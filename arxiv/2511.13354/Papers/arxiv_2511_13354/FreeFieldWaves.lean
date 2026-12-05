module

public import Papers.arxiv_2511_13354.SpectralDecoupling

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Free-Field Shear Waves and Half-Plane Reflection in 1D Hexagonal Quasicrystals

Formalization of Section 4 (`\label{sec4}`,
`\eqref{eq14}`–`\eqref{eq18-2}`) of Tsviatko V. Rangelov, George D. Manolis, and
Petia S. Dineva, *"Half-plane Green\`s function for anti-plane elastic 1D hexagonal QCs"*
(`arXiv:2511.13354`, CC0 1.0):
1. Full-plane harmonic shear wave ansatz, `C^∞` regularity, partial derivatives and scalar
   Laplacian, coupled/decoupled dispersion matrices, PDE-to-dispersion equivalence
   (`\eqref{eq14-1}` ↔ `\eqref{eq16}`), orthogonal decoupling (`\eqref{eq16}` ↔ `\eqref{eq17}`),
   and dispersion determinant factorization (`\eqref{eq17-1}`);
2. Fast (`S_1`) and slow (`S_2`) shear polarizations (`[ζ¹ | ζ²] = Q I₂`, `\eqref{eq17-3}`),
   unit-norm orthogonality, full-plane incident waves (`\eqref{eq18}`), and mode classification;
3. Half-plane free-field solutions (`\eqref{eq18-1}`–`\eqref{eq18-2}`), standing-wave cosine
   identity, global `C^∞` Helmholtz satisfaction, traction-free boundary along `x₂ = 0`,
   mode-preserving reflection uniqueness, and concrete `(4, 1, 3)` witnesses.

## Source correspondence

Corresponds to `RMD_QCs.tex` (Section 4, lines 289–360):
- `\label{eq14}`: `planeWaveFactor`, `incidentShearWave`, `incidentShearPhonon`,
  `incidentShearPhason`, `contDiff_planeWaveFactor`, `planarScalarLaplacian_planeWaveFactor`
- `\label{eq14-1}` ↔ `\label{eq16}`: `qcDispersionMatrix`, `qcHelmholtzOp_incidentShearWave_eq`,
  `qcHelmholtzOp_incidentShearWave_eq_zero_iff`
- `\label{eq17}` & `\label{eq17-1}`: `qcDecoupledDispersionMatrix`,
  `det_qcDecoupledDispersionMatrix`, `det_qcDispersionMatrix_eq`,
  `qcDispersionMatrix_mulVec_eq_zero_iff_decoupled`
- `\label{eq17-2}` & `\label{eq17-3}`: `fastPolarization`, `slowPolarization`,
  `qcRotationMatrixC_mulVec_basisZero`, `qcRotationMatrixC_mulVec_basisOne`,
  `qcRotationMatrixC_eq_polarizations`, `fastPolarization_dotProduct_slowPolarization`
- `\label{eq18}`: `fastShearIncidentWave`, `slowShearIncidentWave`,
  `qcHelmholtzOp_fastShearIncidentWave`, `qcHelmholtzOp_slowShearIncidentWave`,
  `qcHelmholtzOp_incidentShearWave_classification`
- `\label{eq18-1}` & `\label{eq18-2}`: `freeFieldFactor`, `fastShearFreeField`,
  `slowShearFreeField`, `freeFieldFactor_eq_two_mul_cos`, `qcHelmholtzOp_fastShearFreeField`,
  `qcHelmholtzOp_slowShearFreeField`, `phononTraction_fastShearFreeField_eq_zero`,
  `phasonTraction_fastShearFreeField_eq_zero`, `phononTraction_slowShearFreeField_eq_zero`,
  `phasonTraction_slowShearFreeField_eq_zero`, `modePreservingReflection_fastShear_unique`,
  `modePreservingReflection_slowShear_unique`

## Formalization Notes

Minor non-invalidating typographical notes in `RMD_QCs.tex`:
- Line 300: refers to `φ ∈ (0, π / 2)` as "the incident angle in respect to
  `Ox₂` axis" and `(ζ₁, ζ₂)` as "the direction of the wave propagation", whereas line 330 writes
  "with respect to `Ox₁` axis" for `(cos φ, sin φ)` and `(ζ₁, ζ₂)` is the polarization vector.
- Line 344: writes "traction on `Ox₂` is zero", whereas the half-plane
  `{x | x₂ < 0}` has boundary `x₂ = 0` (`Ox₁` axis, normal `Elasticity.planarBasis 1`), and
  `\eqref{eq18-1}`–`\eqref{eq18-2}` reflect `x₂ ↦ -x₂` so tractions vanish along `x₂ = 0`.
- Line 320: writes `k_i = √(ρ ω² / a_i)`, coinciding with `qcWaveNumber a_i rho omega` for
  `0 ≤ ρ`, `0 < a_i`, `0 ≤ ω` (`qcWaveNumber_eq_sqrt_div`).
-/

public section

namespace Papers.arxiv_2511_13354

open Matrix
open scoped ContDiff

/-! ### Full-Plane Wave Ansatz, Dispersion Matrices, and Similarity Reduction -/

section PlaneWaveAnsatz

private noncomputable def coordCLM (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) j)

private lemma coordCLM_planarBasis (j k : Fin 2) :
    coordCLM j (Elasticity.planarBasis k) = if k = j then 1 else 0 := by
  change ((Elasticity.planarBasis k j : ℝ) : ℂ) = if k = j then 1 else 0
  fin_cases j <;> fin_cases k <;> simp [Elasticity.planarBasis_apply]

private noncomputable def obliqueWaveFactor (kx ky : ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * (kx * (x 0 : ℂ) + ky * (x 1 : ℂ)))

private noncomputable def obliquePhaseCLM (kx ky : ℂ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  (Complex.I * kx) • coordCLM 0 + (Complex.I * ky) • coordCLM 1

private lemma obliqueWaveFactor_eq_comp (kx ky : ℂ) :
    obliqueWaveFactor kx ky = fun x ↦ Complex.exp (obliquePhaseCLM kx ky x) := by
  ext x; simp only [obliqueWaveFactor, obliquePhaseCLM, add_apply, smul_apply, smul_eq_mul,
    coordCLM, ContinuousLinearMap.comp_apply, PiLp.proj_apply, Complex.ofRealCLM_apply]
  congr 1; ring

private lemma contDiff_obliqueWaveFactor (kx ky : ℂ) :
    ContDiff ℝ ∞ (obliqueWaveFactor kx ky) := by
  rw [obliqueWaveFactor_eq_comp]; exact Complex.contDiff_exp.comp (obliquePhaseCLM kx ky).contDiff

private lemma planarPartial_obliqueWaveFactor (kx ky : ℂ) (j : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial j (obliqueWaveFactor kx ky) x =
      Complex.I * (if j = 0 then kx else ky) * obliqueWaveFactor kx ky x := by
  have hf : HasFDerivAt (obliqueWaveFactor kx ky)
      (obliqueWaveFactor kx ky x • obliquePhaseCLM kx ky) x := by
    rw [obliqueWaveFactor_eq_comp]; exact (obliquePhaseCLM kx ky).hasFDerivAt.cexp
  rw [hf.planarPartial j]
  change obliqueWaveFactor kx ky x *
    ((Complex.I * kx) * coordCLM 0 (Elasticity.planarBasis j) +
      (Complex.I * ky) * coordCLM 1 (Elasticity.planarBasis j)) = _
  rw [coordCLM_planarBasis, coordCLM_planarBasis]
  fin_cases j <;> norm_num <;> ring

private lemma planarScalarLaplacian_const_mul (c : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (fun y ↦ c * f y) x =
      c * Elasticity.planarScalarLaplacian f x := by
  have hp : ∀ j : Fin 2,
      Elasticity.planarPartial j (fun y ↦ c * f y) = fun y ↦ c * Elasticity.planarPartial j f y :=
    fun j ↦ funext fun y ↦ Elasticity.planarPartial_const_mul j c f y
  rw [Elasticity.planarScalarLaplacian_def, hp 0, hp 1, Elasticity.planarPartial_const_mul,
    Elasticity.planarPartial_const_mul, Elasticity.planarScalarLaplacian_def]; ring

private lemma planarScalarLaplacian_obliqueWaveFactor (kx ky : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (obliqueWaveFactor kx ky) x =
      -(kx ^ 2 + ky ^ 2) * obliqueWaveFactor kx ky x := by
  have hp : ∀ j : Fin 2, Elasticity.planarPartial j (obliqueWaveFactor kx ky) =
      fun y ↦ (Complex.I * (if j = 0 then kx else ky)) * obliqueWaveFactor kx ky y :=
    fun j ↦ funext (planarPartial_obliqueWaveFactor kx ky j)
  rw [Elasticity.planarScalarLaplacian_def, hp 0, hp 1, Elasticity.planarPartial_const_mul,
    Elasticity.planarPartial_const_mul, planarPartial_obliqueWaveFactor,
    planarPartial_obliqueWaveFactor]
  simp only [↓reduceIte, Fin.reduceEq]
  linear_combination (kx ^ 2 + ky ^ 2) * obliqueWaveFactor kx ky x * Complex.I_sq

/-- Scalar plane-wave propagation factor `exp(i k (x₀ cos φ + x₁ sin φ))`. -/
noncomputable def planeWaveFactor (k phi : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * ((x 0 * Real.cos phi + x 1 * Real.sin phi : ℝ) : ℂ))

/-- Definitional unfolding of `planeWaveFactor`. -/
lemma planeWaveFactor_def (k phi : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeWaveFactor k phi x =
      Complex.exp (Complex.I * (k : ℂ) * ((x 0 * Real.cos phi + x 1 * Real.sin phi : ℝ) : ℂ)) := by
  rfl

private lemma planeWaveFactor_eq_oblique (k phi : ℝ) :
    planeWaveFactor k phi =
      obliqueWaveFactor ((k * Real.cos phi : ℝ) : ℂ) ((k * Real.sin phi : ℝ) : ℂ) := by
  ext x; rw [planeWaveFactor_def, obliqueWaveFactor]; congr 1; push_cast; ring

/-- At zero wavenumber `k = 0`, `planeWaveFactor 0 phi x = 1`. -/
@[simp, grind =] lemma planeWaveFactor_zero_wavenumber (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : planeWaveFactor 0 phi x = 1 := by
  simp [planeWaveFactor_def]

/-- At the origin `x = 0`, `planeWaveFactor k phi 0 = 1`. -/
@[simp, grind =] lemma planeWaveFactor_zero_point (k phi : ℝ) :
    planeWaveFactor k phi 0 = 1 := by
  simp [planeWaveFactor_def]

/-- The plane-wave factor `planeWaveFactor k phi x` is everywhere nonzero. -/
theorem planeWaveFactor_ne_zero (k phi : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeWaveFactor k phi x ≠ 0 := by exact Complex.exp_ne_zero _

/-- Symmetry along `x₁ = 0`: `planeWaveFactor k (-phi) x = planeWaveFactor k phi x`. -/
lemma planeWaveFactor_neg_angle_of_coord_one_eq_zero (k phi : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx1 : x 1 = 0) :
    planeWaveFactor k (-phi) x = planeWaveFactor k phi x := by
  simp [planeWaveFactor_def, hx1]

/-- Global `C^∞` smoothness of `planeWaveFactor k phi` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_planeWaveFactor (k phi : ℝ) : ContDiff ℝ ∞ (planeWaveFactor k phi) := by
  rw [planeWaveFactor_eq_oblique]; exact contDiff_obliqueWaveFactor _ _

/-- Pointwise differentiability of `planeWaveFactor k phi`. -/
lemma differentiableAt_planeWaveFactor (k phi : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (planeWaveFactor k phi) x :=
  (contDiff_planeWaveFactor k phi).contDiffAt.differentiableAt (by simp)

/-- First coordinate partial derivative
`∂₀ (planeWaveFactor k phi) x = i k cos φ * planeWaveFactor k phi x`. -/
theorem planarPartial_planeWaveFactor_zero (k phi : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial 0 (planeWaveFactor k phi) x =
      Complex.I * (k : ℂ) * (Real.cos phi : ℂ) * planeWaveFactor k phi x := by
  rw [planeWaveFactor_eq_oblique, planarPartial_obliqueWaveFactor]
  simp only [Fin.isValue, ↓reduceIte]; push_cast; ring

/-- Second coordinate partial derivative
`∂₁ (planeWaveFactor k phi) x = i k sin φ * planeWaveFactor k phi x`. -/
theorem planarPartial_planeWaveFactor_one (k phi : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial 1 (planeWaveFactor k phi) x =
      Complex.I * (k : ℂ) * (Real.sin phi : ℂ) * planeWaveFactor k phi x := by
  rw [planeWaveFactor_eq_oblique, planarPartial_obliqueWaveFactor]
  simp only [Fin.isValue, Fin.reduceEq, ite_false]; push_cast; ring

/-- Scalar Laplacian identity `Δ (planeWaveFactor k phi) x = -k² * planeWaveFactor k phi x`. -/
theorem planarScalarLaplacian_planeWaveFactor (k phi : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (planeWaveFactor k phi) x =
      -((k ^ 2 : ℝ) : ℂ) * planeWaveFactor k phi x := by
  rw [planeWaveFactor_eq_oblique, planarScalarLaplacian_obliqueWaveFactor]
  congr 1; norm_cast; linear_combination -k ^ 2 * Real.sin_sq_add_cos_sq phi

/-- Incident shear plane-wave ansatz
`(u^{in}_3, w^{in}_3) = A ζ exp(i k (x₀ cos φ + x₁ sin φ))`. -/
noncomputable def incidentShearWave (A : ℂ) (zeta : Fin 2 → ℂ) (k phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  fun i ↦ A * zeta i * planeWaveFactor k phi x

/-- Definitional unfolding of `incidentShearWave`. -/
lemma incidentShearWave_def (A : ℂ) (zeta : Fin 2 → ℂ) (k phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    incidentShearWave A zeta k phi x = fun i ↦ A * zeta i * planeWaveFactor k phi x := by rfl

/-- Coordinatewise evaluation of `incidentShearWave`. -/
@[simp, grind =] lemma incidentShearWave_apply (A : ℂ) (zeta : Fin 2 → ℂ) (k phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    incidentShearWave A zeta k phi x i = A * zeta i * planeWaveFactor k phi x := by rfl

/-- Phonon displacement component `u^{in}_3` of `incidentShearWave`. -/
noncomputable def incidentShearPhonon (A : ℂ) (zeta : Fin 2 → ℂ) (k phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ := incidentShearWave A zeta k phi x 0

/-- Definitional unfolding of `incidentShearPhonon`. -/
lemma incidentShearPhonon_def (A : ℂ) (zeta : Fin 2 → ℂ) (k phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    incidentShearPhonon A zeta k phi x = A * zeta 0 * planeWaveFactor k phi x := by rfl

/-- Zero amplitude gives zero incident shear phonon displacement. -/
@[simp, grind =] lemma incidentShearPhonon_zero_amp (zeta : Fin 2 → ℂ) (k phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : incidentShearPhonon 0 zeta k phi x = 0 := by
  simp [incidentShearPhonon_def]

/-- Phason displacement component `w^{in}_3` of `incidentShearWave`. -/
noncomputable def incidentShearPhason (A : ℂ) (zeta : Fin 2 → ℂ) (k phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ := incidentShearWave A zeta k phi x 1

/-- Definitional unfolding of `incidentShearPhason`. -/
lemma incidentShearPhason_def (A : ℂ) (zeta : Fin 2 → ℂ) (k phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    incidentShearPhason A zeta k phi x = A * zeta 1 * planeWaveFactor k phi x := by rfl

/-- Zero amplitude gives zero incident shear phason displacement. -/
@[simp, grind =] lemma incidentShearPhason_zero_amp (zeta : Fin 2 → ℂ) (k phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : incidentShearPhason 0 zeta k phi x = 0 := by
  simp [incidentShearPhason_def]

/-- Global `C^∞` smoothness of `incidentShearPhonon A zeta k phi`. -/
theorem contDiff_incidentShearPhonon (A : ℂ) (zeta : Fin 2 → ℂ) (k phi : ℝ) :
    ContDiff ℝ ∞ (incidentShearPhonon A zeta k phi) := by
  exact contDiff_const.mul (contDiff_planeWaveFactor k phi)

/-- Global `C^∞` smoothness of `incidentShearPhason A zeta k phi`. -/
theorem contDiff_incidentShearPhason (A : ℂ) (zeta : Fin 2 → ℂ) (k phi : ℝ) :
    ContDiff ℝ ∞ (incidentShearPhason A zeta k phi) := by
  exact contDiff_const.mul (contDiff_planeWaveFactor k phi)

/-- Global `C^∞` smoothness of the vector field `incidentShearWave A zeta k phi`. -/
theorem contDiff_incidentShearWave (A : ℂ) (zeta : Fin 2 → ℂ) (k phi : ℝ) :
    ContDiff ℝ ∞ (incidentShearWave A zeta k phi) := by
  exact contDiff_pi.mpr fun _ ↦ contDiff_const.mul (contDiff_planeWaveFactor k phi)

/-- Coupled plane-wave dispersion matrix `-k² C + ρ ω² I₂`. -/
def qcDispersionMatrix (c44 R3 K2 rho omega k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -((k ^ 2 : ℝ) : ℂ) • qcConstitutiveMatrixC c44 R3 K2 + qcFrequencyMatrixC rho omega

/-- Definitional unfolding of `qcDispersionMatrix`. -/
lemma qcDispersionMatrix_def (c44 R3 K2 rho omega k : ℝ) :
    qcDispersionMatrix c44 R3 K2 rho omega k =
      -((k ^ 2 : ℝ) : ℂ) • qcConstitutiveMatrixC c44 R3 K2 + qcFrequencyMatrixC rho omega := by
  rfl

/-- Entrywise evaluation of `qcDispersionMatrix`. -/
@[simp, grind =] lemma qcDispersionMatrix_apply (c44 R3 K2 rho omega k : ℝ) (i j : Fin 2) :
    qcDispersionMatrix c44 R3 K2 rho omega k i j =
      if i = 0 then
        (if j = 0 then -(c44 : ℂ) * (k : ℂ) ^ 2 + (rho : ℂ) * (omega : ℂ) ^ 2
        else -(R3 : ℂ) * (k : ℂ) ^ 2)
      else
        (if j = 0 then -(R3 : ℂ) * (k : ℂ) ^ 2
        else -(K2 : ℂ) * (k : ℂ) ^ 2 + (rho : ℂ) * (omega : ℂ) ^ 2) := by
  fin_cases i <;> fin_cases j <;>
    simp [qcDispersionMatrix_def, qcConstitutiveMatrixC_apply, qcConstitutiveMatrix_apply,
      qcFrequencyMatrixC_apply] <;> ring

/-- Symmetry of `qcDispersionMatrix`. -/
@[simp] lemma qcDispersionMatrix_isSymm (c44 R3 K2 rho omega k : ℝ) :
    (qcDispersionMatrix c44 R3 K2 rho omega k).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- At zero wavenumber `k = 0`, `qcDispersionMatrix` reduces to `qcFrequencyMatrixC`. -/
@[simp, grind =] lemma qcDispersionMatrix_zero_wavenumber (c44 R3 K2 rho omega : ℝ) :
    qcDispersionMatrix c44 R3 K2 rho omega 0 = qcFrequencyMatrixC rho omega := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Decoupled plane-wave dispersion matrix `-k² diag(a₁, a₂) + ρ ω² I₂`. -/
def qcDecoupledDispersionMatrix (a1 a2 rho omega k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -((k ^ 2 : ℝ) : ℂ) • qcDiagMatrixC a1 a2 + qcFrequencyMatrixC rho omega

/-- Definitional unfolding of `qcDecoupledDispersionMatrix`. -/
lemma qcDecoupledDispersionMatrix_def (a1 a2 rho omega k : ℝ) :
    qcDecoupledDispersionMatrix a1 a2 rho omega k =
      -((k ^ 2 : ℝ) : ℂ) • qcDiagMatrixC a1 a2 + qcFrequencyMatrixC rho omega := by rfl

/-- Entrywise evaluation of `qcDecoupledDispersionMatrix`. -/
@[simp, grind =] lemma qcDecoupledDispersionMatrix_apply (a1 a2 rho omega k : ℝ) (i j : Fin 2) :
    qcDecoupledDispersionMatrix a1 a2 rho omega k i j =
      if i = j then
        -((k : ℂ) ^ 2) * (if i = 0 then (a1 : ℂ) else (a2 : ℂ)) + (rho : ℂ) * (omega : ℂ) ^ 2
      else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [qcDecoupledDispersionMatrix_def, qcDiagMatrixC_apply, qcDiagMatrix_apply,
      qcFrequencyMatrixC_apply]

/-- Symmetry of `qcDecoupledDispersionMatrix`. -/
@[simp] lemma qcDecoupledDispersionMatrix_isSymm (a1 a2 rho omega k : ℝ) :
    (qcDecoupledDispersionMatrix a1 a2 rho omega k).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- At zero wavenumber `k = 0`, `qcDecoupledDispersionMatrix` reduces to `qcFrequencyMatrixC`. -/
@[simp, grind =] lemma qcDecoupledDispersionMatrix_zero_wavenumber (a1 a2 rho omega : ℝ) :
    qcDecoupledDispersionMatrix a1 a2 rho omega 0 = qcFrequencyMatrixC rho omega := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Determinant factorization
`det(-k² diag(a₁, a₂) + ρ ω² I₂) = (-a₁ k² + ρ ω²)(-a₂ k² + ρ ω²)`. -/
theorem det_qcDecoupledDispersionMatrix (a1 a2 rho omega k : ℝ) :
    (qcDecoupledDispersionMatrix a1 a2 rho omega k).det =
      ((-a1 * k ^ 2 + rho * omega ^ 2 : ℝ) : ℂ) *
        ((-a2 * k ^ 2 + rho * omega ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [qcDecoupledDispersionMatrix_apply, Fin.isValue, ↓reduceIte,
    (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0))]
  push_cast; ring

/-- Algebraic reduction of `qcHelmholtzOp` on an incident plane-wave ansatz to
`(A * planeWaveFactor k phi x) • (qcDispersionMatrix c44 R3 K2 rho omega k *ᵥ zeta)`. -/
theorem qcHelmholtzOp_incidentShearWave_eq (c44 R3 K2 rho omega : ℝ) (A : ℂ)
    (zeta : Fin 2 → ℂ) (k phi : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    qcHelmholtzOp c44 R3 K2 rho omega
        (incidentShearPhonon A zeta k phi) (incidentShearPhason A zeta k phi) x =
      (A * planeWaveFactor k phi x) •
        (qcDispersionMatrix c44 R3 K2 rho omega k *ᵥ zeta) := by
  have hlap : ∀ i : Fin 2, Elasticity.planarScalarLaplacian
      (fun y ↦ A * zeta i * planeWaveFactor k phi y) x =
      (A * zeta i) * (-((k ^ 2 : ℝ) : ℂ) * planeWaveFactor k phi x) := fun i ↦ by
    rw [planarScalarLaplacian_const_mul, planarScalarLaplacian_planeWaveFactor]
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    · simp only [qcHelmholtzOp_zero_apply, qcHelmholtzOp_one_apply,
        show incidentShearPhonon A zeta k phi = fun y ↦ A * zeta 0 * planeWaveFactor k phi y from
          funext (incidentShearPhonon_def A zeta k phi),
        show incidentShearPhason A zeta k phi = fun y ↦ A * zeta 1 * planeWaveFactor k phi y from
          funext (incidentShearPhason_def A zeta k phi),
        hlap, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        qcDispersionMatrix_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
      push_cast; ring

/-- For nonzero amplitude `A ≠ 0`, the incident shear plane wave solves `qcHelmholtzOp = 0` at `x`
if and only if `qcDispersionMatrix c44 R3 K2 rho omega k *ᵥ zeta = 0`. -/
theorem qcHelmholtzOp_incidentShearWave_eq_zero_iff (c44 R3 K2 rho omega : ℝ)
    {A : ℂ} (hA : A ≠ 0) (zeta : Fin 2 → ℂ) (k phi : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    qcHelmholtzOp c44 R3 K2 rho omega
        (incidentShearPhonon A zeta k phi) (incidentShearPhason A zeta k phi) x = 0 ↔
      qcDispersionMatrix c44 R3 K2 rho omega k *ᵥ zeta = 0 := by
  rw [qcHelmholtzOp_incidentShearWave_eq, smul_eq_zero]
  have hfac : A * planeWaveFactor k phi x ≠ 0 :=
    mul_ne_zero hA (planeWaveFactor_ne_zero k phi x)
  exact ⟨fun h ↦ h.resolve_left hfac, Or.inr⟩

private lemma matrix_map_ofReal_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Similarity diagonalization of `qcDispersionMatrix` from an orthogonal diagonalizing rotation
`Q(ψ)ᵀ C Q(ψ) = diag(a₁, a₂)`. -/
theorem qcRotationMatrixC_transpose_mul_qcDispersionMatrix_mul_of_diag
    (c44 R3 K2 rho omega k psi a1 a2 : ℝ)
    (hdiag : (qcRotationMatrix psi)ᵀ * qcConstitutiveMatrix c44 R3 K2 * qcRotationMatrix psi =
      qcDiagMatrix a1 a2) :
    (qcRotationMatrixC psi)ᵀ * qcDispersionMatrix c44 R3 K2 rho omega k *
        qcRotationMatrixC psi =
      qcDecoupledDispersionMatrix a1 a2 rho omega k := by
  have hdiagC :
      (qcRotationMatrixC psi)ᵀ * qcConstitutiveMatrixC c44 R3 K2 * qcRotationMatrixC psi =
        qcDiagMatrixC a1 a2 := by
    rw [qcRotationMatrixC_def, qcConstitutiveMatrixC_def, qcDiagMatrixC_def,
      ← Matrix.transpose_map, matrix_map_ofReal_mul, matrix_map_ofReal_mul, hdiag]
  rw [qcDispersionMatrix_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    hdiagC, qcRotationMatrixC_transpose_mul_qcFrequencyMatrixC_mul,
    qcDecoupledDispersionMatrix_def]

/-- Under `IsWellPosedQC c44 R3 K2`, `Q_ℂ(ψ)ᵀ * qcDispersionMatrix * Q_ℂ(ψ)` equals
`qcDecoupledDispersionMatrix a₁ a₂`. -/
theorem qcRotationMatrixC_transpose_mul_qcDispersionMatrix_mul
    {c44 R3 K2 : ℝ} (h : IsWellPosedQC c44 R3 K2) (rho omega k : ℝ) :
    (qcRotationMatrixC (qcAngle c44 R3 K2))ᵀ * qcDispersionMatrix c44 R3 K2 rho omega k *
        qcRotationMatrixC (qcAngle c44 R3 K2) =
      qcDecoupledDispersionMatrix (qcEigenvaluePos c44 R3 K2) (qcEigenvalueNeg c44 R3 K2)
        rho omega k :=
  qcRotationMatrixC_transpose_mul_qcDispersionMatrix_mul_of_diag c44 R3 K2 rho omega k
    (qcAngle c44 R3 K2) (qcEigenvaluePos c44 R3 K2) (qcEigenvalueNeg c44 R3 K2)
    (qcRotationMatrix_transpose_mul_qcConstitutiveMatrix_mul h)

/-- Unconditional determinant identity:
`det(-k² C + ρ ω² I₂) = (-a₁ k² + ρ ω²)(-a₂ k² + ρ ω²)`. -/
theorem det_qcDispersionMatrix_eq (c44 R3 K2 rho omega k : ℝ) :
    (qcDispersionMatrix c44 R3 K2 rho omega k).det =
      ((-qcEigenvaluePos c44 R3 K2 * k ^ 2 + rho * omega ^ 2 : ℝ) : ℂ) *
        ((-qcEigenvalueNeg c44 R3 K2 * k ^ 2 + rho * omega ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [qcDispersionMatrix_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
  norm_cast
  linear_combination -k ^ 4 * qcEigenvaluePos_mul_qcEigenvalueNeg c44 R3 K2 +
    rho * omega ^ 2 * k ^ 2 * qcEigenvaluePos_add_qcEigenvalueNeg c44 R3 K2

/-- General dispersion decoupling equivalence from an orthogonal diagonalization
`Q(ψ)ᵀ C Q(ψ) = diag(a₁, a₂)`. -/
theorem qcDispersionMatrix_mulVec_eq_zero_iff_decoupled_of_diag
    (c44 R3 K2 rho omega k psi a1 a2 : ℝ)
    (hdiag : (qcRotationMatrix psi)ᵀ * qcConstitutiveMatrix c44 R3 K2 * qcRotationMatrix psi =
      qcDiagMatrix a1 a2) (tau : Fin 2 → ℂ) :
    qcDispersionMatrix c44 R3 K2 rho omega k *ᵥ (qcRotationMatrixC psi *ᵥ tau) = 0 ↔
      qcDecoupledDispersionMatrix a1 a2 rho omega k *ᵥ tau = 0 := by
  have hsim := qcRotationMatrixC_transpose_mul_qcDispersionMatrix_mul_of_diag
    c44 R3 K2 rho omega k psi a1 a2 hdiag
  have hmul : qcDecoupledDispersionMatrix a1 a2 rho omega k *ᵥ tau =
      (qcRotationMatrixC psi)ᵀ *ᵥ
        (qcDispersionMatrix c44 R3 K2 rho omega k *ᵥ (qcRotationMatrixC psi *ᵥ tau)) := by
    rw [← hsim, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hmul]
  refine ⟨fun hv ↦ by rw [hv, Matrix.mulVec_zero], fun hv ↦ ?_⟩
  have hback := congr_arg (qcRotationMatrixC psi).mulVec hv
  rwa [Matrix.mulVec_mulVec, qcRotationMatrixC_mul_transpose, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hback

/-- Under `IsWellPosedQC c44 R3 K2`, `qcDispersionMatrix *ᵥ (Q_ℂ(ψ) *ᵥ τ) = 0 ↔
qcDecoupledDispersionMatrix *ᵥ τ = 0`. -/
theorem qcDispersionMatrix_mulVec_eq_zero_iff_decoupled
    {c44 R3 K2 : ℝ} (h : IsWellPosedQC c44 R3 K2) (rho omega k : ℝ) (tau : Fin 2 → ℂ) :
    qcDispersionMatrix c44 R3 K2 rho omega k *ᵥ
        (qcRotationMatrixC (qcAngle c44 R3 K2) *ᵥ tau) = 0 ↔
      qcDecoupledDispersionMatrix (qcEigenvaluePos c44 R3 K2) (qcEigenvalueNeg c44 R3 K2)
        rho omega k *ᵥ tau = 0 :=
  qcDispersionMatrix_mulVec_eq_zero_iff_decoupled_of_diag c44 R3 K2 rho omega k
    (qcAngle c44 R3 K2) (qcEigenvaluePos c44 R3 K2) (qcEigenvalueNeg c44 R3 K2)
    (qcRotationMatrix_transpose_mul_qcConstitutiveMatrix_mul h) tau

end PlaneWaveAnsatz

/-! ### Fast (`S_1`) and Slow (`S_2`) Incident Shear Modes and Mode Classification -/

section FastAndSlowShearModes

/-- Fast shear mode polarization vector `ζ¹ = (cos ψ, sin ψ)`, independent of incident angle. -/
noncomputable def fastPolarization (c44 R3 K2 : ℝ) : Fin 2 → ℂ :=
  fun i ↦ if i = 0 then (Real.cos (qcAngle c44 R3 K2) : ℂ) else (Real.sin (qcAngle c44 R3 K2) : ℂ)

/-- Definitional unfolding of `fastPolarization`. -/
lemma fastPolarization_def (c44 R3 K2 : ℝ) :
    fastPolarization c44 R3 K2 = fun i ↦
      if i = 0 then (Real.cos (qcAngle c44 R3 K2) : ℂ)
      else (Real.sin (qcAngle c44 R3 K2) : ℂ) := by rfl

/-- Coordinate evaluation of `fastPolarization`. -/
lemma fastPolarization_apply (c44 R3 K2 : ℝ) (i : Fin 2) :
    fastPolarization c44 R3 K2 i =
      if i = 0 then (Real.cos (qcAngle c44 R3 K2) : ℂ)
      else (Real.sin (qcAngle c44 R3 K2) : ℂ) := by rfl

/-- Zeroth coordinate of `fastPolarization`. -/
@[simp, grind =] lemma fastPolarization_zero_apply (c44 R3 K2 : ℝ) :
    fastPolarization c44 R3 K2 0 = (Real.cos (qcAngle c44 R3 K2) : ℂ) := by rfl

/-- First coordinate of `fastPolarization`. -/
@[simp, grind =] lemma fastPolarization_one_apply (c44 R3 K2 : ℝ) :
    fastPolarization c44 R3 K2 1 = (Real.sin (qcAngle c44 R3 K2) : ℂ) := by rfl

/-- Slow shear mode polarization vector `ζ² = (-sin ψ, cos ψ)`, independent of incident angle. -/
noncomputable def slowPolarization (c44 R3 K2 : ℝ) : Fin 2 → ℂ :=
  fun i ↦
    if i = 0 then (-Real.sin (qcAngle c44 R3 K2) : ℂ) else (Real.cos (qcAngle c44 R3 K2) : ℂ)

/-- Definitional unfolding of `slowPolarization`. -/
lemma slowPolarization_def (c44 R3 K2 : ℝ) :
    slowPolarization c44 R3 K2 = fun i ↦
      if i = 0 then (-Real.sin (qcAngle c44 R3 K2) : ℂ)
      else (Real.cos (qcAngle c44 R3 K2) : ℂ) := by rfl

/-- Coordinate evaluation of `slowPolarization`. -/
lemma slowPolarization_apply (c44 R3 K2 : ℝ) (i : Fin 2) :
    slowPolarization c44 R3 K2 i =
      if i = 0 then (-Real.sin (qcAngle c44 R3 K2) : ℂ)
      else (Real.cos (qcAngle c44 R3 K2) : ℂ) := by rfl

/-- Zeroth coordinate of `slowPolarization`. -/
@[simp, grind =] lemma slowPolarization_zero_apply (c44 R3 K2 : ℝ) :
    slowPolarization c44 R3 K2 0 = (-Real.sin (qcAngle c44 R3 K2) : ℂ) := by rfl

/-- First coordinate of `slowPolarization`. -/
@[simp, grind =] lemma slowPolarization_one_apply (c44 R3 K2 : ℝ) :
    slowPolarization c44 R3 K2 1 = (Real.cos (qcAngle c44 R3 K2) : ℂ) := by rfl

/-- Rotation column image `Q_ℂ(ψ) *ᵥ (1, 0) = fastPolarization c44 R3 K2`. -/
theorem qcRotationMatrixC_mulVec_basisZero (c44 R3 K2 : ℝ) :
    qcRotationMatrixC (qcAngle c44 R3 K2) *ᵥ (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0) =
      fastPolarization c44 R3 K2 := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, qcRotationMatrixC_apply, qcRotationMatrix_apply]

/-- Rotation column image `Q_ℂ(ψ) *ᵥ (0, 1) = slowPolarization c44 R3 K2`. -/
theorem qcRotationMatrixC_mulVec_basisOne (c44 R3 K2 : ℝ) :
    qcRotationMatrixC (qcAngle c44 R3 K2) *ᵥ (fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 1) =
      slowPolarization c44 R3 K2 := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, qcRotationMatrixC_apply, qcRotationMatrix_apply]

/-- Matrix column identity `[ζ¹ | ζ²] = Q_ℂ(ψ) I₂`. -/
theorem qcRotationMatrixC_eq_polarizations (c44 R3 K2 : ℝ) :
    qcRotationMatrixC (qcAngle c44 R3 K2) * (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of fun i j ↦
        if j = 0 then fastPolarization c44 R3 K2 i else slowPolarization c44 R3 K2 i := by
  rw [Matrix.mul_one]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [qcRotationMatrixC_apply, qcRotationMatrix_apply]

/-- For `R3 ≠ 0`, `fastPolarization` equals the complexification of `qcEigenvectorOne`. -/
theorem fastPolarization_eq_ofReal_eigenvectorOne {c44 R3 K2 : ℝ} (hR3 : R3 ≠ 0) :
    fastPolarization c44 R3 K2 = fun i ↦ (qcEigenvectorOne c44 R3 K2 i : ℂ) := by
  ext i; rw [qcEigenvectorOne_eq_cos_sin hR3]; fin_cases i <;> simp

/-- For `R3 ≠ 0`, `slowPolarization` equals the complexification of `qcEigenvectorTwo`. -/
theorem slowPolarization_eq_ofReal_eigenvectorTwo {c44 R3 K2 : ℝ} (hR3 : R3 ≠ 0) :
    slowPolarization c44 R3 K2 = fun i ↦ (qcEigenvectorTwo c44 R3 K2 i : ℂ) := by
  ext i; rw [qcEigenvectorTwo_eq_neg_sin_cos hR3]; fin_cases i <;> simp

/-- Unit-dot-product identity `ζ¹ ⬝ᵥ ζ¹ = 1`. -/
theorem fastPolarization_dotProduct_self (c44 R3 K2 : ℝ) :
    fastPolarization c44 R3 K2 ⬝ᵥ fastPolarization c44 R3 K2 = 1 := by
  rw [dotProduct, Fin.sum_univ_two, fastPolarization_zero_apply, fastPolarization_one_apply]
  norm_cast; simpa [sq, add_comm] using Real.sin_sq_add_cos_sq (qcAngle c44 R3 K2)

/-- Unit-dot-product identity `ζ² ⬝ᵥ ζ² = 1`. -/
theorem slowPolarization_dotProduct_self (c44 R3 K2 : ℝ) :
    slowPolarization c44 R3 K2 ⬝ᵥ slowPolarization c44 R3 K2 = 1 := by
  rw [dotProduct, Fin.sum_univ_two, slowPolarization_zero_apply, slowPolarization_one_apply]
  norm_cast; simpa [sq] using Real.sin_sq_add_cos_sq (qcAngle c44 R3 K2)

/-- Squared Euclidean norm `∑ i, ‖fastPolarization c44 R3 K2 i‖ ^ 2 = 1`. -/
theorem fastPolarization_norm_sq_sum (c44 R3 K2 : ℝ) :
    ∑ i : Fin 2, ‖fastPolarization c44 R3 K2 i‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_two, fastPolarization_zero_apply, fastPolarization_one_apply]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact Real.cos_sq_add_sin_sq (qcAngle c44 R3 K2)

/-- Squared Euclidean norm `∑ i, ‖slowPolarization c44 R3 K2 i‖ ^ 2 = 1`. -/
theorem slowPolarization_norm_sq_sum (c44 R3 K2 : ℝ) :
    ∑ i : Fin 2, ‖slowPolarization c44 R3 K2 i‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_two, slowPolarization_zero_apply, slowPolarization_one_apply]
  simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact Real.sin_sq_add_cos_sq (qcAngle c44 R3 K2)

/-- Euclidean `L²` norm `‖WithLp.toLp 2 (fastPolarization c44 R3 K2)‖ = 1`. -/
@[simp] theorem norm_toLp_fastPolarization (c44 R3 K2 : ℝ) :
    ‖WithLp.toLp 2 (fastPolarization c44 R3 K2)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (fastPolarization c44 R3 K2)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; exact fastPolarization_norm_sq_sum c44 R3 K2
  nlinarith [norm_nonneg (WithLp.toLp 2 (fastPolarization c44 R3 K2))]

/-- Euclidean `L²` norm `‖WithLp.toLp 2 (slowPolarization c44 R3 K2)‖ = 1`. -/
@[simp] theorem norm_toLp_slowPolarization (c44 R3 K2 : ℝ) :
    ‖WithLp.toLp 2 (slowPolarization c44 R3 K2)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (slowPolarization c44 R3 K2)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; exact slowPolarization_norm_sq_sum c44 R3 K2
  nlinarith [norm_nonneg (WithLp.toLp 2 (slowPolarization c44 R3 K2))]

/-- `fastPolarization c44 R3 K2` is unconditionally nonzero. -/
theorem fastPolarization_ne_zero (c44 R3 K2 : ℝ) : fastPolarization c44 R3 K2 ≠ 0 := by
  intro h0; have hd := fastPolarization_dotProduct_self c44 R3 K2
  rw [h0, zero_dotProduct] at hd; exact zero_ne_one hd

/-- `slowPolarization c44 R3 K2` is unconditionally nonzero. -/
theorem slowPolarization_ne_zero (c44 R3 K2 : ℝ) : slowPolarization c44 R3 K2 ≠ 0 := by
  intro h0; have hd := slowPolarization_dotProduct_self c44 R3 K2
  rw [h0, zero_dotProduct] at hd; exact zero_ne_one hd

/-- Orthogonality of fast and slow polarization vectors:
`∑ i : Fin 2, fastPolarization c44 R3 K2 i * slowPolarization c44 R3 K2 i = 0`. -/
theorem fastPolarization_dotProduct_slowPolarization (c44 R3 K2 : ℝ) :
    ∑ i : Fin 2, fastPolarization c44 R3 K2 i * slowPolarization c44 R3 K2 i = 0 := by
  rw [Fin.sum_univ_two, fastPolarization_zero_apply, fastPolarization_one_apply,
    slowPolarization_zero_apply, slowPolarization_one_apply]; ring

/-- `fastPolarization` lies in the kernel of `qcDispersionMatrix` at wavenumber `k₁`. -/
theorem qcDispersionMatrix_mulVec_fastPolarization {c44 R3 K2 rho : ℝ}
    (h : IsWellPosedQC c44 R3 K2) (hrho : 0 ≤ rho) (omega : ℝ) :
    qcDispersionMatrix c44 R3 K2 rho omega
        (qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega) *ᵥ
        fastPolarization c44 R3 K2 = 0 := by
  rw [← qcRotationMatrixC_mulVec_basisZero, qcDispersionMatrix_mulVec_eq_zero_iff_decoupled h]
  have hdisp := mul_qcWaveNumber_sq (qcEigenvaluePos_pos h.isPosDefQC) hrho omega
  refine funext (Fin.forall_fin_two.mpr ⟨?_, by simp [Matrix.mulVec, dotProduct]⟩)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, qcDecoupledDispersionMatrix_apply,
    Fin.isValue, ite_true, Fin.reduceEq, ite_false, mul_one, mul_zero, add_zero, Pi.zero_apply]
  exact_mod_cast (by linarith : -(qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega ^ 2) *
    qcEigenvaluePos c44 R3 K2 + rho * omega ^ 2 = 0)

/-- `slowPolarization` lies in the kernel of `qcDispersionMatrix` at wavenumber `k₂`. -/
theorem qcDispersionMatrix_mulVec_slowPolarization {c44 R3 K2 rho : ℝ}
    (h : IsWellPosedQC c44 R3 K2) (hrho : 0 ≤ rho) (omega : ℝ) :
    qcDispersionMatrix c44 R3 K2 rho omega
        (qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega) *ᵥ
        slowPolarization c44 R3 K2 = 0 := by
  rw [← qcRotationMatrixC_mulVec_basisOne, qcDispersionMatrix_mulVec_eq_zero_iff_decoupled h]
  have hdisp := mul_qcWaveNumber_sq (qcEigenvalueNeg_pos h.isPosDefQC) hrho omega
  refine funext (Fin.forall_fin_two.mpr ⟨by simp [Matrix.mulVec, dotProduct], ?_⟩)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, qcDecoupledDispersionMatrix_apply,
    Fin.isValue, ite_true, Fin.reduceEq, ite_false, mul_zero, mul_one, zero_add, Pi.zero_apply]
  exact_mod_cast (by linarith : -(qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega ^ 2) *
    qcEigenvalueNeg c44 R3 K2 + rho * omega ^ 2 = 0)

/-- Fast (`S_1`) incident shear wave `(u^{in,S_1}_3, w^{in,S_1}_3)`. -/
noncomputable def fastShearIncidentWave (c44 R3 K2 rho omega : ℝ) (A : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  incidentShearWave A (fastPolarization c44 R3 K2)
    (qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega) phi x

/-- Definitional unfolding of `fastShearIncidentWave`. -/
lemma fastShearIncidentWave_def (c44 R3 K2 rho omega : ℝ) (A : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fastShearIncidentWave c44 R3 K2 rho omega A phi x =
      incidentShearWave A (fastPolarization c44 R3 K2)
        (qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega) phi x := by rfl

/-- Coordinatewise evaluation of `fastShearIncidentWave`. -/
@[simp, grind =] lemma fastShearIncidentWave_apply (c44 R3 K2 rho omega : ℝ) (A : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    fastShearIncidentWave c44 R3 K2 rho omega A phi x i =
      A * fastPolarization c44 R3 K2 i *
        planeWaveFactor (qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega) phi x := by rfl

/-- Slow (`S_2`) incident shear wave `(u^{in,S_2}_3, w^{in,S_2}_3)`. -/
noncomputable def slowShearIncidentWave (c44 R3 K2 rho omega : ℝ) (A : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  incidentShearWave A (slowPolarization c44 R3 K2)
    (qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega) phi x

/-- Definitional unfolding of `slowShearIncidentWave`. -/
lemma slowShearIncidentWave_def (c44 R3 K2 rho omega : ℝ) (A : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    slowShearIncidentWave c44 R3 K2 rho omega A phi x =
      incidentShearWave A (slowPolarization c44 R3 K2)
        (qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega) phi x := by rfl

/-- Coordinatewise evaluation of `slowShearIncidentWave`. -/
@[simp, grind =] lemma slowShearIncidentWave_apply (c44 R3 K2 rho omega : ℝ) (A : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    slowShearIncidentWave c44 R3 K2 rho omega A phi x i =
      A * slowPolarization c44 R3 K2 i *
        planeWaveFactor (qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega) phi x := by rfl

/-- Global `C^∞` smoothness of `fastShearIncidentWave` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_fastShearIncidentWave (c44 R3 K2 rho omega : ℝ) (A : ℂ) (phi : ℝ) :
    ContDiff ℝ ∞ (fastShearIncidentWave c44 R3 K2 rho omega A phi) := by
  exact contDiff_incidentShearWave A (fastPolarization c44 R3 K2)
    (qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega) phi

/-- Global `C^∞` smoothness of `slowShearIncidentWave` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_slowShearIncidentWave (c44 R3 K2 rho omega : ℝ) (A : ℂ) (phi : ℝ) :
    ContDiff ℝ ∞ (slowShearIncidentWave c44 R3 K2 rho omega A phi) := by
  exact contDiff_incidentShearWave A (slowPolarization c44 R3 K2)
    (qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega) phi

/-- Under `IsWellPosedQC c44 R3 K2` and `0 ≤ rho`, `fastShearIncidentWave` satisfies
`qcHelmholtzOp = 0` everywhere on `ℝ²`. -/
theorem qcHelmholtzOp_fastShearIncidentWave {c44 R3 K2 rho : ℝ}
    (h : IsWellPosedQC c44 R3 K2) (hrho : 0 ≤ rho) (omega : ℝ) (A : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    qcHelmholtzOp c44 R3 K2 rho omega
        (fun y ↦ fastShearIncidentWave c44 R3 K2 rho omega A phi y 0)
        (fun y ↦ fastShearIncidentWave c44 R3 K2 rho omega A phi y 1) x = 0 := by
  have heq := qcHelmholtzOp_incidentShearWave_eq c44 R3 K2 rho omega A (fastPolarization c44 R3 K2)
    (qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega) phi x
  rwa [qcDispersionMatrix_mulVec_fastPolarization h hrho omega, smul_zero] at heq

/-- Under `IsWellPosedQC c44 R3 K2` and `0 ≤ rho`, `slowShearIncidentWave` satisfies
`qcHelmholtzOp = 0` everywhere on `ℝ²`. -/
theorem qcHelmholtzOp_slowShearIncidentWave {c44 R3 K2 rho : ℝ}
    (h : IsWellPosedQC c44 R3 K2) (hrho : 0 ≤ rho) (omega : ℝ) (A : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    qcHelmholtzOp c44 R3 K2 rho omega
        (fun y ↦ slowShearIncidentWave c44 R3 K2 rho omega A phi y 0)
        (fun y ↦ slowShearIncidentWave c44 R3 K2 rho omega A phi y 1) x = 0 := by
  have heq := qcHelmholtzOp_incidentShearWave_eq c44 R3 K2 rho omega A (slowPolarization c44 R3 K2)
    (qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega) phi x
  rwa [qcDispersionMatrix_mulVec_slowPolarization h hrho omega, smul_zero] at heq

private lemma waveNumber_eq_of_sq_eq {a rho omega k : ℝ} (ha : 0 < a) (hrho : 0 ≤ rho)
    (homega : 0 ≤ omega) (hk : 0 ≤ k) (heq : -a * k ^ 2 + rho * omega ^ 2 = 0) :
    k = qcWaveNumber a rho omega := by
  have hsq : k ^ 2 = rho * omega ^ 2 / a := by field_simp [ha.ne']; linarith
  rw [qcWaveNumber_eq_sqrt_div hrho ha homega, ← hsq, Real.sqrt_sq hk]

/-- Complete Plane-Wave Mode Classification: under `IsWellPosedQC c44 R3 K2`, `0 < rho`, and
`0 < omega`, any nontrivial (`A ≠ 0`, `ζ ≠ 0`) nonnegative-wavenumber (`0 ≤ k`) plane wave
solving `qcHelmholtzOp = 0` at some point `x` must be either the fast (`S_1`) mode `(k₁, ℂˣ · ζ¹)`
or the slow (`S_2`) mode `(k₂, ℂˣ · ζ²)`. -/
theorem qcHelmholtzOp_incidentShearWave_classification
    {c44 R3 K2 rho omega : ℝ} (h : IsWellPosedQC c44 R3 K2)
    (hrho : 0 < rho) (homega : 0 < omega) {A : ℂ} (hA : A ≠ 0)
    {zeta : Fin 2 → ℂ} (hzeta : zeta ≠ 0) {k : ℝ} (hk : 0 ≤ k)
    (phi : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (heq : qcHelmholtzOp c44 R3 K2 rho omega
      (incidentShearPhonon A zeta k phi) (incidentShearPhason A zeta k phi) x = 0) :
    (k = qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega ∧
      ∃ c : ℂ, c ≠ 0 ∧ zeta = c • fastPolarization c44 R3 K2) ∨
    (k = qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega ∧
      ∃ c : ℂ, c ≠ 0 ∧ zeta = c • slowPolarization c44 R3 K2) := by
  have hdisp := (qcHelmholtzOp_incidentShearWave_eq_zero_iff c44 R3 K2 rho omega hA zeta k phi x).mp
    heq
  let tau : Fin 2 → ℂ := (qcRotationMatrixC (qcAngle c44 R3 K2))ᵀ *ᵥ zeta
  have hzeta_eq : qcRotationMatrixC (qcAngle c44 R3 K2) *ᵥ tau = zeta := by
    simp [tau, Matrix.mulVec_mulVec, qcRotationMatrixC_mul_transpose]
  have hdec : qcDecoupledDispersionMatrix (qcEigenvaluePos c44 R3 K2)
      (qcEigenvalueNeg c44 R3 K2) rho omega k *ᵥ tau = 0 := by
    rwa [← qcDispersionMatrix_mulVec_eq_zero_iff_decoupled h rho omega k tau, hzeta_eq]
  have hcomp : ∀ i : Fin 2, ((-((if i = 0 then qcEigenvaluePos c44 R3 K2
      else qcEigenvalueNeg c44 R3 K2) * k ^ 2) + rho * omega ^ 2 : ℝ) : ℂ) * tau i = 0 := by
    intro i; have hc := congr_fun hdec i
    fin_cases i <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, qcDecoupledDispersionMatrix_apply,
          Fin.isValue, Pi.zero_apply] at hc ⊢
        push_cast at hc ⊢; linear_combination hc
  have htau_cases : tau 0 ≠ 0 ∨ tau 1 ≠ 0 := by
    by_contra hboth; push Not at hboth; apply hzeta
    rw [← hzeta_eq, show tau = 0 from funext (Fin.forall_fin_two.mpr hboth), Matrix.mulVec_zero]
  have hnot_both : ¬ (-qcEigenvaluePos c44 R3 K2 * k ^ 2 + rho * omega ^ 2 = 0 ∧
      -qcEigenvalueNeg c44 R3 K2 * k ^ 2 + rho * omega ^ 2 = 0) := by
    rintro ⟨hd1, hd2⟩
    have hpow : 0 < rho * omega ^ 2 := mul_pos hrho (sq_pos_of_ne_zero homega.ne')
    have hk_pos : 0 < k ^ 2 := lt_of_le_of_ne (sq_nonneg k) fun hk0 ↦ by rw [← hk0] at hd1; linarith
    have hR3 : R3 ≠ 0 := ((isWellPosedQC_iff c44 R3 K2).mp h).2.2.1.ne'
    have hlt := mul_lt_mul_of_pos_right
      (qcEigenvalueNeg_lt_qcEigenvaluePos (c44 := c44) (K2 := K2) (Or.inl hR3)) hk_pos
    linarith
  rcases htau_cases with ht0 | ht1
  · left
    have hc0 : -qcEigenvaluePos c44 R3 K2 * k ^ 2 + rho * omega ^ 2 = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (by simpa using hcomp 0)).resolve_right ht0)
    have htau1 : tau 1 = 0 := (mul_eq_zero.mp (by simpa using hcomp 1)).resolve_left
      (Complex.ofReal_ne_zero.mpr fun hc1 ↦ hnot_both ⟨hc0, hc1⟩)
    have htau_eq : tau = tau 0 • fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0 :=
      funext (Fin.forall_fin_two.mpr ⟨by simp, by simp [htau1]⟩)
    refine ⟨waveNumber_eq_of_sq_eq (qcEigenvaluePos_pos h.isPosDefQC) hrho.le homega.le hk hc0,
      tau 0, ht0, ?_⟩
    rw [← hzeta_eq]; nth_rw 1 [htau_eq]; rw [Matrix.mulVec_smul, qcRotationMatrixC_mulVec_basisZero]
  · right
    have hc1 : -qcEigenvalueNeg c44 R3 K2 * k ^ 2 + rho * omega ^ 2 = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (by simpa using hcomp 1)).resolve_right ht1)
    have htau0 : tau 0 = 0 := (mul_eq_zero.mp (by simpa using hcomp 0)).resolve_left
      (Complex.ofReal_ne_zero.mpr fun hc0 ↦ hnot_both ⟨hc0, hc1⟩)
    have htau_eq : tau = tau 1 • fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 1 :=
      funext (Fin.forall_fin_two.mpr ⟨by simp [htau0], by simp⟩)
    refine ⟨waveNumber_eq_of_sq_eq (qcEigenvalueNeg_pos h.isPosDefQC) hrho.le homega.le hk hc1,
      tau 1, ht1, ?_⟩
    rw [← hzeta_eq]; nth_rw 1 [htau_eq]; rw [Matrix.mulVec_smul, qcRotationMatrixC_mulVec_basisOne]

end FastAndSlowShearModes

/-! ### Half-Plane Free-Field Wave Solutions and Mode-Preserving Reflection Uniqueness -/

section HalfPlaneFreeFields

/-- Half-plane free-field standing/propagating factor
`exp(i k (x₀ cos φ + x₁ sin φ)) + exp(i k (x₀ cos φ - x₁ sin φ))`. -/
noncomputable def freeFieldFactor (k phi : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  planeWaveFactor k phi x + planeWaveFactor k (-phi) x

/-- Definitional unfolding of `freeFieldFactor`. -/
lemma freeFieldFactor_def (k phi : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    freeFieldFactor k phi x = planeWaveFactor k phi x + planeWaveFactor k (-phi) x := by rfl

/-- At zero wavenumber `k = 0`, `freeFieldFactor 0 phi x = 2`. -/
@[simp, grind =] lemma freeFieldFactor_zero_wavenumber (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : freeFieldFactor 0 phi x = 2 := by
  simp [freeFieldFactor_def]; norm_num

/-- At the origin `x = 0`, `freeFieldFactor k phi 0 = 2`. -/
@[simp, grind =] lemma freeFieldFactor_zero_point (k phi : ℝ) :
    freeFieldFactor k phi 0 = 2 := by
  simp [freeFieldFactor_def]; norm_num

/-- Angle-flip invariance `freeFieldFactor k (-phi) x = freeFieldFactor k phi x`. -/
lemma freeFieldFactor_neg_angle (k phi : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    freeFieldFactor k (-phi) x = freeFieldFactor k phi x := by
  rw [freeFieldFactor_def, freeFieldFactor_def, neg_neg, add_comm]

/-- Global `C^∞` smoothness of `freeFieldFactor k phi`. -/
theorem contDiff_freeFieldFactor (k phi : ℝ) : ContDiff ℝ ∞ (freeFieldFactor k phi) := by
  exact (contDiff_planeWaveFactor k phi).add (contDiff_planeWaveFactor k (-phi))

/-- Factorization into horizontal propagation and vertical standing wave:
`freeFieldFactor k phi x = 2 * exp(i k x₀ cos φ) * cos(k x₁ sin φ)`. -/
theorem freeFieldFactor_eq_two_mul_cos (k phi : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    freeFieldFactor k phi x =
      2 * Complex.exp (Complex.I * (k : ℂ) * ((x 0 * Real.cos phi : ℝ) : ℂ)) *
        (Real.cos (k * x 1 * Real.sin phi) : ℂ) := by
  let a : ℂ := Complex.I * (k : ℂ) * ((x 0 * Real.cos phi : ℝ) : ℂ)
  let b : ℂ := ((k * x 1 * Real.sin phi : ℝ) : ℂ)
  have h1 : Complex.I * (k : ℂ) * ((x 0 * Real.cos phi + x 1 * Real.sin phi : ℝ) : ℂ) =
      a + b * Complex.I := by simp only [a, b]; push_cast; ring
  have h2 : Complex.I * (k : ℂ) * ((x 0 * Real.cos (-phi) + x 1 * Real.sin (-phi) : ℝ) : ℂ) =
      a + -(b * Complex.I) := by simp only [a, b, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [freeFieldFactor_def, planeWaveFactor_def, planeWaveFactor_def, h1, h2,
    Complex.exp_add, Complex.exp_add, ← mul_add, Complex.ofReal_cos, Complex.cos]
  simp only [b, neg_mul]; ring

/-- Second coordinate partial derivative of `freeFieldFactor`:
`∂₁ (freeFieldFactor k phi) x = i k sin φ * (planeWaveFactor k φ x - planeWaveFactor k (-φ) x)`. -/
theorem planarPartial_freeFieldFactor_one (k phi : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial 1 (freeFieldFactor k phi) x =
      Complex.I * (k : ℂ) * (Real.sin phi : ℂ) *
        (planeWaveFactor k phi x - planeWaveFactor k (-phi) x) := by
  rw [show freeFieldFactor k phi = fun y ↦ planeWaveFactor k phi y + planeWaveFactor k (-phi) y
      from rfl,
    Elasticity.planarPartial_add 1 (differentiableAt_planeWaveFactor k phi x)
      (differentiableAt_planeWaveFactor k (-phi) x),
    planarPartial_planeWaveFactor_one, planarPartial_planeWaveFactor_one,
    Real.sin_neg, Complex.ofReal_neg]; ring

/-- Vanishing of `∂₁ (freeFieldFactor k phi) x` along the boundary `x₁ = 0`. -/
theorem planarPartial_freeFieldFactor_one_of_coord_one_eq_zero (k phi : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx1 : x 1 = 0) :
    Elasticity.planarPartial 1 (freeFieldFactor k phi) x = 0 := by
  rw [planarPartial_freeFieldFactor_one, planeWaveFactor_neg_angle_of_coord_one_eq_zero k phi hx1,
    sub_self, mul_zero]

private lemma planarScalarLaplacian_add {f g : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Elasticity.planarScalarLaplacian (fun y ↦ f y + g y) x =
      Elasticity.planarScalarLaplacian f x + Elasticity.planarScalarLaplacian g x := by
  have hpart : ∀ l : Fin 2, Elasticity.planarPartial l (fun z ↦ f z + g z) =ᶠ[nhds x]
      fun z ↦ Elasticity.planarPartial l f z + Elasticity.planarPartial l g z := fun l ↦ by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
    exact Elasticity.planarPartial_add l (hyf.differentiableAt (by simp))
      (hyg.differentiableAt (by simp))
  rw [Elasticity.planarScalarLaplacian_def,
    Elasticity.planarPartial_congr_nhds 0 (hpart 0),
    Elasticity.planarPartial_congr_nhds 1 (hpart 1),
    Elasticity.planarPartial_add 0 (hf.differentiableAt_planarPartial 0)
      (hg.differentiableAt_planarPartial 0),
    Elasticity.planarPartial_add 1 (hf.differentiableAt_planarPartial 1)
      (hg.differentiableAt_planarPartial 1),
    Elasticity.planarScalarLaplacian_def, Elasticity.planarScalarLaplacian_def]; ring

/-- Scalar Laplacian identity `Δ (freeFieldFactor k phi) x = -k² * freeFieldFactor k phi x`. -/
theorem planarScalarLaplacian_freeFieldFactor (k phi : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (freeFieldFactor k phi) x =
      -((k ^ 2 : ℝ) : ℂ) * freeFieldFactor k phi x := by
  rw [show freeFieldFactor k phi = fun y ↦ planeWaveFactor k phi y + planeWaveFactor k (-phi) y
      from rfl,
    planarScalarLaplacian_add ((contDiff_planeWaveFactor k phi).contDiffAt.of_le (by simp))
      ((contDiff_planeWaveFactor k (-phi)).contDiffAt.of_le (by simp)),
    planarScalarLaplacian_planeWaveFactor, planarScalarLaplacian_planeWaveFactor]
  dsimp only; ring

/-- Half-plane fast (`S_1`) free-field shear wave. -/
noncomputable def fastShearFreeField (c44 R3 K2 rho omega : ℝ) (A1 : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  fun i ↦ A1 * fastPolarization c44 R3 K2 i *
    freeFieldFactor (qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega) phi x

/-- Definitional unfolding of `fastShearFreeField`. -/
lemma fastShearFreeField_def (c44 R3 K2 rho omega : ℝ) (A1 : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fastShearFreeField c44 R3 K2 rho omega A1 phi x = fun i ↦
      A1 * fastPolarization c44 R3 K2 i *
        freeFieldFactor (qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega) phi x := by rfl

/-- Coordinatewise evaluation of `fastShearFreeField`. -/
@[simp, grind =] lemma fastShearFreeField_apply (c44 R3 K2 rho omega : ℝ) (A1 : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    fastShearFreeField c44 R3 K2 rho omega A1 phi x i =
      A1 * fastPolarization c44 R3 K2 i *
        freeFieldFactor (qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega) phi x := by rfl

/-- Superposition decomposition of `fastShearFreeField` into incident (`φ`) and reflected (`-φ`)
fast shear waves. -/
theorem fastShearFreeField_eq_add_incident (c44 R3 K2 rho omega : ℝ) (A1 : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fastShearFreeField c44 R3 K2 rho omega A1 phi x =
      fastShearIncidentWave c44 R3 K2 rho omega A1 phi x +
        fastShearIncidentWave c44 R3 K2 rho omega A1 (-phi) x := by
  ext i; simp only [Pi.add_apply, fastShearFreeField_apply, fastShearIncidentWave_apply,
    freeFieldFactor_def]; ring

/-- Half-plane slow (`S_2`) free-field shear wave. -/
noncomputable def slowShearFreeField (c44 R3 K2 rho omega : ℝ) (A2 : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  fun i ↦ A2 * slowPolarization c44 R3 K2 i *
    freeFieldFactor (qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega) phi x

/-- Definitional unfolding of `slowShearFreeField`. -/
lemma slowShearFreeField_def (c44 R3 K2 rho omega : ℝ) (A2 : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    slowShearFreeField c44 R3 K2 rho omega A2 phi x = fun i ↦
      A2 * slowPolarization c44 R3 K2 i *
        freeFieldFactor (qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega) phi x := by rfl

/-- Coordinatewise evaluation of `slowShearFreeField`. -/
@[simp, grind =] lemma slowShearFreeField_apply (c44 R3 K2 rho omega : ℝ) (A2 : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    slowShearFreeField c44 R3 K2 rho omega A2 phi x i =
      A2 * slowPolarization c44 R3 K2 i *
        freeFieldFactor (qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega) phi x := by rfl

/-- Superposition decomposition of `slowShearFreeField` into incident (`φ`) and reflected (`-φ`)
slow shear waves. -/
theorem slowShearFreeField_eq_add_incident (c44 R3 K2 rho omega : ℝ) (A2 : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    slowShearFreeField c44 R3 K2 rho omega A2 phi x =
      slowShearIncidentWave c44 R3 K2 rho omega A2 phi x +
        slowShearIncidentWave c44 R3 K2 rho omega A2 (-phi) x := by
  ext i; simp only [Pi.add_apply, slowShearFreeField_apply, slowShearIncidentWave_apply,
    freeFieldFactor_def]; ring

/-- Global `C^∞` smoothness of `fastShearFreeField` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_fastShearFreeField (c44 R3 K2 rho omega : ℝ) (A1 : ℂ) (phi : ℝ) :
    ContDiff ℝ ∞ (fastShearFreeField c44 R3 K2 rho omega A1 phi) := by
  exact contDiff_pi.mpr fun _ ↦ contDiff_const.mul (contDiff_freeFieldFactor _ _)

/-- Global `C^∞` smoothness of `slowShearFreeField` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_slowShearFreeField (c44 R3 K2 rho omega : ℝ) (A2 : ℂ) (phi : ℝ) :
    ContDiff ℝ ∞ (slowShearFreeField c44 R3 K2 rho omega A2 phi) := by
  exact contDiff_pi.mpr fun _ ↦ contDiff_const.mul (contDiff_freeFieldFactor _ _)

private lemma qcHelmholtzOp_scalarFactor_mul_vec (c44 R3 K2 rho omega : ℝ)
    (A : ℂ) (zeta : Fin 2 → ℂ) (k : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hlap : Elasticity.planarScalarLaplacian f x = -((k ^ 2 : ℝ) : ℂ) * f x)
    (hdisp : qcDispersionMatrix c44 R3 K2 rho omega k *ᵥ zeta = 0) :
    qcHelmholtzOp c44 R3 K2 rho omega (fun y ↦ A * zeta 0 * f y) (fun y ↦ A * zeta 1 * f y) x =
      0 := by
  have h0 := congr_fun hdisp 0; have h1 := congr_fun hdisp 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, qcDispersionMatrix_apply,
    Fin.isValue, ite_true, Fin.reduceEq, ite_false, Pi.zero_apply] at h0 h1
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [qcHelmholtzOp_zero_apply, planarScalarLaplacian_const_mul, planarScalarLaplacian_const_mul,
      hlap, Pi.zero_apply]; push_cast at h0 ⊢; linear_combination (A * f x) * h0
  · rw [qcHelmholtzOp_one_apply, planarScalarLaplacian_const_mul, planarScalarLaplacian_const_mul,
      hlap, Pi.zero_apply]; push_cast at h1 ⊢; linear_combination (A * f x) * h1

/-- Under `IsWellPosedQC c44 R3 K2` and `0 ≤ rho`, `fastShearFreeField` satisfies
`qcHelmholtzOp = 0` everywhere on `ℝ²`. -/
theorem qcHelmholtzOp_fastShearFreeField {c44 R3 K2 rho : ℝ}
    (h : IsWellPosedQC c44 R3 K2) (hrho : 0 ≤ rho) (omega : ℝ) (A1 : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    qcHelmholtzOp c44 R3 K2 rho omega
        (fun y ↦ fastShearFreeField c44 R3 K2 rho omega A1 phi y 0)
        (fun y ↦ fastShearFreeField c44 R3 K2 rho omega A1 phi y 1) x = 0 := by
  exact qcHelmholtzOp_scalarFactor_mul_vec c44 R3 K2 rho omega A1 (fastPolarization c44 R3 K2)
    (qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega)
    (freeFieldFactor (qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega) phi)
    (planarScalarLaplacian_freeFieldFactor _ phi x)
    (qcDispersionMatrix_mulVec_fastPolarization h hrho omega)

/-- Under `IsWellPosedQC c44 R3 K2` and `0 ≤ rho`, `slowShearFreeField` satisfies
`qcHelmholtzOp = 0` everywhere on `ℝ²`. -/
theorem qcHelmholtzOp_slowShearFreeField {c44 R3 K2 rho : ℝ}
    (h : IsWellPosedQC c44 R3 K2) (hrho : 0 ≤ rho) (omega : ℝ) (A2 : ℂ) (phi : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    qcHelmholtzOp c44 R3 K2 rho omega
        (fun y ↦ slowShearFreeField c44 R3 K2 rho omega A2 phi y 0)
        (fun y ↦ slowShearFreeField c44 R3 K2 rho omega A2 phi y 1) x = 0 := by
  exact qcHelmholtzOp_scalarFactor_mul_vec c44 R3 K2 rho omega A2 (slowPolarization c44 R3 K2)
    (qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega)
    (freeFieldFactor (qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega) phi)
    (planarScalarLaplacian_freeFieldFactor _ phi x)
    (qcDispersionMatrix_mulVec_slowPolarization h hrho omega)

private lemma normalDerivScalar_planarBasis_one_const_mul_freeField (c : ℂ) (k phi : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx1 : x 1 = 0) :
    Elasticity.normalDerivScalar (Elasticity.planarBasis 1)
      (fun y ↦ c * freeFieldFactor k phi y) x = 0 := by
  rw [Elasticity.normalDerivScalar_const_mul, Elasticity.normalDerivScalar_def,
    ← Elasticity.planarPartial_def,
    planarPartial_freeFieldFactor_one_of_coord_one_eq_zero k phi hx1, mul_zero]

/-- Vanishing phonon traction of `fastShearFreeField` along `x₁ = 0` with unit normal
`planarBasis 1 = (0, 1)`. -/
theorem phononTraction_fastShearFreeField_eq_zero (c44 R3 K2 rho omega : ℝ) (A1 : ℂ) (phi : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx1 : x 1 = 0) :
    phononTraction c44 R3 (Elasticity.planarBasis 1)
      (fun y ↦ fastShearFreeField c44 R3 K2 rho omega A1 phi y 0)
      (fun y ↦ fastShearFreeField c44 R3 K2 rho omega A1 phi y 1) x = 0 := by
  simp only [phononTraction_eq_normalDerivScalar, fastShearFreeField_apply,
    normalDerivScalar_planarBasis_one_const_mul_freeField _ _ _ hx1, mul_zero, add_zero]

/-- Vanishing phason traction of `fastShearFreeField` along `x₁ = 0` with unit normal
`planarBasis 1 = (0, 1)`. -/
theorem phasonTraction_fastShearFreeField_eq_zero (c44 R3 K2 rho omega : ℝ) (A1 : ℂ) (phi : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx1 : x 1 = 0) :
    phasonTraction R3 K2 (Elasticity.planarBasis 1)
      (fun y ↦ fastShearFreeField c44 R3 K2 rho omega A1 phi y 0)
      (fun y ↦ fastShearFreeField c44 R3 K2 rho omega A1 phi y 1) x = 0 := by
  simp only [phasonTraction_eq_normalDerivScalar, fastShearFreeField_apply,
    normalDerivScalar_planarBasis_one_const_mul_freeField _ _ _ hx1, mul_zero, add_zero]

/-- Vanishing phonon traction of `slowShearFreeField` along `x₁ = 0` with unit normal
`planarBasis 1 = (0, 1)`. -/
theorem phononTraction_slowShearFreeField_eq_zero (c44 R3 K2 rho omega : ℝ) (A2 : ℂ) (phi : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx1 : x 1 = 0) :
    phononTraction c44 R3 (Elasticity.planarBasis 1)
      (fun y ↦ slowShearFreeField c44 R3 K2 rho omega A2 phi y 0)
      (fun y ↦ slowShearFreeField c44 R3 K2 rho omega A2 phi y 1) x = 0 := by
  simp only [phononTraction_eq_normalDerivScalar, slowShearFreeField_apply,
    normalDerivScalar_planarBasis_one_const_mul_freeField _ _ _ hx1, mul_zero, add_zero]

/-- Vanishing phason traction of `slowShearFreeField` along `x₁ = 0` with unit normal
`planarBasis 1 = (0, 1)`. -/
theorem phasonTraction_slowShearFreeField_eq_zero (c44 R3 K2 rho omega : ℝ) (A2 : ℂ) (phi : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx1 : x 1 = 0) :
    phasonTraction R3 K2 (Elasticity.planarBasis 1)
      (fun y ↦ slowShearFreeField c44 R3 K2 rho omega A2 phi y 0)
      (fun y ↦ slowShearFreeField c44 R3 K2 rho omega A2 phi y 1) x = 0 := by
  simp only [phasonTraction_eq_normalDerivScalar, slowShearFreeField_apply,
    normalDerivScalar_planarBasis_one_const_mul_freeField _ _ _ hx1, mul_zero, add_zero]

private lemma modePreservingReflection_of_oblique
    {c44 R3 K2 : ℝ} (h : IsWellPosedQC c44 R3 K2) (zetaSame zetaCross : Fin 2 → ℂ)
    (hsame : zetaSame ⬝ᵥ zetaSame = 1) (hcross : zetaCross ⬝ᵥ zetaCross = 1)
    (horth : zetaSame ⬝ᵥ zetaCross = 0) (A_inc A_same A_cross : ℂ) (kx kySame kyCross : ℂ)
    (hkySame : kySame ≠ 0) (hkyCross : kyCross ≠ 0)
    (u : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ)
    (hu : u = fun x i ↦
      A_inc * zetaSame i * obliqueWaveFactor kx kySame x +
        A_same * zetaSame i * obliqueWaveFactor kx (-kySame) x +
        A_cross * zetaCross i * obliqueWaveFactor kx (-kyCross) x)
    (htrac : ∀ x : EuclideanSpace ℝ (Fin 2), x 1 = 0 →
      phononTraction c44 R3 (Elasticity.planarBasis 1) (fun y ↦ u y 0) (fun y ↦ u y 1) x = 0 ∧
      phasonTraction R3 K2 (Elasticity.planarBasis 1) (fun y ↦ u y 0) (fun y ↦ u y 1) x = 0) :
    A_cross = 0 ∧ A_same = A_inc := by
  have h0 := (phononTraction_eq_zero_and_phasonTraction_eq_zero_iff h.isPosDefQC
    (Elasticity.planarBasis 1) (fun y ↦ u y 0) (fun y ↦ u y 1) 0).mp (htrac 0 rfl)
  have hd : ∀ k1 k2 c : ℂ, DifferentiableAt ℝ (fun y ↦ c * obliqueWaveFactor k1 k2 y) 0 :=
    fun k1 k2 c ↦ ((contDiff_obliqueWaveFactor k1 k2).contDiffAt.differentiableAt
      (by simp)).const_mul c
  have hob0 : ∀ k1 k2 : ℂ, obliqueWaveFactor k1 k2 0 = 1 := fun _ _ ↦ by simp [obliqueWaveFactor]
  have hpart_coord : ∀ i : Fin 2,
      Elasticity.normalDerivScalar (Elasticity.planarBasis 1) (fun y ↦ u y i) 0 =
        Complex.I * ((A_inc - A_same) * kySame * zetaSame i - A_cross * kyCross * zetaCross i) := by
    intro i
    have hfun : (fun y ↦ u y i) = fun y ↦
        (A_inc * zetaSame i) * obliqueWaveFactor kx kySame y +
          ((A_same * zetaSame i) * obliqueWaveFactor kx (-kySame) y +
            (A_cross * zetaCross i) * obliqueWaveFactor kx (-kyCross) y) :=
      funext fun y ↦ by rw [hu]; ring
    rw [Elasticity.normalDerivScalar_def, ← Elasticity.planarPartial_def, hfun,
      Elasticity.planarPartial_add 1 (hd _ _ _) ((hd _ _ _).fun_add (hd _ _ _)),
      Elasticity.planarPartial_add 1 (hd _ _ _) (hd _ _ _),
      Elasticity.planarPartial_const_mul, Elasticity.planarPartial_const_mul,
      Elasticity.planarPartial_const_mul, planarPartial_obliqueWaveFactor,
      planarPartial_obliqueWaveFactor, planarPartial_obliqueWaveFactor, hob0, hob0, hob0]
    simp; ring
  have hvec : ((A_inc - A_same) * kySame) • zetaSame - (A_cross * kyCross) • zetaCross = 0 := by
    ext i
    have hi : Elasticity.normalDerivScalar (Elasticity.planarBasis 1) (fun y ↦ u y i) 0 = 0 := by
      fin_cases i <;> [exact h0.1; exact h0.2]
    rw [hpart_coord i, mul_eq_zero] at hi
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hi.resolve_left Complex.I_ne_zero
  have hdot_same := congr_arg (zetaSame ⬝ᵥ ·) hvec
  have hdot_cross := congr_arg (zetaCross ⬝ᵥ ·) hvec
  simp only [dotProduct_zero, dotProduct_sub, dotProduct_smul, hsame, horth, hcross,
    dotProduct_comm zetaCross zetaSame, smul_eq_mul, mul_one, mul_zero, sub_zero, zero_sub,
    neg_eq_zero, mul_eq_zero] at hdot_same hdot_cross
  exact ⟨hdot_cross.resolve_right hkyCross, (sub_eq_zero.mp (hdot_same.resolve_right hkySame)).symm⟩

private lemma modePreservingReflection_planeWave
    {c44 R3 K2 : ℝ} (h : IsWellPosedQC c44 R3 K2) (zetaSame zetaCross : Fin 2 → ℂ)
    (hsame : zetaSame ⬝ᵥ zetaSame = 1) (hcross : zetaCross ⬝ᵥ zetaCross = 1)
    (horth : zetaSame ⬝ᵥ zetaCross = 0) {kSame phi : ℝ} (hkSame : 0 < kSame)
    (hphi : phi ∈ Set.Ioo 0 (Real.pi / 2)) {kyCross : ℂ} (hkyCross : kyCross ≠ 0)
    (A_inc A_same A_cross : ℂ) :
    let u : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ := fun x i ↦
      A_inc * zetaSame i * planeWaveFactor kSame phi x +
        A_same * zetaSame i * planeWaveFactor kSame (-phi) x +
        A_cross * zetaCross i *
          Complex.exp
            (Complex.I * (((kSame * Real.cos phi : ℝ) : ℂ) * (x 0 : ℂ) - kyCross * (x 1 : ℂ)))
    (∀ x : EuclideanSpace ℝ (Fin 2), x 1 = 0 →
      phononTraction c44 R3 (Elasticity.planarBasis 1) (fun y ↦ u y 0) (fun y ↦ u y 1) x = 0 ∧
      phasonTraction R3 K2 (Elasticity.planarBasis 1) (fun y ↦ u y 0) (fun y ↦ u y 1) x = 0) →
    A_cross = 0 ∧ A_same = A_inc := by
  intro u htrac
  have hsin : 0 < Real.sin phi :=
    Real.sin_pos_of_pos_of_lt_pi hphi.1 (hphi.2.trans (by linarith [Real.pi_pos]))
  have hky : ((kSame * Real.sin phi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos hkSame hsin).ne'
  have hu : u = fun x i ↦
      A_inc * zetaSame i *
          obliqueWaveFactor ((kSame * Real.cos phi : ℝ) : ℂ) ((kSame * Real.sin phi : ℝ) : ℂ) x +
        A_same * zetaSame i *
          obliqueWaveFactor ((kSame * Real.cos phi : ℝ) : ℂ)
            (-((kSame * Real.sin phi : ℝ) : ℂ)) x +
        A_cross * zetaCross i *
          obliqueWaveFactor ((kSame * Real.cos phi : ℝ) : ℂ) (-kyCross) x := by
    ext x i; dsimp only [u]
    rw [planeWaveFactor_eq_oblique, planeWaveFactor_eq_oblique, Real.cos_neg, Real.sin_neg]
    simp only [obliqueWaveFactor, mul_neg, Complex.ofReal_neg]; congr 3; ring
  exact modePreservingReflection_of_oblique h zetaSame zetaCross hsame hcross horth
    A_inc A_same A_cross ((kSame * Real.cos phi : ℝ) : ℂ) ((kSame * Real.sin phi : ℝ) : ℂ)
    kyCross hky hkyCross u hu htrac

private lemma exp_real_sub_eq (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Complex.exp (Complex.I * ((a * x 0 - b * x 1 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((a : ℂ) * (x 0 : ℂ) - (b : ℂ) * (x 1 : ℂ))) := by
  congr 1; push_cast; ring

/-- Mode-preserving reflection uniqueness for an incident fast (`S_1`) shear wave: for
`IsWellPosedQC c44 R3 K2`, `0 < rho`, `0 < omega`, `phi ∈ (0, π / 2)`, and any nonzero reflected
`S_2` vertical wavenumber `ky2 ≠ 0`, traction-free boundary conditions along `{x | x₁ = 0}` force
`A_r2 = 0` and `A_r1 = A_inc`. -/
theorem modePreservingReflection_fastShear_unique
    {c44 R3 K2 rho omega : ℝ} (h : IsWellPosedQC c44 R3 K2)
    (hrho : 0 < rho) (homega : 0 < omega) {phi : ℝ} (hphi : phi ∈ Set.Ioo 0 (Real.pi / 2))
    {ky2 : ℝ} (hky2 : ky2 ≠ 0) (A_inc A_r1 A_r2 : ℂ) :
    let k1 := qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega
    let u : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ := fun x i ↦
      A_inc * fastPolarization c44 R3 K2 i * planeWaveFactor k1 phi x +
        A_r1 * fastPolarization c44 R3 K2 i * planeWaveFactor k1 (-phi) x +
        A_r2 * slowPolarization c44 R3 K2 i *
          Complex.exp (Complex.I * ((k1 * Real.cos phi * x 0 - ky2 * x 1 : ℝ) : ℂ))
    (∀ x : EuclideanSpace ℝ (Fin 2), x 1 = 0 →
      phononTraction c44 R3 (Elasticity.planarBasis 1) (fun y ↦ u y 0) (fun y ↦ u y 1) x = 0 ∧
      phasonTraction R3 K2 (Elasticity.planarBasis 1) (fun y ↦ u y 0) (fun y ↦ u y 1) x = 0) →
    A_r2 = 0 ∧ A_r1 = A_inc := by
  intro k1 u htrac
  simp_rw [u, exp_real_sub_eq] at htrac
  exact modePreservingReflection_planeWave h (fastPolarization c44 R3 K2)
    (slowPolarization c44 R3 K2) (fastPolarization_dotProduct_self c44 R3 K2)
    (slowPolarization_dotProduct_self c44 R3 K2)
    (fastPolarization_dotProduct_slowPolarization c44 R3 K2)
    (qcWaveNumber_pos (qcEigenvaluePos_pos h.isPosDefQC) hrho homega) hphi
    (Complex.ofReal_ne_zero.mpr hky2) A_inc A_r1 A_r2 htrac

/-- Complex-vertical-wavenumber Mode-Preserving Reflection Uniqueness for an incident slow (`S_2`)
shear wave (covering both propagating real `ky1` below the critical angle and evanescent purely
imaginary `ky1` above the critical angle). -/
theorem modePreservingReflection_slowShear_unique_complex
    {c44 R3 K2 rho omega : ℝ} (h : IsWellPosedQC c44 R3 K2)
    (hrho : 0 < rho) (homega : 0 < omega) {phi : ℝ} (hphi : phi ∈ Set.Ioo 0 (Real.pi / 2))
    {ky1 : ℂ} (hky1 : ky1 ≠ 0) (A_inc A_r2 A_r1 : ℂ) :
    let k2 := qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega
    let u : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ := fun x i ↦
      A_inc * slowPolarization c44 R3 K2 i * planeWaveFactor k2 phi x +
        A_r2 * slowPolarization c44 R3 K2 i * planeWaveFactor k2 (-phi) x +
        A_r1 * fastPolarization c44 R3 K2 i *
          Complex.exp
            (Complex.I * (((k2 * Real.cos phi : ℝ) : ℂ) * (x 0 : ℂ) - ky1 * (x 1 : ℂ)))
    (∀ x : EuclideanSpace ℝ (Fin 2), x 1 = 0 →
      phononTraction c44 R3 (Elasticity.planarBasis 1) (fun y ↦ u y 0) (fun y ↦ u y 1) x = 0 ∧
      phasonTraction R3 K2 (Elasticity.planarBasis 1) (fun y ↦ u y 0) (fun y ↦ u y 1) x = 0) →
    A_r1 = 0 ∧ A_r2 = A_inc :=
  modePreservingReflection_planeWave h (slowPolarization c44 R3 K2)
    (fastPolarization c44 R3 K2) (slowPolarization_dotProduct_self c44 R3 K2)
    (fastPolarization_dotProduct_self c44 R3 K2)
    (by rw [dotProduct_comm]; exact fastPolarization_dotProduct_slowPolarization c44 R3 K2)
    (qcWaveNumber_pos (qcEigenvalueNeg_pos h.isPosDefQC) hrho homega) hphi hky1 A_inc A_r2 A_r1

/-- Mode-preserving reflection uniqueness for an incident slow (`S_2`) shear wave: under
`IsWellPosedQC c44 R3 K2`, `0 < rho`, `0 < omega`, `phi ∈ (0, π / 2)`, and any nonzero real
reflected `S_1` vertical wavenumber `ky1 ≠ 0`, traction-free boundary conditions along
`{x | x₁ = 0}` force `A_r1 = 0` and `A_r2 = A_inc`. -/
theorem modePreservingReflection_slowShear_unique
    {c44 R3 K2 rho omega : ℝ} (h : IsWellPosedQC c44 R3 K2)
    (hrho : 0 < rho) (homega : 0 < omega) {phi : ℝ} (hphi : phi ∈ Set.Ioo 0 (Real.pi / 2))
    {ky1 : ℝ} (hky1 : ky1 ≠ 0) (A_inc A_r2 A_r1 : ℂ) :
    let k2 := qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega
    let u : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ := fun x i ↦
      A_inc * slowPolarization c44 R3 K2 i * planeWaveFactor k2 phi x +
        A_r2 * slowPolarization c44 R3 K2 i * planeWaveFactor k2 (-phi) x +
        A_r1 * fastPolarization c44 R3 K2 i *
          Complex.exp (Complex.I * ((k2 * Real.cos phi * x 0 - ky1 * x 1 : ℝ) : ℂ))
    (∀ x : EuclideanSpace ℝ (Fin 2), x 1 = 0 →
      phononTraction c44 R3 (Elasticity.planarBasis 1) (fun y ↦ u y 0) (fun y ↦ u y 1) x = 0 ∧
      phasonTraction R3 K2 (Elasticity.planarBasis 1) (fun y ↦ u y 0) (fun y ↦ u y 1) x = 0) →
    A_r1 = 0 ∧ A_r2 = A_inc := by
  intro k2 u htrac
  simp_rw [u, exp_real_sub_eq] at htrac
  exact modePreservingReflection_slowShear_unique_complex h hrho homega hphi
    (Complex.ofReal_ne_zero.mpr hky1) A_inc A_r2 A_r1 htrac

/-- Snell dispersion positivity for fast-to-slow conversion: since `k₁ < k₂`, the Snell-matched
vertical wavenumber squared `k₂² - (k₁ cos φ)²` is strictly positive for all `φ`. -/
theorem snellSlowVerticalWaveNumberSq_pos
    {c44 R3 K2 rho omega : ℝ} (h : IsWellPosedQC c44 R3 K2)
    (hrho : 0 < rho) (homega : 0 < omega) (phi : ℝ) :
    0 < qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega ^ 2 -
      (qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega * Real.cos phi) ^ 2 := by
  have hk1 := qcWaveNumber_pos (qcEigenvaluePos_pos h.isPosDefQC) hrho homega
  have hlt := qcWaveNumber_pos_lt_neg h.isPosDefQC
    (Or.inl ((isWellPosedQC_iff c44 R3 K2).mp h).2.2.1.ne') hrho homega
  have hcos_sq : Real.cos phi ^ 2 ≤ 1 := by
    linarith [sq_nonneg (Real.sin phi), Real.sin_sq_add_cos_sq phi]
  nlinarith [sq_nonneg (qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega)]

/-- Any Snell-matched reflected `S_2` wave `A_r2 ζ² exp(i (k₁ x₀ cos φ - ky₂ x₁))` with
`ky₂² = k₂² - (k₁ cos φ)²` solves the coupled quasicrystal Helmholtz equation everywhere on `ℝ²`. -/
theorem qcHelmholtzOp_snellReflectedSlowWave_eq_zero
    {c44 R3 K2 rho omega : ℝ} (h : IsWellPosedQC c44 R3 K2)
    (hrho : 0 ≤ rho) (phi ky2 : ℝ)
    (hsnell : (qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega * Real.cos phi) ^ 2 + ky2 ^ 2 =
      qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega ^ 2)
    (A_r2 : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    let k1 := qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega
    let f : EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun y ↦ Complex.exp (Complex.I * ((k1 * Real.cos phi * y 0 - ky2 * y 1 : ℝ) : ℂ))
    qcHelmholtzOp c44 R3 K2 rho omega
      (fun y ↦ A_r2 * slowPolarization c44 R3 K2 0 * f y)
      (fun y ↦ A_r2 * slowPolarization c44 R3 K2 1 * f y) x = 0 := by
  intro k1 f
  have hf_eq : f = obliqueWaveFactor ((k1 * Real.cos phi : ℝ) : ℂ) (-(ky2 : ℂ)) := by
    ext y; simp only [f, obliqueWaveFactor]; congr 1; push_cast; ring
  have hlap : Elasticity.planarScalarLaplacian f x =
      -((qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega ^ 2 : ℝ) : ℂ) * f x := by
    rw [hf_eq, planarScalarLaplacian_obliqueWaveFactor]
    congr 1; norm_cast; linarith [hsnell, show (-(ky2)) ^ 2 = ky2 ^ 2 by ring]
  exact qcHelmholtzOp_scalarFactor_mul_vec c44 R3 K2 rho omega A_r2
    (slowPolarization c44 R3 K2) (qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega) f hlap
    (qcDispersionMatrix_mulVec_slowPolarization h hrho omega)

end HalfPlaneFreeFields

/-! ### Concrete `(4, 1, 3)` Material Witnesses -/

section Witnesses

/-- Concrete `(4, 1, 3)` PDE satisfaction witness for the fast (`S_1`) incident shear wave at
`ρ = 1`, `ω = 1`, `φ = π / 4`. -/
theorem fastShearIncidentWave_witness_eq_zero (A : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    qcHelmholtzOp 4 1 3 1 1 (fun y ↦ fastShearIncidentWave 4 1 3 1 1 A (Real.pi / 4) y 0)
      (fun y ↦ fastShearIncidentWave 4 1 3 1 1 A (Real.pi / 4) y 1) x = 0 :=
  qcHelmholtzOp_fastShearIncidentWave isWellPosedQC_witness zero_le_one 1 A (Real.pi / 4) x

/-- Concrete `(4, 1, 3)` PDE satisfaction witness for the slow (`S_2`) incident shear wave at
`ρ = 1`, `ω = 1`, `φ = π / 4`. -/
theorem slowShearIncidentWave_witness_eq_zero (A : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    qcHelmholtzOp 4 1 3 1 1 (fun y ↦ slowShearIncidentWave 4 1 3 1 1 A (Real.pi / 4) y 0)
      (fun y ↦ slowShearIncidentWave 4 1 3 1 1 A (Real.pi / 4) y 1) x = 0 :=
  qcHelmholtzOp_slowShearIncidentWave isWellPosedQC_witness zero_le_one 1 A (Real.pi / 4) x

/-- Concrete `(4, 1, 3)` dispersion hierarchy and polarization orthogonality witness at
`ρ = 1`, `ω = 1`: `c₂ < c₁`, `k₁ < k₂`, and `ζ¹ ⬝ᵥ ζ² = 0`. -/
theorem waveSpeed_hierarchy_and_polarization_witness :
    qcWaveSpeed (qcEigenvalueNeg 4 1 3) 1 < qcWaveSpeed (qcEigenvaluePos 4 1 3) 1 ∧
      qcWaveNumber (qcEigenvaluePos 4 1 3) 1 1 < qcWaveNumber (qcEigenvalueNeg 4 1 3) 1 1 ∧
      fastPolarization 4 1 3 ⬝ᵥ slowPolarization 4 1 3 = 0 :=
  ⟨qcWaveSpeed_witness_lt, qcWaveNumber_witness_lt,
    fastPolarization_dotProduct_slowPolarization 4 1 3⟩

/-- Concrete `(4, 1, 3)` half-plane free-field witness for the fast (`S_1`) mode at `ρ = 1`,
`ω = 1`, `φ = π / 4`: global `qcHelmholtzOp = 0` and vanishing tractions along `{x | x₁ = 0}`. -/
theorem fastShearFreeField_witness (A1 : ℂ) :
    (∀ x : EuclideanSpace ℝ (Fin 2),
      qcHelmholtzOp 4 1 3 1 1 (fun y ↦ fastShearFreeField 4 1 3 1 1 A1 (Real.pi / 4) y 0)
        (fun y ↦ fastShearFreeField 4 1 3 1 1 A1 (Real.pi / 4) y 1) x = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), x 1 = 0 →
      phononTraction 4 1 (Elasticity.planarBasis 1)
        (fun y ↦ fastShearFreeField 4 1 3 1 1 A1 (Real.pi / 4) y 0)
        (fun y ↦ fastShearFreeField 4 1 3 1 1 A1 (Real.pi / 4) y 1) x = 0 ∧
      phasonTraction 1 3 (Elasticity.planarBasis 1)
        (fun y ↦ fastShearFreeField 4 1 3 1 1 A1 (Real.pi / 4) y 0)
        (fun y ↦ fastShearFreeField 4 1 3 1 1 A1 (Real.pi / 4) y 1) x = 0) :=
  ⟨fun x ↦ qcHelmholtzOp_fastShearFreeField isWellPosedQC_witness zero_le_one 1 A1 (Real.pi / 4) x,
   fun _ hx ↦ ⟨phononTraction_fastShearFreeField_eq_zero 4 1 3 1 1 A1 (Real.pi / 4) hx,
     phasonTraction_fastShearFreeField_eq_zero 4 1 3 1 1 A1 (Real.pi / 4) hx⟩⟩

/-- Concrete `(4, 1, 3)` half-plane free-field witness for the slow (`S_2`) mode at `ρ = 1`,
`ω = 1`, `φ = π / 4`: global `qcHelmholtzOp = 0` and vanishing tractions along `{x | x₁ = 0}`. -/
theorem slowShearFreeField_witness (A2 : ℂ) :
    (∀ x : EuclideanSpace ℝ (Fin 2),
      qcHelmholtzOp 4 1 3 1 1 (fun y ↦ slowShearFreeField 4 1 3 1 1 A2 (Real.pi / 4) y 0)
        (fun y ↦ slowShearFreeField 4 1 3 1 1 A2 (Real.pi / 4) y 1) x = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), x 1 = 0 →
      phononTraction 4 1 (Elasticity.planarBasis 1)
        (fun y ↦ slowShearFreeField 4 1 3 1 1 A2 (Real.pi / 4) y 0)
        (fun y ↦ slowShearFreeField 4 1 3 1 1 A2 (Real.pi / 4) y 1) x = 0 ∧
      phasonTraction 1 3 (Elasticity.planarBasis 1)
        (fun y ↦ slowShearFreeField 4 1 3 1 1 A2 (Real.pi / 4) y 0)
        (fun y ↦ slowShearFreeField 4 1 3 1 1 A2 (Real.pi / 4) y 1) x = 0) :=
  ⟨fun x ↦ qcHelmholtzOp_slowShearFreeField isWellPosedQC_witness zero_le_one 1 A2 (Real.pi / 4) x,
   fun _ hx ↦ ⟨phononTraction_slowShearFreeField_eq_zero 4 1 3 1 1 A2 (Real.pi / 4) hx,
     phasonTraction_slowShearFreeField_eq_zero 4 1 3 1 1 A2 (Real.pi / 4) hx⟩⟩

/-- Concrete `(4, 1, 3)` mode-preserving reflection witness at `ρ = 1`, `ω = 1`, `φ = π / 4`
with Snell-matched reflected `S_2` vertical wavenumber `ky2 = √(k₂² - (k₁ cos(π/4))²) > 0`. -/
theorem modePreservingReflection_fastShear_witness (A_inc A_r1 A_r2 : ℂ) :
    let k1 := qcWaveNumber (qcEigenvaluePos 4 1 3) 1 1
    let k2 := qcWaveNumber (qcEigenvalueNeg 4 1 3) 1 1
    let ky2 := Real.sqrt (k2 ^ 2 - (k1 * Real.cos (Real.pi / 4)) ^ 2)
    let u : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ := fun x i ↦
      A_inc * fastPolarization 4 1 3 i * planeWaveFactor k1 (Real.pi / 4) x +
        A_r1 * fastPolarization 4 1 3 i * planeWaveFactor k1 (-(Real.pi / 4)) x +
        A_r2 * slowPolarization 4 1 3 i *
          Complex.exp (Complex.I * ((k1 * Real.cos (Real.pi / 4) * x 0 - ky2 * x 1 : ℝ) : ℂ))
    0 < ky2 ∧
      ((∀ x : EuclideanSpace ℝ (Fin 2), x 1 = 0 →
        phononTraction 4 1 (Elasticity.planarBasis 1) (fun y ↦ u y 0) (fun y ↦ u y 1) x = 0 ∧
        phasonTraction 1 3 (Elasticity.planarBasis 1) (fun y ↦ u y 0) (fun y ↦ u y 1) x = 0) →
      A_r2 = 0 ∧ A_r1 = A_inc) := by
  intro k1 k2 ky2 u
  have hphi : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hky2_pos : 0 < ky2 :=
    Real.sqrt_pos.mpr (snellSlowVerticalWaveNumberSq_pos isWellPosedQC_witness one_pos one_pos _)
  exact ⟨hky2_pos, modePreservingReflection_fastShear_unique isWellPosedQC_witness one_pos one_pos
    hphi hky2_pos.ne' A_inc A_r1 A_r2⟩

end Witnesses

end Papers.arxiv_2511_13354
