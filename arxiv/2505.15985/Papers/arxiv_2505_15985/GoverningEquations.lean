module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Brown, Joscha Fregin, Thomas Bendall,
   Thomas Melvin, Daniel Ruprecht, Jemma Shipton, "Fast-wave slow-wave spectral deferred
   correction methods applied to the compressible Euler equations", arXiv:2505.15985,
   https://arxiv.org/abs/2505.15985v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Alex
Brown, Joscha Fregin, Thomas Bendall, Thomas Melvin, Daniel Ruprecht, and Jemma Shipton,
"Fast-wave slow-wave spectral deferred correction methods applied to the compressible Euler
equations", arXiv:2505.15985 (v1), https://arxiv.org/abs/2505.15985v1. Original paper copyright:
(c) Crown Copyright, Met Office; copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors, the Met
Office, or copyright holders is implied. See Papers/arxiv_2505_15985/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Governing Equations for the Moist Compressible Euler Equations

Formalization under standard Lean axioms of the continuous governing equations, moist atmospheric
thermodynamics, equation of state, fast-wave/slow-wave operator splitting, moisture conservation
laws, and hydrostatic equilibrium solutions presented in Section 2.1 of Alex Brown, Joscha Fregin,
Thomas Bendall, Thomas Melvin, Daniel Ruprecht, and Jemma Shipton, *Fast-wave slow-wave spectral
deferred correction methods applied to the compressible Euler equations* (`arXiv:2505.15985v1`,
<https://arxiv.org/abs/2505.15985v1>).

## Main declarations

* Three-dimensional `(2 + 1)` vector calculus (`MoistCompressibleEuler`):
  `verticalUnit`, `vertVec`, `horizVec`, `coriolisVec`, `spatialPartial`, `spatialGrad`,
  `spatialDiv`, `vertGrad`, `horizGrad`, `scalarAdvect`, `vecAdvect`,
  `horizAdvect_add_vertAdvect`, `spatialDiv_smul_eq`.
* Moist atmospheric thermodynamics and equation of state (`MoistCompressibleEuler`):
  `MoistGasConstants`, `IsPhysicalGasConstants`, `earthGasConstants`,
  `instIsPhysicalGasConstantsEarth`, `kappa`, `totalMoisture`, `moistGasConst`, `moistCp`,
  `moistCv`, `dryPotentialTemp`, `virtualDryPotentialTemp`, `thermoMu`, `thermoMu_dry`,
  `thermoMu_earthGasConstants_ne_zero`, `sourceThetaVd`, `sourceMv`, `sourceMc`,
  `sourceMv_add_sourceMc`, `exnerOfPressure`, `exnerOfState`, `exnerOfPressure_eq_exnerOfState`,
  `pressure_eq_of_exnerOfState`, `exnerOfState_eq_iff`.
* Moist compressible Euler PDEs, fast-slow splitting, conservation laws, and hydrostatic balance
  (`MoistCompressibleEuler`):
  `timePartial`, `vecTimePartial`, `eulerFastMom`, `eulerSlowMom`, `eulerFastRho`, `eulerSlowRho`,
  `eulerFastTheta`, `eulerSlowTheta`, `eulerFastTracer`, `eulerSlowTracer`,
  `IsMoistEulerSolution`, `IsDryEulerSolution`, `isMoistEulerSolution_iff_fast_slow`,
  `isDryEulerSolution_iff_isMoistEulerSolution`, `totalMoisture_material_conservation`,
  `totalMoisture_flux_conservation`, `hydrostaticDomain`, `hydrostaticExner`, `hydrostaticRho`,
  `isDryEulerSolution_hydrostatic_earth`, `isMoistEulerSolution_hydrostatic_earth`,
  `not_isMoistEulerSolution_hydrostatic_perturbed`.

## Source correspondence

* `main_arxiv.tex`, lines 138–176 (Section 2.1, *Governing Equations*):
  * Virtual dry potential temperature (lines 140–142): `dryPotentialTemp`,
    `virtualDryPotentialTemp`, `virtualDryPotentialTemp_eq_dryPotentialTemp_mul`.
  * Moist compressible Euler system `\label{eqn:compressible_euler}`, momentum equation
    `\label{eqn:compressible_euler_mom}`, continuity equation `\label{eqn:compressible_euler_rho}`,
    potential temperature and moisture transport equations, and horizontal-vertical `(2 + 1)`
    splitting (lines 144–154, 170–171): `eulerFastMom`, `eulerSlowMom`, `eulerFastRho`,
    `eulerSlowRho`, `eulerFastTheta`, `eulerSlowTheta`, `eulerFastTracer`, `eulerSlowTracer`,
    `IsMoistEulerSolution`, `isMoistEulerSolution_iff_fast_slow`.
  * Moist thermodynamic factor `\mu` and microphysics condensation/evaporation sources
    (lines 155–169): `totalMoisture`, `thermoMu`, `thermoMu_dry`, `sourceThetaVd`, `sourceMv`,
    `sourceMc`, `sourceMv_add_sourceMc`.
  * Exner pressure and equation of state `\label{eqn:eos}` (lines 172–176): `kappa`,
    `exnerOfPressure`, `exnerOfState`, `exnerOfPressure_eq_exnerOfState`,
    `pressure_eq_of_exnerOfState`, `exnerOfState_eq_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_15985

open Matrix

/-! ### 1. Three-Dimensional Vector Calculus and Horizontal-Vertical Decomposition -/

/-- The upward unit vector `![0, 0, 1]` along the vertical coordinate axis in `ℝ³`. -/
def verticalUnit : Fin 3 → ℝ := ![0, 0, 1]

lemma verticalUnit_def : verticalUnit = ![0, 0, 1] := rfl
@[simp, grind =] lemma verticalUnit_zero : verticalUnit 0 = 0 := rfl
@[simp, grind =] lemma verticalUnit_one : verticalUnit 1 = 0 := rfl
@[simp, grind =] lemma verticalUnit_two : verticalUnit 2 = 1 := rfl

/-- The vertical unit vector has Euclidean norm squared equal to `1`. -/
@[grind =]
theorem dotProduct_verticalUnit_self : dotProduct verticalUnit verticalUnit = 1 := by
  simp [verticalUnit_def]

@[simp, grind =]
lemma dotProduct_verticalUnit_left (u : Fin 3 → ℝ) : dotProduct verticalUnit u = u 2 := by
  rw [verticalUnit_def, vec3_dotProduct]
  simp

@[simp, grind =]
lemma dotProduct_verticalUnit_right (u : Fin 3 → ℝ) : dotProduct u verticalUnit = u 2 := by
  rw [dotProduct_comm, dotProduct_verticalUnit_left]

/-- Vertical projection `(k̂ · u) k̂` of a three-dimensional vector `u`. -/
def vertVec (u : Fin 3 → ℝ) : Fin 3 → ℝ := (dotProduct verticalUnit u) • verticalUnit

lemma vertVec_def (u : Fin 3 → ℝ) : vertVec u = (dotProduct verticalUnit u) • verticalUnit := rfl

@[simp, grind =]
lemma vertVec_apply (u : Fin 3 → ℝ) (i : Fin 3) : vertVec u i = u 2 * verticalUnit i := by
  simp [vertVec_def]

/-- Explicit coordinate representation `![0, 0, u 2]` of the vertical projection. -/
theorem vertVec_eq_vec3 (u : Fin 3 → ℝ) : vertVec u = ![0, 0, u 2] := by
  ext i; fin_cases i <;> simp

/-- Horizontal projection `u - vertVec u` of a three-dimensional vector `u`. -/
def horizVec (u : Fin 3 → ℝ) : Fin 3 → ℝ := u - vertVec u

lemma horizVec_def (u : Fin 3 → ℝ) : horizVec u = u - vertVec u := rfl

@[simp, grind =]
lemma horizVec_apply (u : Fin 3 → ℝ) (i : Fin 3) :
    horizVec u i = u i - u 2 * verticalUnit i := by
  simp [horizVec_def]

/-- Explicit coordinate representation `![u 0, u 1, 0]` of the horizontal projection. -/
theorem horizVec_eq_vec3 (u : Fin 3 → ℝ) : horizVec u = ![u 0, u 1, 0] := by
  ext i; fin_cases i <;> simp

/-- Every three-dimensional vector decomposes into the sum of its horizontal and vertical parts. -/
@[simp, grind =]
theorem horizVec_add_vertVec (u : Fin 3 → ℝ) : horizVec u + vertVec u = u :=
  sub_add_cancel u (vertVec u)

/-- Commuted additive decomposition of a three-dimensional vector into vertical and horizontal
parts. -/
@[simp, grind =]
theorem vertVec_add_horizVec (u : Fin 3 → ℝ) : vertVec u + horizVec u = u := by
  rw [add_comm, horizVec_add_vertVec]

@[simp, grind =]
lemma vertVec_zero : vertVec 0 = 0 := by ext i; simp

@[simp, grind =]
lemma horizVec_zero : horizVec 0 = 0 := by ext i; simp

/-- Vertical projection is idempotent. -/
@[simp, grind =]
theorem vertVec_vertVec (u : Fin 3 → ℝ) : vertVec (vertVec u) = vertVec u := by
  ext i; fin_cases i <;> simp

/-- Horizontal projection annihilates vertical vectors. -/
@[simp, grind =]
theorem horizVec_vertVec (u : Fin 3 → ℝ) : horizVec (vertVec u) = 0 := by
  rw [horizVec_def, vertVec_vertVec, sub_self]

/-- Vertical projection annihilates horizontal vectors. -/
@[simp, grind =]
theorem vertVec_horizVec (u : Fin 3 → ℝ) : vertVec (horizVec u) = 0 := by
  ext i; fin_cases i <;> simp

/-- Horizontal projection is idempotent. -/
@[simp, grind =]
theorem horizVec_horizVec (u : Fin 3 → ℝ) : horizVec (horizVec u) = horizVec u := by
  rw [horizVec_def, vertVec_horizVec, sub_zero]

/-- Horizontal and vertical projections are mutually orthogonal with respect to the Euclidean dot
product. -/
@[simp, grind =]
theorem dotProduct_horizVec_vertVec (u v : Fin 3 → ℝ) :
    dotProduct (horizVec u) (vertVec v) = 0 := by
  simp [horizVec_eq_vec3, vertVec_eq_vec3]

@[simp, grind =]
lemma dotProduct_vertVec_horizVec (u v : Fin 3 → ℝ) :
    dotProduct (vertVec u) (horizVec v) = 0 := by
  rw [dotProduct_comm, dotProduct_horizVec_vertVec]

/-- Bilinear orthogonal splitting of the three-dimensional dot product into horizontal and vertical
contributions. -/
theorem dotProduct_eq_horizVec_add_vertVec (u v : Fin 3 → ℝ) :
    dotProduct u v =
      dotProduct (horizVec u) (horizVec v) + dotProduct (vertVec u) (vertVec v) := by
  conv_lhs => rw [← horizVec_add_vertVec u, ← horizVec_add_vertVec v]
  rw [add_dotProduct, dotProduct_add, dotProduct_add]
  simp

/-- Pythagorean identity for the horizontal-vertical decomposition on `ℝ³`. -/
theorem dotProduct_self_eq_horizVec_add_vertVec (u : Fin 3 → ℝ) :
    dotProduct u u =
      dotProduct (horizVec u) (horizVec u) + dotProduct (vertVec u) (vertVec u) :=
  dotProduct_eq_horizVec_add_vertVec u u

/-- Coriolis vector `(f k̂) × u` associated with planetary rotation parameter `f : ℝ`. -/
def coriolisVec (f : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ := crossProduct (f • verticalUnit) u

lemma coriolisVec_def (f : ℝ) (u : Fin 3 → ℝ) :
    coriolisVec f u = crossProduct (f • verticalUnit) u := rfl

/-- Explicit coordinate representation `![-f * u 1, f * u 0, 0]` of the Coriolis acceleration
term. -/
theorem coriolisVec_eq_vec3 (f : ℝ) (u : Fin 3 → ℝ) :
    coriolisVec f u = ![-f * u 1, f * u 0, 0] := by
  rw [coriolisVec_def, verticalUnit_def, smul_vec3, cross_apply]
  ext i; fin_cases i <;> simp

@[simp, grind =]
lemma coriolisVec_apply (f : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) :
    coriolisVec f u i = (![-f * u 1, f * u 0, 0] : Fin 3 → ℝ) i := by
  rw [coriolisVec_eq_vec3]

@[simp, grind =]
lemma coriolisVec_zero_left (u : Fin 3 → ℝ) : coriolisVec 0 u = 0 := by simp [coriolisVec_def]

@[simp, grind =]
lemma coriolisVec_zero_right (f : ℝ) : coriolisVec f 0 = 0 := by simp [coriolisVec_def]

/-- The Coriolis acceleration is pointwise orthogonal to the wind velocity and therefore performs
zero mechanical work. -/
@[simp, grind =]
theorem dotProduct_coriolisVec_self (f : ℝ) (u : Fin 3 → ℝ) :
    dotProduct (coriolisVec f u) u = 0 := by
  rw [coriolisVec_def, dotProduct_comm]
  exact dot_cross_self (f • verticalUnit) u

/-- The Coriolis acceleration has zero vertical component as measured by the inner product with
`verticalUnit`. -/
@[grind =]
theorem dotProduct_coriolisVec_verticalUnit (f : ℝ) (u : Fin 3 → ℝ) :
    dotProduct (coriolisVec f u) verticalUnit = 0 := by
  simp

/-- The vertical projection of the Coriolis acceleration vanishes identically. -/
@[simp, grind =]
theorem vertVec_coriolisVec (f : ℝ) (u : Fin 3 → ℝ) : vertVec (coriolisVec f u) = 0 := by
  ext i; fin_cases i <;> simp

/-- The Coriolis acceleration is purely horizontal. -/
@[simp, grind =]
theorem horizVec_coriolisVec (f : ℝ) (u : Fin 3 → ℝ) :
    horizVec (coriolisVec f u) = coriolisVec f u := by
  rw [horizVec_def, vertVec_coriolisVec, sub_zero]

/-- Spatial partial derivative `∂φ/∂x_i` of a scalar field `φ : (Fin 3 → ℝ) → ℝ` at `x`, defined
via the Fréchet derivative along the `i`-th standard basis vector `Pi.single i 1`. -/
noncomputable def spatialPartial (i : Fin 3) (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ φ x (Pi.single i 1)

lemma spatialPartial_def (i : Fin 3) (φ : (Fin 3 → ℝ) → ℝ) :
    spatialPartial i φ = fun x ↦ fderiv ℝ φ x (Pi.single i 1) := rfl

@[simp, grind =]
lemma spatialPartial_apply (i : Fin 3) (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    spatialPartial i φ x = fderiv ℝ φ x (Pi.single i 1) := rfl

/-- Evaluation of `spatialPartial` from an explicit Fréchet derivative witness `HasFDerivAt`. -/
theorem spatialPartial_of_hasFDerivAt {φ : (Fin 3 → ℝ) → ℝ} {φ' : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {x : Fin 3 → ℝ} (hφ : HasFDerivAt φ φ' x) (i : Fin 3) :
    spatialPartial i φ x = φ' (Pi.single i 1) := by
  rw [spatialPartial_apply, hφ.fderiv]

/-- Spatial gradient `∇φ` of a scalar field `φ : (Fin 3 → ℝ) → ℝ` at `x`. -/
noncomputable def spatialGrad (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ spatialPartial i φ x

lemma spatialGrad_def (φ : (Fin 3 → ℝ) → ℝ) :
    spatialGrad φ = fun x i ↦ spatialPartial i φ x := rfl

@[simp, grind =]
lemma spatialGrad_apply (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    spatialGrad φ x i = spatialPartial i φ x := rfl

/-- Linearity of the spatial gradient under addition for differentiable scalar fields. -/
theorem spatialGrad_add {φ ψ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    spatialGrad (fun y ↦ φ y + ψ y) x = spatialGrad φ x + spatialGrad ψ x := by
  ext i; simp [spatialGrad_apply, fderiv_fun_add hφ hψ]

/-- Product rule for the spatial gradient of two differentiable scalar fields. -/
theorem spatialGrad_mul {φ ψ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    spatialGrad (fun y ↦ φ y * ψ y) x =
      φ x • spatialGrad ψ x + ψ x • spatialGrad φ x := by
  ext i; simp [spatialGrad_apply, fderiv_fun_mul hφ hψ, smul_eq_mul]

/-- Spatial divergence `∇ · u = ∑_{i=0}^2 ∂u_i/∂x_i` of a vector field `u` at `x`. -/
noncomputable def spatialDiv (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, spatialPartial i (fun y ↦ u y i) x

lemma spatialDiv_def (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    spatialDiv u = fun x ↦ ∑ i : Fin 3, spatialPartial i (fun y ↦ u y i) x := rfl

@[simp, grind =]
lemma spatialDiv_apply (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    spatialDiv u x = ∑ i : Fin 3, fderiv ℝ (fun y ↦ u y i) x (Pi.single i 1) := rfl

/-- Vertical gradient `∇_v φ = k̂ (k̂ · ∇φ)` of a scalar field `φ` at `x`. -/
noncomputable def vertGrad (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  vertVec (spatialGrad φ x)

lemma vertGrad_def (φ : (Fin 3 → ℝ) → ℝ) : vertGrad φ = fun x ↦ vertVec (spatialGrad φ x) := rfl

@[simp, grind =]
lemma vertGrad_apply (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    vertGrad φ x i = vertVec (spatialGrad φ x) i := rfl

/-- Horizontal gradient `∇_h φ = ∇φ - ∇_v φ` of a scalar field `φ` at `x`. -/
noncomputable def horizGrad (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  horizVec (spatialGrad φ x)

lemma horizGrad_def (φ : (Fin 3 → ℝ) → ℝ) : horizGrad φ = fun x ↦ horizVec (spatialGrad φ x) := rfl

@[simp, grind =]
lemma horizGrad_apply (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    horizGrad φ x i = horizVec (spatialGrad φ x) i := rfl

/-- Scalar advection operator `(v · ∇) φ` evaluated at `x` along velocity vector `v`. -/
noncomputable def scalarAdvect (v : Fin 3 → ℝ) (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  dotProduct v (spatialGrad φ x)

lemma scalarAdvect_def (v : Fin 3 → ℝ) (φ : (Fin 3 → ℝ) → ℝ) :
    scalarAdvect v φ = fun x ↦ dotProduct v (spatialGrad φ x) := rfl

@[simp, grind =]
lemma scalarAdvect_apply (v : Fin 3 → ℝ) (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    scalarAdvect v φ x = dotProduct v (spatialGrad φ x) := rfl

/-- Vector momentum advection `((v · ∇) u)_i = v · ∇(u_i)` evaluated at `x`. -/
noncomputable def vecAdvect (v : Fin 3 → ℝ) (u : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ dotProduct v (spatialGrad (fun y ↦ u y i) x)

lemma vecAdvect_def (v : Fin 3 → ℝ) (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    vecAdvect v u = fun x i ↦ dotProduct v (spatialGrad (fun y ↦ u y i) x) := rfl

@[simp, grind =]
lemma vecAdvect_apply (v : Fin 3 → ℝ) (u : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) (i : Fin 3) :
    vecAdvect v u x i = dotProduct v (spatialGrad (fun y ↦ u y i) x) := rfl

/-- Directional advection splitting: the sum of horizontal advection `(v_h · ∇_h) φ` and vertical
advection `(v_v · ∇_v) φ` equals the full three-dimensional advection `(v · ∇) φ`. -/
theorem horizAdvect_add_vertAdvect (v : Fin 3 → ℝ) (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    dotProduct (horizVec v) (horizGrad φ x) + dotProduct (vertVec v) (vertGrad φ x) =
      dotProduct v (spatialGrad φ x) := by
  rw [horizGrad_def, vertGrad_def, ← dotProduct_eq_horizVec_add_vertVec]

/-- Conservative flux-form identity `ρ (∇ · u) + u · ∇ρ = ∇ · (ρ u)` for differentiable scalar and
vector fields on `ℝ³`. -/
theorem spatialDiv_smul_eq (ρ : (Fin 3 → ℝ) → ℝ) (u : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) (hρ : DifferentiableAt ℝ ρ x)
    (hu : ∀ i, DifferentiableAt ℝ (fun y ↦ u y i) x) :
    ρ x * spatialDiv u x + dotProduct (u x) (spatialGrad ρ x) =
      spatialDiv (fun y ↦ ρ y • u y) x := by
  have hterm : ∀ i : Fin 3,
      fderiv ℝ (fun y ↦ ρ y * u y i) x (Pi.single i 1) =
        ρ x * fderiv ℝ (fun y ↦ u y i) x (Pi.single i 1) +
          u x i * fderiv ℝ ρ x (Pi.single i 1) := by
    intro i
    rw [fderiv_fun_mul hρ (hu i)]
    simp [smul_eq_mul]
  calc
    ρ x * spatialDiv u x + dotProduct (u x) (spatialGrad ρ x)
        = ∑ i : Fin 3, (ρ x * fderiv ℝ (fun y ↦ u y i) x (Pi.single i 1) +
            u x i * fderiv ℝ ρ x (Pi.single i 1)) := by
          rw [spatialDiv_apply, Finset.mul_sum, dotProduct, ← Finset.sum_add_distrib]
          rfl
    _ = ∑ i : Fin 3, fderiv ℝ (fun y ↦ ρ y * u y i) x (Pi.single i 1) :=
          Finset.sum_congr rfl fun i _ ↦ (hterm i).symm
    _ = spatialDiv (fun y ↦ ρ y • u y) x := by
          simp [spatialDiv_apply, Pi.smul_apply, smul_eq_mul]

/-! ### 2. Moist Atmospheric Thermodynamics and Equation of State -/

/-- Thermodynamic and gravitational constants for a two-phase moist compressible atmosphere. -/
@[ext]
structure MoistGasConstants where
  /-- Specific gas constant for dry air `R_d`. -/
  rDry : ℝ
  /-- Specific gas constant for water vapour `R_v`. -/
  rVap : ℝ
  /-- Specific heat capacity of dry air at constant pressure `c_{pd}`. -/
  cpDry : ℝ
  /-- Specific heat capacity of dry air at constant volume `c_{vd}`. -/
  cvDry : ℝ
  /-- Specific heat capacity of water vapour at constant pressure `c_{pv}`. -/
  cpVap : ℝ
  /-- Specific heat capacity of water vapour at constant volume `c_{vv}`. -/
  cvVap : ℝ
  /-- Specific heat capacity of liquid cloud water `c_l`. -/
  cLiq : ℝ
  /-- Reference surface pressure `p_R`. -/
  pRef : ℝ
  /-- Gravitational acceleration magnitude `g`. -/
  g : ℝ

/-- Physical positivity, non-negativity, and Mayer's dry-air relation `c_{pd} = c_{vd} + R_d` for
atmospheric gas constants. -/
class IsPhysicalGasConstants (C : MoistGasConstants) : Prop where
  /-- Dry-air gas constant is strictly positive. -/
  rDry_pos : 0 < C.rDry
  /-- Water-vapour gas constant is strictly positive. -/
  rVap_pos : 0 < C.rVap
  /-- Dry-air isobaric specific heat capacity is strictly positive. -/
  cpDry_pos : 0 < C.cpDry
  /-- Dry-air isochoric specific heat capacity is strictly positive. -/
  cvDry_pos : 0 < C.cvDry
  /-- Water-vapour isobaric specific heat capacity is non-negative. -/
  cpVap_nonneg : 0 ≤ C.cpVap
  /-- Water-vapour isochoric specific heat capacity is non-negative. -/
  cvVap_nonneg : 0 ≤ C.cvVap
  /-- Liquid water specific heat capacity is non-negative. -/
  cLiq_nonneg : 0 ≤ C.cLiq
  /-- Reference pressure is strictly positive. -/
  pRef_pos : 0 < C.pRef
  /-- Gravitational acceleration is strictly positive. -/
  g_pos : 0 < C.g
  /-- Mayer's thermodynamic relation `c_{pd} = c_{vd} + R_d` for an ideal dry gas. -/
  cpDry_eq_cvDry_add_rDry : C.cpDry = C.cvDry + C.rDry

/-- Standard Earth atmospheric gas, heat-capacity, reference-pressure, and gravitational constants
in SI units (`J kg⁻¹ K⁻¹`, `Pa`, `m s⁻²`). -/
noncomputable def earthGasConstants : MoistGasConstants where
  rDry := 287
  rVap := 461.5
  cpDry := 1004.5
  cvDry := 717.5
  cpVap := 1850
  cvVap := 1388.5
  cLiq := 4186
  pRef := 100000
  g := 9.80616

lemma earthGasConstants_def :
    earthGasConstants =
      { rDry := 287, rVap := 461.5, cpDry := 1004.5, cvDry := 717.5, cpVap := 1850,
        cvVap := 1388.5, cLiq := 4186, pRef := 100000, g := 9.80616 } := rfl

@[simp, grind =] lemma earthGasConstants_rDry : earthGasConstants.rDry = 287 := rfl
@[simp, grind =] lemma earthGasConstants_rVap : earthGasConstants.rVap = 461.5 := rfl
@[simp, grind =] lemma earthGasConstants_cpDry : earthGasConstants.cpDry = 1004.5 := rfl
@[simp, grind =] lemma earthGasConstants_cvDry : earthGasConstants.cvDry = 717.5 := rfl
@[simp, grind =] lemma earthGasConstants_cpVap : earthGasConstants.cpVap = 1850 := rfl
@[simp, grind =] lemma earthGasConstants_cvVap : earthGasConstants.cvVap = 1388.5 := rfl
@[simp, grind =] lemma earthGasConstants_cLiq : earthGasConstants.cLiq = 4186 := rfl
@[simp, grind =] lemma earthGasConstants_pRef : earthGasConstants.pRef = 100000 := rfl
@[simp, grind =] lemma earthGasConstants_g : earthGasConstants.g = 9.80616 := rfl

/-- Standard Earth atmospheric constants satisfy all physical positivity bounds and Mayer's dry-air
relation `1004.5 = 717.5 + 287`. -/
instance instIsPhysicalGasConstantsEarth : IsPhysicalGasConstants earthGasConstants where
  rDry_pos := by norm_num
  rVap_pos := by norm_num
  cpDry_pos := by norm_num
  cvDry_pos := by norm_num
  cpVap_nonneg := by norm_num
  cvVap_nonneg := by norm_num
  cLiq_nonneg := by norm_num
  pRef_pos := by norm_num
  g_pos := by norm_num
  cpDry_eq_cvDry_add_rDry := by norm_num

/-- Dry Poisson exponent `κ = R_d / c_{pd}`. -/
noncomputable def kappa (C : MoistGasConstants) : ℝ := C.rDry / C.cpDry

lemma kappa_def (C : MoistGasConstants) : kappa C = C.rDry / C.cpDry := rfl
@[simp, grind =] lemma kappa_apply (C : MoistGasConstants) : kappa C = C.rDry / C.cpDry := rfl

/-- For physical gas constants, the Poisson exponent `κ = R_d / c_{pd}` is strictly positive. -/
theorem kappa_pos (C : MoistGasConstants) [IsPhysicalGasConstants C] : 0 < kappa C :=
  div_pos IsPhysicalGasConstants.rDry_pos IsPhysicalGasConstants.cpDry_pos

/-- Mayer's relation `c_{pd} = c_{vd} + R_d` with `c_{vd} > 0` forces `κ = R_d / c_{pd} < 1`. -/
theorem kappa_lt_one (C : MoistGasConstants) [IsPhysicalGasConstants C] : kappa C < 1 := by
  rw [kappa_apply, div_lt_one IsPhysicalGasConstants.cpDry_pos]
  linarith [IsPhysicalGasConstants.cpDry_eq_cvDry_add_rDry (C := C),
    IsPhysicalGasConstants.cvDry_pos (C := C)]

/-- For physical gas constants, `1 - κ` is strictly positive. -/
theorem one_sub_kappa_pos (C : MoistGasConstants) [IsPhysicalGasConstants C] :
    0 < 1 - kappa C :=
  sub_pos.mpr (kappa_lt_one C)

/-- Total moisture mixing ratio `m_t = m_v + m_c` combining water vapour `m_v` and liquid cloud
water `m_c`. -/
def totalMoisture (m_v m_c : ℝ) : ℝ := m_v + m_c

lemma totalMoisture_def : totalMoisture = fun m_v m_c ↦ m_v + m_c := rfl
@[simp, grind =] lemma totalMoisture_apply (m_v m_c : ℝ) : totalMoisture m_v m_c = m_v + m_c := rfl

/-- For non-negative vapour and cloud mixing ratios, `1 + m_t` is strictly positive. -/
theorem one_add_totalMoisture_pos {m_v m_c : ℝ} (hmv : 0 ≤ m_v) (hmc : 0 ≤ m_c) :
    0 < 1 + totalMoisture m_v m_c := by
  rw [totalMoisture_apply]; linarith

/-- Effective moist specific gas constant `R_m = R_d + m_v R_v` per unit mass of dry air. -/
def moistGasConst (C : MoistGasConstants) (m_v : ℝ) : ℝ := C.rDry + m_v * C.rVap

lemma moistGasConst_def (C : MoistGasConstants) :
    moistGasConst C = fun m_v ↦ C.rDry + m_v * C.rVap := rfl

@[simp, grind =]
lemma moistGasConst_apply (C : MoistGasConstants) (m_v : ℝ) :
    moistGasConst C m_v = C.rDry + m_v * C.rVap := rfl

/-- Strict positivity of `moistGasConst C m_v` for non-negative water-vapour mixing ratio `m_v`. -/
theorem moistGasConst_pos (C : MoistGasConstants) [IsPhysicalGasConstants C]
    {m_v : ℝ} (hmv : 0 ≤ m_v) : 0 < moistGasConst C m_v := by
  rw [moistGasConst_apply]
  have hRv := IsPhysicalGasConstants.rVap_pos (C := C)
  have hRd := IsPhysicalGasConstants.rDry_pos (C := C)
  nlinarith

/-- Moist specific heat capacity at constant pressure `c_{pml} = c_{pd} + m_v c_{pv} + m_c c_l`. -/
def moistCp (C : MoistGasConstants) (m_v m_c : ℝ) : ℝ :=
  C.cpDry + m_v * C.cpVap + m_c * C.cLiq

lemma moistCp_def (C : MoistGasConstants) :
    moistCp C = fun m_v m_c ↦ C.cpDry + m_v * C.cpVap + m_c * C.cLiq := rfl

@[simp, grind =]
lemma moistCp_apply (C : MoistGasConstants) (m_v m_c : ℝ) :
    moistCp C m_v m_c = C.cpDry + m_v * C.cpVap + m_c * C.cLiq := rfl

/-- Strict positivity of `moistCp C m_v m_c` for non-negative mixing ratios. -/
theorem moistCp_pos (C : MoistGasConstants) [IsPhysicalGasConstants C]
    {m_v m_c : ℝ} (hmv : 0 ≤ m_v) (hmc : 0 ≤ m_c) : 0 < moistCp C m_v m_c := by
  rw [moistCp_apply]
  have hcpd := IsPhysicalGasConstants.cpDry_pos (C := C)
  have hcpv := IsPhysicalGasConstants.cpVap_nonneg (C := C)
  have hcl := IsPhysicalGasConstants.cLiq_nonneg (C := C)
  nlinarith

/-- Moist specific heat capacity at constant volume `c_{vml} = c_{vd} + m_v c_{vv} + m_c c_l`. -/
def moistCv (C : MoistGasConstants) (m_v m_c : ℝ) : ℝ :=
  C.cvDry + m_v * C.cvVap + m_c * C.cLiq

lemma moistCv_def (C : MoistGasConstants) :
    moistCv C = fun m_v m_c ↦ C.cvDry + m_v * C.cvVap + m_c * C.cLiq := rfl

@[simp, grind =]
lemma moistCv_apply (C : MoistGasConstants) (m_v m_c : ℝ) :
    moistCv C m_v m_c = C.cvDry + m_v * C.cvVap + m_c * C.cLiq := rfl

/-- Strict positivity of `moistCv C m_v m_c` for non-negative mixing ratios. -/
theorem moistCv_pos (C : MoistGasConstants) [IsPhysicalGasConstants C]
    {m_v m_c : ℝ} (hmv : 0 ≤ m_v) (hmc : 0 ≤ m_c) : 0 < moistCv C m_v m_c := by
  rw [moistCv_apply]
  have hcvd := IsPhysicalGasConstants.cvDry_pos (C := C)
  have hcvv := IsPhysicalGasConstants.cvVap_nonneg (C := C)
  have hcl := IsPhysicalGasConstants.cLiq_nonneg (C := C)
  nlinarith

/-- Dry potential temperature `θ = T (p_R / p)^{R_d / c_{pd}}`. -/
noncomputable def dryPotentialTemp (C : MoistGasConstants) (T p : ℝ) : ℝ :=
  T * (C.pRef / p) ^ kappa C

lemma dryPotentialTemp_def (C : MoistGasConstants) :
    dryPotentialTemp C = fun T p ↦ T * (C.pRef / p) ^ kappa C := rfl

@[simp, grind =]
lemma dryPotentialTemp_apply (C : MoistGasConstants) (T p : ℝ) :
    dryPotentialTemp C T p = T * (C.pRef / p) ^ kappa C := rfl

/-- Strict positivity of dry potential temperature for `T > 0` and `p > 0`. -/
theorem dryPotentialTemp_pos (C : MoistGasConstants) [IsPhysicalGasConstants C]
    {T p : ℝ} (hT : 0 < T) (hp : 0 < p) : 0 < dryPotentialTemp C T p := by
  rw [dryPotentialTemp_apply]
  exact mul_pos hT (Real.rpow_pos_of_pos (div_pos IsPhysicalGasConstants.pRef_pos hp) _)

/-- Virtual dry potential temperature `θ_{vd} = T (p_R / p)^{R_d / c_{pd}} (1 + R_v m_v / R_d)`. -/
noncomputable def virtualDryPotentialTemp (C : MoistGasConstants) (T p m_v : ℝ) : ℝ :=
  T * (C.pRef / p) ^ kappa C * (1 + C.rVap * m_v / C.rDry)

lemma virtualDryPotentialTemp_def (C : MoistGasConstants) :
    virtualDryPotentialTemp C =
      fun T p m_v ↦ T * (C.pRef / p) ^ kappa C * (1 + C.rVap * m_v / C.rDry) := rfl

@[simp, grind =]
lemma virtualDryPotentialTemp_apply (C : MoistGasConstants) (T p m_v : ℝ) :
    virtualDryPotentialTemp C T p m_v =
      T * (C.pRef / p) ^ kappa C * (1 + C.rVap * m_v / C.rDry) := rfl

/-- Factorization `θ_{vd} = θ (1 + R_v m_v / R_d)` expressing virtual dry potential temperature in
terms of dry potential temperature. -/
theorem virtualDryPotentialTemp_eq_dryPotentialTemp_mul (C : MoistGasConstants) (T p m_v : ℝ) :
    virtualDryPotentialTemp C T p m_v =
      dryPotentialTemp C T p * (1 + C.rVap * m_v / C.rDry) := rfl

/-- In the dry-air limit `m_v = 0`, virtual dry potential temperature reduces to dry potential
temperature. -/
theorem virtualDryPotentialTemp_dry (C : MoistGasConstants) (T p : ℝ) :
    virtualDryPotentialTemp C T p 0 = dryPotentialTemp C T p := by simp

/-- Strict positivity of virtual dry potential temperature for `T > 0`, `p > 0`, and `m_v ≥ 0`. -/
theorem virtualDryPotentialTemp_pos (C : MoistGasConstants) [IsPhysicalGasConstants C]
    {T p m_v : ℝ} (hT : 0 < T) (hp : 0 < p) (hmv : 0 ≤ m_v) :
    0 < virtualDryPotentialTemp C T p m_v := by
  rw [virtualDryPotentialTemp_eq_dryPotentialTemp_mul]
  refine mul_pos (dryPotentialTemp_pos C hT hp) ?_
  have hfac : 0 ≤ C.rVap * m_v / C.rDry :=
    div_nonneg (mul_nonneg (le_of_lt IsPhysicalGasConstants.rVap_pos) hmv)
      (le_of_lt IsPhysicalGasConstants.rDry_pos)
  linarith

/-- Moist divergence-coupling factor `μ = R_m / c_{vml} - R_d c_{pml} / (c_{pd} c_{vml})` in the
virtual dry potential temperature equation. -/
noncomputable def thermoMu (C : MoistGasConstants) (m_v m_c : ℝ) : ℝ :=
  moistGasConst C m_v / moistCv C m_v m_c -
    C.rDry * moistCp C m_v m_c / (C.cpDry * moistCv C m_v m_c)

lemma thermoMu_def (C : MoistGasConstants) :
    thermoMu C = fun m_v m_c ↦
      moistGasConst C m_v / moistCv C m_v m_c -
        C.rDry * moistCp C m_v m_c / (C.cpDry * moistCv C m_v m_c) := rfl

@[simp, grind =]
lemma thermoMu_apply (C : MoistGasConstants) (m_v m_c : ℝ) :
    thermoMu C m_v m_c =
      moistGasConst C m_v / moistCv C m_v m_c -
        C.rDry * moistCp C m_v m_c / (C.cpDry * moistCv C m_v m_c) := rfl

/-- In the absence of water (`m_v = 0` and `m_c = 0`), the moist divergence factor `μ` vanishes
identically whenever `c_{pd} > 0`. -/
theorem thermoMu_dry (C : MoistGasConstants) [IsPhysicalGasConstants C] :
    thermoMu C 0 0 = 0 := by
  have hcpd : C.cpDry ≠ 0 := ne_of_gt IsPhysicalGasConstants.cpDry_pos
  simp only [thermoMu_apply, moistGasConst_apply, moistCv_apply, moistCp_apply, zero_mul, add_zero]
  rw [mul_comm C.cpDry C.cvDry, mul_div_mul_right C.rDry C.cvDry hcpd, sub_self]

/-- Non-degeneracy witness on standard Earth constants: at `2%` water-vapour mixing ratio
(`m_v = 2 / 100`, `m_c = 0`), the moist thermodynamic factor `thermoMu` is strictly nonzero. -/
theorem thermoMu_earthGasConstants_ne_zero :
    thermoMu earthGasConstants (2 / 100) 0 ≠ 0 := by
  norm_num [thermoMu_apply]

/-- Microphysical latent-heating and vapour-exchange source term `S_{θ_{vd}}` for virtual dry
potential temperature driven by condensation increment `Δm_c`. -/
noncomputable def sourceThetaVd (C : MoistGasConstants)
    (θ_vd T L_v m_v m_c Δm_c : ℝ) : ℝ :=
  θ_vd *
    (-(C.cvDry * L_v / (moistCv C m_v m_c * C.cpDry * T)) -
      (C.rVap / moistCv C m_v m_c) *
        (1 - C.rDry * moistCv C m_v m_c / (moistGasConst C m_v * C.cpDry)) -
      C.rVap / moistGasConst C m_v) *
    Δm_c

lemma sourceThetaVd_def (C : MoistGasConstants) :
    sourceThetaVd C = fun θ_vd T L_v m_v m_c Δm_c ↦
      θ_vd *
        (-(C.cvDry * L_v / (moistCv C m_v m_c * C.cpDry * T)) -
          (C.rVap / moistCv C m_v m_c) *
            (1 - C.rDry * moistCv C m_v m_c / (moistGasConst C m_v * C.cpDry)) -
          C.rVap / moistGasConst C m_v) *
        Δm_c := rfl

@[simp, grind =]
lemma sourceThetaVd_apply (C : MoistGasConstants) (θ_vd T L_v m_v m_c Δm_c : ℝ) :
    sourceThetaVd C θ_vd T L_v m_v m_c Δm_c =
      θ_vd *
        (-(C.cvDry * L_v / (moistCv C m_v m_c * C.cpDry * T)) -
          (C.rVap / moistCv C m_v m_c) *
            (1 - C.rDry * moistCv C m_v m_c / (moistGasConst C m_v * C.cpDry)) -
          C.rVap / moistGasConst C m_v) *
        Δm_c := rfl

/-- When the condensation increment `Δm_c` vanishes, `sourceThetaVd` is zero. -/
theorem sourceThetaVd_zero (C : MoistGasConstants) (θ_vd T L_v m_v m_c : ℝ) :
    sourceThetaVd C θ_vd T L_v m_v m_c 0 = 0 := by simp

/-- Microphysical source term `S_{m_v} = -Δm_c` for water-vapour mixing ratio. -/
def sourceMv (Δm_c : ℝ) : ℝ := -Δm_c

lemma sourceMv_def : sourceMv = fun Δm_c ↦ -Δm_c := rfl
@[simp, grind =] lemma sourceMv_apply (Δm_c : ℝ) : sourceMv Δm_c = -Δm_c := rfl

/-- Microphysical source term `S_{m_c} = Δm_c` for cloud-water mixing ratio. -/
def sourceMc (Δm_c : ℝ) : ℝ := Δm_c

lemma sourceMc_def : sourceMc = fun Δm_c ↦ Δm_c := rfl
@[simp, grind =] lemma sourceMc_apply (Δm_c : ℝ) : sourceMc Δm_c = Δm_c := rfl

/-- Pointwise cancellation of water-vapour depletion and cloud-water condensation sources:
`S_{m_v} + S_{m_c} = 0`, ensuring conservation of total moisture across phase change. -/
theorem sourceMv_add_sourceMc (Δm_c : ℝ) : sourceMv Δm_c + sourceMc Δm_c = 0 := by simp

/-- When the condensation increment `Δm_c` vanishes, both moisture source terms are zero. -/
theorem sourceMv_zero_and_sourceMc_zero : sourceMv 0 = 0 ∧ sourceMc 0 = 0 := by simp

/-- Exner pressure `(p / p_R)^κ` expressed as a function of thermodynamic pressure `p`. -/
noncomputable def exnerOfPressure (C : MoistGasConstants) (p : ℝ) : ℝ :=
  (p / C.pRef) ^ kappa C

lemma exnerOfPressure_def (C : MoistGasConstants) :
    exnerOfPressure C = fun p ↦ (p / C.pRef) ^ kappa C := rfl

@[simp, grind =]
lemma exnerOfPressure_apply (C : MoistGasConstants) (p : ℝ) :
    exnerOfPressure C p = (p / C.pRef) ^ kappa C := rfl

/-- Exner pressure `(ρ R_d θ_{vd} / p_R)^{κ / (1 - κ)}` expressed in terms of dry density `ρ` and
virtual dry potential temperature `θ_{vd}`. -/
noncomputable def exnerOfState (C : MoistGasConstants) (ρ θ_vd : ℝ) : ℝ :=
  (ρ * C.rDry * θ_vd / C.pRef) ^ (kappa C / (1 - kappa C))

lemma exnerOfState_def (C : MoistGasConstants) :
    exnerOfState C =
      fun ρ θ_vd ↦ (ρ * C.rDry * θ_vd / C.pRef) ^ (kappa C / (1 - kappa C)) := rfl

@[simp, grind =]
lemma exnerOfState_apply (C : MoistGasConstants) (ρ θ_vd : ℝ) :
    exnerOfState C ρ θ_vd =
      (ρ * C.rDry * θ_vd / C.pRef) ^ (kappa C / (1 - kappa C)) := rfl

/-- Equation-of-state equivalence: under the moist ideal gas law `p = ρ R_m T` with `ρ > 0`,
`T > 0`, and `m_v ≥ 0`, the pressure-based Exner function `(p / p_R)^κ` coincides identically
with the prognostic state formula `(ρ R_d θ_{vd} / p_R)^{κ / (1 - κ)}`. -/
theorem exnerOfPressure_eq_exnerOfState (C : MoistGasConstants) [IsPhysicalGasConstants C]
    {T p ρ m_v : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hmv : 0 ≤ m_v)
    (hp : p = ρ * moistGasConst C m_v * T) :
    exnerOfPressure C p = exnerOfState C ρ (virtualDryPotentialTemp C T p m_v) := by
  have hRd_pos : 0 < C.rDry := IsPhysicalGasConstants.rDry_pos
  have hpR_pos : 0 < C.pRef := IsPhysicalGasConstants.pRef_pos
  have hRm_pos : 0 < moistGasConst C m_v := moistGasConst_pos C hmv
  have hp_pos : 0 < p := hp ▸ mul_pos (mul_pos hρ hRm_pos) hT
  have hq_pos : 0 < p / C.pRef := div_pos hp_pos hpR_pos
  have h1k_ne : 1 - kappa C ≠ 0 := ne_of_gt (one_sub_kappa_pos C)
  have hRd_ne : C.rDry ≠ 0 := ne_of_gt hRd_pos
  have hbase :
      ρ * C.rDry * virtualDryPotentialTemp C T p m_v / C.pRef =
        (p / C.pRef) ^ (1 - kappa C) := by
    have hmul : C.rDry * (1 + C.rVap * m_v / C.rDry) = moistGasConst C m_v := by
      rw [moistGasConst_apply]
      field_simp [hRd_ne]
    calc
      ρ * C.rDry * virtualDryPotentialTemp C T p m_v / C.pRef
          = (ρ * (C.rDry * (1 + C.rVap * m_v / C.rDry)) * T) * (C.pRef / p) ^ kappa C / C.pRef := by
            rw [virtualDryPotentialTemp_apply]; ring
      _ = (p / C.pRef) * (C.pRef / p) ^ kappa C := by
            rw [hmul, ← hp, mul_div_right_comm]
      _ = (p / C.pRef) ^ (1 : ℝ) * ((p / C.pRef)⁻¹) ^ kappa C := by
            rw [Real.rpow_one, inv_div]
      _ = (p / C.pRef) ^ (1 : ℝ) * (p / C.pRef) ^ (-kappa C) := by
            rw [Real.inv_rpow (le_of_lt hq_pos), Real.rpow_neg (le_of_lt hq_pos)]
      _ = (p / C.pRef) ^ (1 - kappa C) := by
            rw [← Real.rpow_add hq_pos, sub_eq_add_neg]
  rw [exnerOfState_apply, exnerOfPressure_apply, hbase,
    ← Real.rpow_mul (le_of_lt hq_pos), mul_div_cancel₀ _ h1k_ne]

/-- Inverse pressure recovery from the pressure-based Exner variable: `p = p_R Π^{1 / κ}` for
`p ≥ 0`. -/
theorem pressure_eq_of_exnerOfPressure (C : MoistGasConstants) [IsPhysicalGasConstants C]
    {p : ℝ} (hp : 0 ≤ p) :
    p = C.pRef * (exnerOfPressure C p) ^ (1 / kappa C) := by
  have hpR_pos : 0 < C.pRef := IsPhysicalGasConstants.pRef_pos
  have hk_ne : kappa C ≠ 0 := ne_of_gt (kappa_pos C)
  have hq_nonneg : 0 ≤ p / C.pRef := div_nonneg hp (le_of_lt hpR_pos)
  rw [exnerOfPressure_apply, ← Real.rpow_mul hq_nonneg, mul_one_div_cancel hk_ne, Real.rpow_one,
    mul_div_cancel₀ p (ne_of_gt hpR_pos)]

/-- Inverse thermodynamic pressure recovery `p = p_R (exnerOfState C ρ θ_{vd})^{1 / κ}` from the
equation of state. -/
theorem pressure_eq_of_exnerOfState (C : MoistGasConstants) [IsPhysicalGasConstants C]
    {p ρ θ_vd : ℝ} (hp : 0 ≤ p) (hExner : exnerOfPressure C p = exnerOfState C ρ θ_vd) :
    p = C.pRef * (exnerOfState C ρ θ_vd) ^ (1 / kappa C) := by
  rw [← hExner]
  exact pressure_eq_of_exnerOfPressure C hp

/-- Fixed-pressure density-temperature scaling: for positive densities and virtual dry potential
temperatures, `exnerOfState C ρ₁ θ₁ = exnerOfState C ρ₂ θ₂` holds if and only if
`ρ₁ * θ₁ = ρ₂ * θ₂`. -/
theorem exnerOfState_eq_iff (C : MoistGasConstants) [IsPhysicalGasConstants C]
    {ρ₁ θ₁ ρ₂ θ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hθ₁ : 0 < θ₁) (hρ₂ : 0 < ρ₂) (hθ₂ : 0 < θ₂) :
    exnerOfState C ρ₁ θ₁ = exnerOfState C ρ₂ θ₂ ↔ ρ₁ * θ₁ = ρ₂ * θ₂ := by
  have hRd_pos : 0 < C.rDry := IsPhysicalGasConstants.rDry_pos
  have hpR_pos : 0 < C.pRef := IsPhysicalGasConstants.pRef_pos
  have hexp_ne : kappa C / (1 - kappa C) ≠ 0 :=
    ne_of_gt (div_pos (kappa_pos C) (one_sub_kappa_pos C))
  have hx₁ : 0 < ρ₁ * C.rDry * θ₁ / C.pRef :=
    div_pos (mul_pos (mul_pos hρ₁ hRd_pos) hθ₁) hpR_pos
  have hx₂ : 0 < ρ₂ * C.rDry * θ₂ / C.pRef :=
    div_pos (mul_pos (mul_pos hρ₂ hRd_pos) hθ₂) hpR_pos
  constructor
  · intro hEq
    have hpow := congrArg (fun z : ℝ ↦ z ^ ((kappa C / (1 - kappa C))⁻¹)) hEq
    simp only [exnerOfState_apply, ← Real.rpow_mul (le_of_lt hx₁),
      ← Real.rpow_mul (le_of_lt hx₂), mul_inv_cancel₀ hexp_ne, Real.rpow_one] at hpow
    have hmul : ρ₁ * C.rDry * θ₁ = ρ₂ * C.rDry * θ₂ :=
      (div_left_inj₀ (ne_of_gt hpR_pos)).mp hpow
    have hmul' : (ρ₁ * θ₁) * C.rDry = (ρ₂ * θ₂) * C.rDry := by linarith
    exact mul_right_cancel₀ (ne_of_gt hRd_pos) hmul'
  · intro hprod
    rw [exnerOfState_apply, exnerOfState_apply]
    have harg : ρ₁ * C.rDry * θ₁ = ρ₂ * C.rDry * θ₂ := by
      calc
        ρ₁ * C.rDry * θ₁ = (ρ₁ * θ₁) * C.rDry := by ring
        _ = (ρ₂ * θ₂) * C.rDry := by rw [hprod]
        _ = ρ₂ * C.rDry * θ₂ := by ring
    rw [harg]

/-! ### 3. Moist Compressible Euler System, Fast-Slow Split, and Conservation Laws -/

/-- Partial time derivative `∂φ/∂t` of a time-dependent scalar field `φ : ℝ → (Fin 3 → ℝ) → ℝ` at
time `t` and spatial point `x`. -/
noncomputable def timePartial (φ : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun s ↦ φ s x) t

lemma timePartial_def (φ : ℝ → (Fin 3 → ℝ) → ℝ) :
    timePartial φ = fun t x ↦ deriv (fun s ↦ φ s x) t := rfl

@[simp, grind =]
lemma timePartial_apply (φ : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    timePartial φ t x = deriv (fun s ↦ φ s x) t := rfl

/-- Componentwise partial time derivative `∂u/∂t` of a time-dependent vector field `u` at `(t, x)`.
-/
noncomputable def vecTimePartial (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ timePartial (fun s y ↦ u s y i) t x

lemma vecTimePartial_def (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    vecTimePartial u = fun t x i ↦ timePartial (fun s y ↦ u s y i) t x := rfl

@[simp, grind =]
lemma vecTimePartial_apply (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    vecTimePartial u t x i = deriv (fun s ↦ u s x i) t := rfl

/-- Fast (implicitly integrated) momentum operator
`f × u + (c_{pd} θ_{vd} / (1 + m_t)) ∇Π + g k̂` comprising Coriolis acceleration, Exner pressure
gradient, and gravity. -/
noncomputable def eulerFastMom (C : MoistGasConstants) (f : ℝ)
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (θ_vd m_v m_c exner : ℝ → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  coriolisVec f (u t x) +
    (C.cpDry * θ_vd t x / (1 + totalMoisture (m_v t x) (m_c t x))) • spatialGrad (exner t) x +
    C.g • verticalUnit

lemma eulerFastMom_def (C : MoistGasConstants) (f : ℝ)
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (θ_vd m_v m_c exner : ℝ → (Fin 3 → ℝ) → ℝ) :
    eulerFastMom C f u θ_vd m_v m_c exner = fun t x ↦
      coriolisVec f (u t x) +
        (C.cpDry * θ_vd t x / (1 + totalMoisture (m_v t x) (m_c t x))) • spatialGrad (exner t) x +
        C.g • verticalUnit := rfl

@[simp, grind =]
lemma eulerFastMom_apply (C : MoistGasConstants) (f : ℝ)
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (θ_vd m_v m_c exner : ℝ → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    eulerFastMom C f u θ_vd m_v m_c exner t x i =
      coriolisVec f (u t x) i +
        (C.cpDry * θ_vd t x / (1 + totalMoisture (m_v t x) (m_c t x))) *
          spatialGrad (exner t) x i +
        C.g * verticalUnit i := rfl

/-- Slow (explicitly integrated) nonlinear momentum advection operator `(u · ∇) u`. -/
noncomputable def eulerSlowMom (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  vecAdvect (u t x) (u t) x

lemma eulerSlowMom_def (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    eulerSlowMom u = fun t x ↦ vecAdvect (u t x) (u t) x := rfl

@[simp, grind =]
lemma eulerSlowMom_apply (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    eulerSlowMom u t x i = vecAdvect (u t x) (u t) x i := rfl

/-- Fast (implicitly integrated) dry-density operator `ρ (∇ · u) + (u_v · ∇_v) ρ` comprising
three-dimensional velocity divergence and vertical density advection. -/
noncomputable def eulerFastRho (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ρ : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ρ t x * spatialDiv (u t) x + dotProduct (vertVec (u t x)) (vertGrad (ρ t) x)

lemma eulerFastRho_def (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ρ : ℝ → (Fin 3 → ℝ) → ℝ) :
    eulerFastRho u ρ = fun t x ↦
      ρ t x * spatialDiv (u t) x + dotProduct (vertVec (u t x)) (vertGrad (ρ t) x) := rfl

@[simp, grind =]
lemma eulerFastRho_apply (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ρ : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    eulerFastRho u ρ t x =
      ρ t x * spatialDiv (u t) x + dotProduct (vertVec (u t x)) (vertGrad (ρ t) x) := rfl

/-- Slow (explicitly integrated) horizontal dry-density advection `(u_h · ∇_h) ρ`. -/
noncomputable def eulerSlowRho (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ρ : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  dotProduct (horizVec (u t x)) (horizGrad (ρ t) x)

lemma eulerSlowRho_def (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ρ : ℝ → (Fin 3 → ℝ) → ℝ) :
    eulerSlowRho u ρ = fun t x ↦ dotProduct (horizVec (u t x)) (horizGrad (ρ t) x) := rfl

@[simp, grind =]
lemma eulerSlowRho_apply (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ρ : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    eulerSlowRho u ρ t x = dotProduct (horizVec (u t x)) (horizGrad (ρ t) x) := rfl

/-- Fast (implicitly integrated) virtual dry potential temperature operator
`(u_v · ∇_v) θ_{vd} + μ θ_{vd} (∇ · u)`. -/
noncomputable def eulerFastTheta (C : MoistGasConstants)
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (θ_vd m_v m_c : ℝ → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  dotProduct (vertVec (u t x)) (vertGrad (θ_vd t) x) +
    thermoMu C (m_v t x) (m_c t x) * θ_vd t x * spatialDiv (u t) x

lemma eulerFastTheta_def (C : MoistGasConstants)
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (θ_vd m_v m_c : ℝ → (Fin 3 → ℝ) → ℝ) :
    eulerFastTheta C u θ_vd m_v m_c = fun t x ↦
      dotProduct (vertVec (u t x)) (vertGrad (θ_vd t) x) +
        thermoMu C (m_v t x) (m_c t x) * θ_vd t x * spatialDiv (u t) x := rfl

@[simp, grind =]
lemma eulerFastTheta_apply (C : MoistGasConstants)
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (θ_vd m_v m_c : ℝ → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) :
    eulerFastTheta C u θ_vd m_v m_c t x =
      dotProduct (vertVec (u t x)) (vertGrad (θ_vd t) x) +
        thermoMu C (m_v t x) (m_c t x) * θ_vd t x * spatialDiv (u t) x := rfl

/-- Slow (explicitly integrated) virtual dry potential temperature operator
`(u_h · ∇_h) θ_{vd} - S_{θ_{vd}}`. -/
noncomputable def eulerSlowTheta (θ_vd S_θ : ℝ → (Fin 3 → ℝ) → ℝ)
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  dotProduct (horizVec (u t x)) (horizGrad (θ_vd t) x) - S_θ t x

lemma eulerSlowTheta_def (θ_vd S_θ : ℝ → (Fin 3 → ℝ) → ℝ)
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    eulerSlowTheta θ_vd S_θ u = fun t x ↦
      dotProduct (horizVec (u t x)) (horizGrad (θ_vd t) x) - S_θ t x := rfl

@[simp, grind =]
lemma eulerSlowTheta_apply (θ_vd S_θ : ℝ → (Fin 3 → ℝ) → ℝ)
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (t : ℝ) (x : Fin 3 → ℝ) :
    eulerSlowTheta θ_vd S_θ u t x =
      dotProduct (horizVec (u t x)) (horizGrad (θ_vd t) x) - S_θ t x := rfl

/-- Fast (implicit) moisture tracer tendency, identically zero since moisture transport and
microphysics are treated explicitly. -/
def eulerFastTracer : ℝ → (Fin 3 → ℝ) → ℝ := fun _ _ ↦ 0

lemma eulerFastTracer_def : eulerFastTracer = fun _ _ ↦ 0 := rfl
@[simp, grind =]
lemma eulerFastTracer_apply (t : ℝ) (x : Fin 3 → ℝ) : eulerFastTracer t x = 0 := rfl

/-- Slow (explicitly integrated) tracer operator `(u · ∇) q - S_q` for moisture mixing ratios. -/
noncomputable def eulerSlowTracer (q S_q : ℝ → (Fin 3 → ℝ) → ℝ)
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  dotProduct (u t x) (spatialGrad (q t) x) - S_q t x

lemma eulerSlowTracer_def (q S_q : ℝ → (Fin 3 → ℝ) → ℝ)
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    eulerSlowTracer q S_q u = fun t x ↦ dotProduct (u t x) (spatialGrad (q t) x) - S_q t x := rfl

@[simp, grind =]
lemma eulerSlowTracer_apply (q S_q : ℝ → (Fin 3 → ℝ) → ℝ)
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (t : ℝ) (x : Fin 3 → ℝ) :
    eulerSlowTracer q S_q u t x = dotProduct (u t x) (spatialGrad (q t) x) - S_q t x := rfl

/-- Classical smooth solution predicate on spatial domain `Ω ⊆ ℝ³` for the moist compressible Euler
equations coupled to the Exner equation of state, including temporal and spatial differentiability
and physical positivity (`ρ > 0`, `θ_{vd} > 0`, `m_v ≥ 0`, `m_c ≥ 0`) at every `t : ℝ` and
`x ∈ Ω`. -/
def IsMoistEulerSolution (C : MoistGasConstants) (f : ℝ) (Ω : Set (Fin 3 → ℝ))
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ρ θ_vd m_v m_c exner S_θ S_mv S_mc : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ (t : ℝ), ∀ x ∈ Ω,
    (∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ u s x i) t) ∧
    DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧ DifferentiableAt ℝ (fun s ↦ θ_vd s x) t ∧
    DifferentiableAt ℝ (fun s ↦ m_v s x) t ∧ DifferentiableAt ℝ (fun s ↦ m_c s x) t ∧
    (∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ u t y i) x) ∧
    DifferentiableAt ℝ (ρ t) x ∧ DifferentiableAt ℝ (θ_vd t) x ∧
    DifferentiableAt ℝ (m_v t) x ∧ DifferentiableAt ℝ (m_c t) x ∧ DifferentiableAt ℝ (exner t) x ∧
    0 < ρ t x ∧ 0 < θ_vd t x ∧ 0 ≤ m_v t x ∧ 0 ≤ m_c t x ∧
    vecTimePartial u t x + vecAdvect (u t x) (u t) x + coriolisVec f (u t x) +
        (C.cpDry * θ_vd t x / (1 + totalMoisture (m_v t x) (m_c t x))) • spatialGrad (exner t) x +
        C.g • verticalUnit = 0 ∧
    timePartial ρ t x + ρ t x * spatialDiv (u t) x +
        dotProduct (horizVec (u t x)) (horizGrad (ρ t) x) +
        dotProduct (vertVec (u t x)) (vertGrad (ρ t) x) = 0 ∧
    timePartial θ_vd t x + dotProduct (horizVec (u t x)) (horizGrad (θ_vd t) x) +
        dotProduct (vertVec (u t x)) (vertGrad (θ_vd t) x) +
        thermoMu C (m_v t x) (m_c t x) * θ_vd t x * spatialDiv (u t) x = S_θ t x ∧
    timePartial m_v t x + dotProduct (u t x) (spatialGrad (m_v t) x) = S_mv t x ∧
    timePartial m_c t x + dotProduct (u t x) (spatialGrad (m_c t) x) = S_mc t x ∧
    exner t x = exnerOfState C (ρ t x) (θ_vd t x)

lemma isMoistEulerSolution_def (C : MoistGasConstants) (f : ℝ) (Ω : Set (Fin 3 → ℝ))
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ρ θ_vd m_v m_c exner S_θ S_mv S_mc : ℝ → (Fin 3 → ℝ) → ℝ) :
    IsMoistEulerSolution C f Ω u ρ θ_vd m_v m_c exner S_θ S_mv S_mc =
      ∀ (t : ℝ), ∀ x ∈ Ω,
        (∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ u s x i) t) ∧
        DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧ DifferentiableAt ℝ (fun s ↦ θ_vd s x) t ∧
        DifferentiableAt ℝ (fun s ↦ m_v s x) t ∧ DifferentiableAt ℝ (fun s ↦ m_c s x) t ∧
        (∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ u t y i) x) ∧
        DifferentiableAt ℝ (ρ t) x ∧ DifferentiableAt ℝ (θ_vd t) x ∧
        DifferentiableAt ℝ (m_v t) x ∧ DifferentiableAt ℝ (m_c t) x ∧
        DifferentiableAt ℝ (exner t) x ∧
        0 < ρ t x ∧ 0 < θ_vd t x ∧ 0 ≤ m_v t x ∧ 0 ≤ m_c t x ∧
        vecTimePartial u t x + vecAdvect (u t x) (u t) x + coriolisVec f (u t x) +
            (C.cpDry * θ_vd t x / (1 + totalMoisture (m_v t x) (m_c t x))) •
              spatialGrad (exner t) x +
            C.g • verticalUnit = 0 ∧
        timePartial ρ t x + ρ t x * spatialDiv (u t) x +
            dotProduct (horizVec (u t x)) (horizGrad (ρ t) x) +
            dotProduct (vertVec (u t x)) (vertGrad (ρ t) x) = 0 ∧
        timePartial θ_vd t x + dotProduct (horizVec (u t x)) (horizGrad (θ_vd t) x) +
            dotProduct (vertVec (u t x)) (vertGrad (θ_vd t) x) +
            thermoMu C (m_v t x) (m_c t x) * θ_vd t x * spatialDiv (u t) x = S_θ t x ∧
        timePartial m_v t x + dotProduct (u t x) (spatialGrad (m_v t) x) = S_mv t x ∧
        timePartial m_c t x + dotProduct (u t x) (spatialGrad (m_c t) x) = S_mc t x ∧
        exner t x = exnerOfState C (ρ t x) (θ_vd t x) := rfl

@[simp, grind =]
lemma isMoistEulerSolution_iff (C : MoistGasConstants) (f : ℝ) (Ω : Set (Fin 3 → ℝ))
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ρ θ_vd m_v m_c exner S_θ S_mv S_mc : ℝ → (Fin 3 → ℝ) → ℝ) :
    IsMoistEulerSolution C f Ω u ρ θ_vd m_v m_c exner S_θ S_mv S_mc ↔
      ∀ (t : ℝ), ∀ x ∈ Ω,
        (∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ u s x i) t) ∧
        DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧ DifferentiableAt ℝ (fun s ↦ θ_vd s x) t ∧
        DifferentiableAt ℝ (fun s ↦ m_v s x) t ∧ DifferentiableAt ℝ (fun s ↦ m_c s x) t ∧
        (∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ u t y i) x) ∧
        DifferentiableAt ℝ (ρ t) x ∧ DifferentiableAt ℝ (θ_vd t) x ∧
        DifferentiableAt ℝ (m_v t) x ∧ DifferentiableAt ℝ (m_c t) x ∧
        DifferentiableAt ℝ (exner t) x ∧
        0 < ρ t x ∧ 0 < θ_vd t x ∧ 0 ≤ m_v t x ∧ 0 ≤ m_c t x ∧
        vecTimePartial u t x + vecAdvect (u t x) (u t) x + coriolisVec f (u t x) +
            (C.cpDry * θ_vd t x / (1 + totalMoisture (m_v t x) (m_c t x))) •
              spatialGrad (exner t) x +
            C.g • verticalUnit = 0 ∧
        timePartial ρ t x + ρ t x * spatialDiv (u t) x +
            dotProduct (horizVec (u t x)) (horizGrad (ρ t) x) +
            dotProduct (vertVec (u t x)) (vertGrad (ρ t) x) = 0 ∧
        timePartial θ_vd t x + dotProduct (horizVec (u t x)) (horizGrad (θ_vd t) x) +
            dotProduct (vertVec (u t x)) (vertGrad (θ_vd t) x) +
            thermoMu C (m_v t x) (m_c t x) * θ_vd t x * spatialDiv (u t) x = S_θ t x ∧
        timePartial m_v t x + dotProduct (u t x) (spatialGrad (m_v t) x) = S_mv t x ∧
        timePartial m_c t x + dotProduct (u t x) (spatialGrad (m_c t) x) = S_mc t x ∧
        exner t x = exnerOfState C (ρ t x) (θ_vd t x) := Iff.rfl

/-- Exact fast-slow operator-splitting characterization of `IsMoistEulerSolution`: the moist
compressible Euler PDEs are pointwise equivalent to `∂_t + fast + slow = 0` for momentum, dry
density, virtual dry potential temperature, and both moisture mixing ratios. -/
theorem isMoistEulerSolution_iff_fast_slow (C : MoistGasConstants) (f : ℝ)
    (Ω : Set (Fin 3 → ℝ)) (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ρ θ_vd m_v m_c exner S_θ S_mv S_mc : ℝ → (Fin 3 → ℝ) → ℝ) :
    IsMoistEulerSolution C f Ω u ρ θ_vd m_v m_c exner S_θ S_mv S_mc ↔
      ∀ (t : ℝ), ∀ x ∈ Ω,
        (∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ u s x i) t) ∧
        DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧ DifferentiableAt ℝ (fun s ↦ θ_vd s x) t ∧
        DifferentiableAt ℝ (fun s ↦ m_v s x) t ∧ DifferentiableAt ℝ (fun s ↦ m_c s x) t ∧
        (∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ u t y i) x) ∧
        DifferentiableAt ℝ (ρ t) x ∧ DifferentiableAt ℝ (θ_vd t) x ∧
        DifferentiableAt ℝ (m_v t) x ∧ DifferentiableAt ℝ (m_c t) x ∧
        DifferentiableAt ℝ (exner t) x ∧
        0 < ρ t x ∧ 0 < θ_vd t x ∧ 0 ≤ m_v t x ∧ 0 ≤ m_c t x ∧
        vecTimePartial u t x + eulerFastMom C f u θ_vd m_v m_c exner t x +
            eulerSlowMom u t x = 0 ∧
        timePartial ρ t x + eulerFastRho u ρ t x + eulerSlowRho u ρ t x = 0 ∧
        timePartial θ_vd t x + eulerFastTheta C u θ_vd m_v m_c t x +
            eulerSlowTheta θ_vd S_θ u t x = 0 ∧
        timePartial m_v t x + eulerFastTracer t x + eulerSlowTracer m_v S_mv u t x = 0 ∧
        timePartial m_c t x + eulerFastTracer t x + eulerSlowTracer m_c S_mc u t x = 0 ∧
        exner t x = exnerOfState C (ρ t x) (θ_vd t x) := by
  rw [isMoistEulerSolution_iff]
  refine forall_congr' fun t ↦ forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
  have hmom :
      vecTimePartial u t x + vecAdvect (u t x) (u t) x + coriolisVec f (u t x) +
          (C.cpDry * θ_vd t x / (1 + totalMoisture (m_v t x) (m_c t x))) •
            spatialGrad (exner t) x +
          C.g • verticalUnit = 0 ↔
        vecTimePartial u t x + eulerFastMom C f u θ_vd m_v m_c exner t x +
          eulerSlowMom u t x = 0 := by
    rw [eulerFastMom_def, eulerSlowMom_def]
    constructor <;> intro h <;> ext i <;>
      have hi := congrFun h i <;>
      simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢ <;>
      linarith
  have hrho :
      timePartial ρ t x + ρ t x * spatialDiv (u t) x +
          dotProduct (horizVec (u t x)) (horizGrad (ρ t) x) +
          dotProduct (vertVec (u t x)) (vertGrad (ρ t) x) = 0 ↔
        timePartial ρ t x + eulerFastRho u ρ t x + eulerSlowRho u ρ t x = 0 := by
    rw [eulerFastRho_apply, eulerSlowRho_apply]
    constructor <;> intro h <;> linarith
  have htheta :
      timePartial θ_vd t x + dotProduct (horizVec (u t x)) (horizGrad (θ_vd t) x) +
          dotProduct (vertVec (u t x)) (vertGrad (θ_vd t) x) +
          thermoMu C (m_v t x) (m_c t x) * θ_vd t x * spatialDiv (u t) x = S_θ t x ↔
        timePartial θ_vd t x + eulerFastTheta C u θ_vd m_v m_c t x +
          eulerSlowTheta θ_vd S_θ u t x = 0 := by
    rw [eulerFastTheta_apply, eulerSlowTheta_apply]
    constructor <;> intro h <;> linarith
  have hmv :
      timePartial m_v t x + dotProduct (u t x) (spatialGrad (m_v t) x) = S_mv t x ↔
        timePartial m_v t x + eulerFastTracer t x + eulerSlowTracer m_v S_mv u t x = 0 := by
    rw [eulerFastTracer_apply, eulerSlowTracer_apply]
    constructor <;> intro h <;> linarith
  have hmc :
      timePartial m_c t x + dotProduct (u t x) (spatialGrad (m_c t) x) = S_mc t x ↔
        timePartial m_c t x + eulerFastTracer t x + eulerSlowTracer m_c S_mc u t x = 0 := by
    rw [eulerFastTracer_apply, eulerSlowTracer_apply]
    constructor <;> intro h <;> linarith
  tauto

/-- Classical smooth solution predicate on spatial domain `Ω ⊆ ℝ³` for the dry compressible Euler
equations (`m_v = m_c = 0`, `μ = 0`, zero diabatic source). -/
def IsDryEulerSolution (C : MoistGasConstants) (f : ℝ) (Ω : Set (Fin 3 → ℝ))
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ρ θ exner : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ (t : ℝ), ∀ x ∈ Ω,
    (∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ u s x i) t) ∧
    DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧ DifferentiableAt ℝ (fun s ↦ θ s x) t ∧
    (∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ u t y i) x) ∧
    DifferentiableAt ℝ (ρ t) x ∧ DifferentiableAt ℝ (θ t) x ∧ DifferentiableAt ℝ (exner t) x ∧
    0 < ρ t x ∧ 0 < θ t x ∧
    vecTimePartial u t x + vecAdvect (u t x) (u t) x + coriolisVec f (u t x) +
        (C.cpDry * θ t x) • spatialGrad (exner t) x + C.g • verticalUnit = 0 ∧
    timePartial ρ t x + ρ t x * spatialDiv (u t) x +
        dotProduct (horizVec (u t x)) (horizGrad (ρ t) x) +
        dotProduct (vertVec (u t x)) (vertGrad (ρ t) x) = 0 ∧
    timePartial θ t x + dotProduct (horizVec (u t x)) (horizGrad (θ t) x) +
        dotProduct (vertVec (u t x)) (vertGrad (θ t) x) = 0 ∧
    exner t x = exnerOfState C (ρ t x) (θ t x)

lemma isDryEulerSolution_def (C : MoistGasConstants) (f : ℝ) (Ω : Set (Fin 3 → ℝ))
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ρ θ exner : ℝ → (Fin 3 → ℝ) → ℝ) :
    IsDryEulerSolution C f Ω u ρ θ exner =
      ∀ (t : ℝ), ∀ x ∈ Ω,
        (∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ u s x i) t) ∧
        DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧ DifferentiableAt ℝ (fun s ↦ θ s x) t ∧
        (∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ u t y i) x) ∧
        DifferentiableAt ℝ (ρ t) x ∧ DifferentiableAt ℝ (θ t) x ∧
        DifferentiableAt ℝ (exner t) x ∧
        0 < ρ t x ∧ 0 < θ t x ∧
        vecTimePartial u t x + vecAdvect (u t x) (u t) x + coriolisVec f (u t x) +
            (C.cpDry * θ t x) • spatialGrad (exner t) x + C.g • verticalUnit = 0 ∧
        timePartial ρ t x + ρ t x * spatialDiv (u t) x +
            dotProduct (horizVec (u t x)) (horizGrad (ρ t) x) +
            dotProduct (vertVec (u t x)) (vertGrad (ρ t) x) = 0 ∧
        timePartial θ t x + dotProduct (horizVec (u t x)) (horizGrad (θ t) x) +
            dotProduct (vertVec (u t x)) (vertGrad (θ t) x) = 0 ∧
        exner t x = exnerOfState C (ρ t x) (θ t x) := rfl

@[simp, grind =]
lemma isDryEulerSolution_iff (C : MoistGasConstants) (f : ℝ) (Ω : Set (Fin 3 → ℝ))
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ρ θ exner : ℝ → (Fin 3 → ℝ) → ℝ) :
    IsDryEulerSolution C f Ω u ρ θ exner ↔
      ∀ (t : ℝ), ∀ x ∈ Ω,
        (∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ u s x i) t) ∧
        DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧ DifferentiableAt ℝ (fun s ↦ θ s x) t ∧
        (∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ u t y i) x) ∧
        DifferentiableAt ℝ (ρ t) x ∧ DifferentiableAt ℝ (θ t) x ∧
        DifferentiableAt ℝ (exner t) x ∧
        0 < ρ t x ∧ 0 < θ t x ∧
        vecTimePartial u t x + vecAdvect (u t x) (u t) x + coriolisVec f (u t x) +
            (C.cpDry * θ t x) • spatialGrad (exner t) x + C.g • verticalUnit = 0 ∧
        timePartial ρ t x + ρ t x * spatialDiv (u t) x +
            dotProduct (horizVec (u t x)) (horizGrad (ρ t) x) +
            dotProduct (vertVec (u t x)) (vertGrad (ρ t) x) = 0 ∧
        timePartial θ t x + dotProduct (horizVec (u t x)) (horizGrad (θ t) x) +
            dotProduct (vertVec (u t x)) (vertGrad (θ t) x) = 0 ∧
        exner t x = exnerOfState C (ρ t x) (θ t x) := Iff.rfl

/-- Dry-limit reduction: for physical gas constants, `IsDryEulerSolution` is equivalent to
`IsMoistEulerSolution` with identically zero water-vapour and cloud-water mixing ratios and zero
source terms. -/
theorem isDryEulerSolution_iff_isMoistEulerSolution (C : MoistGasConstants)
    [IsPhysicalGasConstants C] (f : ℝ) (Ω : Set (Fin 3 → ℝ))
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ρ θ exner : ℝ → (Fin 3 → ℝ) → ℝ) :
    IsDryEulerSolution C f Ω u ρ θ exner ↔
      IsMoistEulerSolution C f Ω u ρ θ (fun _ _ ↦ 0) (fun _ _ ↦ 0) exner
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  rw [isDryEulerSolution_iff, isMoistEulerSolution_iff]
  refine forall_congr' fun t ↦ forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
  have hmu : thermoMu C 0 0 = 0 := thermoMu_dry C
  have hzero_grad : spatialGrad (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) x = 0 := by ext i; simp
  simp only [differentiableAt_const, le_refl, totalMoisture_apply, add_zero, div_one, hmu,
    zero_mul, timePartial_apply, deriv_const, hzero_grad, dotProduct_zero, true_and]

/-- Along any `IsMoistEulerSolution`, the split density equation simplifies to the conservative
continuity law `∂ρ/∂t + ∇ · (ρ u) = 0`. -/
theorem continuity_flux_conservation {C : MoistGasConstants} {f : ℝ} {Ω : Set (Fin 3 → ℝ)}
    {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ρ θ_vd m_v m_c exner S_θ S_mv S_mc : ℝ → (Fin 3 → ℝ) → ℝ}
    (hSol : IsMoistEulerSolution C f Ω u ρ θ_vd m_v m_c exner S_θ S_mv S_mc)
    (t : ℝ) {x : Fin 3 → ℝ} (hx : x ∈ Ω) :
    timePartial ρ t x + spatialDiv (fun y ↦ ρ t y • u t y) x = 0 := by
  obtain ⟨_, _, _, _, _, hu_x, hρ_x, _, _, _, _, _, _, _, _, _, hρ_eq, _, _, _, _⟩ := hSol t x hx
  rw [← spatialDiv_smul_eq (ρ t) (u t) x hρ_x hu_x,
    ← horizAdvect_add_vertAdvect (u t x) (ρ t) x]
  linarith

/-- Material conservation of total moisture `m_t = m_v + m_c`: along any `IsMoistEulerSolution`
whose moisture sources arise from phase change (`S_{m_v} = -Δm_c` and `S_{m_c} = Δm_c`), the
Lagrangian derivative `(∂_t + u · ∇)(m_v + m_c)` vanishes identically. -/
theorem totalMoisture_material_conservation {C : MoistGasConstants} {f : ℝ} {Ω : Set (Fin 3 → ℝ)}
    {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ρ θ_vd m_v m_c exner S_θ S_mv S_mc : ℝ → (Fin 3 → ℝ) → ℝ} {Δm_c : ℝ}
    (hSol : IsMoistEulerSolution C f Ω u ρ θ_vd m_v m_c exner S_θ S_mv S_mc)
    (t : ℝ) {x : Fin 3 → ℝ} (hx : x ∈ Ω)
    (hSmv : S_mv t x = sourceMv Δm_c) (hSmc : S_mc t x = sourceMc Δm_c) :
    timePartial (fun s y ↦ m_v s y + m_c s y) t x +
      dotProduct (u t x) (spatialGrad (fun y ↦ m_v t y + m_c t y) x) = 0 := by
  obtain ⟨_, _, _, hmv_t, hmc_t, _, _, _, hmv_x, hmc_x, _, _, _, _, _, _, _, _, hmv_eq, hmc_eq,
      _⟩ := hSol t x hx
  have ht_add :
      timePartial (fun s y ↦ m_v s y + m_c s y) t x =
        timePartial m_v t x + timePartial m_c t x := by
    simp only [timePartial_apply, deriv_fun_add hmv_t hmc_t]
  have hx_add :
      dotProduct (u t x) (spatialGrad (fun y ↦ m_v t y + m_c t y) x) =
        dotProduct (u t x) (spatialGrad (m_v t) x) +
          dotProduct (u t x) (spatialGrad (m_c t) x) := by
    rw [spatialGrad_add hmv_x hmc_x, dotProduct_add]
  have hsrc : S_mv t x + S_mc t x = 0 := by
    rw [hSmv, hSmc, sourceMv_add_sourceMc]
  linarith

/-- Conservative total-moisture flux law: combining dry-air mass continuity with material
conservation of `m_t = m_v + m_c` yields `∂_t (ρ (m_v + m_c)) + ∇ · (ρ (m_v + m_c) u) = 0`. -/
theorem totalMoisture_flux_conservation {C : MoistGasConstants} {f : ℝ} {Ω : Set (Fin 3 → ℝ)}
    {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ρ θ_vd m_v m_c exner S_θ S_mv S_mc : ℝ → (Fin 3 → ℝ) → ℝ} {Δm_c : ℝ}
    (hSol : IsMoistEulerSolution C f Ω u ρ θ_vd m_v m_c exner S_θ S_mv S_mc)
    (t : ℝ) {x : Fin 3 → ℝ} (hx : x ∈ Ω)
    (hSmv : S_mv t x = sourceMv Δm_c) (hSmc : S_mc t x = sourceMc Δm_c) :
    timePartial (fun s y ↦ ρ s y * (m_v s y + m_c s y)) t x +
      spatialDiv (fun y ↦ (ρ t y * (m_v t y + m_c t y)) • u t y) x = 0 := by
  have hmat := totalMoisture_material_conservation hSol t hx hSmv hSmc
  obtain ⟨_, hρ_t, _, hmv_t, hmc_t, hu_x, hρ_x, _, hmv_x, hmc_x, _, _, _, _, _, _, hρ_eq, _, _,
      _, _⟩ := hSol t x hx
  have hmt_t : DifferentiableAt ℝ (fun s ↦ m_v s x + m_c s x) t := hmv_t.add hmc_t
  have hmt_x : DifferentiableAt ℝ (fun y ↦ m_v t y + m_c t y) x := hmv_x.add hmc_x
  have htime_prod :
      timePartial (fun s y ↦ ρ s y * (m_v s y + m_c s y)) t x =
        timePartial ρ t x * (m_v t x + m_c t x) +
          ρ t x * timePartial (fun s y ↦ m_v s y + m_c s y) t x := by
    simp only [timePartial_apply, deriv_fun_mul hρ_t hmt_t]
  have hdiv_prod :
      spatialDiv (fun y ↦ (ρ t y * (m_v t y + m_c t y)) • u t y) x =
        (ρ t x * (m_v t x + m_c t x)) * spatialDiv (u t) x +
          dotProduct (u t x) (spatialGrad (fun y ↦ ρ t y * (m_v t y + m_c t y)) x) :=
    (spatialDiv_smul_eq (fun y ↦ ρ t y * (m_v t y + m_c t y)) (u t) x
      (hρ_x.mul hmt_x) hu_x).symm
  have hgrad_prod :
      dotProduct (u t x) (spatialGrad (fun y ↦ ρ t y * (m_v t y + m_c t y)) x) =
        ρ t x * dotProduct (u t x) (spatialGrad (fun y ↦ m_v t y + m_c t y) x) +
          (m_v t x + m_c t x) * dotProduct (u t x) (spatialGrad (ρ t) x) := by
    rw [spatialGrad_mul hρ_x hmt_x, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
  have hadv_rho :
      dotProduct (horizVec (u t x)) (horizGrad (ρ t) x) +
        dotProduct (vertVec (u t x)) (vertGrad (ρ t) x) =
          dotProduct (u t x) (spatialGrad (ρ t) x) :=
    horizAdvect_add_vertAdvect (u t x) (ρ t) x
  rw [htime_prod, hdiv_prod, hgrad_prod]
  nlinarith

/-! ### 4. Concrete Three-Dimensional Hydrostatic Atmosphere Witness -/

/-- Reference potential temperature `θ₀ = 300 K` for the isentropic hydrostatic atmosphere. -/
def hydrostaticTheta0 : ℝ := 300

lemma hydrostaticTheta0_def : hydrostaticTheta0 = 300 := rfl
@[simp, grind =] lemma hydrostaticTheta0_eq : hydrostaticTheta0 = 300 := rfl

/-- Three-dimensional tropospheric slab domain `Ω = {x ∈ ℝ³ | 0 < x_2 < 10000}` (`0` to `10 km`
altitude). -/
def hydrostaticDomain : Set (Fin 3 → ℝ) := {x | x 2 ∈ Set.Ioo 0 10000}

lemma hydrostaticDomain_def : hydrostaticDomain = {x | x 2 ∈ Set.Ioo 0 10000} := rfl

@[simp, grind =]
lemma mem_hydrostaticDomain_iff (x : Fin 3 → ℝ) :
    x ∈ hydrostaticDomain ↔ 0 < x 2 ∧ x 2 < 10000 := Iff.rfl

/-- Hydrostatic Exner pressure `Π(z) = 1 - (g / (c_{pd} θ₀)) z` varying linearly with altitude
`z = x 2`. -/
noncomputable def hydrostaticExner (C : MoistGasConstants) : ℝ → (Fin 3 → ℝ) → ℝ :=
  fun _ x ↦ 1 - (C.g / (C.cpDry * hydrostaticTheta0)) * x 2

lemma hydrostaticExner_def (C : MoistGasConstants) :
    hydrostaticExner C = fun _ x ↦ 1 - (C.g / (C.cpDry * hydrostaticTheta0)) * x 2 := rfl

@[simp, grind =]
lemma hydrostaticExner_apply (C : MoistGasConstants) (t : ℝ) (x : Fin 3 → ℝ) :
    hydrostaticExner C t x = 1 - (C.g / (C.cpDry * hydrostaticTheta0)) * x 2 := rfl

/-- Hydrostatically balanced dry density `ρ(z) = (p_R / (R_d θ₀)) Π(z)^{(1 - κ) / κ}` obtained by
inverting the Exner equation of state at constant potential temperature `θ₀ = 300 K`. -/
noncomputable def hydrostaticRho (C : MoistGasConstants) : ℝ → (Fin 3 → ℝ) → ℝ :=
  fun t x ↦
    (C.pRef / (C.rDry * hydrostaticTheta0)) *
      (hydrostaticExner C t x) ^ ((1 - kappa C) / kappa C)

lemma hydrostaticRho_def (C : MoistGasConstants) :
    hydrostaticRho C = fun t x ↦
      (C.pRef / (C.rDry * hydrostaticTheta0)) *
        (hydrostaticExner C t x) ^ ((1 - kappa C) / kappa C) := rfl

@[simp, grind =]
lemma hydrostaticRho_apply (C : MoistGasConstants) (t : ℝ) (x : Fin 3 → ℝ) :
    hydrostaticRho C t x =
      (C.pRef / (C.rDry * hydrostaticTheta0)) *
        (hydrostaticExner C t x) ^ ((1 - kappa C) / kappa C) := rfl

/-- On `hydrostaticDomain` (`0 < z < 10 km`), the Earth hydrostatic Exner pressure is strictly
positive everywhere. -/
theorem hydrostaticExner_earth_pos (t : ℝ) {x : Fin 3 → ℝ} (hx : x ∈ hydrostaticDomain) :
    0 < hydrostaticExner earthGasConstants t x := by
  rcases hx with ⟨hz0, hz1⟩
  rw [hydrostaticExner_apply]
  norm_num at *
  linarith

private lemma hasFDerivAt_hydrostaticExner (C : MoistGasConstants) (t : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (hydrostaticExner C t)
      (-((C.g / (C.cpDry * hydrostaticTheta0)) •
          (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)))) x := by
  have hproj : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2)
      (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) x :=
    hasFDerivAt_apply (2 : Fin 3) x
  have hlin := (hasFDerivAt_const (1 : ℝ) x).sub
    (hproj.const_mul (C.g / (C.cpDry * hydrostaticTheta0)))
  rw [zero_sub] at hlin
  exact hlin

/-- Exact spatial gradient `∇Π = -(g / (c_{pd} θ₀)) k̂` of the hydrostatic Exner pressure field. -/
theorem spatialGrad_hydrostaticExner (C : MoistGasConstants) (t : ℝ) (x : Fin 3 → ℝ) :
    spatialGrad (hydrostaticExner C t) x =
      (-(C.g / (C.cpDry * hydrostaticTheta0))) • verticalUnit := by
  have hf := hasFDerivAt_hydrostaticExner C t x
  ext i
  rw [spatialGrad_apply, spatialPartial_of_hasFDerivAt hf i]
  fin_cases i <;> simp

/-- Non-degenerate spatial variation: the vertical derivative `∂ρ/∂z` of the Earth hydrostatic
density column is strictly negative at every point of `hydrostaticDomain`. -/
theorem spatialPartial_two_hydrostaticRho_earth_neg (t : ℝ) {x : Fin 3 → ℝ}
    (hx : x ∈ hydrostaticDomain) :
    spatialPartial 2 (hydrostaticRho earthGasConstants t) x < 0 := by
  have hExner_pos : 0 < hydrostaticExner earthGasConstants t x := hydrostaticExner_earth_pos t hx
  have hfExner := hasFDerivAt_hydrostaticExner earthGasConstants t x
  have hpow := (hfExner.rpow_const
    (p := (1 - kappa earthGasConstants) / kappa earthGasConstants)
    (Or.inl (ne_of_gt hExner_pos))).const_mul
    (earthGasConstants.pRef / (earthGasConstants.rDry * hydrostaticTheta0))
  have hrew : (fun y ↦ (earthGasConstants.pRef / (earthGasConstants.rDry * hydrostaticTheta0)) *
      (hydrostaticExner earthGasConstants t y) ^
        ((1 - kappa earthGasConstants) / kappa earthGasConstants)) =
      hydrostaticRho earthGasConstants t := rfl
  rw [← hrew, spatialPartial_of_hasFDerivAt hpow 2]
  simp only [smul_apply, neg_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
    smul_eq_mul, mul_neg, mul_one]
  have hpow_pos :
      0 < (hydrostaticExner earthGasConstants t x) ^
        ((1 - kappa earthGasConstants) / kappa earthGasConstants - 1) :=
    Real.rpow_pos_of_pos hExner_pos _
  have hcoef :
      0 < (earthGasConstants.pRef / (earthGasConstants.rDry * hydrostaticTheta0)) *
        (((1 - kappa earthGasConstants) / kappa earthGasConstants) *
          (earthGasConstants.g / (earthGasConstants.cpDry * hydrostaticTheta0))) := by
    norm_num
  have hprod :
      0 < (earthGasConstants.pRef / (earthGasConstants.rDry * hydrostaticTheta0)) *
        (((1 - kappa earthGasConstants) / kappa earthGasConstants) *
          (hydrostaticExner earthGasConstants t x) ^
            ((1 - kappa earthGasConstants) / kappa earthGasConstants - 1) *
          (earthGasConstants.g / (earthGasConstants.cpDry * hydrostaticTheta0))) := by
    nlinarith
  linarith

/-- The concrete smooth three-dimensional isentropic Earth atmosphere (`u = 0`, `θ = 300 K`,
altitude-varying `Π(z)` and `ρ(z)`) satisfies `IsDryEulerSolution` everywhere on the `10 km`
tropospheric slab `hydrostaticDomain` for every Coriolis parameter `f : ℝ`. -/
theorem isDryEulerSolution_hydrostatic_earth (f : ℝ) :
    IsDryEulerSolution earthGasConstants f hydrostaticDomain
      (fun _ _ ↦ 0)
      (hydrostaticRho earthGasConstants)
      (fun _ _ ↦ hydrostaticTheta0)
      (hydrostaticExner earthGasConstants) := by
  rw [isDryEulerSolution_iff]
  intro t x hx
  have hExner_pos : 0 < hydrostaticExner earthGasConstants t x := hydrostaticExner_earth_pos t hx
  have hfExner : DifferentiableAt ℝ (hydrostaticExner earthGasConstants t) x :=
    (hasFDerivAt_hydrostaticExner earthGasConstants t x).differentiableAt
  have hfρ : DifferentiableAt ℝ (hydrostaticRho earthGasConstants t) x :=
    (hfExner.rpow_const (Or.inl (ne_of_gt hExner_pos))).const_mul _
  have hρ_pos : 0 < hydrostaticRho earthGasConstants t x := by
    rw [hydrostaticRho_apply]
    refine mul_pos (by norm_num) (Real.rpow_pos_of_pos hExner_pos _)
  have hzero_adv : vecAdvect 0 (fun _ : Fin 3 → ℝ ↦ (0 : Fin 3 → ℝ)) x = 0 := by ext i; simp
  have hmom :
      vecTimePartial (fun _ _ ↦ (0 : Fin 3 → ℝ)) t x +
          vecAdvect 0 (fun _ ↦ 0) x + coriolisVec f 0 +
          (earthGasConstants.cpDry * hydrostaticTheta0) •
            spatialGrad (hydrostaticExner earthGasConstants t) x +
          earthGasConstants.g • verticalUnit = 0 := by
    rw [spatialGrad_hydrostaticExner, smul_smul]
    ext i
    simp only [Pi.add_apply, Pi.zero_apply, vecTimePartial_apply, deriv_const, hzero_adv,
      coriolisVec_zero_right, Pi.smul_apply, smul_eq_mul]
    norm_num
  have heos :
      hydrostaticExner earthGasConstants t x =
        exnerOfState earthGasConstants (hydrostaticRho earthGasConstants t x)
          hydrostaticTheta0 := by
    rw [exnerOfState_apply, hydrostaticRho_apply]
    have hcancel :
        (earthGasConstants.pRef / (earthGasConstants.rDry * hydrostaticTheta0)) *
          (hydrostaticExner earthGasConstants t x) ^
            ((1 - kappa earthGasConstants) / kappa earthGasConstants) *
          earthGasConstants.rDry * hydrostaticTheta0 / earthGasConstants.pRef =
          (hydrostaticExner earthGasConstants t x) ^
            ((1 - kappa earthGasConstants) / kappa earthGasConstants) := by
      norm_num
      ring
    have hexp :
        ((1 - kappa earthGasConstants) / kappa earthGasConstants) *
          (kappa earthGasConstants / (1 - kappa earthGasConstants)) = 1 := by
      norm_num
    rw [hcancel, ← Real.rpow_mul (le_of_lt hExner_pos), hexp, Real.rpow_one]
  have hfρ_t : DifferentiableAt ℝ (fun s ↦ hydrostaticRho earthGasConstants s x) t :=
    differentiableAt_const (hydrostaticRho earthGasConstants 0 x)
  refine ⟨fun _ ↦ differentiableAt_const _, hfρ_t, differentiableAt_const _,
    fun _ ↦ differentiableAt_const _, hfρ, differentiableAt_const _, hfExner, hρ_pos, by norm_num,
    hmom, by simp, by simp, heos⟩

/-- Intended-domain non-vacuity witness: the smooth three-dimensional Earth hydrostatic column
satisfies `IsMoistEulerSolution` on the non-empty open slab `hydrostaticDomain`. -/
theorem isMoistEulerSolution_hydrostatic_earth (f : ℝ) :
    IsMoistEulerSolution earthGasConstants f hydrostaticDomain
      (fun _ _ ↦ 0)
      (hydrostaticRho earthGasConstants)
      (fun _ _ ↦ hydrostaticTheta0)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (hydrostaticExner earthGasConstants)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  (isDryEulerSolution_iff_isMoistEulerSolution earthGasConstants f hydrostaticDomain
    (fun _ _ ↦ 0) (hydrostaticRho earthGasConstants) (fun _ _ ↦ hydrostaticTheta0)
    (hydrostaticExner earthGasConstants)).mp (isDryEulerSolution_hydrostatic_earth f)

/-- Non-triviality check on smooth positive fields: perturbing the potential temperature from
`300 K` to `301 K` without adjusting the hydrostatic Exner pressure or density breaks vertical
momentum balance and violates `IsMoistEulerSolution` on `hydrostaticDomain`. -/
theorem not_isMoistEulerSolution_hydrostatic_perturbed (f : ℝ) :
    ¬ IsMoistEulerSolution earthGasConstants f hydrostaticDomain
      (fun _ _ ↦ 0)
      (hydrostaticRho earthGasConstants)
      (fun _ _ ↦ 301)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (hydrostaticExner earthGasConstants)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  intro hSol
  have hx : (![0, 0, 5000] : Fin 3 → ℝ) ∈ hydrostaticDomain := by
    simp [mem_hydrostaticDomain_iff]
    norm_num
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmom, _, _, _, _, _⟩ :=
    hSol 0 (![0, 0, 5000] : Fin 3 → ℝ) hx
  have hmom2 := congrFun hmom 2
  rw [spatialGrad_hydrostaticExner] at hmom2
  simp only [Pi.add_apply, Pi.zero_apply, vecTimePartial_apply, deriv_const, vecAdvect_apply,
    zero_dotProduct, coriolisVec_zero_right, totalMoisture_apply, add_zero, div_one,
    Pi.smul_apply, smul_eq_mul, verticalUnit_two] at hmom2
  norm_num at hmom2

end Papers.arxiv_2505_15985
