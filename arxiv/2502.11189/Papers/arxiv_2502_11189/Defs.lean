module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, "Szekeres
   Universes with GUP corrections", arXiv:2502.11189 (v1), https://arxiv.org/abs/2502.11189,
   DOI: https://doi.org/10.1016/j.jheap.2025.100357. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible

/-!
# Definitions for GUP-Modified Szekeres Cosmologies

Core mathematical definitions and `@[simp]` evaluation APIs for the formalization of
Andronikos Paliathanasis, *"Szekeres Universes with GUP corrections"* (`arXiv:2502.11189v1`),
covering the classical Szekeres ODE system, its Hamiltonian formulations, the GUP-deformed
Hamiltonian vector field, the modified Szekeres system, the dimensionless phase-space dynamical
system, its eight stationary point families and Jacobian matrices, and the cosmological-constant
extension.

## Main declarations

* `Papers.«arxiv-2502.11189».IsSzekeresSystemAt`: classical Szekeres ODE system.
* `Papers.«arxiv-2502.11189».szekeresUVHamiltonian`: canonical Hamiltonian in `(u, v)` variables.
* `Papers.«arxiv-2502.11189».gupHamiltonianVectorField`: GUP-deformed Hamiltonian vector field.
* `Papers.«arxiv-2502.11189».IsModifiedSzekeresSystemAt`: GUP-modified Szekeres ODE system.
* `Papers.«arxiv-2502.11189».szekeresGUPField`: repaired dimensionless 3D vector field.
* `Papers.«arxiv-2502.11189».P1`..`P8` and `P2Exact`..`P8Exact`: stationary point families.
* `Papers.«arxiv-2502.11189».szekeresGUPLambdaField`: 4D dimensionless system with cosmological
  constant `Λ`, together with `PLambda` and `PLambdaExact`.

## Source correspondence

Corresponds to Sections 2, 3, 4, and 5 of `main.tex`
(`arXiv:2502.11189v1`).

## Source divergences

See `Papers/arxiv-2502.11189/README.md` (`## Formalization Notes`) for verified statement
discrepancies in `(ss.07)-(ss.15)`, `(ms.08)`, the Milne de Sitter parameter sign,
`Ω_R(P_3)`, `Ω_R(P_4)`, eigenvalues of `P_2`, `P_4`, `P_5`, `P_7`, `P_8`, and the Section 5
cosmological-constant extension.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_11189

/-! ### Classical Szekeres system (Section 2) -/

/-- Classical Szekeres ODE system `(ss.01)-(ss.04)` at time `t` for matter density `ρ`,
expansion scalar `θ`, shear `σ`, and electric Weyl component `ℰ`. -/
def IsSzekeresSystemAt (ρ θ σ ℰ : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt ρ (-(θ t * ρ t)) t ∧
    HasDerivAt θ (-(θ t ^ 2 / 3 + 6 * σ t ^ 2 + ρ t / 2)) t ∧
    HasDerivAt σ (σ t ^ 2 - 2 / 3 * θ t * σ t - ℰ t) t ∧
    HasDerivAt ℰ (-(3 * ℰ t * σ t + θ t * ℰ t + ρ t * σ t / 2)) t

theorem isSzekeresSystemAt_def (ρ θ σ ℰ : ℝ → ℝ) (t : ℝ) :
    IsSzekeresSystemAt ρ θ σ ℰ t =
      (HasDerivAt ρ (-(θ t * ρ t)) t ∧
        HasDerivAt θ (-(θ t ^ 2 / 3 + 6 * σ t ^ 2 + ρ t / 2)) t ∧
        HasDerivAt σ (σ t ^ 2 - 2 / 3 * θ t * σ t - ℰ t) t ∧
        HasDerivAt ℰ (-(3 * ℰ t * σ t + θ t * ℰ t + ρ t * σ t / 2)) t) := by rfl

@[simp]
theorem isSzekeresSystemAt_iff {ρ θ σ ℰ : ℝ → ℝ} {t : ℝ} :
    IsSzekeresSystemAt ρ θ σ ℰ t ↔
      HasDerivAt ρ (-(θ t * ρ t)) t ∧
        HasDerivAt θ (-(θ t ^ 2 / 3 + 6 * σ t ^ 2 + ρ t / 2)) t ∧
        HasDerivAt σ (σ t ^ 2 - 2 / 3 * θ t * σ t - ℰ t) t ∧
        HasDerivAt ℰ (-(3 * ℰ t * σ t + θ t * ℰ t + ρ t * σ t / 2)) t := by rfl

/-- Three-dimensional spatial curvature `{}^{(3)}R` determined by the Hamiltonian constraint
`θ^2 / 3 - 3 σ^2 + {}^{(3)}R / 2 = ρ`. -/
def spatialCurvature (ρ θ σ : ℝ) : ℝ :=
  2 * (ρ - θ ^ 2 / 3 + 3 * σ ^ 2)

theorem spatialCurvature_def (ρ θ σ : ℝ) :
    spatialCurvature ρ θ σ = 2 * (ρ - θ ^ 2 / 3 + 3 * σ ^ 2) := by rfl

@[simp]
theorem spatialCurvature_apply (ρ θ σ : ℝ) :
    spatialCurvature ρ θ σ = 2 * (ρ - θ ^ 2 / 3 + 3 * σ ^ 2) := by rfl

/-- Deceleration parameter `q = -1 - 3 θ̇ / θ^2` evaluated at `t` (meaningful when `θ t ≠ 0`
and `θ` is differentiable at `t`). -/
def decelerationParam (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -1 - 3 * deriv θ t / (θ t) ^ 2

theorem decelerationParam_def (θ : ℝ → ℝ) (t : ℝ) :
    decelerationParam θ t = -1 - 3 * deriv θ t / (θ t) ^ 2 := by rfl

@[simp]
theorem decelerationParam_apply (θ : ℝ → ℝ) (t : ℝ) :
    decelerationParam θ t = -1 - 3 * deriv θ t / (θ t) ^ 2 := by rfl

/-! ### Canonical `(u, v)` and `(ρ, Z)` Hamiltonian formulations (Section 2.1) -/

/-- Canonical Szekeres Hamiltonian `h = p_u p_v + v / u^2` on `E × E` with
`E = EuclideanSpace ℝ (Fin 2)`, where `x.1 = (u, v)` and `x.2 = (p_u, p_v)`. -/
def szekeresUVHamiltonian
    (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x.2 0 * x.2 1 + x.1 1 / (x.1 0) ^ 2

theorem szekeresUVHamiltonian_def :
    szekeresUVHamiltonian =
      fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        x.2 0 * x.2 1 + x.1 1 / (x.1 0) ^ 2 := by rfl

@[simp]
theorem szekeresUVHamiltonian_apply
    (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    szekeresUVHamiltonian x = x.2 0 * x.2 1 + x.1 1 / (x.1 0) ^ 2 := by rfl

/-- Matter density `ρ(u, v) = 6 / (u^2 (u - v))` in canonical coordinates. -/
def rhoOfUV (u v : ℝ) : ℝ := 6 / (u ^ 2 * (u - v))

@[simp]
theorem rhoOfUV_apply (u v : ℝ) : rhoOfUV u v = 6 / (u ^ 2 * (u - v)) := by rfl

/-- Electric Weyl component `ℰ(u, v) = -v / (u^3 (u - v))` in canonical coordinates. -/
def electricOfUV (u v : ℝ) : ℝ := -v / (u ^ 3 * (u - v))

@[simp]
theorem electricOfUV_apply (u v : ℝ) : electricOfUV u v = -v / (u ^ 3 * (u - v)) := by rfl

/-- Shear `σ = (v p_v - u p_u) / (3 u (v - u))` along Hamilton's flow `u̇ = p_v, v̇ = p_u`. -/
def sigmaOfUV (u v pu pv : ℝ) : ℝ := (v * pv - u * pu) / (3 * u * (v - u))

@[simp]
theorem sigmaOfUV_apply (u v pu pv : ℝ) :
    sigmaOfUV u v pu pv = (v * pv - u * pu) / (3 * u * (v - u)) := by rfl

/-- Expansion `θ = ((3u - 2v) p_v - u p_u) / (u (u - v))` along Hamilton's flow. -/
def thetaOfUV (u v pu pv : ℝ) : ℝ := ((3 * u - 2 * v) * pv - u * pu) / (u * (u - v))

@[simp]
theorem thetaOfUV_apply (u v pu pv : ℝ) :
    thetaOfUV u v pu pv = ((3 * u - 2 * v) * pv - u * pu) / (u * (u - v)) := by rfl

/-- Electric Weyl scalar `ℰ = (e^{-3Z} - 1) ρ / 6` in `(ρ, Z)` variables. -/
def electricOfExpZ (ρ Z : ℝ) : ℝ :=
  (Real.exp (-3 * Z) - 1) * ρ / 6

@[simp]
theorem electricOfExpZ_apply (ρ Z : ℝ) :
    electricOfExpZ ρ Z = (Real.exp (-3 * Z) - 1) * ρ / 6 := by rfl

/-- Literal `(ρ, Z)` Hamiltonian expression printed in `(ss.07)` of the source paper. -/
def rhoZHamiltonianPaper (ρ Z pρ pZ : ℝ) : ℝ :=
  (1 / 81 : ℝ) * ρ ^ (2 / 3 : ℝ) * Real.exp Z * (6 * pρ - pZ) * (3 * pρ + pZ) +
    (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) * Real.exp (-4 * Z) * (3 - 9 * Real.exp (3 * Z))

@[simp]
theorem rhoZHamiltonianPaper_apply (ρ Z pρ pZ : ℝ) :
    rhoZHamiltonianPaper ρ Z pρ pZ =
      (1 / 81 : ℝ) * ρ ^ (2 / 3 : ℝ) * Real.exp Z * (6 * pρ - pZ) * (3 * pρ + pZ) +
        (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) * Real.exp (-4 * Z) * (3 - 9 * Real.exp (3 * Z)) := by
  rfl

/-- Expansion `θ` in terms of `(ρ, Z, p_ρ, p_Z)` per `(ss.09)`. -/
def thetaOfMomenta (ρ Z pρ pZ : ℝ) : ℝ :=
  (1 / 27 : ℝ) * Real.exp Z * ρ ^ (2 / 3 : ℝ) * (12 * pρ + pZ)

@[simp]
theorem thetaOfMomenta_apply (ρ Z pρ pZ : ℝ) :
    thetaOfMomenta ρ Z pρ pZ = (1 / 27 : ℝ) * Real.exp Z * ρ ^ (2 / 3 : ℝ) * (12 * pρ + pZ) := by
  rfl

/-- Shear `σ` in terms of `(ρ, Z, p_ρ, p_Z)` per `(ss.10)`. -/
def sigmaOfMomenta (ρ Z pρ pZ : ℝ) : ℝ :=
  (1 / 81 : ℝ) * Real.exp Z * ρ ^ (2 / 3 : ℝ) * (3 * pρ - 2 * pZ)

@[simp]
theorem sigmaOfMomenta_apply (ρ Z pρ pZ : ℝ) :
    sigmaOfMomenta ρ Z pρ pZ = (1 / 81 : ℝ) * Real.exp Z * ρ ^ (2 / 3 : ℝ) * (3 * pρ - 2 * pZ) :=
  by rfl

/-- Literal inverse momenta `(p_ρ, p_Z)` printed in `(ss.11)-(ss.12)` of the source paper. -/
def momentaOfThetaSigmaPaper (ρ Z θ σ : ℝ) : ℝ × ℝ :=
  (Real.exp (-Z) * ρ ^ (-2 / 3 : ℝ) * (2 * θ - 3 * σ),
    -3 * Real.exp (-Z) * ρ ^ (-2 / 3 : ℝ) * (θ + 12 * σ))

@[simp]
theorem momentaOfThetaSigmaPaper_apply (ρ Z θ σ : ℝ) :
    momentaOfThetaSigmaPaper ρ Z θ σ =
      (Real.exp (-Z) * ρ ^ (-2 / 3 : ℝ) * (2 * θ - 3 * σ),
        -3 * Real.exp (-Z) * ρ ^ (-2 / 3 : ℝ) * (θ + 12 * σ)) := by rfl

/-- Exact algebraic inverse of `(thetaOfMomenta, sigmaOfMomenta)` for `ρ > 0`. -/
def momentaOfThetaSigmaExact (ρ Z θ σ : ℝ) : ℝ × ℝ :=
  (Real.exp (-Z) * ρ ^ (-2 / 3 : ℝ) * (2 * θ + 3 * σ),
    3 * Real.exp (-Z) * ρ ^ (-2 / 3 : ℝ) * (θ - 12 * σ))

@[simp]
theorem momentaOfThetaSigmaExact_apply (ρ Z θ σ : ℝ) :
    momentaOfThetaSigmaExact ρ Z θ σ =
      (Real.exp (-Z) * ρ ^ (-2 / 3 : ℝ) * (2 * θ + 3 * σ),
        3 * Real.exp (-Z) * ρ ^ (-2 / 3 : ℝ) * (θ - 12 * σ)) := by rfl

/-! ### GUP-deformed Hamiltonian vector field (Section 3) -/

/-- GUP-deformed Hamiltonian vector field `(1 - β f(p)) X_H(q, p)` on `V × V` equipped with
`TauCeti.stdSymplecticForm`. -/
def gupHamiltonianVectorField {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (β : ℝ) (f : V → ℝ) (H : V × V → ℝ)
    (x : V × V) : V × V :=
  (1 - β * f x.2) • (TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField H x

theorem gupHamiltonianVectorField_def {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (β : ℝ) (f : V → ℝ) (H : V × V → ℝ) :
    gupHamiltonianVectorField β f H = fun x ↦
      (1 - β * f x.2) • (TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField H x := by
  rfl

@[simp]
theorem gupHamiltonianVectorField_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (β : ℝ) (f : V → ℝ) (H : V × V → ℝ)
    (x : V × V) :
    gupHamiltonianVectorField β f H x =
      (1 - β * f x.2) • (TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField H x := by
  rfl

/-! ### Modified Szekeres system & 3D dimensionless dynamical system (Section 4) -/

/-- GUP-modified Szekeres system `(ms.01)-(ms.03)` and `(ms.05)` at time `t`. -/
def IsModifiedSzekeresSystemAt (β : ℝ) (f : ℝ → ℝ) (ρ Z θ σ ℰ p : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt ρ (-(1 + β * f (p t)) * (ρ t * θ t)) t ∧
    HasDerivAt Z ((1 - β * f (p t)) * σ t) t ∧
    HasDerivAt θ (-(1 - β * f (p t)) * (θ t ^ 2 / 3 + 6 * σ t ^ 2) -
      (1 + β * f (p t)) * (ρ t / 2)) t ∧
    HasDerivAt σ (σ t ^ 2 - 2 / 3 * θ t * σ t - (1 + 2 * β * f (p t)) * ℰ t) t

theorem isModifiedSzekeresSystemAt_def (β : ℝ) (f : ℝ → ℝ) (ρ Z θ σ ℰ p : ℝ → ℝ) (t : ℝ) :
    IsModifiedSzekeresSystemAt β f ρ Z θ σ ℰ p t =
      (HasDerivAt ρ (-(1 + β * f (p t)) * (ρ t * θ t)) t ∧
        HasDerivAt Z ((1 - β * f (p t)) * σ t) t ∧
        HasDerivAt θ (-(1 - β * f (p t)) * (θ t ^ 2 / 3 + 6 * σ t ^ 2) -
          (1 + β * f (p t)) * (ρ t / 2)) t ∧
        HasDerivAt σ (σ t ^ 2 - 2 / 3 * θ t * σ t - (1 + 2 * β * f (p t)) * ℰ t) t) := by
  rfl

@[simp]
theorem isModifiedSzekeresSystemAt_iff {β : ℝ} {f : ℝ → ℝ} {ρ Z θ σ ℰ p : ℝ → ℝ} {t : ℝ} :
    IsModifiedSzekeresSystemAt β f ρ Z θ σ ℰ p t ↔
      HasDerivAt ρ (-(1 + β * f (p t)) * (ρ t * θ t)) t ∧
        HasDerivAt Z ((1 - β * f (p t)) * σ t) t ∧
        HasDerivAt θ (-(1 - β * f (p t)) * (θ t ^ 2 / 3 + 6 * σ t ^ 2) -
          (1 + β * f (p t)) * (ρ t / 2)) t ∧
        HasDerivAt σ (σ t ^ 2 - 2 / 3 * θ t * σ t - (1 + 2 * β * f (p t)) * ℰ t) t := by
  rfl

/-- Complete modified Szekeres system with constant `f(p) = 1`, supplementing `(ms.01)-(ms.05)`
with the evolution equation for `ℰ` matching `(ms.10)`. -/
def IsModifiedSzekeresFullAt (β : ℝ) (ρ Z θ σ ℰ : ℝ → ℝ) (t : ℝ) : Prop :=
  IsModifiedSzekeresSystemAt β (fun _ ↦ 1) ρ Z θ σ ℰ (fun _ ↦ 0) t ∧
    HasDerivAt ℰ (-(1 + β) * (θ t * ℰ t + 3 * σ t * ℰ t + ρ t * σ t / 2)) t

@[simp]
theorem isModifiedSzekeresFullAt_iff {β : ℝ} {ρ Z θ σ ℰ : ℝ → ℝ} {t : ℝ} :
    IsModifiedSzekeresFullAt β ρ Z θ σ ℰ t ↔
      IsModifiedSzekeresSystemAt β (fun _ ↦ 1) ρ Z θ σ ℰ (fun _ ↦ 0) t ∧
        HasDerivAt ℰ (-(1 + β) * (θ t * ℰ t + 3 * σ t * ℰ t + ρ t * σ t / 2)) t := by
  rfl

/-- Repaired 3D dimensionless autonomous vector field `(Ω_m', Σ', A')` for the GUP-modified
Szekeres system (`+ Ω_m` in the `β^0` factor of `Ω_m'`). Coordinates are `x = (Ω_m, Σ, A)`. -/
def szekeresGUPField (β : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => x 0 * (36 * x 1 ^ 2 + x 0 - 1) / 3 + β * x 0 * (x 0 - 5 - 36 * x 1 ^ 2) / 3
  | 1 => x 1 * (x 0 - 2 + 6 * x 1 * (1 + 6 * x 1)) / 6 - x 2 +
      β * (x 1 * (x 0 - 2 - 36 * x 1 ^ 2) - 12 * x 2) / 6
  | 2 => (2 * x 2 * (9 * x 1 * (4 * x 1 - 1) + x 0 - 1) - x 1 * x 0) / 6 -
      β * (2 * x 2 * (5 + 9 * x 1 * (1 + 4 * x 1) - x 0) + x 1 * x 0) / 6

@[simp]
theorem szekeresGUPField_zero (β : ℝ) (x : Fin 3 → ℝ) :
    szekeresGUPField β x 0 =
      x 0 * (36 * x 1 ^ 2 + x 0 - 1) / 3 + β * x 0 * (x 0 - 5 - 36 * x 1 ^ 2) / 3 := by rfl

@[simp]
theorem szekeresGUPField_one (β : ℝ) (x : Fin 3 → ℝ) :
    szekeresGUPField β x 1 =
      x 1 * (x 0 - 2 + 6 * x 1 * (1 + 6 * x 1)) / 6 - x 2 +
        β * (x 1 * (x 0 - 2 - 36 * x 1 ^ 2) - 12 * x 2) / 6 := by rfl

@[simp]
theorem szekeresGUPField_two (β : ℝ) (x : Fin 3 → ℝ) :
    szekeresGUPField β x 2 =
      (2 * x 2 * (9 * x 1 * (4 * x 1 - 1) + x 0 - 1) - x 1 * x 0) / 6 -
        β * (2 * x 2 * (5 + 9 * x 1 * (1 + 4 * x 1) - x 0) + x 1 * x 0) / 6 := by rfl

/-- Literal `(ms.08)-(ms.10)` vector field from the source paper (with `- Ω_m` in the `β^0`
part of `Ω_m'`). -/
def szekeresGUPFieldPaper (β : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => x 0 * (36 * x 1 ^ 2 - x 0 - 1) / 3 + β * x 0 * (x 0 - 5 - 36 * x 1 ^ 2) / 3
  | 1 => szekeresGUPField β x 1
  | 2 => szekeresGUPField β x 2

@[simp]
theorem szekeresGUPFieldPaper_zero (β : ℝ) (x : Fin 3 → ℝ) :
    szekeresGUPFieldPaper β x 0 =
      x 0 * (36 * x 1 ^ 2 - x 0 - 1) / 3 + β * x 0 * (x 0 - 5 - 36 * x 1 ^ 2) / 3 := by rfl

@[simp]
theorem szekeresGUPFieldPaper_one (β : ℝ) (x : Fin 3 → ℝ) :
    szekeresGUPFieldPaper β x 1 = szekeresGUPField β x 1 := by rfl

@[simp]
theorem szekeresGUPFieldPaper_two (β : ℝ) (x : Fin 3 → ℝ) :
    szekeresGUPFieldPaper β x 2 = szekeresGUPField β x 2 := by rfl

/-- Dimensionless spatial curvature parameter `Ω_R = Ω_m - 1 + 9 Σ^2` per `(ms.11)`. -/
def omegaR (x : Fin 3 → ℝ) : ℝ :=
  x 0 - 1 + 9 * x 1 ^ 2

@[simp]
theorem omegaR_apply (x : Fin 3 → ℝ) : omegaR x = x 0 - 1 + 9 * x 1 ^ 2 := by rfl

/-- Dimensionless deceleration parameter `q̃ = 18 Σ^2 + Ω_m / 2 - β (1 + 18 Σ^2 - Ω_m / 2)`
per `(ms.12)`. -/
def qTildeDimless (β : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  18 * x 1 ^ 2 + x 0 / 2 - β * (1 + 18 * x 1 ^ 2 - x 0 / 2)

@[simp]
theorem qTildeDimless_apply (β : ℝ) (x : Fin 3 → ℝ) :
    qTildeDimless β x = 18 * x 1 ^ 2 + x 0 / 2 - β * (1 + 18 * x 1 ^ 2 - x 0 / 2) := by rfl

/-- Jacobian matrix of `szekeresGUPField β` at `x = (Ω_m, Σ, A)`. -/
def szekeresGUPJacobian (β : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (36 * x 1 ^ 2 + 2 * x 0 - 1) / 3 + β * (2 * x 0 - 5 - 36 * x 1 ^ 2) / 3
    | 0, 1 => 24 * (1 - β) * x 0 * x 1
    | 0, 2 => 0
    | 1, 0 => (1 + β) * x 1 / 6
    | 1, 1 => (x 0 - 2 + 12 * x 1 + 108 * x 1 ^ 2) / 6 +
        β * (x 0 - 2 - 108 * x 1 ^ 2) / 6
    | 1, 2 => -(1 + 2 * β)
    | 2, 0 => (2 * x 2 - x 1) * (1 + β) / 6
    | 2, 1 => (2 * x 2 * (72 * x 1 - 9) - x 0) / 6 -
        β * (2 * x 2 * (9 + 72 * x 1) + x 0) / 6
    | 2, 2 => (9 * x 1 * (4 * x 1 - 1) + x 0 - 1) / 3 -
        β * (5 + 9 * x 1 * (1 + 4 * x 1) - x 0) / 3

@[simp]
theorem szekeresGUPJacobian_apply (β : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    szekeresGUPJacobian β x i j = match i, j with
      | 0, 0 => (36 * x 1 ^ 2 + 2 * x 0 - 1) / 3 + β * (2 * x 0 - 5 - 36 * x 1 ^ 2) / 3
      | 0, 1 => 24 * (1 - β) * x 0 * x 1
      | 0, 2 => 0
      | 1, 0 => (1 + β) * x 1 / 6
      | 1, 1 => (x 0 - 2 + 12 * x 1 + 108 * x 1 ^ 2) / 6 +
          β * (x 0 - 2 - 108 * x 1 ^ 2) / 6
      | 1, 2 => -(1 + 2 * β)
      | 2, 0 => (2 * x 2 - x 1) * (1 + β) / 6
      | 2, 1 => (2 * x 2 * (72 * x 1 - 9) - x 0) / 6 -
          β * (2 * x 2 * (9 + 72 * x 1) + x 0) / 6
      | 2, 2 => (9 * x 1 * (4 * x 1 - 1) + x 0 - 1) / 3 -
          β * (5 + 9 * x 1 * (1 + 4 * x 1) - x 0) / 3 := by rfl

/-! ### Perturbative and exact stationary points `P₁..P₈` (Section 4) -/

/-- Stationary point `P₁ = (0, 0, 0)`. -/
def P1 (_β : ℝ) : Fin 3 → ℝ := ![0, 0, 0]

/-- First-order stationary point `P₂ = (1 + 4β, 0, 0)`. -/
def P2 (β : ℝ) : Fin 3 → ℝ := ![1 + 4 * β, 0, 0]

/-- First-order stationary point `P₃ = (0, 1/3 + 4β/5, 2/9 + 49β/45)`. -/
def P3 (β : ℝ) : Fin 3 → ℝ := ![0, 1 / 3 + 4 / 5 * β, 2 / 9 + 49 / 45 * β]

/-- First-order stationary point `P₄ = (0, -(1/12 + 3β/10), 1/32 + 13β/160)`. -/
def P4 (β : ℝ) : Fin 3 → ℝ := ![0, -(1 / 12 + 3 / 10 * β), 1 / 32 + 13 / 160 * β]

/-- First-order stationary point `P₅ = (0, -(1 + β)/3, 0)`. -/
def P5 (β : ℝ) : Fin 3 → ℝ := ![0, -(1 + β) / 3, 0]

/-- First-order stationary point `P₆ = (0, (1 + β)/6, 0)`. -/
def P6 (β : ℝ) : Fin 3 → ℝ := ![0, (1 + β) / 6, 0]

/-- First-order stationary point `P₇ = (-4β, 1/6 + 5β/6, 2β/9)`. -/
def P7 (β : ℝ) : Fin 3 → ℝ := ![-4 * β, 1 / 6 + 5 / 6 * β, 2 * β / 9]

/-- First-order stationary point `P₈ = (-3 + 4β, -(1 + β)/3, 1/6 - 2β/9)`. -/
def P8 (β : ℝ) : Fin 3 → ℝ := ![-3 + 4 * β, -(1 + β) / 3, 1 / 6 - 2 / 9 * β]

@[simp] theorem P1_apply (β : ℝ) : P1 β = ![0, 0, 0] := by rfl
@[simp] theorem P2_apply (β : ℝ) : P2 β = ![1 + 4 * β, 0, 0] := by rfl
@[simp] theorem P3_apply (β : ℝ) :
    P3 β = ![0, 1 / 3 + 4 / 5 * β, 2 / 9 + 49 / 45 * β] := by rfl
@[simp] theorem P4_apply (β : ℝ) :
    P4 β = ![0, -(1 / 12 + 3 / 10 * β), 1 / 32 + 13 / 160 * β] := by rfl
@[simp] theorem P5_apply (β : ℝ) : P5 β = ![0, -(1 + β) / 3, 0] := by rfl
@[simp] theorem P6_apply (β : ℝ) : P6 β = ![0, (1 + β) / 6, 0] := by rfl
@[simp] theorem P7_apply (β : ℝ) : P7 β = ![-4 * β, 1 / 6 + 5 / 6 * β, 2 * β / 9] := by rfl
@[simp] theorem P8_apply (β : ℝ) :
    P8 β = ![-3 + 4 * β, -(1 + β) / 3, 1 / 6 - 2 / 9 * β] := by rfl

/-- Exact algebraic stationary point `P₂^{exact}(β) = ((1 + 5β)/(1 + β), 0, 0)`. -/
def P2Exact (β : ℝ) : Fin 3 → ℝ := ![(1 + 5 * β) / (1 + β), 0, 0]

/-- Auxiliary `A(0, S, β)` expression making the second component of `szekeresGUPField` vanish
when `Ω_m = 0`. -/
def vacuumAOfS (β S : ℝ) : ℝ :=
  S * (-2 + 6 * S * (1 + 6 * S) + β * (-2 - 36 * S ^ 2)) / (6 * (1 + 2 * β))

@[simp]
theorem vacuumAOfS_apply (β S : ℝ) :
    vacuumAOfS β S =
      S * (-2 + 6 * S * (1 + 6 * S) + β * (-2 - 36 * S ^ 2)) / (6 * (1 + 2 * β)) := by rfl

/-- Exact `Σ`-coordinate for `P₃^{exact}(β)`. -/
def s3Exact (β : ℝ) : ℝ :=
  (9 * (1 + β) + 3 * Real.sqrt (25 + 82 * β - 71 * β ^ 2)) / (72 * (1 - β))

/-- Exact `Σ`-coordinate for `P₄^{exact}(β)`. -/
def s4Exact (β : ℝ) : ℝ :=
  (9 * (1 + β) - 3 * Real.sqrt (25 + 82 * β - 71 * β ^ 2)) / (72 * (1 - β))

/-- Exact `Σ`-coordinate for `P₅^{exact}(β)`. -/
def s5Exact (β : ℝ) : ℝ :=
  (-1 - Real.sqrt (9 - 8 * β ^ 2)) / (12 * (1 - β))

/-- Exact `Σ`-coordinate for `P₆^{exact}(β)`. -/
def s6Exact (β : ℝ) : ℝ :=
  (-1 + Real.sqrt (9 - 8 * β ^ 2)) / (12 * (1 - β))

/-- Discriminant polynomial for the `Ω_m ≠ 0` stationary points `P₇^{exact}, P₈^{exact}`. -/
def disc78 (β : ℝ) : ℝ :=
  9 + 60 * β + 102 * β ^ 2 - 132 * β ^ 3 - 311 * β ^ 4

@[simp]
theorem disc78_apply (β : ℝ) :
    disc78 β = 9 + 60 * β + 102 * β ^ 2 - 132 * β ^ 3 - 311 * β ^ 4 := by rfl

/-- Exact `Σ`-coordinate for `P₇^{exact}(β)`. -/
def s7Exact (β : ℝ) : ℝ :=
  (-3 * (1 - 2 * β - 3 * β ^ 2) + 3 * Real.sqrt (disc78 β)) / (36 * (1 + β - 4 * β ^ 2))

/-- Exact `Σ`-coordinate for `P₈^{exact}(β)`. -/
def s8Exact (β : ℝ) : ℝ :=
  (-3 * (1 - 2 * β - 3 * β ^ 2) - 3 * Real.sqrt (disc78 β)) / (36 * (1 + β - 4 * β ^ 2))

/-- Auxiliary `Ω_m` determined by `S` for `Ω_m ≠ 0` equilibria of `szekeresGUPField`. -/
def nonVacuumOmOfS (β S : ℝ) : ℝ :=
  ((1 + 5 * β) - 36 * (1 - β) * S ^ 2) / (1 + β)

/-- Auxiliary `A` determined by `S` for `Ω_m ≠ 0` equilibria of `szekeresGUPField`. -/
def nonVacuumAOfS (β S : ℝ) : ℝ :=
  let om := nonVacuumOmOfS β S
  S * (om - 2 + 6 * S * (1 + 6 * S) + β * (om - 2 - 36 * S ^ 2)) / (6 * (1 + 2 * β))

/-- Exact algebraic stationary point `P₃^{exact}(β)`. -/
def P3Exact (β : ℝ) : Fin 3 → ℝ :=
  ![0, s3Exact β, vacuumAOfS β (s3Exact β)]

/-- Exact algebraic stationary point `P₄^{exact}(β)`. -/
def P4Exact (β : ℝ) : Fin 3 → ℝ :=
  ![0, s4Exact β, vacuumAOfS β (s4Exact β)]

/-- Exact algebraic stationary point `P₅^{exact}(β)`. -/
def P5Exact (β : ℝ) : Fin 3 → ℝ :=
  ![0, s5Exact β, 0]

/-- Exact algebraic stationary point `P₆^{exact}(β)`. -/
def P6Exact (β : ℝ) : Fin 3 → ℝ :=
  ![0, s6Exact β, 0]

/-- Exact algebraic stationary point `P₇^{exact}(β)`. -/
def P7Exact (β : ℝ) : Fin 3 → ℝ :=
  ![nonVacuumOmOfS β (s7Exact β), s7Exact β, nonVacuumAOfS β (s7Exact β)]

/-- Exact algebraic stationary point `P₈^{exact}(β)`. -/
def P8Exact (β : ℝ) : Fin 3 → ℝ :=
  ![nonVacuumOmOfS β (s8Exact β), s8Exact β, nonVacuumAOfS β (s8Exact β)]

@[simp] theorem P2Exact_apply (β : ℝ) : P2Exact β = ![(1 + 5 * β) / (1 + β), 0, 0] := by rfl
@[simp] theorem P3Exact_apply (β : ℝ) :
    P3Exact β = ![0, s3Exact β, vacuumAOfS β (s3Exact β)] := by rfl
@[simp] theorem P4Exact_apply (β : ℝ) :
    P4Exact β = ![0, s4Exact β, vacuumAOfS β (s4Exact β)] := by rfl
@[simp] theorem P5Exact_apply (β : ℝ) : P5Exact β = ![0, s5Exact β, 0] := by rfl
@[simp] theorem P6Exact_apply (β : ℝ) : P6Exact β = ![0, s6Exact β, 0] := by rfl
@[simp] theorem P7Exact_apply (β : ℝ) :
    P7Exact β = ![nonVacuumOmOfS β (s7Exact β), s7Exact β, nonVacuumAOfS β (s7Exact β)] := by rfl
@[simp] theorem P8Exact_apply (β : ℝ) :
    P8Exact β = ![nonVacuumOmOfS β (s8Exact β), s8Exact β, nonVacuumAOfS β (s8Exact β)] := by rfl

@[simp] theorem s3Exact_apply (β : ℝ) :
    s3Exact β = (9 * (1 + β) + 3 * Real.sqrt (25 + 82 * β - 71 * β ^ 2)) / (72 * (1 - β)) := by
  rfl
@[simp] theorem s4Exact_apply (β : ℝ) :
    s4Exact β = (9 * (1 + β) - 3 * Real.sqrt (25 + 82 * β - 71 * β ^ 2)) / (72 * (1 - β)) := by
  rfl
@[simp] theorem s5Exact_apply (β : ℝ) :
    s5Exact β = (-1 - Real.sqrt (9 - 8 * β ^ 2)) / (12 * (1 - β)) := by rfl
@[simp] theorem s6Exact_apply (β : ℝ) :
    s6Exact β = (-1 + Real.sqrt (9 - 8 * β ^ 2)) / (12 * (1 - β)) := by rfl
@[simp] theorem s7Exact_apply (β : ℝ) :
    s7Exact β =
      (-3 * (1 - 2 * β - 3 * β ^ 2) + 3 * Real.sqrt (disc78 β)) /
        (36 * (1 + β - 4 * β ^ 2)) := by rfl
@[simp] theorem s8Exact_apply (β : ℝ) :
    s8Exact β =
      (-3 * (1 - 2 * β - 3 * β ^ 2) - 3 * Real.sqrt (disc78 β)) /
        (36 * (1 + β - 4 * β ^ 2)) := by rfl
@[simp] theorem nonVacuumOmOfS_apply (β S : ℝ) :
    nonVacuumOmOfS β S = ((1 + 5 * β) - 36 * (1 - β) * S ^ 2) / (1 + β) := by rfl
@[simp] theorem nonVacuumAOfS_apply (β S : ℝ) :
    nonVacuumAOfS β S =
      S * (nonVacuumOmOfS β S - 2 + 6 * S * (1 + 6 * S) +
        β * (nonVacuumOmOfS β S - 2 - 36 * S ^ 2)) / (6 * (1 + 2 * β)) := by rfl

/-! ### Cosmological constant extension (Section 5) -/

/-- Repaired GUP-modified Szekeres system with cosmological constant `Λ` (and constant `f = 1`)
at time `t`, matching `(593)`, `(601)-(615)`, and `(621)`. -/
def IsLambdaModifiedSzekeresAt (β Λ : ℝ) (ρ Z θ σ ℰ : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt ρ (-(1 + β) * (ρ t * θ t)) t ∧
    HasDerivAt Z ((1 - β) * σ t) t ∧
    HasDerivAt θ (-(1 - β) * (θ t ^ 2 / 3 + 6 * σ t ^ 2) -
      (1 + β) * (ρ t / 2 - Λ)) t ∧
    HasDerivAt σ (σ t ^ 2 - 2 / 3 * θ t * σ t - (1 + 2 * β) * ℰ t) t ∧
    HasDerivAt ℰ (-(1 + β) * (θ t * ℰ t + 3 * σ t * ℰ t + ρ t * σ t / 2)) t

@[simp]
theorem isLambdaModifiedSzekeresAt_iff {β Λ : ℝ} {ρ Z θ σ ℰ : ℝ → ℝ} {t : ℝ} :
    IsLambdaModifiedSzekeresAt β Λ ρ Z θ σ ℰ t ↔
      HasDerivAt ρ (-(1 + β) * (ρ t * θ t)) t ∧
        HasDerivAt Z ((1 - β) * σ t) t ∧
        HasDerivAt θ (-(1 - β) * (θ t ^ 2 / 3 + 6 * σ t ^ 2) -
          (1 + β) * (ρ t / 2 - Λ)) t ∧
        HasDerivAt σ (σ t ^ 2 - 2 / 3 * θ t * σ t - (1 + 2 * β) * ℰ t) t ∧
        HasDerivAt ℰ (-(1 + β) * (θ t * ℰ t + 3 * σ t * ℰ t + ρ t * σ t / 2)) t := by rfl

/-- Repaired 4D dimensionless autonomous vector field `(Ω_m', Σ', A', Ω_Λ')` with cosmological
constant, where `x = (Ω_m, Σ, A, Ω_Λ)`. -/
def szekeresGUPLambdaField (β : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => x 0 * (36 * x 1 ^ 2 + x 0 - 1 - 2 * x 3) / 3 +
      β * x 0 * (x 0 - 2 * x 3 - 5 - 36 * x 1 ^ 2) / 3
  | 1 => x 1 * (x 0 - 2 + 6 * x 1 * (1 + 6 * x 1) - 2 * x 3) / 6 - x 2 +
      β * (x 1 * (x 0 - 2 * x 3 - 2 - 36 * x 1 ^ 2) - 12 * x 2) / 6
  | 2 => (2 * x 2 * (9 * x 1 * (4 * x 1 - 1) + x 0 - 1 - 2 * x 3) - x 1 * x 0) / 6 -
      β * (2 * x 2 * (5 + 9 * x 1 * (1 + 4 * x 1) - x 0 + 2 * x 3) + x 1 * x 0) / 6
  | 3 => x 3 * (2 + 36 * x 1 ^ 2 + x 0 - 2 * x 3) / 3 +
      β * x 3 * (x 0 - 2 * (1 + x 3) - 36 * x 1 ^ 2) / 3

@[simp]
theorem szekeresGUPLambdaField_zero (β : ℝ) (x : Fin 4 → ℝ) :
    szekeresGUPLambdaField β x 0 =
      x 0 * (36 * x 1 ^ 2 + x 0 - 1 - 2 * x 3) / 3 +
        β * x 0 * (x 0 - 2 * x 3 - 5 - 36 * x 1 ^ 2) / 3 := by rfl

@[simp]
theorem szekeresGUPLambdaField_one (β : ℝ) (x : Fin 4 → ℝ) :
    szekeresGUPLambdaField β x 1 =
      x 1 * (x 0 - 2 + 6 * x 1 * (1 + 6 * x 1) - 2 * x 3) / 6 - x 2 +
        β * (x 1 * (x 0 - 2 * x 3 - 2 - 36 * x 1 ^ 2) - 12 * x 2) / 6 := by rfl

@[simp]
theorem szekeresGUPLambdaField_two (β : ℝ) (x : Fin 4 → ℝ) :
    szekeresGUPLambdaField β x 2 =
      (2 * x 2 * (9 * x 1 * (4 * x 1 - 1) + x 0 - 1 - 2 * x 3) - x 1 * x 0) / 6 -
        β * (2 * x 2 * (5 + 9 * x 1 * (1 + 4 * x 1) - x 0 + 2 * x 3) + x 1 * x 0) / 6 := by rfl

@[simp]
theorem szekeresGUPLambdaField_three (β : ℝ) (x : Fin 4 → ℝ) :
    szekeresGUPLambdaField β x 3 =
      x 3 * (2 + 36 * x 1 ^ 2 + x 0 - 2 * x 3) / 3 +
        β * x 3 * (x 0 - 2 * (1 + x 3) - 36 * x 1 ^ 2) / 3 := by rfl

/-- Dimensionless spatial curvature with cosmological constant:
`Ω_R = Ω_m + Ω_Λ - 1 + 9 Σ^2`. -/
def omegaRLambda (x : Fin 4 → ℝ) : ℝ :=
  x 0 + x 3 - 1 + 9 * x 1 ^ 2

@[simp]
theorem omegaRLambda_apply (x : Fin 4 → ℝ) :
    omegaRLambda x = x 0 + x 3 - 1 + 9 * x 1 ^ 2 := by rfl

/-- Dimensionless deceleration parameter with cosmological constant:
`q̃_Λ = q̃ - (1 + β) Ω_Λ`. -/
def qTildeLambda (β : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  18 * x 1 ^ 2 + x 0 / 2 - β * (1 + 18 * x 1 ^ 2 - x 0 / 2) - (1 + β) * x 3

@[simp]
theorem qTildeLambda_apply (β : ℝ) (x : Fin 4 → ℝ) :
    qTildeLambda β x =
      18 * x 1 ^ 2 + x 0 / 2 - β * (1 + 18 * x 1 ^ 2 - x 0 / 2) - (1 + β) * x 3 := by rfl

/-- Jacobian matrix of `szekeresGUPLambdaField β` at `x = (Ω_m, Σ, A, Ω_Λ)`. -/
def szekeresGUPLambdaJacobian (β : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (36 * x 1 ^ 2 + 2 * x 0 - 1 - 2 * x 3) / 3 +
        β * (2 * x 0 - 2 * x 3 - 5 - 36 * x 1 ^ 2) / 3
    | 0, 1 => 24 * (1 - β) * x 0 * x 1
    | 0, 2 => 0
    | 0, 3 => -(2 / 3 : ℝ) * (1 + β) * x 0
    | 1, 0 => (1 + β) * x 1 / 6
    | 1, 1 => (x 0 - 2 + 12 * x 1 + 108 * x 1 ^ 2 - 2 * x 3) / 6 +
        β * (x 0 - 2 * x 3 - 2 - 108 * x 1 ^ 2) / 6
    | 1, 2 => -(1 + 2 * β)
    | 1, 3 => -(1 + β) * x 1 / 3
    | 2, 0 => (2 * x 2 - x 1) * (1 + β) / 6
    | 2, 1 => (2 * x 2 * (72 * x 1 - 9) - x 0) / 6 -
        β * (2 * x 2 * (9 + 72 * x 1) + x 0) / 6
    | 2, 2 => (9 * x 1 * (4 * x 1 - 1) + x 0 - 1 - 2 * x 3) / 3 -
        β * (5 + 9 * x 1 * (1 + 4 * x 1) - x 0 + 2 * x 3) / 3
    | 2, 3 => -(2 / 3 : ℝ) * (1 + β) * x 2
    | 3, 0 => (1 + β) * x 3 / 3
    | 3, 1 => 24 * (1 - β) * x 1 * x 3
    | 3, 2 => 0
    | 3, 3 => (2 + 36 * x 1 ^ 2 + x 0 - 4 * x 3) / 3 +
        β * (x 0 - 2 - 4 * x 3 - 36 * x 1 ^ 2) / 3

@[simp]
theorem szekeresGUPLambdaJacobian_apply (β : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    szekeresGUPLambdaJacobian β x i j = match i, j with
      | 0, 0 => (36 * x 1 ^ 2 + 2 * x 0 - 1 - 2 * x 3) / 3 +
          β * (2 * x 0 - 2 * x 3 - 5 - 36 * x 1 ^ 2) / 3
      | 0, 1 => 24 * (1 - β) * x 0 * x 1
      | 0, 2 => 0
      | 0, 3 => -(2 / 3 : ℝ) * (1 + β) * x 0
      | 1, 0 => (1 + β) * x 1 / 6
      | 1, 1 => (x 0 - 2 + 12 * x 1 + 108 * x 1 ^ 2 - 2 * x 3) / 6 +
          β * (x 0 - 2 * x 3 - 2 - 108 * x 1 ^ 2) / 6
      | 1, 2 => -(1 + 2 * β)
      | 1, 3 => -(1 + β) * x 1 / 3
      | 2, 0 => (2 * x 2 - x 1) * (1 + β) / 6
      | 2, 1 => (2 * x 2 * (72 * x 1 - 9) - x 0) / 6 -
          β * (2 * x 2 * (9 + 72 * x 1) + x 0) / 6
      | 2, 2 => (9 * x 1 * (4 * x 1 - 1) + x 0 - 1 - 2 * x 3) / 3 -
          β * (5 + 9 * x 1 * (1 + 4 * x 1) - x 0 + 2 * x 3) / 3
      | 2, 3 => -(2 / 3 : ℝ) * (1 + β) * x 2
      | 3, 0 => (1 + β) * x 3 / 3
      | 3, 1 => 24 * (1 - β) * x 1 * x 3
      | 3, 2 => 0
      | 3, 3 => (2 + 36 * x 1 ^ 2 + x 0 - 4 * x 3) / 3 +
          β * (x 0 - 2 - 4 * x 3 - 36 * x 1 ^ 2) / 3 := by rfl

/-- First-order de Sitter-like stationary point `P_Λ = (0, 0, 0, 1 - 2β)`. -/
def PLambda (β : ℝ) : Fin 4 → ℝ := ![0, 0, 0, 1 - 2 * β]

/-- Exact de Sitter-like stationary point `P_Λ^{exact} = (0, 0, 0, (1 - β)/(1 + β))`. -/
def PLambdaExact (β : ℝ) : Fin 4 → ℝ := ![0, 0, 0, (1 - β) / (1 + β)]

@[simp] theorem PLambda_apply (β : ℝ) : PLambda β = ![0, 0, 0, 1 - 2 * β] := by rfl
@[simp] theorem PLambdaExact_apply (β : ℝ) :
    PLambdaExact β = ![0, 0, 0, (1 - β) / (1 + β)] := by rfl

end Papers.arxiv_2502_11189
