module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Balitactac, C. Rodriguez, "Inclined flow
   of a second-gradient incompressible fluid with pressure-dependent viscosity",
   arXiv:2507.01986 (v1), https://arxiv.org/abs/2507.01986v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LinearScalar
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Definitions for Inclined Flow of a Second-Gradient Fluid with Pressure-Dependent Viscosity

Core constitutive relations, 3D shear-flow tensor fields, dimensional and dimensionless pressure
and velocity profiles, and boundary value problem predicates for steady gravity-driven inclined
flow of a second-gradient incompressible fluid with Barus pressure-dependent viscosity.

## Main declarations

* Constitutive laws and 3D fields: `barusViscosity`, `cauchyStress`, `hyperstress`,
  `shearVelocity`, `shearPressure`, `shearBodyForce`.
* Dimensional profiles and BVPs: `secondGradPressure`, `classicalPressure`, `constViscVelocity`,
  `classicalPressureDepVelocity`, `classicalConstViscVelocity`, `IsDimPressureSol`,
  `IsDimVelocitySol`, `IsClassicalPressureDepSol`.
* Dimensionless profiles and BVPs: `nondimPressure`, `nondimClassicalVelocity`,
  `nondimConstViscVelocity`, `nondimClassicalPressure`, `nondimClassicalConstViscVelocity`,
  `IsNondimShearRateSol`, `IsNondimVelocitySol`.

## Source correspondence

`main.tex` (`arXiv:2507.01986v1`):
- `\label{eq:barus}`: `barusViscosity`.
- `\label{eq:Gequations}`: `cauchyStress`, `hyperstress`.
- `\label{eq:fieldeqns}`–`\label{eq:bdrycnd}`: `shearVelocity`, `shearPressure`, `shearBodyForce`.
- `\label{eq:pressureeqn}`–`\label{eq:ellequals0pressure}`: `IsDimPressureSol`,
  `secondGradPressure`, `classicalPressure`.
- `\label{eq:velocitypressuredep}`–`\label{eq:classicalsoln}`: `IsDimVelocitySol`,
  `constViscVelocity`, `IsClassicalPressureDepSol`, `classicalPressureDepVelocity`,
  `classicalConstViscVelocity`.
- `\label{eq:nondvelocitypressuredep}`–`\label{eq:nondvelocitypressuredep2}`: `nondimPressure`,
  `nondimClassicalVelocity`, `nondimConstViscVelocity`, `nondimClassicalPressure`,
  `nondimClassicalConstViscVelocity`, `IsNondimShearRateSol`, `IsNondimVelocitySol`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_01986

/-! ### 1. Constitutive Laws and 3D Shear-Flow Fields -/

/-- Barus' exponential pressure-dependent viscosity law `\hat{\mu}(p) = \mu_0 \exp(\beta p)`. -/
noncomputable def barusViscosity (μ₀ β p : ℝ) : ℝ :=
  μ₀ * Real.exp (β * p)

theorem barusViscosity_def (μ₀ β p : ℝ) :
    barusViscosity μ₀ β p = μ₀ * Real.exp (β * p) := by rfl

@[simp] theorem barusViscosity_zero_beta (μ₀ p : ℝ) :
    barusViscosity μ₀ 0 p = μ₀ := by
  simp [barusViscosity]

theorem barusViscosity_pos {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (β p : ℝ) :
    0 < barusViscosity μ₀ β p :=
  mul_pos hμ₀ (Real.exp_pos _)

theorem barusViscosity_ne_zero {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0) (β p : ℝ) :
    barusViscosity μ₀ β p ≠ 0 :=
  mul_ne_zero hμ₀ (Real.exp_ne_zero _)

/-- Cauchy stress tensor `\mathbf{T} = -p\mathbf{I} + 2\hat{\mu}(p)\mathbf{D}` in `3D`. -/
noncomputable def cauchyStress (μ₀ β p : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  -p • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 * barusViscosity μ₀ β p) • D

theorem cauchyStress_def (μ₀ β p : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) :
    cauchyStress μ₀ β p D =
      -p • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 * barusViscosity μ₀ β p) • D := by rfl

@[simp] theorem cauchyStress_apply (μ₀ β p : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    cauchyStress μ₀ β p D i j =
      -p * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + (2 * barusViscosity μ₀ β p) * D i j := by
  simp [cauchyStress]

/-- Third-order hyperstress tensor `\mathbb{G}_{ijk}` of the second-gradient incompressible
fluid model evaluated on pressure gradient `gradP`, velocity Hessian `hessV_{ijk} = \partial_k
\partial_j v_i`, and velocity Laplacian `lapV`. -/
noncomputable def hyperstress (μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ : ℝ) (gradP : Fin 3 → ℝ)
    (hessV : Fin 3 → Fin 3 → Fin 3 → ℝ) (lapV : Fin 3 → ℝ) (i j k : Fin 3) : ℝ :=
  let δ : Matrix (Fin 3) (Fin 3) ℝ := 1;
  -(ℓ₁ ^ 2 / 2) * (δ i j * gradP k + δ i k * gradP j) +
    μ₀ * (ℓ₂ ^ 2 + ℓ₃ ^ 2) * hessV i j k +
    (1 / 2) * μ₀ * (ℓ₂ ^ 2 - ℓ₃ ^ 2) * (hessV j i k + hessV k j i - lapV i * δ j k) +
    μ₀ * (-(1 / 16) * ℓ₂ ^ 2 + (1 / 4) * ℓ₃ ^ 2 - (1 / 2) * ℓ₄ ^ 2) *
      (δ i j * lapV k + δ i k * lapV j - 4 * (lapV i * δ j k))

theorem hyperstress_def (μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ : ℝ) (gradP : Fin 3 → ℝ)
    (hessV : Fin 3 → Fin 3 → Fin 3 → ℝ) (lapV : Fin 3 → ℝ) (i j k : Fin 3) :
    hyperstress μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ gradP hessV lapV i j k =
      let δ : Matrix (Fin 3) (Fin 3) ℝ := 1;
      -(ℓ₁ ^ 2 / 2) * (δ i j * gradP k + δ i k * gradP j) +
        μ₀ * (ℓ₂ ^ 2 + ℓ₃ ^ 2) * hessV i j k +
        (1 / 2) * μ₀ * (ℓ₂ ^ 2 - ℓ₃ ^ 2) * (hessV j i k + hessV k j i - lapV i * δ j k) +
        μ₀ * (-(1 / 16) * ℓ₂ ^ 2 + (1 / 4) * ℓ₃ ^ 2 - (1 / 2) * ℓ₄ ^ 2) *
          (δ i j * lapV k + δ i k * lapV j - 4 * (lapV i * δ j k)) := by
  rfl

/-- Shear velocity field `\mathbf{v}(x, y, z) = v(y)\mathbf{e}_x` in rotated coordinates. -/
def shearVelocity (v : ℝ → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v (x 1), 0, 0]

@[simp] theorem shearVelocity_zero (v : ℝ → ℝ) (x : Fin 3 → ℝ) :
    shearVelocity v x 0 = v (x 1) := by rfl

@[simp] theorem shearVelocity_one (v : ℝ → ℝ) (x : Fin 3 → ℝ) :
    shearVelocity v x 1 = 0 := by rfl

@[simp] theorem shearVelocity_two (v : ℝ → ℝ) (x : Fin 3 → ℝ) :
    shearVelocity v x 2 = 0 := by rfl

/-- Shear pressure field `p(x, y, z) = p(y)` depending only on the normal coordinate `y`. -/
def shearPressure (p : ℝ → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  p (x 1)

@[simp] theorem shearPressure_apply (p : ℝ → ℝ) (x : Fin 3 → ℝ) :
    shearPressure p x = p (x 1) := by rfl

/-- Gravity body force per unit volume `\rho\mathbf{b} = \rho g(\sin\alpha\,\mathbf{e}_x -
\cos\alpha\,\mathbf{e}_y)` in coordinates rotated by incline angle `\alpha`. -/
noncomputable def shearBodyForce (ρ g α : ℝ) : Fin 3 → ℝ :=
  ![ρ * g * Real.sin α, -(ρ * g * Real.cos α), 0]

@[simp] theorem shearBodyForce_zero (ρ g α : ℝ) :
    shearBodyForce ρ g α 0 = ρ * g * Real.sin α := by rfl

@[simp] theorem shearBodyForce_one (ρ g α : ℝ) :
    shearBodyForce ρ g α 1 = -(ρ * g * Real.cos α) := by rfl

@[simp] theorem shearBodyForce_two (ρ g α : ℝ) :
    shearBodyForce ρ g α 2 = 0 := by rfl

/-! ### 2. Dimensional Profiles and Boundary Value Problems -/

/-- Exact dimensional pressure profile `p(y)` of the second-gradient inclined flow. -/
noncomputable def secondGradPressure (ℓ ρ g α p₁ h y : ℝ) : ℝ :=
  (ℓ * ρ * g * Real.cos α) / (2 * Real.sinh (h / ℓ)) *
      ((1 - Real.exp (-h / ℓ)) * Real.exp (y / ℓ) +
        (1 - Real.exp (h / ℓ)) * Real.exp (-y / ℓ)) +
    p₁ + ρ * g * (h - y) * Real.cos α

theorem secondGradPressure_def (ℓ ρ g α p₁ h y : ℝ) :
    secondGradPressure ℓ ρ g α p₁ h y =
      (ℓ * ρ * g * Real.cos α) / (2 * Real.sinh (h / ℓ)) *
          ((1 - Real.exp (-h / ℓ)) * Real.exp (y / ℓ) +
            (1 - Real.exp (h / ℓ)) * Real.exp (-y / ℓ)) +
        p₁ + ρ * g * (h - y) * Real.cos α := by rfl

/-- Classical hydrostatic pressure profile `p_c(y) = p_1 + \rho g(h - y)\cos\alpha`. -/
noncomputable def classicalPressure (ρ g α p₁ h y : ℝ) : ℝ :=
  p₁ + ρ * g * (h - y) * Real.cos α

theorem classicalPressure_def (ρ g α p₁ h y : ℝ) :
    classicalPressure ρ g α p₁ h y = p₁ + ρ * g * (h - y) * Real.cos α := by rfl

/-- Closed-form dimensional velocity `v_{\beta = 0}(y)` for constant viscosity (`\beta = 0`). -/
noncomputable def constViscVelocity (μ₀ ℓ ρ g α h y : ℝ) : ℝ :=
  (g * ρ * Real.sin α) / (2 * μ₀) *
    (2 * h * y - y ^ 2 - 2 * ℓ ^ 2 +
      2 * ℓ ^ 2 * Real.cosh ((h - 2 * y) / (2 * ℓ)) * (Real.cosh (h / (2 * ℓ)))⁻¹)

theorem constViscVelocity_def (μ₀ ℓ ρ g α h y : ℝ) :
    constViscVelocity μ₀ ℓ ρ g α h y =
      (g * ρ * Real.sin α) / (2 * μ₀) *
        (2 * h * y - y ^ 2 - 2 * ℓ ^ 2 +
          2 * ℓ ^ 2 * Real.cosh ((h - 2 * y) / (2 * ℓ)) * (Real.cosh (h / (2 * ℓ)))⁻¹) := by rfl

/-- Classical pressure-dependent viscosity velocity `v_c(y)` (`\ell = 0`, `\beta \ne 0`). -/
noncomputable def classicalPressureDepVelocity (μ₀ β ρ g α p₁ h y : ℝ) : ℝ :=
  ((Real.cos α)⁻¹ * Real.tan α * Real.exp (-β * (g * h * ρ * Real.cos α + p₁))) /
      (g * β ^ 2 * ρ * μ₀) *
    (Real.exp (y * g * β * ρ * Real.cos α) * (1 + g * β * ρ * Real.cos α * (h - y)) -
      g * h * β * ρ * Real.cos α - 1)

theorem classicalPressureDepVelocity_def (μ₀ β ρ g α p₁ h y : ℝ) :
    classicalPressureDepVelocity μ₀ β ρ g α p₁ h y =
      ((Real.cos α)⁻¹ * Real.tan α * Real.exp (-β * (g * h * ρ * Real.cos α + p₁))) /
          (g * β ^ 2 * ρ * μ₀) *
        (Real.exp (y * g * β * ρ * Real.cos α) * (1 + g * β * ρ * Real.cos α * (h - y)) -
          g * h * β * ρ * Real.cos α - 1) := by rfl

/-- Classical constant-viscosity Nusselt profile `v_{c, \beta = 0}(y)`. -/
noncomputable def classicalConstViscVelocity (μ₀ ρ g α h y : ℝ) : ℝ :=
  (g * ρ * Real.sin α) / (2 * μ₀) * (2 * h * y - y ^ 2)

theorem classicalConstViscVelocity_def (μ₀ ρ g α h y : ℝ) :
    classicalConstViscVelocity μ₀ ρ g α h y =
      (g * ρ * Real.sin α) / (2 * μ₀) * (2 * h * y - y ^ 2) := by rfl

/-- Dimensional pressure boundary value problem on `[0, h]`:
`\ell^2 p''(y) - p(y) = -p_1 - (h - y)\rho g\cos\alpha`, `p'(0) = p'(h) = 0`. -/
def IsDimPressureSol (ℓ ρ g α p₁ h : ℝ) (p : ℝ → ℝ) : Prop :=
  (∀ y ∈ Set.Icc (0 : ℝ) h, ContDiffAt ℝ 2 p y) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) h,
      ℓ ^ 2 * iteratedDeriv 2 p y - p y = -p₁ - (h - y) * ρ * g * Real.cos α) ∧
    deriv p 0 = 0 ∧ deriv p h = 0

@[simp] theorem isDimPressureSol_iff (ℓ ρ g α p₁ h : ℝ) (p : ℝ → ℝ) :
    IsDimPressureSol ℓ ρ g α p₁ h p ↔
      (∀ y ∈ Set.Icc (0 : ℝ) h, ContDiffAt ℝ 2 p y) ∧
        (∀ y ∈ Set.Icc (0 : ℝ) h,
          ℓ ^ 2 * iteratedDeriv 2 p y - p y = -p₁ - (h - y) * ρ * g * Real.cos α) ∧
        deriv p 0 = 0 ∧ deriv p h = 0 := by rfl

/-- Dimensional velocity boundary value problem on `[0, h]`:
`\mu_0 \ell^2 v'''(y) - \hat{\mu}(p(y)) v'(y) = -\rho g(h - y)\sin\alpha`,
`v(0) = 0`, `v''(0) = v''(h) = 0`. -/
def IsDimVelocitySol (μ₀ β ℓ ρ g α h : ℝ) (p v : ℝ → ℝ) : Prop :=
  (∀ y ∈ Set.Icc (0 : ℝ) h, ContDiffAt ℝ 3 v y) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) h,
      μ₀ * ℓ ^ 2 * iteratedDeriv 3 v y - barusViscosity μ₀ β (p y) * deriv v y =
        -(ρ * g * (h - y) * Real.sin α)) ∧
    v 0 = 0 ∧ iteratedDeriv 2 v 0 = 0 ∧ iteratedDeriv 2 v h = 0

@[simp] theorem isDimVelocitySol_iff (μ₀ β ℓ ρ g α h : ℝ) (p v : ℝ → ℝ) :
    IsDimVelocitySol μ₀ β ℓ ρ g α h p v ↔
      (∀ y ∈ Set.Icc (0 : ℝ) h, ContDiffAt ℝ 3 v y) ∧
        (∀ y ∈ Set.Icc (0 : ℝ) h,
          μ₀ * ℓ ^ 2 * iteratedDeriv 3 v y - barusViscosity μ₀ β (p y) * deriv v y =
            -(ρ * g * (h - y) * Real.sin α)) ∧
        v 0 = 0 ∧ iteratedDeriv 2 v 0 = 0 ∧ iteratedDeriv 2 v h = 0 := by rfl

/-- Classical pressure-dependent viscosity boundary value problem on `[0, h]`:
`-\hat{\mu}(p(y)) v'(y) = -\rho g(h - y)\sin\alpha`, `v(0) = 0`. -/
def IsClassicalPressureDepSol (μ₀ β ρ g α h : ℝ) (p v : ℝ → ℝ) : Prop :=
  (∀ y ∈ Set.Icc (0 : ℝ) h, ContDiffAt ℝ 1 v y) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) h,
      -(barusViscosity μ₀ β (p y) * deriv v y) = -(ρ * g * (h - y) * Real.sin α)) ∧
    v 0 = 0

@[simp] theorem isClassicalPressureDepSol_iff (μ₀ β ρ g α h : ℝ) (p v : ℝ → ℝ) :
    IsClassicalPressureDepSol μ₀ β ρ g α h p v ↔
      (∀ y ∈ Set.Icc (0 : ℝ) h, ContDiffAt ℝ 1 v y) ∧
        (∀ y ∈ Set.Icc (0 : ℝ) h,
          -(barusViscosity μ₀ β (p y) * deriv v y) = -(ρ * g * (h - y) * Real.sin α)) ∧
        v 0 = 0 := by rfl

/-! ### 3. Dimensionless Profiles and Boundary Value Problems -/

/-- Dimensionless second-gradient pressure `\pi(\sigma)` on `[0, 1]`. -/
noncomputable def nondimPressure (lam α π₁ σ : ℝ) : ℝ :=
  (lam * Real.cos α) / (2 * Real.sinh (1 / lam)) *
      ((1 - Real.exp (-1 / lam)) * Real.exp (σ / lam) +
        (1 - Real.exp (1 / lam)) * Real.exp (-σ / lam)) +
    π₁ + (1 - σ) * Real.cos α

theorem nondimPressure_def (lam α π₁ σ : ℝ) :
    nondimPressure lam α π₁ σ =
      (lam * Real.cos α) / (2 * Real.sinh (1 / lam)) *
          ((1 - Real.exp (-1 / lam)) * Real.exp (σ / lam) +
            (1 - Real.exp (1 / lam)) * Real.exp (-σ / lam)) +
        π₁ + (1 - σ) * Real.cos α := by rfl

/-- Dimensionless classical pressure-dependent viscosity velocity `u_c(\sigma)`. -/
noncomputable def nondimClassicalVelocity (γ α π₁ σ : ℝ) : ℝ :=
  ((Real.cos α)⁻¹ * Real.tan α * Real.exp (-γ * (Real.cos α + π₁))) / (γ ^ 2) *
    (Real.exp (σ * γ * Real.cos α) * (1 + (1 - σ) * γ * Real.cos α) -
      γ * Real.cos α - 1)

theorem nondimClassicalVelocity_def (γ α π₁ σ : ℝ) :
    nondimClassicalVelocity γ α π₁ σ =
      ((Real.cos α)⁻¹ * Real.tan α * Real.exp (-γ * (Real.cos α + π₁))) / (γ ^ 2) *
        (Real.exp (σ * γ * Real.cos α) * (1 + (1 - σ) * γ * Real.cos α) -
          γ * Real.cos α - 1) := by rfl

/-- Dimensionless constant-viscosity second-gradient velocity `u_{\gamma = 0}(\sigma)`. -/
noncomputable def nondimConstViscVelocity (lam α σ : ℝ) : ℝ :=
  Real.sin α * (σ - σ ^ 2 / 2 -
    lam ^ 2 * (1 - Real.cosh ((1 - 2 * σ) / (2 * lam)) * (Real.cosh (1 / (2 * lam)))⁻¹))

theorem nondimConstViscVelocity_def (lam α σ : ℝ) :
    nondimConstViscVelocity lam α σ =
      Real.sin α * (σ - σ ^ 2 / 2 -
        lam ^ 2 * (1 - Real.cosh ((1 - 2 * σ) / (2 * lam)) * (Real.cosh (1 / (2 * lam)))⁻¹)) := by
  rfl

/-- Dimensionless classical hydrostatic pressure `\pi_c(\sigma) = \pi_1 + (1 - \sigma)\cos\alpha`.
-/
noncomputable def nondimClassicalPressure (α π₁ σ : ℝ) : ℝ :=
  π₁ + (1 - σ) * Real.cos α

theorem nondimClassicalPressure_def (α π₁ σ : ℝ) :
    nondimClassicalPressure α π₁ σ = π₁ + (1 - σ) * Real.cos α := by rfl

/-- Dimensionless classical constant-viscosity velocity `u_{c, \gamma = 0}(\sigma)`. -/
noncomputable def nondimClassicalConstViscVelocity (α σ : ℝ) : ℝ :=
  Real.sin α * (σ - σ ^ 2 / 2)

theorem nondimClassicalConstViscVelocity_def (α σ : ℝ) :
    nondimClassicalConstViscVelocity α σ = Real.sin α * (σ - σ ^ 2 / 2) := by rfl

/-- Second-order Neumann BVP for the dimensionless shear rate `f = u'` on `[0, 1]`:
`\lambda^2 f''(\sigma) - \exp(\gamma \pi(\sigma)) f(\sigma) = -(1 - \sigma)\sin\alpha`,
`f'(0) = f'(1) = 0`. -/
def IsNondimShearRateSol (lam γ α : ℝ) (pi f : ℝ → ℝ) : Prop :=
  ODE.IsSecondOrderLinearSolOn (fun _ ↦ lam ^ 2) 0 (fun σ ↦ -Real.exp (γ * pi σ))
    (fun σ ↦ -(1 - σ) * Real.sin α) (Set.Icc 0 1) f ∧
    deriv f 0 = 0 ∧ deriv f 1 = 0

@[simp] theorem isNondimShearRateSol_iff (lam γ α : ℝ) (pi f : ℝ → ℝ) :
    IsNondimShearRateSol lam γ α pi f ↔
      ODE.IsSecondOrderLinearSolOn (fun _ ↦ lam ^ 2) 0 (fun σ ↦ -Real.exp (γ * pi σ))
        (fun σ ↦ -(1 - σ) * Real.sin α) (Set.Icc 0 1) f ∧
        deriv f 0 = 0 ∧ deriv f 1 = 0 := by rfl

/-- Third-order BVP for the dimensionless velocity `u` on `[0, 1]`:
`\lambda^2 u'''(\sigma) - \exp(\gamma \pi(\sigma)) u'(\sigma) = -(1 - \sigma)\sin\alpha`,
`u(0) = 0`, `u''(0) = u''(1) = 0`. -/
def IsNondimVelocitySol (lam γ α : ℝ) (pi u : ℝ → ℝ) : Prop :=
  (∀ σ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 3 u σ) ∧
    (∀ σ ∈ Set.Icc (0 : ℝ) 1,
      lam ^ 2 * iteratedDeriv 3 u σ - Real.exp (γ * pi σ) * deriv u σ =
        -(1 - σ) * Real.sin α) ∧
    u 0 = 0 ∧ iteratedDeriv 2 u 0 = 0 ∧ iteratedDeriv 2 u 1 = 0

@[simp] theorem isNondimVelocitySol_iff (lam γ α : ℝ) (pi u : ℝ → ℝ) :
    IsNondimVelocitySol lam γ α pi u ↔
      (∀ σ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 3 u σ) ∧
        (∀ σ ∈ Set.Icc (0 : ℝ) 1,
          lam ^ 2 * iteratedDeriv 3 u σ - Real.exp (γ * pi σ) * deriv u σ =
            -(1 - σ) * Real.sin α) ∧
        u 0 = 0 ∧ iteratedDeriv 2 u 0 = 0 ∧ iteratedDeriv 2 u 1 = 0 := by rfl

end Papers.arxiv_2507_01986
