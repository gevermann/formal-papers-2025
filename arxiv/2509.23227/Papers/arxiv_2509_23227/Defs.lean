module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C Fetecau, Hansol Park, Vishnu
   Vaidya, "Global energy minimizers for a diffusion-aggregation model on sphere",
   arXiv:2509.23227, https://arxiv.org/abs/2509.23227, DOI:
   https://doi.org/10.1088/1361-6544/ae6961. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.Geometry.Sphere.CapVolume
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Core Definitions for the Diffusion-Aggregation Free Energy on the Sphere

This module defines the geometric carriers, probability-density predicates, nonlinear
diffusion-aggregation free energy (both extended-nonnegative and real-valued), variational
equilibria, second-order and nonlinear $L^\infty$ stability predicates, critical interaction
thresholds $\kappa_1, \kappa_2, \kappa_3$, one-dimensional zonal transition functions $H(\eta)$
and $F(\phi)$, auxiliary energy-comparison functions, and canonical equilibrium density profiles
on the unit sphere $\mathbb{S}^d \subset \mathbb{R}^{d+1}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_23227.AmbientSpace`, `Papers.arxiv_2509_23227.UnitSphere`,
  `Papers.arxiv_2509_23227.sphereMeasure`, `Papers.arxiv_2509_23227.colatitude`
* `Papers.arxiv_2509_23227.IsProbDensity`, `Papers.arxiv_2509_23227.extFreeEnergy`,
  `Papers.arxiv_2509_23227.freeEnergy`, `Papers.arxiv_2509_23227.centerOfMass`
* `Papers.arxiv_2509_23227.uniformDensity`, `Papers.arxiv_2509_23227.lambdaUni`,
  `Papers.arxiv_2509_23227.IsEquilibrium`, `Papers.arxiv_2509_23227.IsSecondOrderStable`,
  `Papers.arxiv_2509_23227.IsStrictLInftyLocalMin`, `Papers.arxiv_2509_23227.IsLInftyLocalMin`
* `Papers.arxiv_2509_23227.kappa1`, `Papers.arxiv_2509_23227.kappa2`,
  `Papers.arxiv_2509_23227.kappa3`, `Papers.arxiv_2509_23227.barPhi`
* `Papers.arxiv_2509_23227.transitionH`, `Papers.arxiv_2509_23227.transitionF`,
  `Papers.arxiv_2509_23227.functionalH`, `Papers.arxiv_2509_23227.fsCenterRatio`,
  `Papers.arxiv_2509_23227.csCenterRatio`
* `Papers.arxiv_2509_23227.kktProfile`, `Papers.arxiv_2509_23227.fsProfile`,
  `Papers.arxiv_2509_23227.csProfile`, `Papers.arxiv_2509_23227.quadFsProfile`

## Source correspondence

* `arXiv:2509.23227`, `main.tex`:
  - `\label{energy-sphere}`: `extFreeEnergy`, `freeEnergy`
  - `\label{eqn:cm}`: `centerOfMass`
  - `\label{eqn:rho-uni}`, `\label{eqn:lambda-uni}`: `uniformDensity`, `lambdaUni`
  - `\label{eqn:equil}`, `\label{eqn:equil-cs}`: `IsEquilibrium`,
    `kktProfile`, `fsProfile`, `csProfile`
  - `\label{eqn:calF}`, `\label{eqn:kappa1}`: `ZeroMeanNonzeroL2`, `extCalF`, `calF`, `kappa1`
  - `\label{eqn:s-eta}`, `\label{eqn:kappa2}`: `fsCenterRatio`, `transitionH`,
    `kappa2`
  - `\label{eqn:s-phi}`, `\label{eqn:F}`: `csCenterRatio`, `transitionF`
  - `\label{eqn:g1p}`,
    `\label{eqn:barh}`: `fsG1`, `fsG2`, `fsAuxH`, `csG1`, `csG2`, `csAuxH`
  - `\label{eqn:rhok-fs-m2}`: `quadFsProfile`
  - `\label{eqn:kappa3}`: `barPhi`, `kappa3`
  - `\label{eqn:Hmd}`: `functionalH`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_23227

open MeasureTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Ambient Euclidean space, unit sphere, surface measure, and colatitude -/

/-- Ambient Euclidean space $\mathbb{R}^{d+1}$ containing the $d$-dimensional unit sphere. -/
abbrev AmbientSpace (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (d + 1))

/-- The $d$-dimensional unit sphere $\mathbb{S}^d \subset \mathbb{R}^{d+1}$. -/
abbrev UnitSphere (d : ℕ) : Type :=
  Metric.sphere (0 : AmbientSpace d) 1

/-- Canonical surface area measure $\mathrm{d}S$ on $\mathbb{S}^d$, given by the polar surface
measure induced from Lebesgue volume on $\mathbb{R}^{d+1}$ (coinciding with $d$-dimensional
Euclidean Hausdorff measure restricted to $\mathbb{S}^d$). -/
def sphereMeasure (d : ℕ) : Measure (UnitSphere d) :=
  (volume : Measure (AmbientSpace d)).toSphere

/-- Definitional unfolding of `sphereMeasure`. -/
theorem sphereMeasure_def (d : ℕ) :
    sphereMeasure d = (volume : Measure (AmbientSpace d)).toSphere := by rfl

/-- Colatitude angle $\theta_x = \arccos\langle x_0, x\rangle \in [0, \pi]$ between a pole
$x_0 \in \mathbb{S}^d$ and $x \in \mathbb{S}^d$. -/
def colatitude {d : ℕ} (x₀ x : UnitSphere d) : ℝ :=
  Real.arccos ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫

/-- Definitional unfolding of `colatitude`. -/
theorem colatitude_def {d : ℕ} (x₀ x : UnitSphere d) :
    colatitude x₀ x = Real.arccos ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by rfl

@[simp]
theorem colatitude_apply {d : ℕ} (x₀ x : UnitSphere d) :
    colatitude x₀ x = Real.arccos ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by rfl

/-! ### Probability densities, center of mass, and free energy functional -/

/-- Predicate that $\rho : \mathbb{S}^d \to \mathbb{R}$ is an absolutely continuous probability
density on $(\mathbb{S}^d, \mathrm{d}S)$: integrable, almost everywhere nonnegative, and of unit
total mass. -/
def IsProbDensity (d : ℕ) (ρ : UnitSphere d → ℝ) : Prop :=
  Integrable ρ (sphereMeasure d) ∧
    (∀ᵐ x ∂sphereMeasure d, 0 ≤ ρ x) ∧
    ∫ x, ρ x ∂sphereMeasure d = 1

@[simp]
theorem isProbDensity_iff {d : ℕ} {ρ : UnitSphere d → ℝ} :
    IsProbDensity d ρ ↔
      Integrable ρ (sphereMeasure d) ∧
        (∀ᵐ x ∂sphereMeasure d, 0 ≤ ρ x) ∧
        ∫ x, ρ x ∂sphereMeasure d = 1 := by rfl

/-- Probability measure $\rho\,\mathrm{d}S$ on $\mathbb{S}^d$ associated with a density $\rho$. -/
def densityMeasure (d : ℕ) (ρ : UnitSphere d → ℝ) : Measure (UnitSphere d) :=
  (sphereMeasure d).withDensity fun x ↦ ENNReal.ofReal (ρ x)

/-- Definitional unfolding of `densityMeasure`. -/
theorem densityMeasure_def (d : ℕ) (ρ : UnitSphere d → ℝ) :
    densityMeasure d ρ = (sphereMeasure d).withDensity fun x ↦ ENNReal.ofReal (ρ x) := by rfl

/-- Extended-nonnegative diffusion-aggregation free energy
$E[\rho] = \frac{1}{m-1}\int_{\mathbb{S}^d} \rho(x)^m\,\mathrm{d}S(x)
+ \frac{\kappa}{4}\iint_{\mathbb{S}^d \times \mathbb{S}^d} \|x - y\|^2 \rho(x)\rho(y)
\,\mathrm{d}S(x)\,\mathrm{d}S(y)$ valued in $[0, \infty]$, avoiding finite-value totalization when
$\rho \notin L^m(\mathbb{S}^d)$. -/
def extFreeEnergy (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (m - 1)) *
      ∫⁻ x, ENNReal.ofReal (ρ x ^ m) ∂sphereMeasure d +
    ENNReal.ofReal (κ / 4) *
      ∫⁻ p : UnitSphere d × UnitSphere d,
        ENNReal.ofReal
          (‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 * ρ p.1 * ρ p.2)
        ∂(sphereMeasure d).prod (sphereMeasure d)

/-- Definitional unfolding of `extFreeEnergy`. -/
theorem extFreeEnergy_def (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) :
    extFreeEnergy d m κ ρ =
      ENNReal.ofReal (1 / (m - 1)) *
          ∫⁻ x, ENNReal.ofReal (ρ x ^ m) ∂sphereMeasure d +
        ENNReal.ofReal (κ / 4) *
          ∫⁻ p : UnitSphere d × UnitSphere d,
            ENNReal.ofReal
              (‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 * ρ p.1 * ρ p.2)
            ∂(sphereMeasure d).prod (sphereMeasure d) := by rfl

/-- Extended-nonnegative free energy evaluated directly on a measure $\mu$ on $\mathbb{S}^d$ via
its Radon-Nikodym derivative with respect to $\mathrm{d}S$. -/
def extMeasureFreeEnergy (d : ℕ) (m κ : ℝ) (μ : Measure (UnitSphere d)) : ℝ≥0∞ :=
  extFreeEnergy d m κ fun x ↦ (μ.rnDeriv (sphereMeasure d) x).toReal

/-- Definitional unfolding of `extMeasureFreeEnergy`. -/
theorem extMeasureFreeEnergy_def (d : ℕ) (m κ : ℝ) (μ : Measure (UnitSphere d)) :
    extMeasureFreeEnergy d m κ μ =
      extFreeEnergy d m κ fun x ↦ (μ.rnDeriv (sphereMeasure d) x).toReal := by rfl

/-- Real-valued diffusion-aggregation free energy
$E[\rho] = \frac{1}{m-1}\int_{\mathbb{S}^d} \rho(x)^m\,\mathrm{d}S(x)
+ \frac{\kappa}{4}\iint_{\mathbb{S}^d \times \mathbb{S}^d} \|x - y\|^2 \rho(x)\rho(y)
\,\mathrm{d}S(x)\,\mathrm{d}S(y)$ on $\mathbb{S}^d$. -/
def freeEnergy (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) : ℝ :=
  (1 / (m - 1)) * ∫ x, ρ x ^ m ∂sphereMeasure d +
    (κ / 4) *
      ∫ p : UnitSphere d × UnitSphere d,
        ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 * ρ p.1 * ρ p.2
        ∂(sphereMeasure d).prod (sphereMeasure d)

/-- Definitional unfolding of `freeEnergy`. -/
theorem freeEnergy_def (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) :
    freeEnergy d m κ ρ =
      (1 / (m - 1)) * ∫ x, ρ x ^ m ∂sphereMeasure d +
        (κ / 4) *
          ∫ p : UnitSphere d × UnitSphere d,
            ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 * ρ p.1 * ρ p.2
            ∂(sphereMeasure d).prod (sphereMeasure d) := by rfl

/-- Linear-diffusion Onsager free energy
$E_1[\rho] = \int_{\mathbb{S}^d} \rho(x)\log\rho(x)\,\mathrm{d}S(x)
- \frac{\kappa}{2}\left\|\int_{\mathbb{S}^d} x\rho(x)\,\mathrm{d}S(x)\right\|^2
+ \frac{\kappa}{2}$ on $\mathbb{S}^d$. -/
def linearFreeEnergy (d : ℕ) (κ : ℝ) (ρ : UnitSphere d → ℝ) : ℝ :=
  (∫ x, ρ x * Real.log (ρ x) ∂sphereMeasure d) -
    (κ / 2) * ‖∫ x, ρ x • (x : AmbientSpace d) ∂sphereMeasure d‖ ^ 2 + κ / 2

/-- Definitional unfolding of `linearFreeEnergy`. -/
theorem linearFreeEnergy_def (d : ℕ) (κ : ℝ) (ρ : UnitSphere d → ℝ) :
    linearFreeEnergy d κ ρ =
      (∫ x, ρ x * Real.log (ρ x) ∂sphereMeasure d) -
        (κ / 2) * ‖∫ x, ρ x • (x : AmbientSpace d) ∂sphereMeasure d‖ ^ 2 + κ / 2 := by rfl

/-- Center of mass $c_\rho = \int_{\mathbb{S}^d} x\rho(x)\,\mathrm{d}S(x) \in \mathbb{R}^{d+1}$
of a scalar function $\rho$ on $\mathbb{S}^d$. -/
def centerOfMass (d : ℕ) (ρ : UnitSphere d → ℝ) : AmbientSpace d :=
  ∫ x, ρ x • (x : AmbientSpace d) ∂sphereMeasure d

/-- Definitional unfolding of `centerOfMass`. -/
theorem centerOfMass_def (d : ℕ) (ρ : UnitSphere d → ℝ) :
    centerOfMass d ρ = ∫ x, ρ x • (x : AmbientSpace d) ∂sphereMeasure d := by rfl

/-! ### Uniform distribution, variational equilibria, and stability predicates -/

/-- Constant uniform probability density $\rho_{\mathrm{uni}}(x) = |\mathbb{S}^d|^{-1}$ on
$\mathbb{S}^d$. -/
def uniformDensity (d : ℕ) : UnitSphere d → ℝ :=
  fun _ ↦ 1 / TauCeti.roundSphereVolume d

/-- Definitional unfolding of `uniformDensity`. -/
theorem uniformDensity_def (d : ℕ) :
    uniformDensity d = fun _ ↦ 1 / TauCeti.roundSphereVolume d := by rfl

@[simp]
theorem uniformDensity_apply (d : ℕ) (x : UnitSphere d) :
    uniformDensity d x = 1 / TauCeti.roundSphereVolume d := by rfl

/-- Euler-Lagrange constant $\lambda_{\mathrm{uni}} = \frac{m}{m-1}|\mathbb{S}^d|^{-(m-1)}$ of
the uniform density. -/
def lambdaUni (d : ℕ) (m : ℝ) : ℝ :=
  (m / (m - 1)) * (1 / TauCeti.roundSphereVolume d ^ (m - 1))

/-- Definitional unfolding of `lambdaUni`. -/
theorem lambdaUni_def (d : ℕ) (m : ℝ) :
    lambdaUni d m = (m / (m - 1)) * (1 / TauCeti.roundSphereVolume d ^ (m - 1)) := by rfl

/-- Variational equilibrium (critical point) of the free energy $E$ on
$\mathcal{P}_{\mathrm{ac}}(\mathbb{S}^d)$: a finite-energy probability density $\rho$ along which
every convex perturbation $(1 - t)\rho + t\nu$ toward another finite-energy probability density
$\nu$ has nonnegative first variation at $t = 0^+$. -/
def IsEquilibrium (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) : Prop :=
  IsProbDensity d ρ ∧
    Integrable (fun x ↦ ρ x ^ m) (sphereMeasure d) ∧
    ∀ ν : UnitSphere d → ℝ, IsProbDensity d ν →
      Integrable (fun x ↦ ν x ^ m) (sphereMeasure d) →
      ∃ δ : ℝ,
        HasDerivWithinAt
          (fun t : ℝ ↦ freeEnergy d m κ (fun x ↦ (1 - t) * ρ x + t * ν x))
          δ (Set.Ici 0) 0 ∧
        0 ≤ δ

@[simp]
theorem isEquilibrium_iff {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ} :
    IsEquilibrium d m κ ρ ↔
      IsProbDensity d ρ ∧
        Integrable (fun x ↦ ρ x ^ m) (sphereMeasure d) ∧
        ∀ ν : UnitSphere d → ℝ, IsProbDensity d ν →
          Integrable (fun x ↦ ν x ^ m) (sphereMeasure d) →
          ∃ δ : ℝ,
            HasDerivWithinAt
              (fun t : ℝ ↦ freeEnergy d m κ (fun x ↦ (1 - t) * ρ x + t * ν x))
              δ (Set.Ici 0) 0 ∧
            0 ≤ δ := by rfl

/-- Admissible zero-mean, non-almost-everywhere-zero $L^2(\mathbb{S}^d)$ perturbations
$\mathcal{A} = \{\psi \in L^2(\mathbb{S}^d) : \int_{\mathbb{S}^d} \psi\,\mathrm{d}S = 0,\;
\psi \not\equiv 0\}$. -/
def ZeroMeanNonzeroL2 (d : ℕ) (ψ : UnitSphere d → ℝ) : Prop :=
  MemLp ψ 2 (sphereMeasure d) ∧
    ∫ x, ψ x ∂sphereMeasure d = 0 ∧
    ¬ (ψ =ᵐ[sphereMeasure d] 0)

@[simp]
theorem zeroMeanNonzeroL2_iff {d : ℕ} {ψ : UnitSphere d → ℝ} :
    ZeroMeanNonzeroL2 d ψ ↔
      MemLp ψ 2 (sphereMeasure d) ∧
        ∫ x, ψ x ∂sphereMeasure d = 0 ∧
        ¬ (ψ =ᵐ[sphereMeasure d] 0) := by rfl

/-- Extended-nonnegative Rayleigh-type quotient $\mathcal{F}[\psi] \in [0, \infty]$ on
$\mathcal{A}$, dividing $\int_{\mathbb{S}^d} \psi(x)^2\,\mathrm{d}S(x)$ by
$\|\int_{\mathbb{S}^d} x\psi(x)\,\mathrm{d}S(x)\|^2$ (taking the value $\infty$ when the first
moment vanishes). -/
def extCalF (d : ℕ) (ψ : UnitSphere d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ x, ψ x ^ 2 ∂sphereMeasure d) /
    ENNReal.ofReal (‖centerOfMass d ψ‖ ^ 2)

/-- Definitional unfolding of `extCalF`. -/
theorem extCalF_def (d : ℕ) (ψ : UnitSphere d → ℝ) :
    extCalF d ψ =
      ENNReal.ofReal (∫ x, ψ x ^ 2 ∂sphereMeasure d) /
        ENNReal.ofReal (‖centerOfMass d ψ‖ ^ 2) := by rfl

/-- Real-valued Rayleigh-type quotient $\mathcal{F}[\psi]$ dividing
$\int_{\mathbb{S}^d} \psi(x)^2\,\mathrm{d}S(x)$ by
$\|\int_{\mathbb{S}^d} x\psi(x)\,\mathrm{d}S(x)\|^2$ for perturbations with nonzero first moment. -/
def calF (d : ℕ) (ψ : UnitSphere d → ℝ) : ℝ :=
  (∫ x, ψ x ^ 2 ∂sphereMeasure d) / ‖centerOfMass d ψ‖ ^ 2

/-- Definitional unfolding of `calF`. -/
theorem calF_def (d : ℕ) (ψ : UnitSphere d → ℝ) :
    calF d ψ = (∫ x, ψ x ^ 2 ∂sphereMeasure d) / ‖centerOfMass d ψ‖ ^ 2 := by rfl

/-- Strict second-variation stability of an equilibrium $\rho$: it is a variational equilibrium and
every bounded, zero-mean, non-almost-everywhere-zero perturbation $\psi$ yields a strictly positive
second derivative $\left.\frac{\mathrm{d}^2}{\mathrm{d}\varepsilon^2}\right|_{\varepsilon=0}
E[\rho + \varepsilon\psi] > 0$. -/
def IsSecondOrderStable (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) : Prop :=
  IsEquilibrium d m κ ρ ∧
    ∀ ψ : UnitSphere d → ℝ,
      MemLp ψ ⊤ (sphereMeasure d) →
      ∫ x, ψ x ∂sphereMeasure d = 0 →
      ¬ (ψ =ᵐ[sphereMeasure d] 0) →
      0 < deriv (deriv (fun ε : ℝ ↦ freeEnergy d m κ (fun x ↦ ρ x + ε * ψ x))) 0

@[simp]
theorem isSecondOrderStable_iff {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ} :
    IsSecondOrderStable d m κ ρ ↔
      IsEquilibrium d m κ ρ ∧
        ∀ ψ : UnitSphere d → ℝ,
          MemLp ψ ⊤ (sphereMeasure d) →
          ∫ x, ψ x ∂sphereMeasure d = 0 →
          ¬ (ψ =ᵐ[sphereMeasure d] 0) →
          0 < deriv (deriv (fun ε : ℝ ↦ freeEnergy d m κ (fun x ↦ ρ x + ε * ψ x))) 0 := by rfl

/-- Nonlinear $L^\infty$-local minimizer of the extended free energy on
$\mathcal{P}_{\mathrm{ac}}(\mathbb{S}^d)$. -/
def IsLInftyLocalMin (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) : Prop :=
  IsProbDensity d ρ ∧
    ∃ δ > 0, ∀ ν : UnitSphere d → ℝ, IsProbDensity d ν →
      eLpNorm (fun x ↦ ν x - ρ x) ⊤ (sphereMeasure d) < ENNReal.ofReal δ →
      extFreeEnergy d m κ ρ ≤ extFreeEnergy d m κ ν

@[simp]
theorem isLInftyLocalMin_iff {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ} :
    IsLInftyLocalMin d m κ ρ ↔
      IsProbDensity d ρ ∧
        ∃ δ > 0, ∀ ν : UnitSphere d → ℝ, IsProbDensity d ν →
          eLpNorm (fun x ↦ ν x - ρ x) ⊤ (sphereMeasure d) < ENNReal.ofReal δ →
          extFreeEnergy d m κ ρ ≤ extFreeEnergy d m κ ν := by rfl

/-- Strict nonlinear $L^\infty$-local minimizer of the extended free energy on
$\mathcal{P}_{\mathrm{ac}}(\mathbb{S}^d)$. -/
def IsStrictLInftyLocalMin (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) : Prop :=
  IsProbDensity d ρ ∧
    ∃ δ > 0, ∀ ν : UnitSphere d → ℝ, IsProbDensity d ν →
      eLpNorm (fun x ↦ ν x - ρ x) ⊤ (sphereMeasure d) < ENNReal.ofReal δ →
      ¬ (ν =ᵐ[sphereMeasure d] ρ) →
      extFreeEnergy d m κ ρ < extFreeEnergy d m κ ν

@[simp]
theorem isStrictLInftyLocalMin_iff {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ} :
    IsStrictLInftyLocalMin d m κ ρ ↔
      IsProbDensity d ρ ∧
        ∃ δ > 0, ∀ ν : UnitSphere d → ℝ, IsProbDensity d ν →
          eLpNorm (fun x ↦ ν x - ρ x) ⊤ (sphereMeasure d) < ENNReal.ofReal δ →
          ¬ (ν =ᵐ[sphereMeasure d] ρ) →
          extFreeEnergy d m κ ρ < extFreeEnergy d m κ ν := by rfl

/-! ### Critical interaction values and one-dimensional zonal transition functions -/

/-- First critical interaction strength $\kappa_1 = \frac{m(d+1)}{|\mathbb{S}^d|^{m-1}}$ at which
the uniform distribution loses linear stability. -/
def kappa1 (d : ℕ) (m : ℝ) : ℝ :=
  m * ((d : ℝ) + 1) / TauCeti.roundSphereVolume d ^ (m - 1)

/-- Definitional unfolding of `kappa1`. -/
theorem kappa1_def (d : ℕ) (m : ℝ) :
    kappa1 d m = m * ((d : ℝ) + 1) / TauCeti.roundSphereVolume d ^ (m - 1) := by rfl

/-- Zeroth zonal moment
$\int_0^\pi (\cos\theta - \eta)^{\frac{1}{m-1}}\sin^{d-1}\theta\,\mathrm{d}\theta$
for full-support profiles ($\eta \le -1$). -/
def fsKernel0 (d : ℕ) (m η : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)

/-- Definitional unfolding of `fsKernel0`. -/
theorem fsKernel0_def (d : ℕ) (m η : ℝ) :
    fsKernel0 d m η =
      ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) := by rfl

/-- First zonal moment
$\int_0^\pi (\cos\theta - \eta)^{\frac{1}{m-1}}\sin^{d-1}\theta\cos\theta\,\mathrm{d}\theta$
for full-support profiles ($\eta \le -1$). -/
def fsKernel1 (d : ℕ) (m η : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi,
    (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ

/-- Definitional unfolding of `fsKernel1`. -/
theorem fsKernel1_def (d : ℕ) (m η : ℝ) :
    fsKernel1 d m η =
      ∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ := by rfl

/-- Center-of-mass norm $s(\eta)$ of a full-support equilibrium parameterized by $\eta \le -1$. -/
def fsCenterRatio (d : ℕ) (m η : ℝ) : ℝ :=
  fsKernel1 d m η / fsKernel0 d m η

/-- Definitional unfolding of `fsCenterRatio`. -/
theorem fsCenterRatio_def (d : ℕ) (m η : ℝ) :
    fsCenterRatio d m η = fsKernel1 d m η / fsKernel0 d m η := by rfl

/-- Full-support bifurcation function $H(\eta) = \frac{m-1}{m}(d w_d)^{m-1} I_1(\eta)
I_0(\eta)^{m-2}$ for $\eta \le -1$, where $I_0(\eta)$ and $I_1(\eta)$ are the zeroth and first
zonal moments of $(\cos\theta - \eta)^{\frac{1}{m-1}}$. -/
def transitionH (d : ℕ) (m η : ℝ) : ℝ :=
  ((m - 1) / m) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) *
    fsKernel1 d m η * (fsKernel0 d m η) ^ (m - 2)

/-- Definitional unfolding of `transitionH`. -/
theorem transitionH_def (d : ℕ) (m η : ℝ) :
    transitionH d m η =
      ((m - 1) / m) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) *
        fsKernel1 d m η * (fsKernel0 d m η) ^ (m - 2) := by rfl

/-- Second critical interaction strength $\kappa_2 = H(-1)^{-1}$ separating full-support and
strictly-supported equilibria. -/
def kappa2 (d : ℕ) (m : ℝ) : ℝ :=
  (transitionH d m (-1))⁻¹

/-- Definitional unfolding of `kappa2`. -/
theorem kappa2_def (d : ℕ) (m : ℝ) :
    kappa2 d m = (transitionH d m (-1))⁻¹ := by rfl

/-- Zeroth zonal moment
$\int_0^\phi (\cos\theta - \cos\phi)^{\frac{1}{m-1}}\sin^{d-1}\theta\,\mathrm{d}\theta$
for cap-supported profiles ($0 < \phi \le \pi$). -/
def csKernel0 (d : ℕ) (m φ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)

/-- Definitional unfolding of `csKernel0`. -/
theorem csKernel0_def (d : ℕ) (m φ : ℝ) :
    csKernel0 d m φ =
      ∫ θ in (0 : ℝ)..φ,
        (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) := by rfl

/-- First zonal moment
$\int_0^\phi (\cos\theta - \cos\phi)^{\frac{1}{m-1}}\sin^{d-1}\theta\cos\theta\,\mathrm{d}\theta$
for cap-supported profiles ($0 < \phi \le \pi$). -/
def csKernel1 (d : ℕ) (m φ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ,
    (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ

/-- Definitional unfolding of `csKernel1`. -/
theorem csKernel1_def (d : ℕ) (m φ : ℝ) :
    csKernel1 d m φ =
      ∫ θ in (0 : ℝ)..φ,
        (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ := by rfl

/-- Center-of-mass norm $s(\phi)$ of a strictly-supported cap equilibrium of geodesic radius
$\phi \in (0, \pi)$. -/
def csCenterRatio (d : ℕ) (m φ : ℝ) : ℝ :=
  csKernel1 d m φ / csKernel0 d m φ

/-- Definitional unfolding of `csCenterRatio`. -/
theorem csCenterRatio_def (d : ℕ) (m φ : ℝ) :
    csCenterRatio d m φ = csKernel1 d m φ / csKernel0 d m φ := by rfl

/-- Strict-support cap bifurcation function $F(\phi) = \frac{m-1}{m}(d w_d)^{m-1}
\bar{I}_1(\phi)\bar{I}_0(\phi)^{m-2}$ for $0 < \phi < \pi$, where $\bar{I}_0(\phi)$ and
$\bar{I}_1(\phi)$ are the cap zonal moments of $(\cos\theta - \cos\phi)^{\frac{1}{m-1}}$. -/
def transitionF (d : ℕ) (m φ : ℝ) : ℝ :=
  ((m - 1) / m) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) *
    csKernel1 d m φ * (csKernel0 d m φ) ^ (m - 2)

/-- Definitional unfolding of `transitionF`. -/
theorem transitionF_def (d : ℕ) (m φ : ℝ) :
    transitionF d m φ =
      ((m - 1) / m) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) *
        csKernel1 d m φ * (csKernel0 d m φ) ^ (m - 2) := by rfl

/-- Turning-point angle $\bar{\phi}(m) = \pi - \arccos\left(\frac{m^2 - m + 1}{m^2 - 1}\right)$
at which $F(\phi)$ attains its global maximum for $d = 2$ and $m > 2$. -/
def barPhi (m : ℝ) : ℝ :=
  Real.pi - Real.arccos ((m ^ 2 - m + 1) / (m ^ 2 - 1))

/-- Definitional unfolding of `barPhi`. -/
theorem barPhi_def (m : ℝ) :
    barPhi m = Real.pi - Real.arccos ((m ^ 2 - m + 1) / (m ^ 2 - 1)) := by rfl

/-- Third critical interaction strength $\kappa_3 = F(\bar{\phi})^{-1}$ for $d = 2$ and $m > 2$,
where a pair of strictly-supported equilibria bifurcates. -/
def kappa3 (m : ℝ) : ℝ :=
  (transitionF 2 m (barPhi m))⁻¹

/-- Definitional unfolding of `kappa3`. -/
theorem kappa3_def (m : ℝ) :
    kappa3 m = (transitionF 2 m (barPhi m))⁻¹ := by rfl

/-! ### Auxiliary integral determinant $\mathcal{H}_{m,d}(\xi)$ and energy-difference factors -/

/-- Auxiliary determinant functional $\mathcal{H}_{m,d}(\xi)$ on $\xi > 1$ governing the sign of
$H'(\eta)$ at $\xi = -\eta$. -/
def functionalH (m : ℝ) (d : ℕ) (ξ : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..Real.pi, (ξ + Real.cos θ) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1)) *
      (∫ θ in (0 : ℝ)..Real.pi, (ξ + Real.cos θ) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d + 1)) -
    (∫ θ in (0 : ℝ)..Real.pi, (ξ + Real.cos θ) ^ (1 / (m - 1) - 2) * Real.sin θ ^ (d + 1)) *
      (∫ θ in (0 : ℝ)..Real.pi, (ξ + Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1))

/-- Definitional unfolding of `functionalH`. -/
theorem functionalH_def (m : ℝ) (d : ℕ) (ξ : ℝ) :
    functionalH m d ξ =
      (∫ θ in (0 : ℝ)..Real.pi, (ξ + Real.cos θ) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1)) *
          (∫ θ in (0 : ℝ)..Real.pi, (ξ + Real.cos θ) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d + 1)) -
        (∫ θ in (0 : ℝ)..Real.pi, (ξ + Real.cos θ) ^ (1 / (m - 1) - 2) * Real.sin θ ^ (d + 1)) *
          (∫ θ in (0 : ℝ)..Real.pi, (ξ + Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)) := by
  rfl

/-- Numerator factor $g_1(\eta)$ in the full-support energy difference identity. -/
def fsG1 (d : ℕ) (m η : ℝ) : ℝ :=
  m * fsKernel1 d m η -
    2 * ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ (m / (m - 1)) * Real.sin θ ^ (d - 1)

/-- Definitional unfolding of `fsG1`. -/
theorem fsG1_def (d : ℕ) (m η : ℝ) :
    fsG1 d m η =
      m * fsKernel1 d m η -
        2 * ∫ θ in (0 : ℝ)..Real.pi,
          (Real.cos θ - η) ^ (m / (m - 1)) * Real.sin θ ^ (d - 1) := by rfl

/-- Denominator factor $g_2(\eta)$ in the full-support energy difference identity. -/
def fsG2 (d : ℕ) (m η : ℝ) : ℝ :=
  1 / (2 * (m - 1) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) * (fsKernel0 d m η) ^ m)

/-- Definitional unfolding of `fsG2`. -/
theorem fsG2_def (d : ℕ) (m η : ℝ) :
    fsG2 d m η =
      1 / (2 * (m - 1) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) *
        (fsKernel0 d m η) ^ m) := by rfl

/-- Positive auxiliary weight $h(\eta)$ relating $(g_1 g_2)'(\eta)$ and $H'(\eta) / H(\eta)$. -/
def fsAuxH (d : ℕ) (m η : ℝ) : ℝ :=
  (m / (2 * (m - 1) ^ 2 * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1))) *
    (fsKernel1 d m η / (fsKernel0 d m η) ^ m)

/-- Definitional unfolding of `fsAuxH`. -/
theorem fsAuxH_def (d : ℕ) (m η : ℝ) :
    fsAuxH d m η =
      (m / (2 * (m - 1) ^ 2 * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1))) *
        (fsKernel1 d m η / (fsKernel0 d m η) ^ m) := by rfl

/-- Numerator factor $\bar{g}_1(\phi)$ in the cap-supported energy difference identity. -/
def csG1 (d : ℕ) (m φ : ℝ) : ℝ :=
  m * csKernel1 d m φ -
    2 * ∫ θ in (0 : ℝ)..φ, (Real.cos θ - Real.cos φ) ^ (m / (m - 1)) * Real.sin θ ^ (d - 1)

/-- Definitional unfolding of `csG1`. -/
theorem csG1_def (d : ℕ) (m φ : ℝ) :
    csG1 d m φ =
      m * csKernel1 d m φ -
        2 * ∫ θ in (0 : ℝ)..φ,
          (Real.cos θ - Real.cos φ) ^ (m / (m - 1)) * Real.sin θ ^ (d - 1) := by rfl

/-- Denominator factor $\bar{g}_2(\phi)$ in the cap-supported energy difference identity. -/
def csG2 (d : ℕ) (m φ : ℝ) : ℝ :=
  1 / (2 * (m - 1) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) * (csKernel0 d m φ) ^ m)

/-- Definitional unfolding of `csG2`. -/
theorem csG2_def (d : ℕ) (m φ : ℝ) :
    csG2 d m φ =
      1 / (2 * (m - 1) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) *
        (csKernel0 d m φ) ^ m) := by rfl

/-- Positive auxiliary weight $\bar{h}(\phi)$ relating $(\bar{g}_1 \bar{g}_2)'(\phi)$ and
$F'(\phi) / F(\phi)$. -/
def csAuxH (d : ℕ) (m φ : ℝ) : ℝ :=
  (m / (2 * (m - 1) ^ 2 * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1))) *
    (csKernel1 d m φ / (csKernel0 d m φ) ^ m)

/-- Definitional unfolding of `csAuxH`. -/
theorem csAuxH_def (d : ℕ) (m φ : ℝ) :
    csAuxH d m φ =
      (m / (2 * (m - 1) ^ 2 * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1))) *
        (csKernel1 d m φ / (csKernel0 d m φ) ^ m) := by rfl

/-! ### Canonical equilibrium density profiles on $\mathbb{S}^d$ -/

/-- Unified Karush-Kuhn-Tucker density profile
$\rho(x) = \left(\frac{m-1}{m}\right)^{\frac{1}{m-1}}
\max(\lambda + \langle v, x\rangle, 0)^{\frac{1}{m-1}}$ on $\mathbb{S}^d$. -/
def kktProfile (d : ℕ) (m lam : ℝ) (v : AmbientSpace d) (x : UnitSphere d) : ℝ :=
  ((m - 1) / m) ^ (1 / (m - 1)) * max (lam + ⟪v, (x : AmbientSpace d)⟫) 0 ^ (1 / (m - 1))

/-- Definitional unfolding of `kktProfile`. -/
theorem kktProfile_def (d : ℕ) (m lam : ℝ) (v : AmbientSpace d) :
    kktProfile d m lam v = fun x : UnitSphere d ↦
      ((m - 1) / m) ^ (1 / (m - 1)) *
        max (lam + ⟪v, (x : AmbientSpace d)⟫) 0 ^ (1 / (m - 1)) := by rfl

@[simp]
theorem kktProfile_apply (d : ℕ) (m lam : ℝ) (v : AmbientSpace d) (x : UnitSphere d) :
    kktProfile d m lam v x =
      ((m - 1) / m) ^ (1 / (m - 1)) *
        max (lam + ⟪v, (x : AmbientSpace d)⟫) 0 ^ (1 / (m - 1)) := by rfl

/-- Full-support radially symmetric density profile
$\rho(x) = \left(\frac{m-1}{m}\right)^{\frac{1}{m-1}}
(\lambda + \kappa s \cos\theta_x)^{\frac{1}{m-1}}$ centered at pole $x_0 \in \mathbb{S}^d$. -/
def fsProfile (d : ℕ) (m κ lam s : ℝ) (x₀ x : UnitSphere d) : ℝ :=
  ((m - 1) / m) ^ (1 / (m - 1)) * (lam + κ * s * Real.cos (colatitude x₀ x)) ^ (1 / (m - 1))

/-- Definitional unfolding of `fsProfile`. -/
theorem fsProfile_def (d : ℕ) (m κ lam s : ℝ) (x₀ : UnitSphere d) :
    fsProfile d m κ lam s x₀ = fun x ↦
      ((m - 1) / m) ^ (1 / (m - 1)) *
        (lam + κ * s * Real.cos (colatitude x₀ x)) ^ (1 / (m - 1)) := by rfl

@[simp]
theorem fsProfile_apply (d : ℕ) (m κ lam s : ℝ) (x₀ x : UnitSphere d) :
    fsProfile d m κ lam s x₀ x =
      ((m - 1) / m) ^ (1 / (m - 1)) *
        (lam + κ * s * Real.cos (colatitude x₀ x)) ^ (1 / (m - 1)) := by rfl

/-- Strictly-supported spherical-cap density profile
$\rho(x) = \left(\frac{m-1}{m}\right)^{\frac{1}{m-1}}
(\lambda + \kappa s \cos\theta_x)^{\frac{1}{m-1}}$ for
$0 \le \theta_x \le \arccos\left(-\frac{\lambda}{\kappa s}\right)$ and $0$ otherwise, centered
at pole $x_0 \in \mathbb{S}^d$. -/
def csProfile (d : ℕ) (m κ lam s : ℝ) (x₀ x : UnitSphere d) : ℝ :=
  if 0 ≤ colatitude x₀ x ∧ colatitude x₀ x ≤ Real.arccos (-lam / (κ * s)) then
    ((m - 1) / m) ^ (1 / (m - 1)) * (lam + κ * s * Real.cos (colatitude x₀ x)) ^ (1 / (m - 1))
  else 0

/-- Definitional unfolding of `csProfile`. -/
theorem csProfile_def (d : ℕ) (m κ lam s : ℝ) (x₀ : UnitSphere d) :
    csProfile d m κ lam s x₀ = fun x ↦
      if 0 ≤ colatitude x₀ x ∧ colatitude x₀ x ≤ Real.arccos (-lam / (κ * s)) then
        ((m - 1) / m) ^ (1 / (m - 1)) *
          (lam + κ * s * Real.cos (colatitude x₀ x)) ^ (1 / (m - 1))
      else 0 := by rfl

@[simp]
theorem csProfile_apply (d : ℕ) (m κ lam s : ℝ) (x₀ x : UnitSphere d) :
    csProfile d m κ lam s x₀ x =
      if 0 ≤ colatitude x₀ x ∧ colatitude x₀ x ≤ Real.arccos (-lam / (κ * s)) then
        ((m - 1) / m) ^ (1 / (m - 1)) *
          (lam + κ * s * Real.cos (colatitude x₀ x)) ^ (1 / (m - 1))
      else 0 := by rfl

/-- Degenerate $m = 2$ full-support equilibrium family
$\rho_{\kappa_1}(x; s) = \frac{1}{2}\left(\frac{2}{|\mathbb{S}^d|} + \kappa_1 s \cos\theta_x\right)$
parameterized by $s \in \left[0, \frac{1}{d+1}\right]$ and pole $x_0 \in \mathbb{S}^d$. -/
def quadFsProfile (d : ℕ) (s : ℝ) (x₀ x : UnitSphere d) : ℝ :=
  (1 / 2 : ℝ) *
    (2 / TauCeti.roundSphereVolume d + kappa1 d 2 * s * Real.cos (colatitude x₀ x))

/-- Definitional unfolding of `quadFsProfile`. -/
theorem quadFsProfile_def (d : ℕ) (s : ℝ) (x₀ : UnitSphere d) :
    quadFsProfile d s x₀ = fun x ↦
      (1 / 2 : ℝ) *
        (2 / TauCeti.roundSphereVolume d + kappa1 d 2 * s * Real.cos (colatitude x₀ x)) := by rfl

@[simp]
theorem quadFsProfile_apply (d : ℕ) (s : ℝ) (x₀ x : UnitSphere d) :
    quadFsProfile d s x₀ x =
      (1 / 2 : ℝ) *
        (2 / TauCeti.roundSphereVolume d + kappa1 d 2 * s * Real.cos (colatitude x₀ x)) := by rfl

end Papers.arxiv_2509_23227
