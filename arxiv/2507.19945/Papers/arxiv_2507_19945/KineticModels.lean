module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crouseilles, Zhen Hao, Liu Liu, "A
   Bi-fidelity numerical method for velocity discretization of Boltzmann equations",
   arXiv:2507.19945, https://arxiv.org/abs/2507.19945. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Collisional Kinetic Models and Uniform Velocity/Spatial Grids

Continuous kinetic models and uniform phase-space grids formalized under standard Lean axioms
for `arXiv:2507.19945`: the Vlasov–Boltzmann transport operator, low-fidelity relaxation
surrogates, the diffusive-scaling semiconductor linear Boltzmann collision operator, the nonlinear
elastic Boltzmann collision operator and two-dimensional local Maxwellian equilibrium, and uniform
spatial and tensor-product velocity meshes. (The Carleman DVM collision operator and Mieussens
discrete Maxwellian equilibria live in `Papers.arxiv-2507.19945.DiscreteVelocityMethod`.)

## Main declarations

- Phase-space carriers, Vlasov–Boltzmann transport, and relaxation surrogates:
  `Papers.arxiv_2507_19945.VelSpace`, `Papers.arxiv_2507_19945.PosSpace`,
  `Papers.arxiv_2507_19945.SpatialVec`, `Papers.arxiv_2507_19945.vlasovBoltzmannLHS`,
  `Papers.arxiv_2507_19945.IsVlasovBoltzmannSol`, `Papers.arxiv_2507_19945.relaxationOp`.
- Semiconductor linear Boltzmann model:
  `Papers.arxiv_2507_19945.stdMaxwellian1D`, `Papers.arxiv_2507_19945.stdMaxwellian`,
  `Papers.arxiv_2507_19945.integral_stdMaxwellian1D`,
  `Papers.arxiv_2507_19945.macroDensity1D`, `Papers.arxiv_2507_19945.collisionFreq1D`,
  `Papers.arxiv_2507_19945.linearBoltzmannOp1D`, `Papers.arxiv_2507_19945.linearBoltzmannOp`,
  `Papers.arxiv_2507_19945.semiPenalizationOp1D`,
  `Papers.arxiv_2507_19945.integral_linearBoltzmannOp1D_eq_zero`,
  `Papers.arxiv_2507_19945.integral_linearBoltzmannOp1D_mul_div_nonpos`.
- Nonlinear Boltzmann operator and continuous local Maxwellians:
  `Papers.arxiv_2507_19945.postVel`, `Papers.arxiv_2507_19945.postVelStar`,
  `Papers.arxiv_2507_19945.scatteringCos`, `Papers.arxiv_2507_19945.nonlinearBoltzmannOp`,
  `Papers.arxiv_2507_19945.nonlinearBoltzmannLossOp`, `Papers.arxiv_2507_19945.velDensity`,
  `Papers.arxiv_2507_19945.bulkVelocity`, `Papers.arxiv_2507_19945.kineticTemp2D`,
  `Papers.arxiv_2507_19945.kineticTemp`, `Papers.arxiv_2507_19945.maxwellianProfile2D`,
  `Papers.arxiv_2507_19945.localMaxwellian2D`,
  `Papers.arxiv_2507_19945.nonlinearBoltzmannOp_maxwellianProfile2D`,
  `Papers.arxiv_2507_19945.integral_kineticEnergy_maxwellianProfile2D`.
- Uniform velocity and spatial grids:
  `Papers.arxiv_2507_19945.velSpacing`, `Papers.arxiv_2507_19945.velGridCoord`,
  `Papers.arxiv_2507_19945.VelGridIdx`, `Papers.arxiv_2507_19945.velGridEquiv`,
  `Papers.arxiv_2507_19945.velGridPoint`, `Papers.arxiv_2507_19945.spatialSpacing`,
  `Papers.arxiv_2507_19945.spatialGridPoint`.

## Source correspondence

- `2_Kinetic_models.tex`:
  - `\label{vlasov_b}`: `vlasovBoltzmannLHS`, `IsVlasovBoltzmannSol`.
  - `\label{eq:diffusiveBP}` and `\label{equation:LinearBoltzmann}`: `diffusiveSemiconductorLHS`,
    `IsDiffusiveSemiconductorSol`, `stdMaxwellian1D`, `stdMaxwellian`, `macroDensity1D`,
    `linearBoltzmannOp1D`, `linearBoltzmannOp`, and conservation/dissipation theorems.
  - `\label{equation:NonlinearBoltzmann}`, and
    `\label{equation:macroscopic_moments}`: `postVel`, `postVelStar`, `scatteringCos`,
    `nonlinearBoltzmannOp`, `nonlinearBoltzmannLHS`, `IsNonlinearBoltzmannSol`, `velDensity`,
    `bulkVelocity`, `kineticTemp2D`, `kineticTemp`, `maxwellianProfile2D`, `localMaxwellian2D`.
- `3_Bifidelity.tex`:
  - Section 3.1 discretization meshes: `velSpacing`, `velGridCoord`, `VelGridIdx`,
    `card_velGridIdx`, `velGridEquiv`, `velGridPoint`, `spatialSpacing`, `spatialGridPoint`.
  - `\label{equation:relaxation_operator}`, and
    `\label{equation:lowfid_operator_semi}`: `relaxationOp`, `collisionFreq1D`,
    `semiPenalizationOp1D`, `nonlinearBoltzmannLossOp`,
    `integral_kineticEnergy_maxwellianProfile2D`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Real
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2507_19945

/-! ### Section 1: Phase-Space Carriers, Vlasov–Boltzmann Equation, and Relaxation Operator -/

/-- Continuous $d_v$-dimensional Euclidean velocity space $\mathbb{R}^{d_v}$. -/
abbrev VelSpace (d_v : ℕ) : Type := EuclideanSpace ℝ (Fin d_v)

/-- Continuous $d_x$-dimensional Euclidean position space $\mathbb{R}^{d_x}$. -/
abbrev PosSpace (d_x : ℕ) : Type := EuclideanSpace ℝ (Fin d_x)

/-- Discrete spatial grid state vector in $\mathbb{R}^{N_x}$ equipped with the Euclidean norm. -/
abbrev SpatialVec (N_x : ℕ) : Type := EuclideanSpace ℝ (Fin N_x)

/-- Vlasov–Boltzmann phase-space advection operator
$\partial_t f(t, x, v) + \langle v, \nabla_x f(t, x, v)\rangle +
\langle \nabla_x \Phi(t, x), \nabla_v f(t, x, v)\rangle$ with electric potential $\Phi$. -/
noncomputable def vlasovBoltzmannLHS {d : ℕ} (Φ : ℝ → PosSpace d → ℝ)
    (f : ℝ → PosSpace d → VelSpace d → ℝ) (t : ℝ) (x : PosSpace d) (v : VelSpace d) : ℝ :=
  deriv (fun s ↦ f s x v) t + inner ℝ v (gradient (fun y ↦ f t y v) x) +
    inner ℝ (gradient (Φ t) x) (gradient (f t x) v)

/-- Unfolding identity for `vlasovBoltzmannLHS`. -/
theorem vlasovBoltzmannLHS_def {d : ℕ} (Φ : ℝ → PosSpace d → ℝ)
    (f : ℝ → PosSpace d → VelSpace d → ℝ) (t : ℝ) (x : PosSpace d) (v : VelSpace d) :
    vlasovBoltzmannLHS Φ f t x v =
      deriv (fun s ↦ f s x v) t + inner ℝ v (gradient (fun y ↦ f t y v) x) +
        inner ℝ (gradient (Φ t) x) (gradient (f t x) v) := rfl

@[simp, grind =]
lemma vlasovBoltzmannLHS_apply {d : ℕ} (Φ : ℝ → PosSpace d → ℝ)
    (f : ℝ → PosSpace d → VelSpace d → ℝ) (t : ℝ) (x : PosSpace d) (v : VelSpace d) :
    vlasovBoltzmannLHS Φ f t x v =
      deriv (fun s ↦ f s x v) t + inner ℝ v (gradient (fun y ↦ f t y v) x) +
        inner ℝ (gradient (Φ t) x) (gradient (f t x) v) := rfl

/-- Classical phase-space solution predicate for the Vlasov–Boltzmann kinetic equation
$\partial_t f + \langle v, \nabla_x f\rangle + \langle \nabla_x \Phi, \nabla_v f\rangle = Q(f)$
on a time set $I \subseteq \mathbb{R}$ and spatial domain $\Omega \subseteq \mathbb{R}^d$. -/
def IsVlasovBoltzmannSol {d : ℕ} (Φ : ℝ → PosSpace d → ℝ)
    (Q : (VelSpace d → ℝ) → VelSpace d → ℝ) (I : Set ℝ) (Ω : Set (PosSpace d))
    (f : ℝ → PosSpace d → VelSpace d → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω, ∀ v : VelSpace d,
    DifferentiableAt ℝ (fun s ↦ f s x v) t ∧
      DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
      DifferentiableAt ℝ (Φ t) x ∧
      DifferentiableAt ℝ (f t x) v ∧
      vlasovBoltzmannLHS Φ f t x v = Q (f t x) v

@[simp, grind =]
lemma isVlasovBoltzmannSol_iff {d : ℕ} (Φ : ℝ → PosSpace d → ℝ)
    (Q : (VelSpace d → ℝ) → VelSpace d → ℝ) (I : Set ℝ) (Ω : Set (PosSpace d))
    (f : ℝ → PosSpace d → VelSpace d → ℝ) :
    IsVlasovBoltzmannSol Φ Q I Ω f ↔
      ∀ t ∈ I, ∀ x ∈ Ω, ∀ v : VelSpace d,
        DifferentiableAt ℝ (fun s ↦ f s x v) t ∧
          DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
          DifferentiableAt ℝ (Φ t) x ∧
          DifferentiableAt ℝ (f t x) v ∧
          vlasovBoltzmannLHS Φ f t x v = Q (f t x) v := Iff.rfl

/-- Any smooth velocity profile $M$ in the kernel of $Q$ defines a stationary spatially homogeneous
solution of the force-free Vlasov–Boltzmann equation. -/
theorem isVlasovBoltzmannSol_stationary {d : ℕ} (Q : (VelSpace d → ℝ) → VelSpace d → ℝ)
    (M : VelSpace d → ℝ) (hM : Differentiable ℝ M) (hQ : ∀ v, Q M v = 0) :
    IsVlasovBoltzmannSol (fun _ _ ↦ 0) Q Set.univ Set.univ (fun _ _ v ↦ M v) := by
  intro t _ x _ v
  refine ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _, hM v, ?_⟩
  have hgx : gradient (fun _ : PosSpace d ↦ M v) x = 0 := by
    simp [gradient, fderiv_const_apply]
  have hgΦ : gradient (fun _ : PosSpace d ↦ (0 : ℝ)) x = 0 := by
    simp [gradient, fderiv_const_apply]
  simp [vlasovBoltzmannLHS, hgx, hgΦ, hQ v]

/-- General relaxation collision surrogate $\mathcal{Q}_{\mathrm{LF}}(f)(v) = \lambda (E[f](v) -
f(v))$ relaxing $f$ toward an equilibrium map $E[f]$ at rate $\lambda \in \mathbb{R}$. -/
def relaxationOp {α : Type*} (lam : ℝ) (eqMap : (α → ℝ) → α → ℝ) (f : α → ℝ) (v : α) : ℝ :=
  lam * (eqMap f v - f v)

/-- Unfolding identity for `relaxationOp`. -/
theorem relaxationOp_def {α : Type*} (lam : ℝ) (eqMap : (α → ℝ) → α → ℝ) (f : α → ℝ) (v : α) :
    relaxationOp lam eqMap f v = lam * (eqMap f v - f v) := rfl

@[simp, grind =]
lemma relaxationOp_apply {α : Type*} (lam : ℝ) (eqMap : (α → ℝ) → α → ℝ) (f : α → ℝ) (v : α) :
    relaxationOp lam eqMap f v = lam * (eqMap f v - f v) := rfl

/-- `relaxationOp` vanishes pointwise at every fixed point $E[f] = f$. -/
lemma relaxationOp_eq_zero_of_fixed {α : Type*} (lam : ℝ) (eqMap : (α → ℝ) → α → ℝ) {f : α → ℝ}
    (hf : eqMap f = f) (v : α) :
    relaxationOp lam eqMap f v = 0 := by
  simp [relaxationOp, hf]

/-! ### Section 2: Semiconductor Linear Boltzmann Operator in Diffusive Scaling -/

/-- One-dimensional normalized standard Maxwellian $M(v) = (2\pi)^{-1/2} \exp(-v^2 / 2)$. -/
noncomputable def stdMaxwellian1D (v : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v ^ 2) / 2)

/-- Unfolding identity for `stdMaxwellian1D`. -/
theorem stdMaxwellian1D_def (v : ℝ) :
    stdMaxwellian1D v = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v ^ 2) / 2) := rfl

@[simp, grind =]
lemma stdMaxwellian1D_apply (v : ℝ) :
    stdMaxwellian1D v = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v ^ 2) / 2) := rfl

/-- Multi-dimensional normalized standard Maxwellian
$M(v) = (2\pi)^{-d_v / 2} \exp(-\lVert v \rVert^2 / 2)$ on `VelSpace d_v`. -/
noncomputable def stdMaxwellian (d_v : ℕ) (v : VelSpace d_v) : ℝ :=
  (2 * Real.pi) ^ (-(d_v : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2)

/-- Unfolding identity for `stdMaxwellian`. -/
theorem stdMaxwellian_def (d_v : ℕ) (v : VelSpace d_v) :
    stdMaxwellian d_v v = (2 * Real.pi) ^ (-(d_v : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2) := rfl

@[simp, grind =]
lemma stdMaxwellian_apply (d_v : ℕ) (v : VelSpace d_v) :
    stdMaxwellian d_v v = (2 * Real.pi) ^ (-(d_v : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2) := rfl

/-- Strict positivity of the one-dimensional standard Maxwellian. -/
theorem stdMaxwellian1D_pos (v : ℝ) : 0 < stdMaxwellian1D v := by
  unfold stdMaxwellian1D
  positivity

/-- Evenness $M(-v) = M(v)$ of the one-dimensional standard Maxwellian. -/
theorem stdMaxwellian1D_neg (v : ℝ) : stdMaxwellian1D (-v) = stdMaxwellian1D v := by
  simp [stdMaxwellian1D]

/-- Strict positivity of the $d_v$-dimensional standard Maxwellian. -/
theorem stdMaxwellian_pos (d_v : ℕ) (v : VelSpace d_v) : 0 < stdMaxwellian d_v v := by
  unfold stdMaxwellian
  positivity

/-- Evenness $M(-v) = M(v)$ of the $d_v$-dimensional standard Maxwellian. -/
theorem stdMaxwellian_neg (d_v : ℕ) (v : VelSpace d_v) :
    stdMaxwellian d_v (-v) = stdMaxwellian d_v v := by
  simp [stdMaxwellian]

/-- Integrability of `stdMaxwellian1D` over $\mathbb{R}$. -/
theorem integrable_stdMaxwellian1D : Integrable stdMaxwellian1D := by
  have h : Integrable (fun v : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * v ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  refine (h.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [stdMaxwellian1D]
  congr 2
  ring

/-- Unit normalization $\int_{\mathbb{R}} M(v) \, \mathrm{d}v = 1$ of `stdMaxwellian1D`. -/
theorem integral_stdMaxwellian1D : (∫ v : ℝ, stdMaxwellian1D v) = 1 := by
  have hrew : (fun v : ℝ ↦ stdMaxwellian1D v) =
      fun v : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
    ext v
    simp only [stdMaxwellian1D]
    congr 2
    ring
  rw [hrew, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
  have hpi : π / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

/-- Integrability of `stdMaxwellian d_v` over `VelSpace d_v`. -/
theorem integrable_stdMaxwellian (d_v : ℕ) : Integrable (stdMaxwellian d_v) := by
  refine (MeasureTheory.integrable_standardMaxwellian d_v).congr
    (Filter.Eventually.of_forall fun v ↦ ?_)
  simp [stdMaxwellian, MeasureTheory.standardMaxwellian_apply, MeasureTheory.globalMaxwellian_apply]

/-- One-dimensional macroscopic particle density
$\rho(f) = \int_{\mathbb{R}} f(v) \, \mathrm{d}v$. -/
noncomputable def macroDensity1D (f : ℝ → ℝ) : ℝ :=
  ∫ v, f v

/-- Unfolding identity for `macroDensity1D`. -/
theorem macroDensity1D_def (f : ℝ → ℝ) : macroDensity1D f = ∫ v, f v := rfl

@[simp, grind =]
lemma macroDensity1D_apply (f : ℝ → ℝ) : macroDensity1D f = ∫ v, f v := rfl

/-- One-dimensional collision frequency
$\mu(v) = \int_{\mathbb{R}} \sigma(v, w) M(w) \, \mathrm{d}w$. -/
noncomputable def collisionFreq1D (σ : ℝ → ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ w, σ v w * stdMaxwellian1D w

/-- Unfolding identity for `collisionFreq1D`. -/
theorem collisionFreq1D_def (σ : ℝ → ℝ → ℝ) (v : ℝ) :
    collisionFreq1D σ v = ∫ w, σ v w * stdMaxwellian1D w := rfl

@[simp, grind =]
lemma collisionFreq1D_apply (σ : ℝ → ℝ → ℝ) (v : ℝ) :
    collisionFreq1D σ v = ∫ w, σ v w * stdMaxwellian1D w := rfl

/-- One-dimensional anisotropic linear Boltzmann collision operator
$\mathcal{Q}_{\mathrm{LB}}(f)(v) = \int_{\mathbb{R}} \sigma(v, w) (M(v) f(w) - M(w) f(v)) \,
\mathrm{d}w$. -/
noncomputable def linearBoltzmannOp1D (σ : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ w, σ v w * (stdMaxwellian1D v * f w - stdMaxwellian1D w * f v)

/-- Unfolding identity for `linearBoltzmannOp1D`. -/
theorem linearBoltzmannOp1D_def (σ : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (v : ℝ) :
    linearBoltzmannOp1D σ f v =
      ∫ w, σ v w * (stdMaxwellian1D v * f w - stdMaxwellian1D w * f v) := rfl

@[simp, grind =]
lemma linearBoltzmannOp1D_apply (σ : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (v : ℝ) :
    linearBoltzmannOp1D σ f v =
      ∫ w, σ v w * (stdMaxwellian1D v * f w - stdMaxwellian1D w * f v) := rfl

/-- Multi-dimensional anisotropic linear Boltzmann collision operator on `VelSpace d_v`. -/
noncomputable def linearBoltzmannOp {d_v : ℕ} (σ : VelSpace d_v → VelSpace d_v → ℝ)
    (f : VelSpace d_v → ℝ) (v : VelSpace d_v) : ℝ :=
  ∫ w, σ v w * (stdMaxwellian d_v v * f w - stdMaxwellian d_v w * f v)

/-- Unfolding identity for `linearBoltzmannOp`. -/
theorem linearBoltzmannOp_def {d_v : ℕ} (σ : VelSpace d_v → VelSpace d_v → ℝ)
    (f : VelSpace d_v → ℝ) (v : VelSpace d_v) :
    linearBoltzmannOp σ f v =
      ∫ w, σ v w * (stdMaxwellian d_v v * f w - stdMaxwellian d_v w * f v) := rfl

@[simp, grind =]
lemma linearBoltzmannOp_apply {d_v : ℕ} (σ : VelSpace d_v → VelSpace d_v → ℝ)
    (f : VelSpace d_v → ℝ) (v : VelSpace d_v) :
    linearBoltzmannOp σ f v =
      ∫ w, σ v w * (stdMaxwellian d_v v * f w - stdMaxwellian d_v w * f v) := rfl

/-- Diffusive-scaling one-dimensional semiconductor Boltzmann advection operator
$\varepsilon \partial_t f + v \partial_x f + \partial_x \Phi \, \partial_v f$. -/
noncomputable def diffusiveSemiconductorLHS (ε : ℝ) (Φ : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) : ℝ :=
  ε * deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x +
    deriv (Φ t) x * deriv (f t x) v

/-- Unfolding identity for `diffusiveSemiconductorLHS`. -/
theorem diffusiveSemiconductorLHS_def (ε : ℝ) (Φ : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) :
    diffusiveSemiconductorLHS ε Φ f t x v =
      ε * deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x +
        deriv (Φ t) x * deriv (f t x) v := rfl

/-- Classical solution predicate for the diffusive-scaling semiconductor Boltzmann equation
$\varepsilon \partial_t f + v \partial_x f + \partial_x \Phi \, \partial_v f =
\varepsilon^{-1} \mathcal{Q}_{\mathrm{LB}}(f)$. -/
def IsDiffusiveSemiconductorSol (ε : ℝ) (Φ : ℝ → ℝ → ℝ) (σ : ℝ → ℝ → ℝ)
    (I Ω : Set ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  0 < ε ∧ ∀ t ∈ I, ∀ x ∈ Ω, ∀ v : ℝ,
    DifferentiableAt ℝ (fun s ↦ f s x v) t ∧
      DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
      DifferentiableAt ℝ (Φ t) x ∧
      DifferentiableAt ℝ (f t x) v ∧
      diffusiveSemiconductorLHS ε Φ f t x v = (1 / ε) * linearBoltzmannOp1D σ (f t x) v

/-- Semiconductor relaxation penalization operator
$P(g)(v) = \lambda (\rho(g) M(v) - g(v))$ with $\rho(g) = \int_{\mathbb{R}} g(w) \, \mathrm{d}w$. -/
noncomputable def semiPenalizationOp1D (lam : ℝ) (g : ℝ → ℝ) (v : ℝ) : ℝ :=
  lam * (macroDensity1D g * stdMaxwellian1D v - g v)

/-- Unfolding identity for `semiPenalizationOp1D`. -/
theorem semiPenalizationOp1D_def (lam : ℝ) (g : ℝ → ℝ) (v : ℝ) :
    semiPenalizationOp1D lam g v = lam * (macroDensity1D g * stdMaxwellian1D v - g v) := rfl

@[simp, grind =]
lemma semiPenalizationOp1D_apply (lam : ℝ) (g : ℝ → ℝ) (v : ℝ) :
    semiPenalizationOp1D lam g v = lam * (macroDensity1D g * stdMaxwellian1D v - g v) := rfl

/-- `semiPenalizationOp1D` is an instance of `relaxationOp` with equilibrium $\rho(g) M$. -/
theorem semiPenalizationOp1D_eq_relaxationOp (lam : ℝ) (g : ℝ → ℝ) (v : ℝ) :
    semiPenalizationOp1D lam g v =
      relaxationOp lam (fun h w ↦ macroDensity1D h * stdMaxwellian1D w) g v := rfl

/-- Mass conservation $\int_{\mathbb{R}} P(g)(v) \, \mathrm{d}v = 0$ of `semiPenalizationOp1D`. -/
theorem integral_semiPenalizationOp1D_eq_zero (lam : ℝ) {g : ℝ → ℝ} (hg : Integrable g) :
    (∫ v, semiPenalizationOp1D lam g v) = 0 := by
  simp only [semiPenalizationOp1D]
  rw [integral_const_mul, integral_sub (integrable_stdMaxwellian1D.const_mul (macroDensity1D g)) hg,
    integral_const_mul, integral_stdMaxwellian1D, mul_one, macroDensity1D, sub_self, mul_zero]

/-- Equilibrium vanishing $\mathcal{Q}_{\mathrm{LB}}(\rho M) = 0$ in one velocity dimension. -/
theorem linearBoltzmannOp1D_mul_stdMaxwellian1D (σ : ℝ → ℝ → ℝ) (ρ v : ℝ) :
    linearBoltzmannOp1D σ (fun w ↦ ρ * stdMaxwellian1D w) v = 0 := by
  simp only [linearBoltzmannOp1D]
  have hzero : (fun w : ℝ ↦
      σ v w * (stdMaxwellian1D v * (ρ * stdMaxwellian1D w) -
        stdMaxwellian1D w * (ρ * stdMaxwellian1D v))) = fun _ ↦ 0 := by
    ext w
    ring
  rw [hzero, integral_zero]

/-- Equilibrium vanishing $\mathcal{Q}_{\mathrm{LB}}(\rho M) = 0$ in dimension $d_v$. -/
theorem linearBoltzmannOp_mul_stdMaxwellian {d_v : ℕ} (σ : VelSpace d_v → VelSpace d_v → ℝ)
    (ρ : ℝ) (v : VelSpace d_v) :
    linearBoltzmannOp σ (fun w ↦ ρ * stdMaxwellian d_v w) v = 0 := by
  simp only [linearBoltzmannOp]
  have hzero : (fun w : VelSpace d_v ↦
      σ v w * (stdMaxwellian d_v v * (ρ * stdMaxwellian d_v w) -
        stdMaxwellian d_v w * (ρ * stdMaxwellian d_v v))) = fun _ ↦ 0 := by
    ext w
    ring
  rw [hzero, integral_zero]

/-- Homogeneity $\mathcal{Q}_{\mathrm{LB}}(c f) = c \mathcal{Q}_{\mathrm{LB}}(f)$ of
`linearBoltzmannOp1D`. -/
theorem linearBoltzmannOp1D_smul (σ : ℝ → ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    linearBoltzmannOp1D σ (fun w ↦ c * f w) v = c * linearBoltzmannOp1D σ f v := by
  simp only [linearBoltzmannOp1D]
  rw [← integral_const_mul]
  congr 1
  ext w
  ring

/-- Additivity $\mathcal{Q}_{\mathrm{LB}}(f + g)(v) = \mathcal{Q}_{\mathrm{LB}}(f)(v) +
\mathcal{Q}_{\mathrm{LB}}(g)(v)$ under pointwise kernel integrability. -/
theorem linearBoltzmannOp1D_add (σ : ℝ → ℝ → ℝ) {f g : ℝ → ℝ} {v : ℝ}
    (hf : Integrable (fun w ↦ σ v w * (stdMaxwellian1D v * f w - stdMaxwellian1D w * f v)))
    (hg : Integrable (fun w ↦ σ v w * (stdMaxwellian1D v * g w - stdMaxwellian1D w * g v))) :
    linearBoltzmannOp1D σ (fun w ↦ f w + g w) v =
      linearBoltzmannOp1D σ f v + linearBoltzmannOp1D σ g v := by
  simp only [linearBoltzmannOp1D]
  rw [← integral_add hf hg]
  congr 1
  ext w
  ring

/-- Mass conservation $\int_{\mathbb{R}} \mathcal{Q}_{\mathrm{LB}}(f)(v) \, \mathrm{d}v = 0$ for a
symmetric collision cross-section $\sigma(v, w) = \sigma(w, v)$ under joint integrability on
$\mathbb{R}^2$. -/
theorem integral_linearBoltzmannOp1D_eq_zero {σ : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hσ_symm : ∀ v w, σ v w = σ w v)
    (hint : Integrable (fun p : ℝ × ℝ ↦
      σ p.1 p.2 * (stdMaxwellian1D p.1 * f p.2 - stdMaxwellian1D p.2 * f p.1))) :
    (∫ v, linearBoltzmannOp1D σ f v) = 0 := by
  let K : ℝ × ℝ → ℝ := fun p ↦
    σ p.1 p.2 * (stdMaxwellian1D p.1 * f p.2 - stdMaxwellian1D p.2 * f p.1)
  have hint' : Integrable K ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rwa [← Measure.volume_eq_prod]
  have hI : (∫ v, linearBoltzmannOp1D σ f v) = ∫ p : ℝ × ℝ, K p := by
    rw [Measure.volume_eq_prod, integral_prod K hint']
    rfl
  have hswap : (∫ p : ℝ × ℝ, K p) = ∫ p : ℝ × ℝ, K p.swap :=
    (integral_prod_swap K).symm
  have hneg : (fun p : ℝ × ℝ ↦ K p.swap) = fun p : ℝ × ℝ ↦ -K p := by
    ext ⟨v, w⟩
    simp only [K, Prod.swap_prod_mk, hσ_symm w v]
    ring
  rw [hneg, integral_neg] at hswap
  linarith

/-- Weighted $L^2(M^{-1})$ dissipation inequality
$\int_{\mathbb{R}} \mathcal{Q}_{\mathrm{LB}}(f)(v) \frac{f(v)}{M(v)} \, \mathrm{d}v \le 0$ for any
non-negative symmetric collision cross-section $\sigma$. -/
theorem integral_linearBoltzmannOp1D_mul_div_nonpos {σ : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hσ_nonneg : ∀ v w, 0 ≤ σ v w) (hσ_symm : ∀ v w, σ v w = σ w v)
    (hint : Integrable (fun p : ℝ × ℝ ↦
      σ p.1 p.2 * (stdMaxwellian1D p.1 * f p.2 - stdMaxwellian1D p.2 * f p.1) *
        (f p.1 / stdMaxwellian1D p.1))) :
    (∫ v, linearBoltzmannOp1D σ f v * (f v / stdMaxwellian1D v)) ≤ 0 := by
  let H : ℝ × ℝ → ℝ := fun p ↦
    σ p.1 p.2 * (stdMaxwellian1D p.1 * f p.2 - stdMaxwellian1D p.2 * f p.1) *
      (f p.1 / stdMaxwellian1D p.1)
  have hint' : Integrable H ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rwa [← Measure.volume_eq_prod]
  have hI : (∫ v, linearBoltzmannOp1D σ f v * (f v / stdMaxwellian1D v)) = ∫ p : ℝ × ℝ, H p := by
    have hmul : ∀ v : ℝ, linearBoltzmannOp1D σ f v * (f v / stdMaxwellian1D v) =
        ∫ w, H (v, w) := fun v ↦ by
      simp only [linearBoltzmannOp1D, H, ← integral_mul_const]
    simp_rw [hmul]
    rw [Measure.volume_eq_prod, integral_prod H hint']
  have hswap_int : Integrable (fun p : ℝ × ℝ ↦ H p.swap) := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap.integrable_comp hint'.aestronglyMeasurable |>.mpr hint'
  have hswap : (∫ p : ℝ × ℝ, H p.swap) = ∫ p : ℝ × ℝ, H p := integral_prod_swap H
  have hsum_nonpos : (∫ p : ℝ × ℝ, (H p + H p.swap)) ≤ 0 := by
    refine integral_nonpos fun ⟨v, w⟩ ↦ ?_
    change H (v, w) + H (w, v) ≤ 0
    have hMv : 0 < stdMaxwellian1D v := stdMaxwellian1D_pos v
    have hMw : 0 < stdMaxwellian1D w := stdMaxwellian1D_pos w
    have hid : H (v, w) + H (w, v) =
        -(σ v w * stdMaxwellian1D v * stdMaxwellian1D w *
          (f v / stdMaxwellian1D v - f w / stdMaxwellian1D w) ^ 2) := by
      simp only [H, hσ_symm w v]
      field_simp [hMv.ne', hMw.ne']
      ring
    rw [hid, neg_nonpos]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (hσ_nonneg v w) hMv.le) hMw.le)
      (sq_nonneg _)
  rw [integral_add hint hswap_int, hswap] at hsum_nonpos
  linarith

/-! ### Section 3: Nonlinear Boltzmann Operator and Continuous Local Maxwellian -/

/-- First elastic post-collision velocity
$v' = \frac{1}{2}(v + v_*) + \frac{1}{2} \lVert v - v_* \rVert \sigma$ in
$\sigma$-representation. -/
noncomputable def postVel {d_v : ℕ} (v vStar σ : VelSpace d_v) : VelSpace d_v :=
  (1 / 2 : ℝ) • (v + vStar) + (‖v - vStar‖ / 2) • σ

/-- Unfolding identity for `postVel`. -/
theorem postVel_def {d_v : ℕ} (v vStar σ : VelSpace d_v) :
    postVel v vStar σ = (1 / 2 : ℝ) • (v + vStar) + (‖v - vStar‖ / 2) • σ := rfl

@[simp, grind =]
lemma postVel_apply {d_v : ℕ} (v vStar σ : VelSpace d_v) :
    postVel v vStar σ = (1 / 2 : ℝ) • (v + vStar) + (‖v - vStar‖ / 2) • σ := rfl

/-- Second elastic post-collision velocity
$v_*' = \frac{1}{2}(v + v_*) - \frac{1}{2} \lVert v - v_* \rVert \sigma$ in
$\sigma$-representation. -/
noncomputable def postVelStar {d_v : ℕ} (v vStar σ : VelSpace d_v) : VelSpace d_v :=
  (1 / 2 : ℝ) • (v + vStar) - (‖v - vStar‖ / 2) • σ

/-- Unfolding identity for `postVelStar`. -/
theorem postVelStar_def {d_v : ℕ} (v vStar σ : VelSpace d_v) :
    postVelStar v vStar σ = (1 / 2 : ℝ) • (v + vStar) - (‖v - vStar‖ / 2) • σ := rfl

@[simp, grind =]
lemma postVelStar_apply {d_v : ℕ} (v vStar σ : VelSpace d_v) :
    postVelStar v vStar σ = (1 / 2 : ℝ) • (v + vStar) - (‖v - vStar‖ / 2) • σ := rfl

/-- Microscopic momentum conservation $v' + v_*' = v + v_*$ in $\sigma$-representation. -/
theorem postVel_add_postVelStar {d_v : ℕ} (v vStar σ : VelSpace d_v) :
    postVel v vStar σ + postVelStar v vStar σ = v + vStar := by
  ext c
  simp only [postVel, postVelStar, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Preservation of relative speed $\lVert v' - v_*' \rVert = \lVert v - v_* \rVert$ for unit
scattering direction $\lVert \sigma \rVert = 1$. -/
theorem norm_postVel_sub_postVelStar {d_v : ℕ} {v vStar σ : VelSpace d_v} (hσ : ‖σ‖ = 1) :
    ‖postVel v vStar σ - postVelStar v vStar σ‖ = ‖v - vStar‖ := by
  have hsub : postVel v vStar σ - postVelStar v vStar σ = ‖v - vStar‖ • σ := by
    ext c
    simp only [postVel, postVelStar, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hσ, mul_one]

/-- Microscopic kinetic energy conservation $\lVert v' \rVert^2 + \lVert v_*' \rVert^2 =
\lVert v \rVert^2 + \lVert v_* \rVert^2$ for unit scattering direction
$\lVert \sigma \rVert = 1$. -/
theorem norm_postVel_sq_add_sq {d_v : ℕ} {v vStar σ : VelSpace d_v} (hσ : ‖σ‖ = 1) :
    ‖postVel v vStar σ‖ ^ 2 + ‖postVelStar v vStar σ‖ ^ 2 = ‖v‖ ^ 2 + ‖vStar‖ ^ 2 := by
  have hpara : ∀ x y : VelSpace d_v, 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) = ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 :=
    fun x y ↦ by rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have h1 := hpara (postVel v vStar σ) (postVelStar v vStar σ)
  rw [postVel_add_postVelStar, norm_postVel_sub_postVelStar hσ] at h1
  linarith [hpara v vStar]

/-- Cosine of the scattering deflection angle
$\cos \theta = \langle \sigma, v - v_* \rangle / \lVert v - v_* \rVert$. -/
noncomputable def scatteringCos {d_v : ℕ} (v vStar σ : VelSpace d_v) : ℝ :=
  inner ℝ σ (v - vStar) / ‖v - vStar‖

/-- Unfolding identity for `scatteringCos`. -/
theorem scatteringCos_def {d_v : ℕ} (v vStar σ : VelSpace d_v) :
    scatteringCos v vStar σ = inner ℝ σ (v - vStar) / ‖v - vStar‖ := rfl

@[simp, grind =]
lemma scatteringCos_apply {d_v : ℕ} (v vStar σ : VelSpace d_v) :
    scatteringCos v vStar σ = inner ℝ σ (v - vStar) / ‖v - vStar‖ := rfl

/-- Bilinear nonlinear Boltzmann collision operator
$\mathcal{Q}_{\mathrm{NB}}(f, g)(v) = \int_{\mathbb{R}^{d_v}} \int_{\mathbb{S}^{d_v - 1}}
B(\lVert v - v_* \rVert, \cos \theta) (f(v') g(v_*') - f(v) g(v_*)) \, \mathrm{d}\sigma \,
\mathrm{d}v_*$ integrated against `MeasureTheory.sphereSurfaceMeasure`. -/
noncomputable def nonlinearBoltzmannOp {d_v : ℕ} (B : ℝ → ℝ → ℝ)
    (f g : VelSpace d_v → ℝ) (v : VelSpace d_v) : ℝ :=
  ∫ vStar : VelSpace d_v, ∫ σ : VelSpace d_v,
    B ‖v - vStar‖ (scatteringCos v vStar σ) *
      (f (postVel v vStar σ) * g (postVelStar v vStar σ) - f v * g vStar)
      ∂MeasureTheory.sphereSurfaceMeasure d_v

/-- Unfolding identity for `nonlinearBoltzmannOp`. -/
theorem nonlinearBoltzmannOp_def {d_v : ℕ} (B : ℝ → ℝ → ℝ)
    (f g : VelSpace d_v → ℝ) (v : VelSpace d_v) :
    nonlinearBoltzmannOp B f g v =
      ∫ vStar : VelSpace d_v, ∫ σ : VelSpace d_v,
        B ‖v - vStar‖ (scatteringCos v vStar σ) *
          (f (postVel v vStar σ) * g (postVelStar v vStar σ) - f v * g vStar)
          ∂MeasureTheory.sphereSurfaceMeasure d_v := rfl

/-- Nonlinear Boltzmann collisional loss operator
$\mathcal{Q}^-_{\mathrm{NB}}(f, g)(v) = f(v) \int_{\mathbb{R}^{d_v}} \int_{\mathbb{S}^{d_v - 1}}
B(\lVert v - v_* \rVert, \cos \theta) g(v_*) \, \mathrm{d}\sigma \, \mathrm{d}v_*$. -/
noncomputable def nonlinearBoltzmannLossOp {d_v : ℕ} (B : ℝ → ℝ → ℝ)
    (f g : VelSpace d_v → ℝ) (v : VelSpace d_v) : ℝ :=
  f v * ∫ vStar : VelSpace d_v, ∫ σ : VelSpace d_v,
    B ‖v - vStar‖ (scatteringCos v vStar σ) * g vStar
      ∂MeasureTheory.sphereSurfaceMeasure d_v

/-- Unfolding identity for `nonlinearBoltzmannLossOp`. -/
theorem nonlinearBoltzmannLossOp_def {d_v : ℕ} (B : ℝ → ℝ → ℝ)
    (f g : VelSpace d_v → ℝ) (v : VelSpace d_v) :
    nonlinearBoltzmannLossOp B f g v =
      f v * ∫ vStar : VelSpace d_v, ∫ σ : VelSpace d_v,
        B ‖v - vStar‖ (scatteringCos v vStar σ) * g vStar
          ∂MeasureTheory.sphereSurfaceMeasure d_v := rfl

/-- Free-transport left-hand side $\partial_t f(t, x, v) + \langle v, \nabla_x f(t, x, v)\rangle$
of the force-free nonlinear Boltzmann equation. -/
noncomputable def nonlinearBoltzmannLHS {d : ℕ} (f : ℝ → PosSpace d → VelSpace d → ℝ)
    (t : ℝ) (x : PosSpace d) (v : VelSpace d) : ℝ :=
  deriv (fun s ↦ f s x v) t + inner ℝ v (gradient (fun y ↦ f t y v) x)

/-- Classical solution predicate for the scaled nonlinear Boltzmann equation
$\partial_t f + \langle v, \nabla_x f\rangle = \varepsilon^{-1} \mathcal{Q}_{\mathrm{NB}}(f, f)$. -/
def IsNonlinearBoltzmannSol {d : ℕ} (ε : ℝ) (B : ℝ → ℝ → ℝ)
    (I : Set ℝ) (Ω : Set (PosSpace d)) (f : ℝ → PosSpace d → VelSpace d → ℝ) : Prop :=
  0 < ε ∧ ∀ t ∈ I, ∀ x ∈ Ω, ∀ v : VelSpace d,
    DifferentiableAt ℝ (fun s ↦ f s x v) t ∧
      DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
      nonlinearBoltzmannLHS f t x v = (1 / ε) * nonlinearBoltzmannOp B (f t x) (f t x) v

/-- Macroscopic particle density $\rho(f) = \int_{\mathbb{R}^{d_v}} f(v) \, \mathrm{d}v$. -/
noncomputable def velDensity {d_v : ℕ} (f : VelSpace d_v → ℝ) : ℝ :=
  ∫ v, f v

/-- Unfolding identity for `velDensity`. -/
theorem velDensity_def {d_v : ℕ} (f : VelSpace d_v → ℝ) : velDensity f = ∫ v, f v := rfl

@[simp, grind =]
lemma velDensity_apply {d_v : ℕ} (f : VelSpace d_v → ℝ) : velDensity f = ∫ v, f v := rfl

/-- Macroscopic bulk velocity
$u(f) = \rho(f)^{-1} \int_{\mathbb{R}^{d_v}} f(v) v \, \mathrm{d}v$. -/
noncomputable def bulkVelocity {d_v : ℕ} (f : VelSpace d_v → ℝ) : VelSpace d_v :=
  (velDensity f)⁻¹ • ∫ v, f v • v

/-- Unfolding identity for `bulkVelocity`. -/
theorem bulkVelocity_def {d_v : ℕ} (f : VelSpace d_v → ℝ) :
    bulkVelocity f = (velDensity f)⁻¹ • ∫ v, f v • v := rfl

@[simp, grind =]
lemma bulkVelocity_apply {d_v : ℕ} (f : VelSpace d_v → ℝ) :
    bulkVelocity f = (velDensity f)⁻¹ • ∫ v, f v • v := rfl

/-- Two-dimensional kinetic temperature
$T(f) = (2 \rho(f))^{-1} \int_{\mathbb{R}^2} \lVert v - u(f) \rVert^2 f(v) \, \mathrm{d}v$. -/
noncomputable def kineticTemp2D (f : VelSpace 2 → ℝ) : ℝ :=
  (2 * velDensity f)⁻¹ * ∫ v, ‖v - bulkVelocity f‖ ^ 2 * f v

/-- Unfolding identity for `kineticTemp2D`. -/
theorem kineticTemp2D_def (f : VelSpace 2 → ℝ) :
    kineticTemp2D f = (2 * velDensity f)⁻¹ * ∫ v, ‖v - bulkVelocity f‖ ^ 2 * f v := rfl

@[simp, grind =]
lemma kineticTemp2D_apply (f : VelSpace 2 → ℝ) :
    kineticTemp2D f = (2 * velDensity f)⁻¹ * ∫ v, ‖v - bulkVelocity f‖ ^ 2 * f v := rfl

/-- General $d_v$-dimensional kinetic temperature
$T(f) = (d_v \rho(f))^{-1} \int_{\mathbb{R}^{d_v}} \lVert v - u(f) \rVert^2 f(v) \, \mathrm{d}v$. -/
noncomputable def kineticTemp {d_v : ℕ} (f : VelSpace d_v → ℝ) : ℝ :=
  ((d_v : ℝ) * velDensity f)⁻¹ * ∫ v, ‖v - bulkVelocity f‖ ^ 2 * f v

/-- Unfolding identity for `kineticTemp`. -/
theorem kineticTemp_def {d_v : ℕ} (f : VelSpace d_v → ℝ) :
    kineticTemp f = ((d_v : ℝ) * velDensity f)⁻¹ * ∫ v, ‖v - bulkVelocity f‖ ^ 2 * f v := rfl

/-- `kineticTemp` specializes at $d_v = 2$ to `kineticTemp2D`. -/
@[simp]
theorem kineticTemp_two_eq_kineticTemp2D (f : VelSpace 2 → ℝ) :
    kineticTemp f = kineticTemp2D f := by
  simp [kineticTemp, kineticTemp2D]

/-- Two-dimensional Maxwellian velocity profile
$M_{\rho, u, T}(v) = \frac{\rho}{2 \pi T} \exp(-\lVert v - u \rVert^2 / (2 T))$. -/
noncomputable def maxwellianProfile2D (ρ : ℝ) (u : VelSpace 2) (T : ℝ) (v : VelSpace 2) : ℝ :=
  (ρ / (2 * Real.pi * T)) * Real.exp (-‖v - u‖ ^ 2 / (2 * T))

/-- Unfolding identity for `maxwellianProfile2D`. -/
theorem maxwellianProfile2D_def (ρ : ℝ) (u : VelSpace 2) (T : ℝ) (v : VelSpace 2) :
    maxwellianProfile2D ρ u T v =
      (ρ / (2 * Real.pi * T)) * Real.exp (-‖v - u‖ ^ 2 / (2 * T)) := rfl

@[simp, grind =]
lemma maxwellianProfile2D_apply (ρ : ℝ) (u : VelSpace 2) (T : ℝ) (v : VelSpace 2) :
    maxwellianProfile2D ρ u T v =
      (ρ / (2 * Real.pi * T)) * Real.exp (-‖v - u‖ ^ 2 / (2 * T)) := rfl

/-- Two-dimensional local Maxwellian equilibrium $M(f) = M_{\rho(f), u(f), T(f)}$ sharing the
macroscopic moments of $f$. -/
noncomputable def localMaxwellian2D (f : VelSpace 2 → ℝ) : VelSpace 2 → ℝ :=
  maxwellianProfile2D (velDensity f) (bulkVelocity f) (kineticTemp2D f)

/-- Unfolding identity for `localMaxwellian2D`. -/
theorem localMaxwellian2D_def (f : VelSpace 2 → ℝ) :
    localMaxwellian2D f =
      maxwellianProfile2D (velDensity f) (bulkVelocity f) (kineticTemp2D f) := rfl

@[simp, grind =]
lemma localMaxwellian2D_apply (f : VelSpace 2 → ℝ) (v : VelSpace 2) :
    localMaxwellian2D f v =
      maxwellianProfile2D (velDensity f) (bulkVelocity f) (kineticTemp2D f) v := rfl

/-- Two-dimensional Bhatnagar–Gross–Krook (BGK) relaxation operator
$P(f)(v) = \lambda (M(f)(v) - f(v))$. -/
noncomputable def bgkOp2D (lam : ℝ) (f : VelSpace 2 → ℝ) (v : VelSpace 2) : ℝ :=
  relaxationOp lam localMaxwellian2D f v

/-- Strict positivity of `maxwellianProfile2D` for $\rho > 0$ and $T > 0$. -/
theorem maxwellianProfile2D_pos {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u v : VelSpace 2) :
    0 < maxwellianProfile2D ρ u T v := by
  unfold maxwellianProfile2D
  positivity

private lemma volume_real_unitBall_velSpace2 :
    (volume : Measure (VelSpace 2)).real (Metric.ball 0 1) = Real.pi := by
  simp [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_ofReal Real.pi_nonneg]

private lemma integral_exp_neg_norm_sq_div_two_mul_velSpace2 {T : ℝ} (hT : 0 < T) :
    (∫ v : VelSpace 2, Real.exp (-‖v‖ ^ 2 / (2 * T))) = 2 * Real.pi * T := by
  have hb : 0 < 1 / (2 * T) := by positivity
  rw [MeasureTheory.integral_fun_norm_addHaar (volume : Measure (VelSpace 2))
    (fun r : ℝ ↦ Real.exp (-r ^ 2 / (2 * T)))]
  rw [finrank_euclideanSpace_fin, volume_real_unitBall_velSpace2]
  have hrew : ∀ y ∈ Set.Ioi (0 : ℝ),
      y ^ (2 - 1) • Real.exp (-y ^ 2 / (2 * T)) =
        y ^ (1 : ℝ) * Real.exp (-(1 / (2 * T)) * y ^ (2 : ℝ)) := by
    intro y _
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, smul_eq_mul, Real.rpow_one, Real.rpow_two]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrew,
    integral_rpow_mul_exp_neg_mul_rpow zero_lt_two (by norm_num : (-1 : ℝ) < 1) hb]
  have hexp : -((1 : ℝ) + 1) / 2 = -1 := by norm_num
  have hg1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [hexp, hg1, Real.Gamma_one, Real.rpow_neg_one, one_div, inv_inv, nsmul_eq_mul, smul_eq_mul]
  ring

private lemma integral_norm_sq_mul_exp_velSpace2 {T : ℝ} (hT : 0 < T) :
    (∫ v : VelSpace 2, ‖v‖ ^ 2 * Real.exp (-‖v‖ ^ 2 / (2 * T))) = 4 * Real.pi * T ^ 2 := by
  have hb : 0 < 1 / (2 * T) := by positivity
  rw [MeasureTheory.integral_fun_norm_addHaar (volume : Measure (VelSpace 2))
    (fun r : ℝ ↦ r ^ 2 * Real.exp (-r ^ 2 / (2 * T)))]
  rw [finrank_euclideanSpace_fin, volume_real_unitBall_velSpace2]
  have hrew : ∀ y ∈ Set.Ioi (0 : ℝ),
      y ^ (2 - 1) • (y ^ 2 * Real.exp (-y ^ 2 / (2 * T))) =
        y ^ (3 : ℝ) * Real.exp (-(1 / (2 * T)) * y ^ (2 : ℝ)) := by
    intro y _
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, smul_eq_mul, ← mul_assoc,
      show y * y ^ 2 = y ^ (3 : ℕ) by ring, ← Real.rpow_natCast y 3, Nat.cast_ofNat, Real.rpow_two]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrew,
    integral_rpow_mul_exp_neg_mul_rpow zero_lt_two (by norm_num : (-1 : ℝ) < 3) hb]
  have hexp : -((3 : ℝ) + 1) / 2 = -2 := by norm_num
  have hg2 : ((3 : ℝ) + 1) / 2 = 2 := by norm_num
  have hgam2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [hexp, hg2, hgam2, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hb.le,
    Real.rpow_natCast, one_div, inv_pow, inv_inv, nsmul_eq_mul, smul_eq_mul]
  ring

private lemma integrable_exp_velSpace2 {T : ℝ} (hT : 0 < T) :
    Integrable (fun v : VelSpace 2 ↦ Real.exp (-‖v‖ ^ 2 / (2 * T))) := by
  have hb : 0 < 1 / (2 * T) := by positivity
  rw [MeasureTheory.integrable_fun_norm_addHaar (volume : Measure (VelSpace 2))
    (f := fun r : ℝ ↦ Real.exp (-r ^ 2 / (2 * T))), finrank_euclideanSpace_fin]
  refine (integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 1) (by norm_num)).congr_fun
    (fun y _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_one, show (2 - 1 : ℕ) = 1 from rfl, pow_one, smul_eq_mul]
  congr 2
  ring

private lemma integrable_norm_mul_exp_velSpace2 {T : ℝ} (hT : 0 < T) :
    Integrable (fun v : VelSpace 2 ↦ ‖v‖ * Real.exp (-‖v‖ ^ 2 / (2 * T))) := by
  have hb : 0 < 1 / (2 * T) := by positivity
  rw [MeasureTheory.integrable_fun_norm_addHaar (volume : Measure (VelSpace 2))
    (f := fun r : ℝ ↦ r * Real.exp (-r ^ 2 / (2 * T))), finrank_euclideanSpace_fin]
  refine (integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).congr_fun
    (fun y _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_two, show (2 - 1 : ℕ) = 1 from rfl, pow_one, smul_eq_mul, ← mul_assoc, ← sq]
  congr 2
  ring

private lemma integrable_norm_sq_mul_exp_velSpace2 {T : ℝ} (hT : 0 < T) :
    Integrable (fun v : VelSpace 2 ↦ ‖v‖ ^ 2 * Real.exp (-‖v‖ ^ 2 / (2 * T))) := by
  have hb : 0 < 1 / (2 * T) := by positivity
  rw [MeasureTheory.integrable_fun_norm_addHaar (volume : Measure (VelSpace 2))
    (f := fun r : ℝ ↦ r ^ 2 * Real.exp (-r ^ 2 / (2 * T))), finrank_euclideanSpace_fin]
  refine (integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 3) (by norm_num)).congr_fun
    (fun y _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (2 - 1 : ℕ) = 1 from rfl, pow_one, smul_eq_mul, ← mul_assoc,
    show y * y ^ 2 = y ^ (3 : ℕ) by ring]
  congr 2
  ring

private lemma integrable_smul_exp_velSpace2 {T : ℝ} (hT : 0 < T) :
    Integrable (fun v : VelSpace 2 ↦ Real.exp (-‖v‖ ^ 2 / (2 * T)) • v) := by
  refine (integrable_norm_mul_exp_velSpace2 hT).mono' ?_ (Filter.Eventually.of_forall fun v ↦ ?_)
  · exact ((continuous_norm.pow 2).neg.div_const (2 * T)).rexp.smul continuous_id
      |>.aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]

private lemma integral_smul_exp_velSpace2 (T : ℝ) :
    (∫ v : VelSpace 2, Real.exp (-‖v‖ ^ 2 / (2 * T)) • v) = 0 := by
  let F : VelSpace 2 → VelSpace 2 := fun v ↦ Real.exp (-‖v‖ ^ 2 / (2 * T)) • v
  have hneg := integral_neg_eq_self F (volume : Measure (VelSpace 2))
  have hodd : (fun v : VelSpace 2 ↦ F (-v)) = fun v : VelSpace 2 ↦ -F v := by
    ext v c
    simp [F]
  rw [hodd, integral_neg] at hneg
  ext c
  have hc := congr_arg (fun w : VelSpace 2 ↦ w c) hneg
  simp only [PiLp.neg_apply, PiLp.zero_apply] at hc ⊢
  linarith

/-- Integrability of `maxwellianProfile2D ρ u T` over `VelSpace 2` for $T > 0$. -/
theorem integrable_maxwellianProfile2D (ρ : ℝ) (u : VelSpace 2) {T : ℝ} (hT : 0 < T) :
    Integrable (maxwellianProfile2D ρ u T) := by
  have h0 : Integrable (fun v : VelSpace 2 ↦
      (ρ / (2 * Real.pi * T)) * Real.exp (-‖v‖ ^ 2 / (2 * T))) :=
    (integrable_exp_velSpace2 hT).const_mul _
  refine (h0.comp_add_right (-u)).congr (Filter.Eventually.of_forall fun v ↦ ?_)
  simp [maxwellianProfile2D, sub_eq_add_neg]

/-- Exact density reproduction $\rho(M_{\rho, u, T}) = \rho$ for $T > 0$. -/
theorem velDensity_maxwellianProfile2D {ρ T : ℝ} (hT : 0 < T) (u : VelSpace 2) :
    velDensity (maxwellianProfile2D ρ u T) = ρ := by
  simp only [velDensity, maxwellianProfile2D]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure (VelSpace 2)))
    (fun v : VelSpace 2 ↦ (ρ / (2 * Real.pi * T)) * Real.exp (-‖v - u‖ ^ 2 / (2 * T))) u
  simp only [add_sub_cancel_right] at hshift
  rw [← hshift, integral_const_mul, integral_exp_neg_norm_sq_div_two_mul_velSpace2 hT]
  have hden : 2 * Real.pi * T ≠ 0 := by positivity
  exact div_mul_cancel₀ ρ hden

/-- Exact bulk-velocity reproduction $u(M_{\rho, u, T}) = u$ for $\rho > 0$ and $T > 0$. -/
theorem bulkVelocity_maxwellianProfile2D {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u : VelSpace 2) :
    bulkVelocity (maxwellianProfile2D ρ u T) = u := by
  rw [bulkVelocity_def, velDensity_maxwellianProfile2D hT u]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure (VelSpace 2)))
    (fun v : VelSpace 2 ↦ maxwellianProfile2D ρ u T v • v) u
  let g₁ : VelSpace 2 → VelSpace 2 := fun v ↦
    (ρ / (2 * Real.pi * T)) • (Real.exp (-‖v‖ ^ 2 / (2 * T)) • v)
  let g₂ : VelSpace 2 → VelSpace 2 := fun v ↦
    ((ρ / (2 * Real.pi * T)) * Real.exp (-‖v‖ ^ 2 / (2 * T))) • u
  have hrew : (fun v : VelSpace 2 ↦ maxwellianProfile2D ρ u T (v + u) • (v + u)) =
      fun v ↦ g₁ v + g₂ v := by
    ext v c
    simp only [maxwellianProfile2D, add_sub_cancel_right, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, g₁, g₂]
    ring
  have hg₁ : Integrable g₁ := (integrable_smul_exp_velSpace2 hT).smul (ρ / (2 * Real.pi * T))
  have hg₂ : Integrable g₂ := ((integrable_exp_velSpace2 hT).const_mul _).smul_const u
  rw [← hshift, hrew, integral_add hg₁ hg₂]
  simp only [g₁, g₂, integral_smul, integral_smul_exp_velSpace2 T, smul_zero, zero_add,
    integral_smul_const, integral_const_mul, integral_exp_neg_norm_sq_div_two_mul_velSpace2 hT]
  have hden : 2 * Real.pi * T ≠ 0 := by positivity
  rw [div_mul_cancel₀ ρ hden, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]

/-- Exact temperature reproduction $T(M_{\rho, u, T}) = T$ for $\rho > 0$ and $T > 0$. -/
theorem kineticTemp2D_maxwellianProfile2D {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u : VelSpace 2) :
    kineticTemp2D (maxwellianProfile2D ρ u T) = T := by
  rw [kineticTemp2D_def, velDensity_maxwellianProfile2D hT u,
    bulkVelocity_maxwellianProfile2D hρ hT u]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure (VelSpace 2)))
    (fun v : VelSpace 2 ↦ ‖v - u‖ ^ 2 * maxwellianProfile2D ρ u T v) u
  have hrew : (fun v : VelSpace 2 ↦ ‖(v + u) - u‖ ^ 2 * maxwellianProfile2D ρ u T (v + u)) =
      fun v : VelSpace 2 ↦
        (ρ / (2 * Real.pi * T)) * (‖v‖ ^ 2 * Real.exp (-‖v‖ ^ 2 / (2 * T))) := by
    ext v
    simp only [maxwellianProfile2D, add_sub_cancel_right]
    ring
  rw [← hshift, hrew, integral_const_mul, integral_norm_sq_mul_exp_velSpace2 hT]
  field_simp [hρ.ne', hT.ne', Real.pi_ne_zero]
  ring

/-- Total kinetic energy identity
$\int_{\mathbb{R}^2} \frac{1}{2} \lVert v \rVert^2 M_{\rho, u, T}(v) \, \mathrm{d}v =
\frac{1}{2} \rho (\lVert u \rVert^2 + 2 T)$ for $T > 0$. -/
theorem integral_kineticEnergy_maxwellianProfile2D (ρ : ℝ) (u : VelSpace 2) {T : ℝ} (hT : 0 < T) :
    (∫ v : VelSpace 2, (1 / 2 : ℝ) * ‖v‖ ^ 2 * maxwellianProfile2D ρ u T v) =
      (1 / 2 : ℝ) * ρ * (‖u‖ ^ 2 + 2 * T) := by
  have hshift := integral_add_right_eq_self (μ := (volume : Measure (VelSpace 2)))
    (fun v : VelSpace 2 ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * maxwellianProfile2D ρ u T v) u
  let c := ρ / (2 * Real.pi * T)
  let g₁ : VelSpace 2 → ℝ := fun v ↦ (1 / 2 : ℝ) * c * (‖v‖ ^ 2 * Real.exp (-‖v‖ ^ 2 / (2 * T)))
  let g₂ : VelSpace 2 → ℝ := fun v ↦ ((1 / 2 : ℝ) * c * ‖u‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / (2 * T))
  let g₃ : VelSpace 2 → ℝ := fun v ↦ c * inner ℝ (Real.exp (-‖v‖ ^ 2 / (2 * T)) • v) u
  have hrew : (fun v : VelSpace 2 ↦
        (1 / 2 : ℝ) * ‖v + u‖ ^ 2 * maxwellianProfile2D ρ u T (v + u)) =
      fun v ↦ (g₁ v + g₂ v) + g₃ v := by
    ext v
    simp only [maxwellianProfile2D, add_sub_cancel_right, norm_add_sq_real, inner_smul_left,
      conj_trivial, c, g₁, g₂, g₃]
    ring
  have hi1 : Integrable g₁ := (integrable_norm_sq_mul_exp_velSpace2 hT).const_mul _
  have hi2 : Integrable g₂ := (integrable_exp_velSpace2 hT).const_mul _
  have hi3 : Integrable g₃ := by
    have hclm : Integrable (fun v : VelSpace 2 ↦
        (innerSL ℝ u) (Real.exp (-‖v‖ ^ 2 / (2 * T)) • v)) :=
      (innerSL ℝ u).integrable_comp (integrable_smul_exp_velSpace2 hT)
    simpa only [innerSL_apply_apply, real_inner_comm u, g₃] using hclm.const_mul c
  have hint_mid : (∫ v : VelSpace 2, inner ℝ (Real.exp (-‖v‖ ^ 2 / (2 * T)) • v) u) = 0 := by
    have hcomm := (innerSL ℝ u).integral_comp_comm (integrable_smul_exp_velSpace2 hT)
    simp only [innerSL_apply_apply, integral_smul_exp_velSpace2 T, inner_zero_right] at hcomm
    simpa only [real_inner_comm u] using hcomm
  have hadd12 : Integrable (fun v ↦ g₁ v + g₂ v) := hi1.add hi2
  rw [← hshift, hrew, integral_add hadd12 hi3, integral_add hi1 hi2]
  simp only [g₁, g₂, g₃, integral_const_mul, integral_norm_sq_mul_exp_velSpace2 hT,
    integral_exp_neg_norm_sq_div_two_mul_velSpace2 hT, hint_mid, mul_zero, add_zero, c]
  field_simp [hT.ne', Real.pi_ne_zero]
  ring

/-- Idempotence $M(M_{\rho, u, T}) = M_{\rho, u, T}$ of `localMaxwellian2D` for $\rho > 0$,
$T > 0$. -/
@[simp]
theorem localMaxwellian2D_maxwellianProfile2D {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (u : VelSpace 2) :
    localMaxwellian2D (maxwellianProfile2D ρ u T) = maxwellianProfile2D ρ u T := by
  rw [localMaxwellian2D_def, velDensity_maxwellianProfile2D hT u,
    bulkVelocity_maxwellianProfile2D hρ hT u, kineticTemp2D_maxwellianProfile2D hρ hT u]

/-- Pointwise detailed balance $M(v') M(v_*') = M(v) M(v_*)$ of `maxwellianProfile2D` under any
unit scattering vector $\lVert \sigma \rVert = 1$. -/
theorem maxwellianProfile2D_postVel_mul (ρ : ℝ) (u : VelSpace 2) (T : ℝ)
    {v vStar σ : VelSpace 2} (hσ : ‖σ‖ = 1) :
    maxwellianProfile2D ρ u T (postVel v vStar σ) *
        maxwellianProfile2D ρ u T (postVelStar v vStar σ) =
      maxwellianProfile2D ρ u T v * maxwellianProfile2D ρ u T vStar := by
  have hsub_diff : (v - u) - (vStar - u) = v - vStar := sub_sub_sub_cancel_right v vStar u
  have hpv : postVel v vStar σ - u = postVel (v - u) (vStar - u) σ := by
    ext c
    simp only [postVel, hsub_diff, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hpvs : postVelStar v vStar σ - u = postVelStar (v - u) (vStar - u) σ := by
    ext c
    simp only [postVelStar, hsub_diff, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hsq : ‖postVel v vStar σ - u‖ ^ 2 + ‖postVelStar v vStar σ - u‖ ^ 2 =
      ‖v - u‖ ^ 2 + ‖vStar - u‖ ^ 2 := by
    rw [hpv, hpvs]
    exact norm_postVel_sq_add_sq hσ
  have hexp : Real.exp (-‖postVel v vStar σ - u‖ ^ 2 / (2 * T)) *
        Real.exp (-‖postVelStar v vStar σ - u‖ ^ 2 / (2 * T)) =
      Real.exp (-‖v - u‖ ^ 2 / (2 * T)) * Real.exp (-‖vStar - u‖ ^ 2 / (2 * T)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [show -‖postVel v vStar σ - u‖ ^ 2 / (2 * T) +
          -‖postVelStar v vStar σ - u‖ ^ 2 / (2 * T) =
        -(‖postVel v vStar σ - u‖ ^ 2 + ‖postVelStar v vStar σ - u‖ ^ 2) / (2 * T) by ring, hsq]
    ring
  simp only [maxwellianProfile2D]
  linear_combination (ρ / (2 * Real.pi * T)) ^ 2 * hexp

/-- Stationary vanishing $\mathcal{Q}_{\mathrm{NB}}(M_{\rho, u, T}, M_{\rho, u, T}) = 0$ of the
nonlinear Boltzmann collision operator on every two-dimensional Maxwellian profile. -/
@[simp]
theorem nonlinearBoltzmannOp_maxwellianProfile2D (B : ℝ → ℝ → ℝ) (ρ : ℝ) (u : VelSpace 2)
    (T : ℝ) :
    nonlinearBoltzmannOp B (maxwellianProfile2D ρ u T) (maxwellianProfile2D ρ u T) = 0 := by
  ext v
  simp only [nonlinearBoltzmannOp, Pi.zero_apply]
  have hinner : ∀ vStar : VelSpace 2,
      (∫ σ : VelSpace 2,
        B ‖v - vStar‖ (scatteringCos v vStar σ) *
          (maxwellianProfile2D ρ u T (postVel v vStar σ) *
            maxwellianProfile2D ρ u T (postVelStar v vStar σ) -
            maxwellianProfile2D ρ u T v * maxwellianProfile2D ρ u T vStar)
          ∂MeasureTheory.sphereSurfaceMeasure 2) = 0 := fun vStar ↦ by
    have hae : (fun σ : VelSpace 2 ↦
          B ‖v - vStar‖ (scatteringCos v vStar σ) *
            (maxwellianProfile2D ρ u T (postVel v vStar σ) *
              maxwellianProfile2D ρ u T (postVelStar v vStar σ) -
              maxwellianProfile2D ρ u T v * maxwellianProfile2D ρ u T vStar)) =ᵐ[
          MeasureTheory.sphereSurfaceMeasure 2] fun _ ↦ 0 := by
      filter_upwards [MeasureTheory.ae_norm_eq_one_sphereSurfaceMeasure (d := 2)] with σ hσ
      rw [maxwellianProfile2D_postVel_mul ρ u T hσ, sub_self, mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  simp_rw [hinner, integral_zero]

/-! ### Section 4: Uniform Velocity/Spatial Grids and Carleman DVM Collision Operator -/

/-- Uniform velocity mesh spacing $\Delta v = 2 L_v / N_v$ on $[-L_v, L_v]$. -/
noncomputable def velSpacing (L_v : ℝ) (N_v : ℕ) : ℝ :=
  2 * L_v / N_v

/-- Unfolding identity for `velSpacing`. -/
theorem velSpacing_def (L_v : ℝ) (N_v : ℕ) : velSpacing L_v N_v = 2 * L_v / N_v := rfl

@[simp, grind =]
lemma velSpacing_apply (L_v : ℝ) (N_v : ℕ) : velSpacing L_v N_v = 2 * L_v / N_v := rfl

/-- Strict positivity of `velSpacing` when $L_v > 0$ and $N_v > 0$. -/
lemma velSpacing_pos {L_v : ℝ} {N_v : ℕ} (hL : 0 < L_v) (hN : 0 < N_v) :
    0 < velSpacing L_v N_v := by
  unfold velSpacing
  positivity

/-- One-dimensional velocity grid coordinate $v^{(k)} = -L_v + k \Delta v$ for $k \in \mathrm{Fin}
\, N_v$. -/
noncomputable def velGridCoord (L_v : ℝ) (N_v : ℕ) (k : Fin N_v) : ℝ :=
  -L_v + (k : ℝ) * velSpacing L_v N_v

/-- Unfolding identity for `velGridCoord`. -/
theorem velGridCoord_def (L_v : ℝ) (N_v : ℕ) (k : Fin N_v) :
    velGridCoord L_v N_v k = -L_v + (k : ℝ) * velSpacing L_v N_v := rfl

@[simp, grind =]
lemma velGridCoord_apply (L_v : ℝ) (N_v : ℕ) (k : Fin N_v) :
    velGridCoord L_v N_v k = -L_v + (k : ℝ) * velSpacing L_v N_v := rfl

/-- Multi-index type $\{0, \dots, N_v - 1\}^{d_v}$ indexing the $d_v$-dimensional tensor-product
velocity mesh. -/
abbrev VelGridIdx (N_v d_v : ℕ) : Type := Fin d_v → Fin N_v

/-- Cardinality $|\mathcal{N}| = N_v^{d_v}$ of the tensor-product velocity grid index set. -/
theorem card_velGridIdx (N_v d_v : ℕ) : Fintype.card (VelGridIdx N_v d_v) = N_v ^ d_v := by
  simp [VelGridIdx]

/-- Canonical bijection flattening the $d_v$-dimensional velocity multi-index set
`VelGridIdx N_v d_v` onto `Fin (N_v ^ d_v)`. -/
def velGridEquiv (N_v : ℕ) : (d_v : ℕ) → VelGridIdx N_v d_v ≃ Fin (N_v ^ d_v)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun _ ↦ funext fun c ↦ Fin.elim0 c
      right_inv := fun ⟨m, hm⟩ ↦ by
        simp only [pow_zero, Nat.lt_one_iff] at hm
        subst hm
        rfl }
  | d + 1 =>
    (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Fin N_v)).symm.trans <|
      (Equiv.prodCongr (Equiv.refl (Fin N_v)) (velGridEquiv N_v d)).trans <|
        finProdFinEquiv.trans (finCongr (by rw [pow_succ']))

/-- Velocity grid node $v_k = (v^{(k_1)}, \dots, v^{(k_{d_v})}) \in \mathbb{R}^{d_v}$. -/
noncomputable def velGridPoint (L_v : ℝ) (N_v : ℕ) {d_v : ℕ} (k : VelGridIdx N_v d_v) :
    VelSpace d_v :=
  WithLp.toLp 2 (fun c ↦ velGridCoord L_v N_v (k c))

/-- Unfolding identity for `velGridPoint`. -/
theorem velGridPoint_def (L_v : ℝ) (N_v : ℕ) {d_v : ℕ} (k : VelGridIdx N_v d_v) :
    velGridPoint L_v N_v k = WithLp.toLp 2 (fun c ↦ velGridCoord L_v N_v (k c)) := rfl

@[simp, grind =]
lemma velGridPoint_apply (L_v : ℝ) (N_v : ℕ) {d_v : ℕ} (k : VelGridIdx N_v d_v) (c : Fin d_v) :
    velGridPoint L_v N_v k c = velGridCoord L_v N_v (k c) := rfl

/-- Uniform one-dimensional spatial mesh spacing $\Delta x = (x_R - x_L) / N_x$. -/
noncomputable def spatialSpacing (x_L x_R : ℝ) (N_x : ℕ) : ℝ :=
  (x_R - x_L) / N_x

/-- Unfolding identity for `spatialSpacing`. -/
theorem spatialSpacing_def (x_L x_R : ℝ) (N_x : ℕ) :
    spatialSpacing x_L x_R N_x = (x_R - x_L) / N_x := rfl

@[simp, grind =]
lemma spatialSpacing_apply (x_L x_R : ℝ) (N_x : ℕ) :
    spatialSpacing x_L x_R N_x = (x_R - x_L) / N_x := rfl

/-- Uniform one-dimensional spatial grid node $x_i = x_L + i \Delta x$ for $i \in \mathrm{Fin} \,
N_x$. -/
noncomputable def spatialGridPoint (x_L x_R : ℝ) (N_x : ℕ) (i : Fin N_x) : ℝ :=
  x_L + (i : ℝ) * spatialSpacing x_L x_R N_x

/-- Unfolding identity for `spatialGridPoint`. -/
theorem spatialGridPoint_def (x_L x_R : ℝ) (N_x : ℕ) (i : Fin N_x) :
    spatialGridPoint x_L x_R N_x i = x_L + (i : ℝ) * spatialSpacing x_L x_R N_x := rfl

@[simp, grind =]
lemma spatialGridPoint_apply (x_L x_R : ℝ) (N_x : ℕ) (i : Fin N_x) :
    spatialGridPoint x_L x_R N_x i = x_L + (i : ℝ) * spatialSpacing x_L x_R N_x := rfl

end Papers.arxiv_2507_19945


