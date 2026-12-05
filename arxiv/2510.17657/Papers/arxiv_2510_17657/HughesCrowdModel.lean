module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianmaria Viola, Alessandro Della Pia,
   Ioannis Kevrekidis, Lucia Russo, Constantinos Siettos, "PDE-Free Mass-Constrained Learning of
   Complex Systems with Hidden States", arXiv:2510.17657v3,
   https://arxiv.org/abs/2510.17657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Continuum Hughes Crowd Dynamics, Boundary Conditions, and 2D Gaussian Initial Density

This module formalizes under standard Lean axioms the macroscopic crowd PDEs, continuum
Hughes–Eikonal system, perforated-corridor boundary conditions, flux-sign analysis, and 2D
Gaussian initial density normalization from `arXiv:2510.17657v3`:

1. **Macroscopic crowd PDEs and continuum Hughes–Eikonal system**: Fréchet gradient and divergence
   on `EuclideanSpace ℝ (Fin 2)` (`spatialGrad`, `spatialDiv`), continuity and momentum balances
   (`crowdMomentum`, `bellomoInitialOp`, `SatisfiesContinuityPDE`, `SatisfiesMomentumPDE`),
   Greenshields speed and concave flux (`hughesSpeed`, `hughesFundamentalFlux`), corridor geometry
   and boundary conditions (`hughesObstacle`, `hughesCorridorDomain`,
   `SatisfiesHughesBoundaryConditions`, `satisfiesHughesBoundaryConditions_perforated_witness`),
   velocity-form equivalence (`IsClassicalHughesSolution`,
   `satisfiesContinuityPDE_hughesVelocity_iff`), and exact corridor solution
   (`isClassicalHughesSolution_uniformCorridor`).
2. **Flux-sign analysis**: `hughesPhysicalFlux`, `appendixUnsignedFlux`, and
   `exists_appendixUnsignedFlux_reversed_transport`.
3. **2D Gaussian initial density and mass normalization**: `gaussianInitialDensity`,
   `integrableOn_gaussianInitialDensity`, `setIntegral_gaussianInitialDensity_pos`,
   `setIntegral_gaussianInitialDensity_normalized`, `volume_hughesCorridorDomain_pos_and_lt_top`.

## Main declarations

- `Papers.«arxiv-2510.17657».spatialGrad`, `Papers.«arxiv-2510.17657».spatialDiv`,
  `Papers.«arxiv-2510.17657».bellomoInitialOp`, `Papers.«arxiv-2510.17657».SatisfiesContinuityPDE`,
  `Papers.«arxiv-2510.17657».SatisfiesMomentumPDE`, `Papers.«arxiv-2510.17657».hughesSpeed`,
  `Papers.«arxiv-2510.17657».hughesFundamentalFlux`, `Papers.«arxiv-2510.17657».hughesVelocity`,
  `Papers.«arxiv-2510.17657».hughesCorridorDomain`,
  `Papers.«arxiv-2510.17657».SatisfiesHughesBoundaryConditions`,
  `Papers.«arxiv-2510.17657».satisfiesHughesBoundaryConditions_perforated_witness`,
  `Papers.«arxiv-2510.17657».IsClassicalHughesSolution`,
  `Papers.«arxiv-2510.17657».satisfiesContinuityPDE_hughesVelocity_iff`,
  `Papers.«arxiv-2510.17657».isClassicalHughesSolution_uniformCorridor`
- `Papers.«arxiv-2510.17657».hughesPhysicalFlux`, `Papers.«arxiv-2510.17657».appendixUnsignedFlux`,
  `Papers.«arxiv-2510.17657».exists_appendixUnsignedFlux_reversed_transport`
- `Papers.«arxiv-2510.17657».gaussianInitialDensity`,
  `Papers.«arxiv-2510.17657».setIntegral_gaussianInitialDensity_normalized`,
  `Papers.«arxiv-2510.17657».volume_hughesCorridorDomain_pos_and_lt_top`

## Source correspondence

- `main_revised.tex` (`arXiv:2510.17657v3`), Section 3.1 (`\label{sec:layout}`),
  Eqs. `\label{hughes_a}`–`\label{hughes_b}` (Eqs. (36a)–(36b)) and `\label{veldens}` (Eq. (37)):
  `spatialGrad`, `spatialDiv`, `hughesSpeed`, `hughesFundamentalFlux`, `hughesVelocity`,
  `IsClassicalHughesSolution`, `satisfiesContinuityPDE_hughesVelocity_iff`,
  `isClassicalHughesSolution_uniformCorridor` (with general macroscopic continuity/momentum
  predicates `crowdMomentum`, `bellomoInitialOp`, `SatisfiesContinuityPDE`, `SatisfiesMomentumPDE`).
- Appendix A (`\label{app:numerical_scheme}`), Eqs. `\label{eq:initial_condition}`–`\label{bcic}`
  (Eqs. (40)–(42)): `hughesCorridorDomain`, `SatisfiesHughesBoundaryConditions`,
  `satisfiesHughesBoundaryConditions_perforated_witness`, `gaussianInitialDensity`,
  `setIntegral_gaussianInitialDensity_normalized`, `volume_hughesCorridorDomain_pos_and_lt_top`.
- Appendix A (`\label{app:numerical_scheme}`), Eqs. `\label{veldens_new}`–`\label{eq:fluxes_y}`
  (Eqs. (43)–(45)): `hughesPhysicalFlux`, `appendixUnsignedFlux`,
  `exists_appendixUnsignedFlux_reversed_transport`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2510_17657

/-! ### 1. Differential Operators, Macroscopic Crowd PDEs, and Continuum Hughes System -/

/-- Spatial gradient `∇φ(p) = (∂_x φ(p), ∂_y φ(p)) ∈ ℝ²` of a scalar potential on `ℝ²`. -/
noncomputable def spatialGrad (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![fderiv ℝ φ p (EuclideanSpace.single 0 1),
    fderiv ℝ φ p (EuclideanSpace.single 1 1)]

theorem spatialGrad_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    spatialGrad φ p = WithLp.toLp 2 ![fderiv ℝ φ p (EuclideanSpace.single 0 1),
      fderiv ℝ φ p (EuclideanSpace.single 1 1)] := by rfl

@[simp, grind =]
theorem spatialGrad_apply_zero (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    spatialGrad φ p 0 = fderiv ℝ φ p (EuclideanSpace.single 0 1) := by rfl

@[simp, grind =]
theorem spatialGrad_apply_one (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    spatialGrad φ p 1 = fderiv ℝ φ p (EuclideanSpace.single 1 1) := by rfl

/-- Euclidean norm squared of `spatialGrad φ p` equals `(∂_x φ(p))² + (∂_y φ(p))²`. -/
theorem norm_spatialGrad_sq (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖spatialGrad φ p‖ ^ 2 = (spatialGrad φ p 0) ^ 2 + (spatialGrad φ p 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean norm formula `‖∇φ(p)‖ = √((∂_x φ(p))² + (∂_y φ(p))²)`. -/
theorem norm_spatialGrad_eq_sqrt (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖spatialGrad φ p‖ = Real.sqrt ((spatialGrad φ p 0) ^ 2 + (spatialGrad φ p 1) ^ 2) := by
  rw [← norm_spatialGrad_sq, Real.sqrt_sq (norm_nonneg _)]

@[simp]
theorem spatialGrad_const (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    spatialGrad (fun _ ↦ c) p = 0 := by ext i; fin_cases i <;> simp [spatialGrad_def]

/-- Spatial divergence `∇ · F(p) = ∂_x F₀(p) + ∂_y F₁(p)` of a planar vector field on `ℝ²`. -/
noncomputable def spatialDiv (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (fderiv ℝ F p (EuclideanSpace.single 0 1)) 0 + (fderiv ℝ F p (EuclideanSpace.single 1 1)) 1

theorem spatialDiv_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv F p = (fderiv ℝ F p (EuclideanSpace.single 0 1)) 0 +
      (fderiv ℝ F p (EuclideanSpace.single 1 1)) 1 := by rfl

@[simp]
theorem spatialDiv_const (v : EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv (fun _ ↦ v) p = 0 := by simp [spatialDiv_def]

@[simp]
theorem spatialDiv_neg (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv (fun q ↦ -F q) p = -spatialDiv F p := by
  change (fderiv ℝ (-F) p (EuclideanSpace.single 0 1)) 0 +
      (fderiv ℝ (-F) p (EuclideanSpace.single 1 1)) 1 = _
  rw [fderiv_neg]; simp only [neg_apply, PiLp.neg_apply, spatialDiv_def]; ring

/-- Divergence is additive on vector fields differentiable at `p`. -/
theorem spatialDiv_add {F G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    spatialDiv (fun q ↦ F q + G q) p = spatialDiv F p + spatialDiv G p := by
  change (fderiv ℝ (F + G) p (EuclideanSpace.single 0 1)) 0 +
      (fderiv ℝ (F + G) p (EuclideanSpace.single 1 1)) 1 = _
  rw [fderiv_add hF hG]; simp only [add_apply, PiLp.add_apply, spatialDiv_def]; ring

/-- Macroscopic crowd momentum field `q(t, p) = ρ(t, p) • u(t, p) ∈ ℝ²`. -/
def crowdMomentum (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ρ t p • u t p

theorem crowdMomentum_def (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : crowdMomentum ρ u t p = ρ t p • u t p := by rfl

@[simp, grind =]
theorem crowdMomentum_apply (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    crowdMomentum ρ u t p i = ρ t p * u t p i := by rfl

/-- Initial-condition operator `ℐ(ρ, q)(p) = (ρ(p) - ρ₀(p), q(p) - ρ₀(p) u₀(p))`. -/
def bellomoInitialOp (ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  (ρ p - ρ₀ p, q p - ρ₀ p • u₀ p)

theorem bellomoInitialOp_def (ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    bellomoInitialOp ρ₀ u₀ ρ q p = (ρ p - ρ₀ p, q p - ρ₀ p • u₀ p) := by rfl

/-- Pointwise vanishing characterization of `bellomoInitialOp`. -/
@[simp, grind =]
theorem bellomoInitialOp_eq_zero_iff {ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} :
    bellomoInitialOp ρ₀ u₀ ρ q p = 0 ↔ ρ p = ρ₀ p ∧ q p = ρ₀ p • u₀ p := by
  simp [bellomoInitialOp_def, Prod.ext_iff, sub_eq_zero]

/-- Domain-wide vanishing characterization of `bellomoInitialOp` on `Ω ⊆ ℝ²`. -/
theorem bellomoInitialOp_eq_zero_on_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    (∀ p ∈ Ω, bellomoInitialOp ρ₀ u₀ ρ q p = 0) ↔
      (∀ p ∈ Ω, ρ p = ρ₀ p) ∧ (∀ p ∈ Ω, q p = ρ₀ p • u₀ p) := by
  simp_rw [bellomoInitialOp_eq_zero_iff]
  exact ⟨fun h ↦ ⟨fun p hp ↦ (h p hp).1, fun p hp ↦ (h p hp).2⟩,
    fun h p hp ↦ ⟨h.1 p hp, h.2 p hp⟩⟩

/-- Classical macroscopic continuity balance `∂_t ρ + ∇ · f(ρ, u) = S(ρ, u)` on `I × Ω`, with
explicit temporal and spatial differentiability guards. -/
def SatisfiesContinuityPDE (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (massFlux : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (source : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t ∈ I, ∀ p ∈ Ω, DifferentiableAt ℝ (fun s ↦ ρ s p) t ∧
    DifferentiableAt ℝ (fun q ↦ massFlux (ρ t q) (u t q)) p ∧
    deriv (fun s ↦ ρ s p) t + spatialDiv (fun q ↦ massFlux (ρ t q) (u t q)) p =
      source (ρ t p) (u t p)

theorem satisfiesContinuityPDE_def (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (massFlux : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (source : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    SatisfiesContinuityPDE I Ω massFlux source ρ u ↔
      ∀ t ∈ I, ∀ p ∈ Ω, DifferentiableAt ℝ (fun s ↦ ρ s p) t ∧
        DifferentiableAt ℝ (fun q ↦ massFlux (ρ t q) (u t q)) p ∧
        deriv (fun s ↦ ρ s p) t + spatialDiv (fun q ↦ massFlux (ρ t q) (u t q)) p =
          source (ρ t p) (u t p) := Iff.rfl

/-- Classical macroscopic momentum balance `∂_t (ρ u)_i + ∇ · h_i(ρ, u) = F_i(ρ, u, Ψ(ρ))` for each
component `i ∈ {0, 1}` on `I × Ω`, incorporating a nonlocal density functional `Ψ`. -/
def SatisfiesMomentumPDE (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (momFlux : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (force : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (Ψ : (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t ∈ I, ∀ p ∈ Ω, ∀ i : Fin 2, DifferentiableAt ℝ (fun s ↦ crowdMomentum ρ u s p i) t ∧
    DifferentiableAt ℝ (fun q ↦ momFlux i (ρ t q) (u t q)) p ∧
    deriv (fun s ↦ crowdMomentum ρ u s p i) t +
      spatialDiv (fun q ↦ momFlux i (ρ t q) (u t q)) p = force (ρ t p) (u t p) (Ψ (ρ t)) i

theorem satisfiesMomentumPDE_def (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (momFlux : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (force : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (Ψ : (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    SatisfiesMomentumPDE I Ω momFlux force Ψ ρ u ↔
      ∀ t ∈ I, ∀ p ∈ Ω, ∀ i : Fin 2, DifferentiableAt ℝ (fun s ↦ crowdMomentum ρ u s p i) t ∧
        DifferentiableAt ℝ (fun q ↦ momFlux i (ρ t q) (u t q)) p ∧
        deriv (fun s ↦ crowdMomentum ρ u s p i) t +
          spatialDiv (fun q ↦ momFlux i (ρ t q) (u t q)) p =
          force (ρ t p) (u t p) (Ψ (ρ t)) i := Iff.rfl

/-- Greenshields linear pedestrian speed–density relationship `f(ρ) = v_f (1 - ρ / ρ_m)`. -/
noncomputable def hughesSpeed (vf ρm ρ : ℝ) : ℝ := vf * (1 - ρ / ρm)

theorem hughesSpeed_def (vf ρm ρ : ℝ) : hughesSpeed vf ρm ρ = vf * (1 - ρ / ρm) := by rfl

@[simp, grind =]
theorem hughesSpeed_zero (vf ρm : ℝ) : hughesSpeed vf ρm 0 = vf := by simp [hughesSpeed_def]

theorem hughesSpeed_self (vf : ℝ) {ρm : ℝ} (hρm : ρm ≠ 0) : hughesSpeed vf ρm ρm = 0 := by
  simp [hughesSpeed_def, div_self hρm]

/-- Strict antitonicity of `hughesSpeed vf ρm` when `0 < vf` and `0 < ρm`. -/
theorem strictAnti_hughesSpeed {vf ρm : ℝ} (hvf : 0 < vf) (hρm : 0 < ρm) :
    StrictAnti (hughesSpeed vf ρm) := fun _ _ hab ↦ by
  rw [hughesSpeed_def, hughesSpeed_def]
  exact mul_lt_mul_of_pos_left (by linarith [div_lt_div_of_pos_right hab hρm]) hvf

/-- Nonnegativity of `hughesSpeed vf ρm ρ` across `ρ ≤ ρm` when `0 ≤ vf` and `0 < ρm`. -/
theorem hughesSpeed_nonneg {vf ρm ρ : ℝ} (hvf : 0 ≤ vf) (hρm : 0 < ρm) (hρ : ρ ≤ ρm) :
    0 ≤ hughesSpeed vf ρm ρ := by
  rw [hughesSpeed_def]; exact mul_nonneg hvf (by linarith [(div_le_one hρm).mpr hρ])

/-- Strict positivity of `hughesSpeed vf ρm ρ` for sub-jam densities `ρ < ρm` (`0 < vf, 0 < ρm`). -/
theorem hughesSpeed_pos {vf ρm ρ : ℝ} (hvf : 0 < vf) (hρm : 0 < ρm) (hρ : ρ < ρm) :
    0 < hughesSpeed vf ρm ρ := by
  rw [hughesSpeed_def]; exact mul_pos hvf (by linarith [(div_lt_one hρm).mpr hρ])

/-- Scalar Greenshields fundamental flux `Q(ρ) = ρ f(ρ) = ρ v_f (1 - ρ / ρ_m)`. -/
noncomputable def hughesFundamentalFlux (vf ρm ρ : ℝ) : ℝ := ρ * hughesSpeed vf ρm ρ

theorem hughesFundamentalFlux_def (vf ρm ρ : ℝ) :
    hughesFundamentalFlux vf ρm ρ = ρ * hughesSpeed vf ρm ρ := by rfl

@[simp, grind =]
theorem hughesFundamentalFlux_zero (vf ρm : ℝ) : hughesFundamentalFlux vf ρm 0 = 0 := by
  simp [hughesFundamentalFlux_def]

theorem hughesFundamentalFlux_self (vf : ℝ) {ρm : ℝ} (hρm : ρm ≠ 0) :
    hughesFundamentalFlux vf ρm ρm = 0 := by
  rw [hughesFundamentalFlux_def, hughesSpeed_self vf hρm, mul_zero]

/-- Nonnegativity of `hughesFundamentalFlux vf ρm ρ` on `[0, ρm]` for `0 ≤ vf` and `0 < ρm`. -/
theorem hughesFundamentalFlux_nonneg {vf ρm ρ : ℝ} (hvf : 0 ≤ vf) (hρm : 0 < ρm)
    (hρ : ρ ∈ Set.Icc 0 ρm) : 0 ≤ hughesFundamentalFlux vf ρm ρ :=
  mul_nonneg hρ.1 (hughesSpeed_nonneg hvf hρm hρ.2)

/-- Completion-of-the-square identity `Q(ρ) = v_f ρ_m / 4 - (v_f / ρ_m) (ρ - ρ_m / 2)²`. -/
theorem hughesFundamentalFlux_eq_max_sub_sq (vf : ℝ) {ρm : ℝ} (hρm : ρm ≠ 0) (ρ : ℝ) :
    hughesFundamentalFlux vf ρm ρ = vf * ρm / 4 - (vf / ρm) * (ρ - ρm / 2) ^ 2 := by
  rw [hughesFundamentalFlux_def, hughesSpeed_def]; field_simp [hρm]; ring

/-- Global concavity of `hughesFundamentalFlux vf ρm` on `ℝ` for `0 ≤ vf` and `0 < ρm`. -/
theorem concaveOn_hughesFundamentalFlux {vf ρm : ℝ} (hvf : 0 ≤ vf) (hρm : 0 < ρm) :
    ConcaveOn ℝ Set.univ (hughesFundamentalFlux vf ρm) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hdiff : hughesFundamentalFlux vf ρm (a * x + b * y) -
      (a * hughesFundamentalFlux vf ρm x + b * hughesFundamentalFlux vf ρm y) =
      (vf / ρm) * a * b * (x - y) ^ 2 := by
    simp only [hughesFundamentalFlux_def, hughesSpeed_def]
    rw [show b = 1 - a by linarith]; field_simp [hρm.ne']; ring
  have hnn : 0 ≤ (vf / ρm) * a * b * (x - y) ^ 2 := by positivity
  simp only [smul_eq_mul]; linarith

/-- Unique capacity maximum `v_f ρ_m / 4` of `hughesFundamentalFlux` at `ρ = ρ_m / 2`. -/
theorem hughesFundamentalFlux_le_max {vf ρm : ℝ} (hvf : 0 < vf) (hρm : 0 < ρm) (ρ : ℝ) :
    hughesFundamentalFlux vf ρm ρ ≤ vf * ρm / 4 ∧
      (hughesFundamentalFlux vf ρm ρ = vf * ρm / 4 ↔ ρ = ρm / 2) := by
  rw [hughesFundamentalFlux_eq_max_sub_sq vf hρm.ne' ρ]
  have hc : 0 < vf / ρm := div_pos hvf hρm
  refine ⟨by nlinarith [sq_nonneg (ρ - ρm / 2)], ⟨fun heq ↦ ?_, fun h ↦ by rw [h]; ring⟩⟩
  have hsq0 : (vf / ρm) * (ρ - ρm / 2) ^ 2 = 0 := by linarith
  linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq0).resolve_left hc.ne')]

/-- Continuum Hughes pedestrian velocity field `u = -(f(ρ) / ‖∇φ(p)‖) • ∇φ(p) ∈ ℝ²`. -/
noncomputable def hughesVelocity (f : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -(f ρ / ‖spatialGrad φ p‖) • spatialGrad φ p

theorem hughesVelocity_def (f : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hughesVelocity f φ ρ p = -(f ρ / ‖spatialGrad φ p‖) • spatialGrad φ p := by rfl

/-- Wherever `‖∇φ(p)‖ ≠ 0` and `0 ≤ f(ρ)`, the speed `‖hughesVelocity f φ ρ p‖` equals `f(ρ)`. -/
theorem norm_hughesVelocity {f : ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ρ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (hf : 0 ≤ f ρ) (hgrad : ‖spatialGrad φ p‖ ≠ 0) :
    ‖hughesVelocity f φ ρ p‖ = f ρ := by
  rw [hughesVelocity_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_nonneg hf,
    abs_of_nonneg (norm_nonneg _), div_mul_cancel₀ _ hgrad]

/-- Central square obstacle
`Ω_obs = [(L - L_obs)/2, (L + L_obs)/2] × [(H - L_obs)/2, (H + L_obs)/2]`. -/
def hughesObstacle (L H Lobs : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc ((L - Lobs) / 2) ((L + Lobs) / 2) ∧
    p 1 ∈ Set.Icc ((H - Lobs) / 2) ((H + Lobs) / 2)}

theorem hughesObstacle_def (L H Lobs : ℝ) :
    hughesObstacle L H Lobs = {p | p 0 ∈ Set.Icc ((L - Lobs) / 2) ((L + Lobs) / 2) ∧
      p 1 ∈ Set.Icc ((H - Lobs) / 2) ((H + Lobs) / 2)} := by rfl

/-- Perforated rectangular corridor domain `Ω = ((0, L) × (0, H)) \ Ω_obs ⊆ ℝ²`. -/
def hughesCorridorDomain (L H Lobs : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Ioo 0 L ∧ p 1 ∈ Set.Ioo 0 H} \ hughesObstacle L H Lobs

theorem hughesCorridorDomain_def (L H Lobs : ℝ) :
    hughesCorridorDomain L H Lobs =
      {p | p 0 ∈ Set.Ioo 0 L ∧ p 1 ∈ Set.Ioo 0 H} \ hughesObstacle L H Lobs := by rfl

/-- Corridor boundary conditions on `[0, tf]` for `Ω = ((0, L) × (0, H)) \ Ω_obs`: zero normal
flux `(ρ f(ρ) (∂φ/∂n) / ‖∇φ‖) · n = 0` on the horizontal outer walls `Γ_w` (`y ∈ {0, H}`) and on the
four faces of the central obstacle `Γ_obs`, `x`-periodic density `ρ(t, 0, y) = ρ(t, L, y)`, and
zero Dirichlet potential `φ(t, L, y) = 0` at the outlet `Γ_out`. -/
def SatisfiesHughesBoundaryConditions (L H Lobs tf : ℝ) (f : ℝ → ℝ)
    (ρ φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 tf, ∀ x ∈ Set.Icc 0 L, ∀ y ∈ ({0, H} : Set ℝ),
    let p := WithLp.toLp 2 ![x, y]
    ρ t p * f (ρ t p) * spatialGrad (φ t) p 1 / ‖spatialGrad (φ t) p‖ = 0) ∧
  (∀ t ∈ Set.Icc 0 tf,
    ∀ x ∈ ({(L - Lobs) / 2, (L + Lobs) / 2} : Set ℝ),
    ∀ y ∈ Set.Icc ((H - Lobs) / 2) ((H + Lobs) / 2),
    let p := WithLp.toLp 2 ![x, y]
    ρ t p * f (ρ t p) * spatialGrad (φ t) p 0 / ‖spatialGrad (φ t) p‖ = 0) ∧
  (∀ t ∈ Set.Icc 0 tf,
    ∀ x ∈ Set.Icc ((L - Lobs) / 2) ((L + Lobs) / 2),
    ∀ y ∈ ({(H - Lobs) / 2, (H + Lobs) / 2} : Set ℝ),
    let p := WithLp.toLp 2 ![x, y]
    ρ t p * f (ρ t p) * spatialGrad (φ t) p 1 / ‖spatialGrad (φ t) p‖ = 0) ∧
  (∀ t ∈ Set.Icc 0 tf, ∀ y ∈ Set.Icc 0 H,
    ρ t (WithLp.toLp 2 ![0, y]) = ρ t (WithLp.toLp 2 ![L, y])) ∧
  (∀ t ∈ Set.Icc 0 tf, ∀ y ∈ Set.Icc 0 H, φ t (WithLp.toLp 2 ![L, y]) = 0)

theorem satisfiesHughesBoundaryConditions_def (L H Lobs tf : ℝ) (f : ℝ → ℝ)
    (ρ φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    SatisfiesHughesBoundaryConditions L H Lobs tf f ρ φ ↔
      (∀ t ∈ Set.Icc 0 tf, ∀ x ∈ Set.Icc 0 L, ∀ y ∈ ({0, H} : Set ℝ),
        let p := WithLp.toLp 2 ![x, y]
        ρ t p * f (ρ t p) * spatialGrad (φ t) p 1 / ‖spatialGrad (φ t) p‖ = 0) ∧
      (∀ t ∈ Set.Icc 0 tf,
        ∀ x ∈ ({(L - Lobs) / 2, (L + Lobs) / 2} : Set ℝ),
        ∀ y ∈ Set.Icc ((H - Lobs) / 2) ((H + Lobs) / 2),
        let p := WithLp.toLp 2 ![x, y]
        ρ t p * f (ρ t p) * spatialGrad (φ t) p 0 / ‖spatialGrad (φ t) p‖ = 0) ∧
      (∀ t ∈ Set.Icc 0 tf,
        ∀ x ∈ Set.Icc ((L - Lobs) / 2) ((L + Lobs) / 2),
        ∀ y ∈ ({(H - Lobs) / 2, (H + Lobs) / 2} : Set ℝ),
        let p := WithLp.toLp 2 ![x, y]
        ρ t p * f (ρ t p) * spatialGrad (φ t) p 1 / ‖spatialGrad (φ t) p‖ = 0) ∧
      (∀ t ∈ Set.Icc 0 tf, ∀ y ∈ Set.Icc 0 H,
        ρ t (WithLp.toLp 2 ![0, y]) = ρ t (WithLp.toLp 2 ![L, y])) ∧
      (∀ t ∈ Set.Icc 0 tf, ∀ y ∈ Set.Icc 0 H, φ t (WithLp.toLp 2 ![L, y]) = 0) := Iff.rfl

/-- Classical solution of the coupled continuum Hughes–Eikonal PDE system on `I × Ω`:
`∂_t ρ = ∇ · ((ρ f(ρ) / ‖∇φ‖) ∇φ)` and `‖∇φ‖ = 1 / (f(ρ) g(ρ))`, guarded by `‖∇φ‖ ≠ 0`. -/
def IsClassicalHughesSolution (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (f g : ℝ → ℝ) (ρ φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ t ∈ I, ∀ p ∈ Ω, DifferentiableAt ℝ (fun s ↦ ρ s p) t ∧
    DifferentiableAt ℝ
      (fun q ↦ (ρ t q * f (ρ t q) / ‖spatialGrad (φ t) q‖) • spatialGrad (φ t) q) p ∧
    ‖spatialGrad (φ t) p‖ ≠ 0 ∧
    deriv (fun s ↦ ρ s p) t =
      spatialDiv (fun q ↦ (ρ t q * f (ρ t q) / ‖spatialGrad (φ t) q‖) • spatialGrad (φ t) q) p ∧
    ‖spatialGrad (φ t) p‖ = 1 / (f (ρ t p) * g (ρ t p))

theorem isClassicalHughesSolution_def (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (f g : ℝ → ℝ) (ρ φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsClassicalHughesSolution I Ω f g ρ φ ↔
      ∀ t ∈ I, ∀ p ∈ Ω, DifferentiableAt ℝ (fun s ↦ ρ s p) t ∧
        DifferentiableAt ℝ
          (fun q ↦ (ρ t q * f (ρ t q) / ‖spatialGrad (φ t) q‖) • spatialGrad (φ t) q) p ∧
        ‖spatialGrad (φ t) p‖ ≠ 0 ∧
        deriv (fun s ↦ ρ s p) t =
          spatialDiv
            (fun q ↦ (ρ t q * f (ρ t q) / ‖spatialGrad (φ t) q‖) • spatialGrad (φ t) q) p ∧
        ‖spatialGrad (φ t) p‖ = 1 / (f (ρ t p) * g (ρ t p)) := Iff.rfl

/-- **Equivalence between the velocity-form conservation law and the potential-gradient Hughes
system** under the Eikonal relation `‖∇φ‖ = 1 / (f(ρ) g(ρ))` with `‖∇φ‖ ≠ 0`. -/
theorem satisfiesContinuityPDE_hughesVelocity_iff (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (f g : ℝ → ℝ) (ρ φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsClassicalHughesSolution I Ω f g ρ φ ↔
      SatisfiesContinuityPDE I Ω (fun r v ↦ r • v) (fun _ _ ↦ 0) ρ
        (fun t q ↦ hughesVelocity f (φ t) (ρ t q) q) ∧
      ∀ t ∈ I, ∀ p ∈ Ω,
        ‖spatialGrad (φ t) p‖ ≠ 0 ∧ ‖spatialGrad (φ t) p‖ = 1 / (f (ρ t p) * g (ρ t p)) := by
  have hflux_eq : ∀ t : ℝ, (fun q ↦ ρ t q • hughesVelocity f (φ t) (ρ t q) q) =
      -(fun q ↦ (ρ t q * f (ρ t q) / ‖spatialGrad (φ t) q‖) • spatialGrad (φ t) q) := fun t ↦ by
    ext q i
    simp only [hughesVelocity_def, smul_smul, Pi.neg_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  constructor
  · intro h
    refine ⟨fun t ht p hp ↦ ?_, fun t ht p hp ↦ ⟨(h t ht p hp).2.2.1, (h t ht p hp).2.2.2.2⟩⟩
    obtain ⟨hdt, hdp, _, hpde, _⟩ := h t ht p hp
    have hcongr : (fun q ↦ ρ t q • hughesVelocity f (φ t) (ρ t q) q) =
        fun q ↦ -((ρ t q * f (ρ t q) / ‖spatialGrad (φ t) q‖) • spatialGrad (φ t) q) := hflux_eq t
    refine ⟨hdt, hflux_eq t ▸ hdp.neg, ?_⟩
    rw [hcongr, spatialDiv_neg, hpde]; ring
  · rintro ⟨hcont, heik⟩ t ht p hp
    obtain ⟨hdt, hdp_neg, hpde⟩ := hcont t ht p hp
    obtain ⟨hne, heq⟩ := heik t ht p hp
    have hcongr : (fun q ↦ ρ t q • hughesVelocity f (φ t) (ρ t q) q) =
        fun q ↦ -((ρ t q * f (ρ t q) / ‖spatialGrad (φ t) q‖) • spatialGrad (φ t) q) := hflux_eq t
    have hnn : -(fun q ↦ ρ t q • hughesVelocity f (φ t) (ρ t q) q) =
        (fun q ↦ (ρ t q * f (ρ t q) / ‖spatialGrad (φ t) q‖) • spatialGrad (φ t) q) := by
      rw [hflux_eq t, neg_neg]
    rw [hcongr, spatialDiv_neg] at hpde
    exact ⟨hdt, hnn ▸ hdp_neg.neg, hne, by linarith, heq⟩

private lemma spatialGrad_sep {fx fy : ℝ → ℝ} {fx' fy' : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hfx : HasDerivAt fx fx' (p 0)) (hfy : HasDerivAt fy fy' (p 1)) :
    spatialGrad (fun q ↦ fx (q 0) * fy (q 1)) p =
      WithLp.toLp 2 ![fx' * fy (p 1), fx (p 0) * fy'] := by
  let l0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin 2 ↦ ℝ) 0
  let l1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin 2 ↦ ℝ) 1
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ fx (q 0)) (fx' • l0) p :=
    hfx.comp_hasFDerivAt p l0.hasFDerivAt
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ fy (q 1)) (fy' • l1) p :=
    hfy.comp_hasFDerivAt p l1.hasFDerivAt
  have hmul : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ fx (q 0) * fy (q 1))
      ((fx' * fy (p 1)) • l0 + (fx (p 0) * fy') • l1) p := by
    convert h0.mul h1 using 1; ext v; simp; ring
  ext i; fin_cases i <;> simp [spatialGrad_def, hmul.fderiv, l0, l1, EuclideanSpace.single]

private lemma hasDerivAt_const_sub (c x : ℝ) : HasDerivAt (fun z ↦ c - z) (-1) x :=
  (((hasDerivAt_const x c).sub (hasDerivAt_id x)).congr_of_eventuallyEq
    (.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private lemma hasDerivAt_sub_const (c x : ℝ) : HasDerivAt (fun z ↦ z - c) 1 x :=
  (((hasDerivAt_id x).sub (hasDerivAt_const x c)).congr_of_eventuallyEq
    (.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private lemma hasDerivAt_mul' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun z ↦ f z * g z) (f' * g x + f x * g') x :=
  (hf.mul hg).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_sq' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun z ↦ (f z) ^ 2) (2 * f x * f') x := by
  convert hasDerivAt_mul' hf hf using 1
  · ext z; ring
  · ring

private lemma spatialGrad_affine_x (L c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    spatialGrad (fun q ↦ (L - q 0) * c) p = WithLp.toLp 2 ![-c, 0] := by
  simpa using spatialGrad_sep (hasDerivAt_const_sub L (p 0)) (hasDerivAt_const (p 1) c)

/-- **Non-degenerate smooth corridor solution of the continuum Hughes–Eikonal system**: for
`0 < vf`, `0 < ρm`, `0 < g₀`, `ρ₀ ∈ (0, ρm)`, and `Lobs < 0` (unperforated corridor), `ρ(t, p) = ρ₀`
and `φ(t, x, y) = (L - x) / (f(ρ₀) g₀)` satisfy `IsClassicalHughesSolution`,
`SatisfiesHughesBoundaryConditions`, and rightward velocity `(hughesSpeed vf ρm ρ₀, 0)`. -/
theorem isClassicalHughesSolution_uniformCorridor
    {vf ρm g₀ ρ₀ L H Lobs tf : ℝ} (hvf : 0 < vf) (hρm : 0 < ρm) (hg₀ : 0 < g₀)
    (hρ₀ : ρ₀ ∈ Set.Ioo 0 ρm) (hLobs : Lobs < 0) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    let speed₀ := hughesSpeed vf ρm ρ₀
    let ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ ρ₀
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ p ↦ (L - p 0) / (speed₀ * g₀)
    IsClassicalHughesSolution Set.univ Ω (hughesSpeed vf ρm) (fun _ ↦ g₀) ρ φ ∧
      SatisfiesHughesBoundaryConditions L H Lobs tf (hughesSpeed vf ρm) ρ φ ∧
      ∀ t : ℝ, ∀ p : EuclideanSpace ℝ (Fin 2),
        hughesVelocity (hughesSpeed vf ρm) (φ t) (ρ t p) p = WithLp.toLp 2 ![speed₀, 0] := by
  intro speed₀ ρ φ
  have hspeed : 0 < speed₀ := hughesSpeed_pos hvf hρm hρ₀.2
  have hprod : 0 < speed₀ * g₀ := mul_pos hspeed hg₀
  have hgrad : ∀ t : ℝ, ∀ p : EuclideanSpace ℝ (Fin 2),
      spatialGrad (φ t) p = WithLp.toLp 2 ![-(1 / (speed₀ * g₀)), 0] := fun t p ↦ by
    have hrewrite : φ t = fun q ↦ (L - q 0) * (1 / (speed₀ * g₀)) := by
      ext q; simp [φ, div_eq_mul_inv]
    rw [hrewrite, spatialGrad_affine_x]
  have hnorm : ∀ t : ℝ, ∀ p : EuclideanSpace ℝ (Fin 2),
      ‖spatialGrad (φ t) p‖ = 1 / (speed₀ * g₀) := fun t p ↦ by
    rw [norm_spatialGrad_eq_sqrt, hgrad t p]
    have hinv_nn : 0 ≤ g₀⁻¹ * speed₀⁻¹ :=
      mul_nonneg (inv_nonneg.mpr hg₀.le) (inv_nonneg.mpr hspeed.le)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_div, mul_inv_rev, neg_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    exact Real.sqrt_sq hinv_nn
  have hflux_const : ∀ t : ℝ,
      (fun q : EuclideanSpace ℝ (Fin 2) ↦
        (ρ t q * hughesSpeed vf ρm (ρ t q) / ‖spatialGrad (φ t) q‖) • spatialGrad (φ t) q) =
      fun _ ↦ WithLp.toLp 2 ![-(ρ₀ * speed₀), 0] := fun t ↦ by
    ext q i; rw [hnorm t q, hgrad t q]
    fin_cases i
    · change (ρ₀ * speed₀ / (1 / (speed₀ * g₀))) * (-(1 / (speed₀ * g₀))) = -(ρ₀ * speed₀)
      field_simp [hprod.ne']
    · simp [ρ]
  refine ⟨fun t _ p _ ↦ ?_, ?_, fun t p ↦ ?_⟩
  · refine ⟨differentiableAt_const ρ₀, hflux_const t ▸ differentiableAt_const _,
      hnorm t p ▸ (one_div_pos.mpr hprod).ne', ?_, hnorm t p⟩
    rw [hflux_const t, deriv_const, spatialDiv_const]
  · refine ⟨fun t _ x _ y _ ↦ ?_, fun _ _ _ _ y hy ↦ by linarith [hy.1, hy.2],
      fun _ _ x hx _ _ ↦ by linarith [hx.1, hx.2], fun _ _ _ _ ↦ rfl,
      fun t _ y _ ↦ by simp [φ]⟩
    dsimp only; rw [hgrad t]; simp
  · rw [hughesVelocity_def, hnorm t p, hgrad t p]
    ext i; fin_cases i
    · change -(speed₀ / (1 / (speed₀ * g₀))) * (-(1 / (speed₀ * g₀))) = speed₀
      field_simp [hprod.ne']
    · simp

/-- **Perforated-corridor boundary-condition witness**: on `hughesCorridorDomain 20 5 1` (`L = 20`,
`H = 5`, `L_obs = 1`, `t_f = 70`, `v_f = 1`, `ρ_m = 5`), the periodic density `ρ(t, x, y) = 1` and
smooth polynomial potential vanishing at `x = 20` with quadratic tangency along `Γ_w` and all four
faces of `Γ_obs` satisfy `SatisfiesHughesBoundaryConditions 20 5 1 70 (hughesSpeed 1 5) ρ φ` while
remaining strictly positive with nonzero gradient at `(5, 1) ∈ hughesCorridorDomain 20 5 1`. -/
theorem satisfiesHughesBoundaryConditions_perforated_witness :
    let fx : ℝ → ℝ := fun x ↦ (20 - x) * (x - 19 / 2) ^ 2 * (x - 21 / 2) ^ 2
    let fy : ℝ → ℝ := fun y ↦ y ^ 2 * (5 - y) ^ 2 * (y - 2) ^ 2 * (y - 3) ^ 2
    let ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ q ↦ fx (q 0) * fy (q 1)
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 1]
    SatisfiesHughesBoundaryConditions 20 5 1 70 (hughesSpeed 1 5) ρ φ ∧
      p₀ ∈ hughesCorridorDomain 20 5 1 ∧ 0 < φ 0 p₀ ∧ ‖spatialGrad (φ 0) p₀‖ ≠ 0 := by
  intro fx fy ρ φ p₀
  have hfx_deriv : ∀ x : ℝ, HasDerivAt fx
      (((-1) * (x - 19 / 2) ^ 2 + (20 - x) * (2 * (x - 19 / 2) * 1)) * (x - 21 / 2) ^ 2 +
        (20 - x) * (x - 19 / 2) ^ 2 * (2 * (x - 21 / 2) * 1)) x := fun x ↦
    hasDerivAt_mul' (hasDerivAt_mul' (hasDerivAt_const_sub 20 x)
      (hasDerivAt_sq' (hasDerivAt_sub_const (19 / 2) x)))
      (hasDerivAt_sq' (hasDerivAt_sub_const (21 / 2) x))
  have hfy_deriv : ∀ y : ℝ, HasDerivAt fy
      (((2 * y * 1 * (5 - y) ^ 2 + y ^ 2 * (2 * (5 - y) * (-1))) * (y - 2) ^ 2 +
          y ^ 2 * (5 - y) ^ 2 * (2 * (y - 2) * 1)) * (y - 3) ^ 2 +
        y ^ 2 * (5 - y) ^ 2 * (y - 2) ^ 2 * (2 * (y - 3) * 1)) y := fun y ↦
    hasDerivAt_mul'
      (hasDerivAt_mul'
        (hasDerivAt_mul' (hasDerivAt_sq' (hasDerivAt_id y))
          (hasDerivAt_sq' (hasDerivAt_const_sub 5 y)))
        (hasDerivAt_sq' (hasDerivAt_sub_const 2 y)))
      (hasDerivAt_sq' (hasDerivAt_sub_const 3 y))
  have hgrad : ∀ t : ℝ, ∀ q : EuclideanSpace ℝ (Fin 2),
      spatialGrad (φ t) q = WithLp.toLp 2
        ![(((-1) * (q 0 - 19 / 2) ^ 2 + (20 - q 0) * (2 * (q 0 - 19 / 2) * 1)) *
            (q 0 - 21 / 2) ^ 2 +
            (20 - q 0) * (q 0 - 19 / 2) ^ 2 * (2 * (q 0 - 21 / 2) * 1)) * fy (q 1),
          fx (q 0) *
            (((2 * q 1 * 1 * (5 - q 1) ^ 2 + q 1 ^ 2 * (2 * (5 - q 1) * (-1))) * (q 1 - 2) ^ 2 +
              q 1 ^ 2 * (5 - q 1) ^ 2 * (2 * (q 1 - 2) * 1)) * (q 1 - 3) ^ 2 +
              q 1 ^ 2 * (5 - q 1) ^ 2 * (q 1 - 2) ^ 2 * (2 * (q 1 - 3) * 1))] := fun t q ↦
    spatialGrad_sep (hfx_deriv (q 0)) (hfy_deriv (q 1))
  refine ⟨⟨?_, ?_, ?_, fun _ _ _ _ ↦ rfl, ?_⟩, ?_, ?_, ?_⟩
  · intro t _ x _ y hy
    rcases hy with rfl | rfl <;> · dsimp only; rw [hgrad t]; simp
  · intro t _ x hx y _
    rcases hx with rfl | rfl <;> · dsimp only; rw [hgrad t]; simp; norm_num
  · intro t _ x _ y hy
    rcases hy with rfl | rfl <;> · dsimp only; rw [hgrad t]; simp; norm_num
  · intro t _ y _; simp [φ, fx]
  · simp only [hughesCorridorDomain_def, hughesObstacle_def, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_Ioo, Set.mem_Icc, not_and_or, not_le, p₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · simp only [φ, fx, fy, p₀, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · intro h0
    have hc0 : spatialGrad (φ 0) p₀ 0 = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (norm_eq_zero.mp h0)
    rw [hgrad 0 p₀] at hc0
    simp only [fy, p₀, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0
    norm_num at hc0

/-- Physical signed Hughes conservation-law flux
`F(ρ, φ_x, φ_y) = (-ρ f(ρ) φ_x / √(φ_x² + φ_y²), -ρ f(ρ) φ_y / √(φ_x² + φ_y²))`. -/
noncomputable def hughesPhysicalFlux (vf ρm ρ φx φy : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(ρ * hughesSpeed vf ρm ρ * φx / Real.sqrt (φx ^ 2 + φy ^ 2)),
    -(ρ * hughesSpeed vf ρm ρ * φy / Real.sqrt (φx ^ 2 + φy ^ 2))]

theorem hughesPhysicalFlux_def (vf ρm ρ φx φy : ℝ) :
    hughesPhysicalFlux vf ρm ρ φx φy =
      WithLp.toLp 2 ![-(ρ * hughesSpeed vf ρm ρ * φx / Real.sqrt (φx ^ 2 + φy ^ 2)),
        -(ρ * hughesSpeed vf ρm ρ * φy / Real.sqrt (φx ^ 2 + φy ^ 2))] := by rfl

/-- `hughesPhysicalFlux` evaluated on `(∂_x φ(p), ∂_y φ(p))` equals `ρ • hughesVelocity`. -/
theorem hughesPhysicalFlux_eq_smul_hughesVelocity (vf ρm ρ : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hughesPhysicalFlux vf ρm ρ (spatialGrad φ p 0) (spatialGrad φ p 1) =
      ρ • hughesVelocity (hughesSpeed vf ρm) φ ρ p := by
  rw [hughesPhysicalFlux_def, hughesVelocity_def, ← norm_spatialGrad_eq_sqrt]
  ext i; fin_cases i
  · change -(ρ * hughesSpeed vf ρm ρ * spatialGrad φ p 0 / ‖spatialGrad φ p‖) =
      ρ * (-(hughesSpeed vf ρm ρ / ‖spatialGrad φ p‖) * spatialGrad φ p 0); ring
  · change -(ρ * hughesSpeed vf ρm ρ * spatialGrad φ p 1 / ‖spatialGrad φ p‖) =
      ρ * (-(hughesSpeed vf ρm ρ / ‖spatialGrad φ p‖) * spatialGrad φ p 1); ring

/-- Unsigned conservation-law flux expression omitting the leading minus sign:
`(+ρ g(ρ) v_f (1 - ρ/ρ_m) φ_x / √(φ_x² + φ_y²), +ρ g(ρ) v_f (1 - ρ/ρ_m) φ_y / √(φ_x² + φ_y²))`. -/
noncomputable def appendixUnsignedFlux (vf ρm : ℝ) (g : ℝ → ℝ) (ρ φx φy : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ρ * g ρ * hughesSpeed vf ρm ρ * φx / Real.sqrt (φx ^ 2 + φy ^ 2),
    ρ * g ρ * hughesSpeed vf ρm ρ * φy / Real.sqrt (φx ^ 2 + φy ^ 2)]

theorem appendixUnsignedFlux_def (vf ρm : ℝ) (g : ℝ → ℝ) (ρ φx φy : ℝ) :
    appendixUnsignedFlux vf ρm g ρ φx φy =
      WithLp.toLp 2 ![ρ * g ρ * hughesSpeed vf ρm ρ * φx / Real.sqrt (φx ^ 2 + φy ^ 2),
        ρ * g ρ * hughesSpeed vf ρm ρ * φy / Real.sqrt (φx ^ 2 + φy ^ 2)] := by rfl

@[simp]
theorem appendixUnsignedFlux_const_one (vf ρm ρ φx φy : ℝ) :
    appendixUnsignedFlux vf ρm (fun _ ↦ 1) ρ φx φy = -hughesPhysicalFlux vf ρm ρ φx φy := by
  ext i; fin_cases i <;> simp [appendixUnsignedFlux_def, hughesPhysicalFlux_def]

/-- **Flux-sign transport-reversal witness**: on `hughesCorridorDomain 20 5 1` under the benchmark
parameters `v_f = 1`, `ρ_m = 5`, `g(ρ) = 1`, the smooth cubic travel-time potential
`φ(x, y) = 2 (20 - x) + (4000 - 30 x² + x³) / 600` (`φ(20, y) = 0`, `‖∇φ(x, y)‖ = w(x)` with
`w(x) = 2 + x (20 - x) / 200`) and `x`-periodic sub-jam crowd profile `ρ(x, y) = 5 (1 - 1 / w(x))`
satisfy the standing Eikonal equation `‖∇φ‖ = 1 / (f(ρ) g(ρ))` across `[0, 20] × [0, 5]`.
At `p = (5, 1) ∈ hughesCorridorDomain 20 5 1`, `hughesPhysicalFlux` points rightward toward the
exit (`F_phys,x(p) = 440 / 361 > 0`) with `-∇ · F_phys(p) = 48 / 6859 = ∂_t ρ(p)`, whereas
`appendixUnsignedFlux` points leftward (`F_app,x(p) = -440 / 361 < 0`) and negates `∂_t ρ(p)`. -/
theorem exists_appendixUnsignedFlux_reversed_transport :
    let w : ℝ → ℝ := fun x ↦ 2 + x * (20 - x) / 200
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun q ↦ 2 * (20 - q 0) + (4000 - 30 * (q 0) ^ 2 + (q 0) ^ 3) / 600
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ 5 * (1 - 1 / w (q 0))
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 1]
    let hughesRhs := spatialDiv
      (fun q ↦ (ρ q * hughesSpeed 1 5 (ρ q) / ‖spatialGrad φ q‖) • spatialGrad φ q) p
    let Fphys : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun q ↦ hughesPhysicalFlux 1 5 (ρ q) (spatialGrad φ q 0) (spatialGrad φ q 1)
    let Fapp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun q ↦ appendixUnsignedFlux 1 5 (fun _ ↦ 1) (ρ q) (spatialGrad φ q 0) (spatialGrad φ q 1)
    p ∈ hughesCorridorDomain 20 5 1 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 20, ∀ y : ℝ, ρ (WithLp.toLp 2 ![x, y]) ∈ Set.Ioo 0 5) ∧
      (∀ y : ℝ, ρ (WithLp.toLp 2 ![0, y]) = ρ (WithLp.toLp 2 ![20, y])) ∧
      (∀ y : ℝ, φ (WithLp.toLp 2 ![20, y]) = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 20, ∀ y : ℝ,
        let q := WithLp.toLp 2 ![x, y]
        ‖spatialGrad φ q‖ = 1 / (hughesSpeed 1 5 (ρ q) * 1)) ∧
      Fphys p 0 = 440 / 361 ∧ 0 < Fphys p 0 ∧
      Fapp p 0 = -(440 / 361) ∧ Fapp p 0 < 0 ∧
      -spatialDiv Fphys p = 48 / 6859 ∧ -spatialDiv Fphys p = hughesRhs ∧
      -spatialDiv Fapp p = -(48 / 6859) ∧ -spatialDiv Fapp p ≠ hughesRhs := by
  intro w φ ρ p hughesRhs Fphys Fapp
  have hw_ge : ∀ x ∈ Set.Icc (0 : ℝ) 20, 2 ≤ w x := fun x hx ↦ by
    have hnn : 0 ≤ x * (20 - x) / 200 :=
      div_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (by norm_num)
    dsimp [w]; linarith
  have hφx_deriv : ∀ x : ℝ,
      HasDerivAt (fun z ↦ 2 * (20 - z) + (4000 - 30 * z ^ 2 + z ^ 3) / 600) (-w x) x := fun x ↦ by
    have h1 := (hasDerivAt_const_sub 20 x).const_mul (2 : ℝ)
    have h2 := hasDerivAt_sq' (hasDerivAt_id x)
    have h3 : HasDerivAt (fun z : ℝ ↦ z ^ 3) (3 * x ^ 2) x :=
      ((hasDerivAt_mul' (hasDerivAt_id x) h2).congr_of_eventuallyEq
        (.of_forall fun z ↦ by dsimp; ring)).congr_deriv (by dsimp; ring)
    have hnum : HasDerivAt (fun z : ℝ ↦ 4000 - 30 * z ^ 2 + z ^ 3)
        (0 - 30 * (2 * x * 1) + 3 * x ^ 2) x :=
      (((hasDerivAt_const x (4000 : ℝ)).sub (h2.const_mul 30)).add h3).congr_of_eventuallyEq
        (.of_forall fun _ ↦ rfl)
    convert (h1.add (hnum.div_const 600)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) using 1
    dsimp [w]; ring
  have hgrad : ∀ q : EuclideanSpace ℝ (Fin 2),
      spatialGrad φ q = WithLp.toLp 2 ![-w (q 0), 0] := fun q ↦ by
    simpa [φ] using spatialGrad_sep (hφx_deriv (q 0)) (hasDerivAt_const (q 1) (1 : ℝ))
  have hnorm : ∀ {q : EuclideanSpace ℝ (Fin 2)}, 0 < w (q 0) → ‖spatialGrad φ q‖ = w (q 0) :=
    fun {q} hw ↦ by
      rw [norm_spatialGrad_eq_sqrt, hgrad q]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_sq,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact Real.sqrt_sq hw.le
  have hFphys_eq : Fphys =
      fun q ↦ -((ρ q * hughesSpeed 1 5 (ρ q) / ‖spatialGrad φ q‖) • spatialGrad φ q) := by
    ext q i; dsimp only [Fphys]; rw [hughesPhysicalFlux_eq_smul_hughesVelocity]
    simp only [hughesVelocity_def, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
  have hFapp_eq : Fapp = fun q ↦ -Fphys q := by ext q i; simp [Fapp, Fphys]
  have hFphys_on : ∀ q : EuclideanSpace ℝ (Fin 2), 0 < w (q 0) →
      Fphys q = WithLp.toLp 2 ![5 * ((w (q 0))⁻¹ - ((w (q 0))⁻¹) ^ 2), 0] := fun q hw ↦ by
    have hsqrt : Real.sqrt ((-w (q 0)) ^ 2 + 0 ^ 2) = w (q 0) := by
      simp only [neg_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact Real.sqrt_sq hw.le
    dsimp only [Fphys]; rw [hgrad q]
    ext i; fin_cases i
    · change -(ρ q * hughesSpeed 1 5 (ρ q) * (-w (q 0)) / Real.sqrt ((-w (q 0)) ^ 2 + 0 ^ 2)) =
        5 * ((w (q 0))⁻¹ - ((w (q 0))⁻¹) ^ 2)
      rw [hsqrt]; dsimp [ρ, hughesSpeed]; field_simp [hw.ne']; ring
    · simp [hughesPhysicalFlux_def]
  have hdiv_phys_val : -spatialDiv Fphys p = 48 / 6859 := by
    let l0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin 2 ↦ ℝ) 0
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun q ↦ (5 * ((w (q 0))⁻¹ - ((w (q 0))⁻¹) ^ 2)) • e0
    have hev : Fphys =ᶠ[nhds p] g := by
      have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) | 0 < w (q 0)} :=
        isOpen_lt continuous_const (continuous_const.add
          ((l0.continuous.mul (continuous_const.sub l0.continuous)).div_const 200))
      have hp_mem : p ∈ {q : EuclideanSpace ℝ (Fin 2) | 0 < w (q 0)} := by
        change 0 < w 5; norm_num [w]
      filter_upwards [hopen.mem_nhds hp_mem] with q hq
      rw [hFphys_on q hq]; ext i; fin_cases i <;> simp [g, e0, EuclideanSpace.single]
    have hw_deriv : HasDerivAt w ((1 * (20 - 5) + 5 * (-1)) / 200) 5 := by
      have hmul := (hasDerivAt_mul' (hasDerivAt_id 5) (hasDerivAt_const_sub 20 5)).div_const 200
      exact (((hasDerivAt_const 5 (2 : ℝ)).add hmul).congr_of_eventuallyEq
        (.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    have hinv_deriv : HasDerivAt (fun x ↦ (w x)⁻¹)
        (-((1 * (20 - 5) + 5 * (-1)) / 200) / w 5 ^ 2) 5 :=
      (hw_deriv.inv (by norm_num [w])).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    have hsq_deriv := hasDerivAt_sq' hinv_deriv
    have hdiff_deriv : HasDerivAt (fun x ↦ 5 * ((w x)⁻¹ - ((w x)⁻¹) ^ 2))
        (5 * (-((1 * (20 - 5) + 5 * (-1)) / 200) / w 5 ^ 2 -
          2 * (w 5)⁻¹ * (-((1 * (20 - 5) + 5 * (-1)) / 200) / w 5 ^ 2))) 5 :=
      ((hinv_deriv.sub hsq_deriv).const_mul (5 : ℝ)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    have hsc_deriv := hdiff_deriv.comp_hasFDerivAt p l0.hasFDerivAt
    have hg_fd : HasFDerivAt g
        (((5 * (-((1 * (20 - 5) + 5 * (-1)) / 200) / w 5 ^ 2 -
          2 * (w 5)⁻¹ * (-((1 * (20 - 5) + 5 * (-1)) / 200) / w 5 ^ 2))) • l0).smulRight e0) p :=
      (hsc_deriv.smul_const e0).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    have hdiv_g : spatialDiv g p = -(48 / 6859 : ℝ) := by
      rw [spatialDiv_def, hg_fd.fderiv]
      simp [l0, e0, EuclideanSpace.single]; norm_num [w]
    rw [spatialDiv_def, hev.fderiv_eq, ← spatialDiv_def, hdiv_g]; norm_num
  have hdiv_phys : -spatialDiv Fphys p = hughesRhs := by rw [hFphys_eq, spatialDiv_neg, neg_neg]
  have hdiv_app : -spatialDiv Fapp p = -hughesRhs := by
    rw [hFapp_eq, spatialDiv_neg, neg_neg, ← hdiv_phys, neg_neg]
  have hFp0 : Fphys p 0 = 440 / 361 := by
    rw [hFphys_on p (by change 0 < w 5; norm_num [w])]
    simp only [Matrix.cons_val_zero]; norm_num [w, p]
  have hFa0 : Fapp p 0 = -(440 / 361 : ℝ) := by rw [hFapp_eq]; simp [hFp0]
  refine ⟨?_, fun x hx y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun x hx y ↦ ?_, hFp0, by linarith,
    hFa0, by linarith, hdiv_phys_val, hdiv_phys,
    by rw [hdiv_app, ← hdiv_phys, hdiv_phys_val]; norm_num⟩
  · simp only [hughesCorridorDomain_def, hughesObstacle_def, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_Ioo, Set.mem_Icc, not_and_or, not_le, p, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · have hw2 := hw_ge x hx
    dsimp only [ρ, Matrix.cons_val_zero]
    refine ⟨?_, ?_⟩
    · have : 1 / w x < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    · have : 0 < 1 / w x := div_pos zero_lt_one (by linarith)
      linarith
  · dsimp only [ρ, Matrix.cons_val_zero]; norm_num [w]
  · dsimp only [φ, Matrix.cons_val_zero]; norm_num
  · dsimp only
    have hw2 := hw_ge x hx
    have hw_pos : 0 < w (WithLp.toLp 2 ![x, y] 0) := by dsimp; linarith
    rw [hnorm hw_pos]
    dsimp [ρ, hughesSpeed, Matrix.cons_val_zero]
    field_simp [show w x ≠ 0 by linarith]; ring

/-! ### 2. 2D Gaussian Initial Condition and Constant-Mass Normalization -/

/-- Two-dimensional anisotropic Gaussian initial crowd density
`ρ₀(x, y) = Γ₀ exp(-(x - x₀)² / (2 σ_x²) - (y - y₀)² / (2 σ_y²))`. -/
noncomputable def gaussianInitialDensity (Γ₀ x₀ y₀ σx σy : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Γ₀ * Real.exp (-(p 0 - x₀) ^ 2 / (2 * σx ^ 2) - (p 1 - y₀) ^ 2 / (2 * σy ^ 2))

theorem gaussianInitialDensity_def (Γ₀ x₀ y₀ σx σy : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    gaussianInitialDensity Γ₀ x₀ y₀ σx σy p =
      Γ₀ * Real.exp (-(p 0 - x₀) ^ 2 / (2 * σx ^ 2) - (p 1 - y₀) ^ 2 / (2 * σy ^ 2)) := by rfl

@[simp, grind =]
theorem gaussianInitialDensity_center (Γ₀ x₀ y₀ σx σy : ℝ) :
    gaussianInitialDensity Γ₀ x₀ y₀ σx σy (WithLp.toLp 2 ![x₀, y₀]) = Γ₀ := by
  simp [gaussianInitialDensity_def]

theorem gaussianInitialDensity_eq_mul_one (Γ₀ x₀ y₀ σx σy : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    gaussianInitialDensity Γ₀ x₀ y₀ σx σy p =
      Γ₀ * gaussianInitialDensity 1 x₀ y₀ σx σy p := by simp [gaussianInitialDensity_def]

/-- Strict positivity of `gaussianInitialDensity` everywhere on `ℝ²` whenever `0 < Γ₀`. -/
theorem gaussianInitialDensity_pos {Γ₀ : ℝ} (hΓ₀ : 0 < Γ₀) (x₀ y₀ σx σy : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : 0 < gaussianInitialDensity Γ₀ x₀ y₀ σx σy p :=
  mul_pos hΓ₀ (Real.exp_pos _)

theorem gaussianInitialDensity_nonneg {Γ₀ : ℝ} (hΓ₀ : 0 ≤ Γ₀) (x₀ y₀ σx σy : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ gaussianInitialDensity Γ₀ x₀ y₀ σx σy p :=
  mul_nonneg hΓ₀ (Real.exp_pos _).le

/-- Pointwise upper bound `gaussianInitialDensity Γ₀ x₀ y₀ σx σy p ≤ Γ₀` for `0 ≤ Γ₀`. -/
theorem gaussianInitialDensity_le {Γ₀ : ℝ} (hΓ₀ : 0 ≤ Γ₀) (x₀ y₀ σx σy : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : gaussianInitialDensity Γ₀ x₀ y₀ σx σy p ≤ Γ₀ := by
  rw [gaussianInitialDensity_def]
  have hexp_le :
      Real.exp (-(p 0 - x₀) ^ 2 / (2 * σx ^ 2) - (p 1 - y₀) ^ 2 / (2 * σy ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    have h1 : 0 ≤ (p 0 - x₀) ^ 2 / (2 * σx ^ 2) := by positivity
    have h2 : 0 ≤ (p 1 - y₀) ^ 2 / (2 * σy ^ 2) := by positivity
    linarith
  nlinarith

/-- Continuity of `gaussianInitialDensity` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_gaussianInitialDensity (Γ₀ x₀ y₀ σx σy : ℝ) :
    Continuous (gaussianInitialDensity Γ₀ x₀ y₀ σx σy) := by
  unfold gaussianInitialDensity
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  fun_prop

/-- Lebesgue integrability of `gaussianInitialDensity` on any finite-volume domain `Ω ⊆ ℝ²`. -/
theorem integrableOn_gaussianInitialDensity (Γ₀ x₀ y₀ σx σy : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : volume Ω < ⊤) :
    IntegrableOn (gaussianInitialDensity Γ₀ x₀ y₀ σx σy) Ω volume := by
  let _ : Fact (volume Ω < ⊤) := ⟨hΩ⟩
  refine Integrable.of_bound
    (continuous_gaussianInitialDensity Γ₀ x₀ y₀ σx σy).aestronglyMeasurable |Γ₀|
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, gaussianInitialDensity_eq_mul_one, abs_mul,
    abs_of_pos (gaussianInitialDensity_pos zero_lt_one x₀ y₀ σx σy p)]
  exact mul_le_of_le_one_right (abs_nonneg _) (gaussianInitialDensity_le zero_le_one x₀ y₀ σx σy p)

/-- Strict positivity of the unnormalized Gaussian mass integral on any positive-finite-volume
domain `Ω ⊆ ℝ²`. -/
theorem setIntegral_gaussianInitialDensity_pos (x₀ y₀ σx σy : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_pos : 0 < volume Ω) (hΩ_fin : volume Ω < ⊤) :
    0 < ∫ p in Ω, gaussianInitialDensity 1 x₀ y₀ σx σy p := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (.of_forall fun p ↦ gaussianInitialDensity_nonneg zero_le_one x₀ y₀ σx σy p)
    (integrableOn_gaussianInitialDensity 1 x₀ y₀ σx σy hΩ_fin)]
  have hsupp : Function.support (gaussianInitialDensity 1 x₀ y₀ σx σy) = Set.univ := by
    ext p; simp [(gaussianInitialDensity_pos zero_lt_one x₀ y₀ σx σy p).ne']
  rwa [hsupp, Set.univ_inter]

/-- **Exact constant-mass normalization for 2D Gaussian initial crowd densities**: for any domain
`Ω ⊆ ℝ²` with `0 < volume Ω < ⊤` and target crowd mass `0 < m`, `Γ₀ = m / I₀` satisfies `0 < Γ₀`
and `∫ p in Ω, gaussianInitialDensity Γ₀ x₀ y₀ σx σy p = m`. -/
theorem setIntegral_gaussianInitialDensity_normalized (x₀ y₀ σx σy : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ_pos : 0 < volume Ω) (hΩ_fin : volume Ω < ⊤) {m : ℝ} (hm : 0 < m) :
    let I₀ := ∫ p in Ω, gaussianInitialDensity 1 x₀ y₀ σx σy p
    let Γ₀ := m / I₀
    0 < Γ₀ ∧ ∫ p in Ω, gaussianInitialDensity Γ₀ x₀ y₀ σx σy p = m := by
  intro I₀ Γ₀
  have hI₀ : 0 < I₀ := setIntegral_gaussianInitialDensity_pos x₀ y₀ σx σy hΩ_pos hΩ_fin
  refine ⟨div_pos hm hI₀, ?_⟩
  simp_rw [gaussianInitialDensity_eq_mul_one Γ₀]
  rw [integral_const_mul Γ₀ _, div_mul_cancel₀ m hI₀.ne']

/-- Measurability, positive volume, and finite volume of `hughesCorridorDomain L H Lobs` whenever
`0 ≤ Lobs < L` and `0 < H` (including `L = 20, H = 5, L_obs = 1`). -/
theorem volume_hughesCorridorDomain_pos_and_lt_top {L H Lobs : ℝ}
    (hLobs_nn : 0 ≤ Lobs) (hL : Lobs < L) (hH : 0 < H) :
    MeasurableSet (hughesCorridorDomain L H Lobs) ∧
      0 < volume (hughesCorridorDomain L H Lobs) ∧
      volume (hughesCorridorDomain L H Lobs) < ⊤ := by
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hmeas : MeasurableSet (hughesCorridorDomain L H Lobs) :=
    ((isOpen_Ioo.preimage hc0).inter (isOpen_Ioo.preimage hc1)).measurableSet.diff
      ((isClosed_Icc.preimage hc0).inter (isClosed_Icc.preimage hc1)).measurableSet
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(L - Lobs) / 4, H / 2]
  let r : ℝ := min ((L - Lobs) / 8) (H / 4)
  have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
  have hball_sub : Metric.ball c r ⊆ hughesCorridorDomain L H Lobs := fun p hp ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have hp0_abs : |p 0 - (L - Lobs) / 4| < r :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p - c) 0).trans_lt hp
    have hp1_abs : |p 1 - H / 2| < r :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p - c) 1).trans_lt hp
    have hr1 : r ≤ (L - Lobs) / 8 := min_le_left _ _
    have hr2 : r ≤ H / 4 := min_le_right _ _
    refine ⟨⟨⟨by linarith [(abs_lt.mp hp0_abs).1], by linarith [(abs_lt.mp hp0_abs).2]⟩,
      ⟨by linarith [(abs_lt.mp hp1_abs).1], by linarith [(abs_lt.mp hp1_abs).2]⟩⟩,
      fun hobs ↦ by linarith [(abs_lt.mp hp0_abs).2, hobs.1.1]⟩
  have hvol_pos : 0 < volume (hughesCorridorDomain L H Lobs) := by
    refine lt_of_lt_of_le ?_ (measure_mono hball_sub)
    rw [EuclideanSpace.volume_ball_fin_two]
    exact (ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hr_pos).ne')
      (ENNReal.ofReal_pos.mpr Real.pi_pos).ne').bot_lt
  have hsub_big : hughesCorridorDomain L H Lobs ⊆ Metric.ball 0 (L + H + 1) := fun p hp ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖p‖ ^ 2 < (L + H + 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [hp.1.1.1, hp.1.1.2, hp.1.2.1, hp.1.2.2]
    nlinarith [norm_nonneg p]
  have hvol_fin : volume (hughesCorridorDomain L H Lobs) < ⊤ := by
    refine (measure_mono hsub_big).trans_lt ?_
    rw [EuclideanSpace.volume_ball_fin_two]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  exact ⟨hmeas, hvol_pos, hvol_fin⟩


end Papers.arxiv_2510_17657
