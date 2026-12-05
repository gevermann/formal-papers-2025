module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linwan Feng, David Shirokoff, Wooyoung
   Choi, "Preconditioning and Linearly Implicit Time Integration for the Serre-Green-Naghdi
   Equations", arXiv:2506.16045v1, https://arxiv.org/abs/2506.16045v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PeriodicHDiv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Serre-Green-Naghdi Equations, Constraint Form, Conservation Laws, and Solitary Waves
Formalizes the continuous 2D Serre-Green-Naghdi (dispersive shallow water) PDEs, their equivalent
index-1 constraint formulation, flat-bathymetry conservation laws for mass, momentum, and total
energy on the rectangular 2-torus, and the exact traveling solitary wave solution in
`arXiv:2506.16045v1` under standard Lean axioms.

## Main declarations
* `depthAveragedVelocity`, `depthAveragedVelocity_of_z_indep`: vertical depth-averaging and
  recovery of vertically uniform velocity fields.
* `spatialGrad`, `spatialDiv`, `convectiveDeriv`, `secondDirDeriv`, `momentumFluxDiv`,
  `momentumFluxDiv_eq`: Euclidean spatial differential operators and momentum-flux identity.
* `sgnScalarG`, `sgnScalarF`, `sgnStrongOp`, `sgnConstraintForcing`: dispersive acceleration
  scalars, strong elliptic constraint operator, and forcing.
* `IsSGNSolution`, `IsSGNConstraintSolution`,
  `isSGNSolution_and_eq_sgnStrongOp_iff_isSGNConstraintSolution`: classical equivalence between
  standard SGN and its constraint formulation.
* `sgnFlatPotential`, `sgnPeriodicMass`, `sgnPeriodicMomentum`, `sgnPeriodicEnergy`:
  flat-bathymetry potential and doubly-periodic conservation laws.
* `solitarySpeed`, `solitaryWidth`, `solitaryEta`, `solitaryVel`, `isSGNSolution_solitary`,
  `isSGNConstraintSolution_solitary`: smooth 2D solitary wave solution.

## Source correspondence
* Section 2.1 (`Eq:DepthAvV`, `Eq:dswe`, `Eq:defGF`): `depthAveragedVelocity`,
  `depthAveragedVelocity_of_z_indep`, `depthAveragedVelocity_of_z_indep_pos`, `sgnScalarG`,
  `sgnScalarF`, `IsSGNSolution`.
* Section 2.2 (`Eq:MomEq`, `Def:G`, `Eq:DSWEcf`, `Def:bigF`): `sgnStrongOp`,
  `sgnStrongOp_of_spatialGrad_eq_zero`, `momentumFluxDiv`, `sgnConstraintForcing`,
  `sgnMomentumEq`, `IsSGNConstraintSolution`, `sgnVelocityEq_iff_sgnMomentumEq`,
  `timeDerivVec_sgnStrongOp`, `isSGNSolution_and_eq_sgnStrongOp_iff_isSGNConstraintSolution`.
* Section 2.2, Remark 1 (`rmk:dswe_as_constraint`, `Eq:ConservativeForm`): `sgnFlatPotential`,
  `sgnConstraintForcing_const_bathymetry`, `sgnConservativeMomentum_of_const_bathymetry`,
  `sgnPeriodicMass`, `sgnPeriodicMomentum`, `sgnPeriodicEnergy`, `deriv_sgnPeriodicMass_eq_zero`,
  `deriv_sgnPeriodicMomentum_eq_zero`, `deriv_sgnPeriodicEnergy_eq_zero`,
  `sgnPeriodicMass_eq_init`, `sgnPeriodicMomentum_eq_init`, `sgnPeriodicEnergy_eq_init`.
* Section 6 (`ExSleta`, `ExSlu`): `solitarySpeed`, `solitaryWidth`, `solitaryPhase`,
  `solitaryEta`, `solitaryZeta`, `solitaryScalarVel`, `solitaryVel`, `isSGNSolution_solitary`,
  `isSGNConstraintSolution_solitary`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2506_16045

open MeasureTheory
open scoped ContDiff InnerProductSpace

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev proj2 (i : Fin 2) : Vec2 →L[ℝ] ℝ := EuclideanSpace.proj i

/-! ## Depth-Averaged Horizontal Velocity -/
section DepthAvg
variable (u3 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
  (uBar : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
  (h : EuclideanSpace ℝ (Fin 2) → ℝ) (ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
  (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
/-- Depth-averaged horizontal velocity over the vertical water column `[-h(x), ζ(x, t)]`. -/
noncomputable def depthAveragedVelocity : EuclideanSpace ℝ (Fin 2) :=
  (ζ x t + h x)⁻¹ • ∫ z in (-h x)..(ζ x t), u3 x z t
/-- Unapplied definitional formula for `depthAveragedVelocity`. -/
theorem depthAveragedVelocity_def : depthAveragedVelocity u3 h ζ =
    fun x t ↦ (ζ x t + h x)⁻¹ • ∫ z in (-h x)..(ζ x t), u3 x z t := by rfl
/-- Pointwise evaluation formula for `depthAveragedVelocity`. -/
@[simp] theorem depthAveragedVelocity_apply : depthAveragedVelocity u3 h ζ x t =
    (ζ x t + h x)⁻¹ • ∫ z in (-h x)..(ζ x t), u3 x z t := by rfl
/-- Depth-averaging a `z`-independent velocity profile recovers it if `ζ(x, t) + h(x) ≠ 0`. -/
theorem depthAveragedVelocity_of_z_indep (hu : ∀ z : ℝ, u3 x z t = uBar x t)
    (hdepth : ζ x t + h x ≠ 0) : depthAveragedVelocity u3 h ζ x t = uBar x t := by
  rw [depthAveragedVelocity_apply, show (fun z ↦ u3 x z t) = fun _ ↦ uBar x t from funext hu,
    intervalIntegral.integral_const, sub_neg_eq_add, inv_smul_smul₀ hdepth]
/-- Depth-averaging recovers a `z`-independent velocity when `0 < h(x) + ζ(x, t)`. -/
theorem depthAveragedVelocity_of_z_indep_pos (hu : ∀ z : ℝ, u3 x z t = uBar x t)
    (hpos : 0 < h x + ζ x t) : depthAveragedVelocity u3 h ζ x t = uBar x t :=
  depthAveragedVelocity_of_z_indep u3 uBar h ζ x t hu (by linarith)
end DepthAvg

/-! ## Spatial Differential Operators and Dispersive SGN Quantities -/
section SpatialOps
variable (f η h : EuclideanSpace ℝ (Fin 2) → ℝ)
  (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
/-- Horizontal Euclidean gradient `∇f(x)` of a scalar field on `ℝ²`. -/
noncomputable def spatialGrad : EuclideanSpace ℝ (Fin 2) := gradient f x
/-- Unapplied definitional formula for `spatialGrad`. -/
theorem spatialGrad_def : spatialGrad f = fun x ↦ gradient f x := by rfl
/-- Pointwise evaluation formula for `spatialGrad`. -/
@[simp] theorem spatialGrad_apply : spatialGrad f x = gradient f x := by rfl
/-- Horizontal Euclidean divergence `∇ · u(x)` of a vector field on `ℝ²`. -/
noncomputable def spatialDiv : ℝ :=
  ∑ i : Fin 2, fderiv ℝ (fun y ↦ (u y).ofLp i) x (EuclideanSpace.single i 1)
/-- Unapplied definitional formula for `spatialDiv`. -/
theorem spatialDiv_def : spatialDiv u =
    fun x ↦ ∑ i : Fin 2, fderiv ℝ (fun y ↦ (u y).ofLp i) x (EuclideanSpace.single i 1) := by rfl
/-- Pointwise evaluation formula for `spatialDiv`. -/
@[simp] theorem spatialDiv_apply : spatialDiv u x =
    ∑ i : Fin 2, fderiv ℝ (fun y ↦ (u y).ofLp i) x (EuclideanSpace.single i 1) := by rfl
/-- Directional convective derivative `(u · ∇) v` of a vector field `v` along `u` on `ℝ²`. -/
noncomputable def convectiveDeriv : EuclideanSpace ℝ (Fin 2) := fderiv ℝ v x (u x)
/-- Unapplied definitional formula for `convectiveDeriv`. -/
theorem convectiveDeriv_def : convectiveDeriv u v = fun x ↦ fderiv ℝ v x (u x) := by rfl
/-- Pointwise evaluation formula for `convectiveDeriv`. -/
@[simp] theorem convectiveDeriv_apply : convectiveDeriv u v x = fderiv ℝ v x (u x) := by rfl
/-- Iterated advective derivative `(u · ∇)² h(x) = (u · ∇)(u · ∇ h)(x)` on `ℝ²`. -/
noncomputable def secondDirDeriv (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ h y (u y)) x (u x)
/-- Unapplied definitional formula for `secondDirDeriv`. -/
theorem secondDirDeriv_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    secondDirDeriv u h = fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ h y (u y)) x (u x) := by rfl
/-- Pointwise evaluation formula for `secondDirDeriv`. -/
@[simp] theorem secondDirDeriv_apply (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    secondDirDeriv u h x = fderiv ℝ (fun y ↦ fderiv ℝ h y (u y)) x (u x) := by rfl
/-- Divergence `∇(η u ⊗ u)` of the depth-weighted horizontal momentum flux tensor on `ℝ²`. -/
noncomputable def momentumFluxDiv : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ spatialDiv (fun y ↦ (η y * (u y).ofLp i) • u y) x
/-- Unapplied definitional formula for `momentumFluxDiv`. -/
theorem momentumFluxDiv_def : momentumFluxDiv η u = fun x ↦
    WithLp.toLp 2 fun i : Fin 2 ↦ spatialDiv (fun y ↦ (η y * (u y).ofLp i) • u y) x := by rfl
/-- Coordinate evaluation formula for `momentumFluxDiv`. -/
@[simp] theorem momentumFluxDiv_ofLp (i : Fin 2) :
    (momentumFluxDiv η u x).ofLp i = spatialDiv (fun y ↦ (η y * (u y).ofLp i) • u y) x := by rfl
/-- Coordinate formula expressing `(spatialGrad f x).ofLp i` as a directional derivative. -/
theorem spatialGrad_ofLp (i : Fin 2) :
    (spatialGrad f x).ofLp i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have hi : ⟪EuclideanSpace.single i (1 : ℝ), gradient f x⟫_ℝ = (gradient f x).ofLp i := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;> simp
  rw [spatialGrad_apply, ← hi, inner_gradient_right, conj_trivial]
/-- The spatial gradient of a constant scalar field vanishes identically. -/
theorem spatialGrad_const (c : ℝ) : spatialGrad (fun _ ↦ c) x = 0 := by
  ext i; rw [spatialGrad_ofLp]; simp
/-- The second directional derivative of a constant bathymetry profile vanishes identically. -/
theorem secondDirDeriv_const (h₀ : ℝ) : secondDirDeriv u (fun _ ↦ h₀) x = 0 := by simp
/-- The second directional derivative vanishes whenever `spatialGrad h = 0` everywhere. -/
theorem secondDirDeriv_of_spatialGrad_eq_zero {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ∀ y, spatialGrad h y = 0) : secondDirDeriv u h x = 0 := by
  have hfd : ∀ y, fderiv ℝ h y = 0 := fun y ↦ by
    ext w; have hw : w = w.ofLp 0 • EuclideanSpace.single 0 (1 : ℝ) +
        w.ofLp 1 • EuclideanSpace.single 1 (1 : ℝ) := by ext j; fin_cases j <;> simp
    rw [hw, map_add, map_smul, map_smul, ← spatialGrad_ofLp, ← spatialGrad_ofLp, hh y]; simp
  simp [hfd]
end SpatialOps

/-- Partial time derivative `∂_t η(x, t)` of a time-dependent scalar field on `ℝ² × ℝ`. -/
noncomputable def timeDerivScalar (η : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ := deriv (fun s ↦ η x s) t
/-- Unapplied definitional formula for `timeDerivScalar`. -/
theorem timeDerivScalar_def (η : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    timeDerivScalar η = fun x t ↦ deriv (fun s ↦ η x s) t := by rfl
/-- Pointwise evaluation formula for `timeDerivScalar`. -/
@[simp] theorem timeDerivScalar_apply (η : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    timeDerivScalar η x t = deriv (fun s ↦ η x s) t := by rfl
/-- Partial time derivative `∂_t u(x, t)` of a time-dependent vector field on `ℝ² × ℝ`. -/
noncomputable def timeDerivVec (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) := deriv (fun s ↦ u x s) t
/-- Unapplied definitional formula for `timeDerivVec`. -/
theorem timeDerivVec_def (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) :
    timeDerivVec u = fun x t ↦ deriv (fun s ↦ u x s) t := by rfl
/-- Pointwise evaluation formula for `timeDerivVec`. -/
@[simp] theorem timeDerivVec_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    timeDerivVec u x t = deriv (fun s ↦ u x s) t := by rfl
private theorem spatialGrad_add {f g : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialGrad (fun y ↦ f y + g y) x = spatialGrad f x + spatialGrad g x := by
  ext i; simp only [WithLp.ofLp_add, Pi.add_apply, spatialGrad_ofLp]
  exact congr_arg (fun L ↦ L (EuclideanSpace.single i 1)) (fderiv_add hf hg)
private theorem spatialGrad_sub {f g : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialGrad (fun y ↦ f y - g y) x = spatialGrad f x - spatialGrad g x := by
  ext i; simp only [WithLp.ofLp_sub, Pi.sub_apply, spatialGrad_ofLp]
  exact congr_arg (fun L ↦ L (EuclideanSpace.single i 1)) (fderiv_sub hf hg)
private theorem spatialGrad_neg (f : Vec2 → ℝ) (x : Vec2) :
    spatialGrad (fun y ↦ -f y) x = -spatialGrad f x := by
  ext i; simp only [WithLp.ofLp_neg, Pi.neg_apply, spatialGrad_ofLp]
  exact congr_arg (fun L : Vec2 →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) fderiv_fun_neg

/-- Product-rule expansion of `momentumFluxDiv` into mass-divergence and convective parts. -/
theorem momentumFluxDiv_eq {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hη : DifferentiableAt ℝ η x) (hu : DifferentiableAt ℝ u x) : momentumFluxDiv η u x =
      spatialDiv (fun y ↦ η y • u y) x • u x + η x • convectiveDeriv u u x := by
  have hui : ∀ k : Fin 2, DifferentiableAt ℝ (fun y ↦ (u y).ofLp k) x := fun k ↦
    (proj2 k).differentiableAt.comp x hu
  ext i; have hconv : (fderiv ℝ u x (u x)).ofLp i = ∑ j : Fin 2,
      (u x).ofLp j * fderiv ℝ (fun y ↦ (u y).ofLp i) x (EuclideanSpace.single j 1) := by
    have hp : (fderiv ℝ u x (u x)).ofLp i = fderiv ℝ (fun y ↦ (u y).ofLp i) x (u x) := by
      have hfd := ((proj2 i).hasFDerivAt.comp x hu.hasFDerivAt).fderiv
      change ((proj2 i).comp (fderiv ℝ u x)) (u x) = _; rw [← hfd]; rfl
    rw [hp]; conv_lhs =>
      rw [show u x = ∑ j : Fin 2, (u x).ofLp j • EuclideanSpace.single j (1 : ℝ) by
        ext k; fin_cases k <;> simp [Fin.sum_univ_two]]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  simp only [momentumFluxDiv_ofLp, spatialDiv_apply, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, convectiveDeriv_apply, Finset.sum_mul]
  rw [hconv, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change fderiv ℝ (fun y ↦ ((η y * (u y).ofLp i) • u y).ofLp j) x (EuclideanSpace.single j 1) = _
  rw [show (fun y : Vec2 ↦ ((η y * (u y).ofLp i) • u y).ofLp j) =
      (fun y ↦ η y * (u y).ofLp j) * (fun y ↦ (u y).ofLp i) from funext fun y ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]; ring,
    ((hη.fun_mul (hui j)).hasFDerivAt.mul (hui i).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

section SGNDefs
variable (η h : EuclideanSpace ℝ (Fin 2) → ℝ)
  (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
  (ut : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
  (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ)

/-- Dispersive vertical-acceleration scalar `G(u)` of the Serre-Green-Naghdi velocity equation. -/
noncomputable def sgnScalarG : ℝ := spatialDiv (fun y ↦ timeDerivVec ut y t) x +
  ⟪ut x t, spatialGrad (spatialDiv (fun y ↦ ut y t)) x⟫_ℝ - (spatialDiv (fun y ↦ ut y t) x) ^ 2
/-- Unapplied definitional formula for `sgnScalarG`. -/
theorem sgnScalarG_def : sgnScalarG ut = fun x t ↦ spatialDiv (fun y ↦ timeDerivVec ut y t) x +
    ⟪ut x t, spatialGrad (spatialDiv (fun y ↦ ut y t)) x⟫_ℝ -
    (spatialDiv (fun y ↦ ut y t) x) ^ 2 := by rfl
/-- Pointwise evaluation formula for `sgnScalarG`. -/
@[simp] theorem sgnScalarG_apply : sgnScalarG ut x t =
    spatialDiv (fun y ↦ timeDerivVec ut y t) x +
      ⟪ut x t, spatialGrad (spatialDiv (fun y ↦ ut y t)) x⟫_ℝ -
      (spatialDiv (fun y ↦ ut y t) x) ^ 2 := by rfl
/-- Bathymetry-induced vertical-acceleration scalar `F(h, u)` of the Serre-Green-Naghdi system. -/
noncomputable def sgnScalarF : ℝ :=
  ⟪timeDerivVec ut x t, spatialGrad h x⟫_ℝ + secondDirDeriv (fun y ↦ ut y t) h x
/-- Unapplied definitional formula for `sgnScalarF`. -/
theorem sgnScalarF_def : sgnScalarF h ut = fun x t ↦
    ⟪timeDerivVec ut x t, spatialGrad h x⟫_ℝ + secondDirDeriv (fun y ↦ ut y t) h x := by rfl
/-- Pointwise evaluation formula for `sgnScalarF`. -/
@[simp] theorem sgnScalarF_apply : sgnScalarF h ut x t =
    ⟪timeDerivVec ut x t, spatialGrad h x⟫_ℝ + secondDirDeriv (fun y ↦ ut y t) h x := by rfl
/-- Strong variable-coefficient elliptic operator `G_{η, h} u` of the constraint system. -/
noncomputable def sgnStrongOp : EuclideanSpace ℝ (Fin 2) :=
  η x • u x - spatialGrad (fun y ↦ (1 / 3) * η y ^ 3 * spatialDiv u y) x -
    spatialGrad (fun y ↦ (1 / 2) * η y ^ 2 * ⟪spatialGrad h y, u y⟫_ℝ) x +
    ((1 / 2) * η x ^ 2 * spatialDiv u x) • spatialGrad h x +
    (η x * ⟪spatialGrad h x, u x⟫_ℝ) • spatialGrad h x
/-- Unapplied definitional formula for `sgnStrongOp`. -/
theorem sgnStrongOp_def : sgnStrongOp η h u = fun x ↦
    η x • u x - spatialGrad (fun y ↦ (1 / 3) * η y ^ 3 * spatialDiv u y) x -
      spatialGrad (fun y ↦ (1 / 2) * η y ^ 2 * ⟪spatialGrad h y, u y⟫_ℝ) x +
      ((1 / 2) * η x ^ 2 * spatialDiv u x) • spatialGrad h x +
      (η x * ⟪spatialGrad h x, u x⟫_ℝ) • spatialGrad h x := by rfl
/-- Pointwise evaluation formula for `sgnStrongOp`. -/
@[simp] theorem sgnStrongOp_apply : sgnStrongOp η h u x = η x • u x -
      spatialGrad (fun y ↦ (1 / 3) * η y ^ 3 * spatialDiv u y) x -
      spatialGrad (fun y ↦ (1 / 2) * η y ^ 2 * ⟪spatialGrad h y, u y⟫_ℝ) x +
      ((1 / 2) * η x ^ 2 * spatialDiv u x) • spatialGrad h x +
      (η x * ⟪spatialGrad h x, u x⟫_ℝ) • spatialGrad h x := by rfl
/-- When `spatialGrad h = 0` everywhere, the bathymetry terms in `sgnStrongOp` vanish. -/
theorem sgnStrongOp_of_spatialGrad_eq_zero {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ∀ y, spatialGrad h y = 0) : sgnStrongOp η h u x =
      η x • u x - spatialGrad (fun y ↦ (1 / 3) * η y ^ 3 * spatialDiv u y) x := by
  simp only [sgnStrongOp_apply, hh, inner_zero_left, mul_zero, smul_zero, add_zero,
    spatialGrad_const, sub_zero]
/-- Flat-bathymetry simplification of `sgnStrongOp` when `h` is constant. -/
theorem sgnStrongOp_const_bathymetry (h₀ : ℝ) : sgnStrongOp η (fun _ ↦ h₀) u x =
    η x • u x - spatialGrad (fun y ↦ (1 / 3) * η y ^ 3 * spatialDiv u y) x :=
  sgnStrongOp_of_spatialGrad_eq_zero η u x (fun y ↦ spatialGrad_const y h₀)
/-- Nonlinear dispersive and bathymetric forcing vector `F(η, u, h)` of the constraint system. -/
noncomputable def sgnConstraintForcing : EuclideanSpace ℝ (Fin 2) := spatialGrad (fun y ↦
      (1 / 3) * η y ^ 3 * (⟪u y, spatialGrad (spatialDiv u) y⟫_ℝ - (spatialDiv u y) ^ 2) +
      η y ^ 2 * spatialDiv (fun z ↦ η z • u z) y * spatialDiv u y +
      (1 / 2) * η y ^ 2 * secondDirDeriv u h y +
      η y * spatialDiv (fun z ↦ η z • u z) y * ⟪spatialGrad h y, u y⟫_ℝ) x -
    ((1 / 2) * η x ^ 2 * (⟪u x, spatialGrad (spatialDiv u) x⟫_ℝ - (spatialDiv u x) ^ 2) +
      η x * spatialDiv (fun z ↦ η z • u z) x * spatialDiv u x + η x * secondDirDeriv u h x +
      spatialDiv (fun z ↦ η z • u z) x * ⟪spatialGrad h x, u x⟫_ℝ) • spatialGrad h x
/-- Unapplied definitional formula for `sgnConstraintForcing`. -/
theorem sgnConstraintForcing_def : sgnConstraintForcing η h u = fun x ↦ spatialGrad (fun y ↦
        (1 / 3) * η y ^ 3 * (⟪u y, spatialGrad (spatialDiv u) y⟫_ℝ - (spatialDiv u y) ^ 2) +
        η y ^ 2 * spatialDiv (fun z ↦ η z • u z) y * spatialDiv u y +
        (1 / 2) * η y ^ 2 * secondDirDeriv u h y +
        η y * spatialDiv (fun z ↦ η z • u z) y * ⟪spatialGrad h y, u y⟫_ℝ) x -
      ((1 / 2) * η x ^ 2 * (⟪u x, spatialGrad (spatialDiv u) x⟫_ℝ - (spatialDiv u x) ^ 2) +
        η x * spatialDiv (fun z ↦ η z • u z) x * spatialDiv u x + η x * secondDirDeriv u h x +
        spatialDiv (fun z ↦ η z • u z) x * ⟪spatialGrad h x, u x⟫_ℝ) • spatialGrad h x := by rfl
/-- Pointwise evaluation formula for `sgnConstraintForcing`. -/
@[simp] theorem sgnConstraintForcing_apply : sgnConstraintForcing η h u x = spatialGrad (fun y ↦
        (1 / 3) * η y ^ 3 * (⟪u y, spatialGrad (spatialDiv u) y⟫_ℝ - (spatialDiv u y) ^ 2) +
        η y ^ 2 * spatialDiv (fun z ↦ η z • u z) y * spatialDiv u y +
        (1 / 2) * η y ^ 2 * secondDirDeriv u h y +
        η y * spatialDiv (fun z ↦ η z • u z) y * ⟪spatialGrad h y, u y⟫_ℝ) x -
      ((1 / 2) * η x ^ 2 * (⟪u x, spatialGrad (spatialDiv u) x⟫_ℝ - (spatialDiv u x) ^ 2) +
        η x * spatialDiv (fun z ↦ η z • u z) x * spatialDiv u x + η x * secondDirDeriv u h x +
        spatialDiv (fun z ↦ η z • u z) x * ⟪spatialGrad h x, u x⟫_ℝ) • spatialGrad h x := by rfl
end SGNDefs

/-! ## Smoothness Calculus Helpers and Classical Equivalence Theorem -/

private theorem hasDerivAt_sq_fn {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f t * f') t := (hf.pow 2).congr_deriv (by ring)
private theorem hasDerivAt_half_sq_fn {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * f s ^ 2) (f t * f') t :=
  ((hf.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
private theorem hasDerivAt_third_cube_fn {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (1 / 3 : ℝ) * f s ^ 3) (f t ^ 2 * f') t :=
  ((hf.pow 3).const_mul (1 / 3 : ℝ)).congr_deriv (by ring)
private theorem hasFDerivAt_inl (x : Vec2) (t : ℝ) :
    HasFDerivAt (fun y : Vec2 ↦ (y, t)) (ContinuousLinearMap.inl ℝ Vec2 ℝ) x := by
  simpa using ((ContinuousLinearMap.inl ℝ Vec2 ℝ).hasFDerivAt (x := x)).add_const ((0 : Vec2), t)
private theorem hasDerivAt_pair_inr (x : Vec2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : Vec2), (1 : ℝ)) t := by
  simpa using ((ContinuousLinearMap.inr ℝ Vec2 ℝ).hasFDerivAt.const_add (x, (0 : ℝ))).hasDerivAt
private theorem timeDeriv_eq_fderiv_inr {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Vec2 → ℝ → G} {x : Vec2} {t : ℝ} (hF : DifferentiableAt ℝ (Function.uncurry F) (x, t)) :
    deriv (fun s ↦ F x s) t = fderiv ℝ (Function.uncurry F) (x, t) (0, 1) :=
  (hF.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pair_inr x t)).deriv
private theorem contDiff_uncurry_spatialGrad {n : ℕ} {f : Vec2 → ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry fun x t ↦ spatialGrad (fun y ↦ f y t) x) :=
  (show (Function.uncurry fun x t ↦ spatialGrad (fun y ↦ f y t) x) = fun p ↦
      (InnerProductSpace.toDual ℝ Vec2).symm
        ((fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inl ℝ Vec2 ℝ)) from
    funext fun ⟨x, t⟩ ↦ by
      ext i; dsimp only [Function.uncurry_apply_pair]; rw [spatialGrad_ofLp]
      set w := (InnerProductSpace.toDual ℝ Vec2).symm
        ((fderiv ℝ (Function.uncurry f) (x, t)).comp (ContinuousLinearMap.inl ℝ Vec2 ℝ))
      have hi : ⟪EuclideanSpace.single i (1 : ℝ), w⟫_ℝ = w.ofLp i := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;> simp
      rw [← hi, real_inner_comm, InnerProductSpace.toDual_symm_apply]
      exact congr_arg (fun L ↦ L (EuclideanSpace.single i 1))
        (((hf.differentiable (by positivity)).differentiableAt (x := (x, t))).hasFDerivAt.comp x
          (hasFDerivAt_inl x t)).fderiv) ▸
    ((InnerProductSpace.toDual ℝ Vec2).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ Vec2 (Vec2 × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ Vec2 ℝ))).contDiff.comp
      (hf.fderiv_right (m := n) (by norm_cast))
private theorem contDiff_uncurry_spatialDiv {n : ℕ} {u : Vec2 → ℝ → Vec2}
    (hu : ContDiff ℝ (n + 1) (Function.uncurry u)) :
    ContDiff ℝ n (Function.uncurry fun x t ↦ spatialDiv (fun y ↦ u y t) x) :=
  (show (Function.uncurry fun x t ↦ spatialDiv (fun y ↦ u y t) x) = fun p ↦ ∑ i : Fin 2,
      (Function.uncurry (fun x t ↦ spatialGrad (fun y ↦ (u y t).ofLp i) x) p).ofLp i from
    funext fun ⟨x, t⟩ ↦ by
      simp only [Function.uncurry_apply_pair, spatialDiv_apply]
      exact Finset.sum_congr rfl fun i _ ↦ (spatialGrad_ofLp _ x i).symm) ▸ ContDiff.sum fun i _ ↦
      (proj2 i).contDiff.comp (contDiff_uncurry_spatialGrad ((proj2 i).contDiff.comp hu))
private theorem contDiff_uncurry_timeDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} {F : Vec2 → ℝ → G} (hF : ContDiff ℝ (n + 1) (Function.uncurry F)) :
    ContDiff ℝ n (Function.uncurry fun x t ↦ deriv (fun s ↦ F x s) t) :=
  (show (Function.uncurry fun x t ↦ deriv (fun s ↦ F x s) t) =
      fun p ↦ fderiv ℝ (Function.uncurry F) p (0, 1) from funext fun ⟨x, t⟩ ↦
      timeDeriv_eq_fderiv_inr (hF.differentiable (by positivity)).differentiableAt) ▸
    (ContinuousLinearMap.apply ℝ G ((0 : Vec2), (1 : ℝ))).contDiff.comp
      (hF.fderiv_right (m := n) (by norm_cast))
private theorem deriv_time_fderiv_space_comm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Vec2 → ℝ → G} (hF : ContDiff ℝ 2 (Function.uncurry F)) (x : Vec2) (t : ℝ) (v : Vec2) :
    deriv (fun s ↦ fderiv ℝ (fun y ↦ F y s) x v) t =
      fderiv ℝ (fun y ↦ deriv (fun s ↦ F y s) t) x v := by
  let U := Function.uncurry F
  have hU1 : ∀ p, HasFDerivAt U (fderiv ℝ U p) p := fun p ↦
    (hF.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hU2 : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) (x, t)) (x, t) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero).differentiableAt.hasFDerivAt
  rw [show (fun s ↦ fderiv ℝ (fun y ↦ F y s) x v) = fun s ↦ fderiv ℝ U (x, s) (v, 0) from
      funext fun s ↦ congr_arg (fun L ↦ L v) ((hU1 (x, s)).comp x (hasFDerivAt_inl x s)).fderiv,
    show (fun y ↦ deriv (fun s ↦ F y s) t) = fun y ↦ fderiv ℝ U (y, t) (0, 1) from
      funext fun y ↦ timeDeriv_eq_fderiv_inr (hU1 (y, t)).differentiableAt]
  let eT : ((Vec2 × ℝ) →L[ℝ] G) →L[ℝ] G := ContinuousLinearMap.apply ℝ G ((0 : Vec2), 1)
  let eV : ((Vec2 × ℝ) →L[ℝ] G) →L[ℝ] G := ContinuousLinearMap.apply ℝ G (v, (0 : ℝ))
  change deriv ((eV ∘ fderiv ℝ U) ∘ Prod.mk x) t =
    fderiv ℝ ((eT ∘ fderiv ℝ U) ∘ fun y ↦ (y, t)) x v
  rw [((eV.hasFDerivAt.comp (x, t) hU2).comp_hasDerivAt t (hasDerivAt_pair_inr x t)).deriv,
    ((eT.hasFDerivAt.comp (x, t) hU2).comp x (hasFDerivAt_inl x t)).fderiv]
  exact (second_derivative_symmetric hU1 hU2 (v, (0 : ℝ)) ((0 : Vec2), 1)).symm
private theorem hasDerivAt_time_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Vec2 → ℝ → G} (hF : ContDiff ℝ 1 (Function.uncurry F)) (x : Vec2) (t : ℝ) :
    HasDerivAt (fun s ↦ F x s) (deriv (fun s ↦ F x s) t) t :=
  (((hF.differentiable one_ne_zero).differentiableAt (x := (x, t))).comp t
    ((differentiableAt_const x).prodMk differentiableAt_id)).hasDerivAt
private theorem hasDerivAt_spatialGrad_slice {Φ : Vec2 → ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (x : Vec2) (t : ℝ) :
    HasDerivAt (fun s ↦ spatialGrad (fun z ↦ Φ z s) x)
      (spatialGrad (fun y ↦ timeDerivScalar Φ y t) x) t :=
  (show timeDerivVec (fun y s ↦ spatialGrad (fun z ↦ Φ z s) y) x t =
      spatialGrad (fun y ↦ timeDerivScalar Φ y t) x from by
    ext i; rw [show (timeDerivVec (fun y s ↦ spatialGrad (fun z ↦ Φ z s) y) x t).ofLp i =
        deriv (fun s ↦ (spatialGrad (fun z ↦ Φ z s) x).ofLp i) t from
      (((proj2 i).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_time_slice (contDiff_uncurry_spatialGrad hΦ) x t)).deriv).symm,
      spatialGrad_ofLp]; simp only [spatialGrad_ofLp, timeDerivScalar_apply]
    exact deriv_time_fderiv_space_comm hΦ x t (EuclideanSpace.single i 1)) ▸
    hasDerivAt_time_slice (contDiff_uncurry_spatialGrad hΦ) x t
private theorem timeDerivScalar_spatialDiv_comm {u : Vec2 → ℝ → Vec2}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x : Vec2) (t : ℝ) :
    timeDerivScalar (fun y s ↦ spatialDiv (fun z ↦ u z s) y) x t =
      spatialDiv (fun y ↦ timeDerivVec u y t) x := by
  have hui : ∀ i : Fin 2, ContDiff ℝ 2 (Function.uncurry fun y s ↦ (u y s).ofLp i) := fun i ↦
    (proj2 i).contDiff.comp hu; have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasDerivAt_time_slice (F := fun y s ↦ (spatialGrad (fun z ↦ (u z s).ofLp i) y).ofLp i)
      ((proj2 i).contDiff.comp (contDiff_uncurry_spatialGrad (hui i))) x t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (spatialGrad_ofLp (fun z ↦ (u z s).ofLp i) x i).symm)
  rw [timeDerivScalar_apply, show (fun s ↦ spatialDiv (fun z ↦ u z s) x) =
      fun s ↦ ∑ i : Fin 2, fderiv ℝ (fun z ↦ (u z s).ofLp i) x (EuclideanSpace.single i 1) from
      funext fun s ↦ spatialDiv_apply _ x, hsum.deriv, spatialDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun s ↦ (spatialGrad (fun z ↦ (u z s).ofLp i) x).ofLp i) =
      fun s ↦ fderiv ℝ (fun z ↦ (u z s).ofLp i) x (EuclideanSpace.single i 1) from
      funext fun s ↦ spatialGrad_ofLp _ x i,
    deriv_time_fderiv_space_comm (hui i) x t (EuclideanSpace.single i 1)]
  congr 2; funext y; exact ((proj2 i).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_time_slice (hu.of_le (by norm_num)) y t)).deriv

section SGNSys
variable (gGrav : ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ) (η ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
  (u U : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))

/-- Intermediate depth-multiplied momentum equation grouping all `∂_t u` terms into
`sgnStrongOp` on the left-hand side (`g = 1`). -/
def sgnMomentumEq : Prop := ∀ x t, sgnStrongOp (fun y ↦ η y t) h (fun y ↦ timeDerivVec u y t) x +
      η x t • convectiveDeriv (fun y ↦ u y t) (fun y ↦ u y t) x +
      η x t • spatialGrad (fun y ↦ ζ y t) x = spatialGrad (fun y ↦
        (1 / 3) * η y t ^ 3 * (⟪u y t, spatialGrad (spatialDiv (fun z ↦ u z t)) y⟫_ℝ -
          (spatialDiv (fun z ↦ u z t) y) ^ 2) +
        (1 / 2) * η y t ^ 2 * secondDirDeriv (fun z ↦ u z t) h y) x -
      (η x t * ((1 / 2) * η x t * (⟪u x t, spatialGrad (spatialDiv (fun z ↦ u z t)) x⟫_ℝ -
          (spatialDiv (fun z ↦ u z t) x) ^ 2) +
        secondDirDeriv (fun z ↦ u z t) h x)) • spatialGrad h x
/-- Definitional characterization of `sgnMomentumEq`. -/
@[simp] theorem sgnMomentumEq_iff : sgnMomentumEq h η ζ u ↔
      ∀ x t, sgnStrongOp (fun y ↦ η y t) h (fun y ↦ timeDerivVec u y t) x +
          η x t • convectiveDeriv (fun y ↦ u y t) (fun y ↦ u y t) x +
          η x t • spatialGrad (fun y ↦ ζ y t) x = spatialGrad (fun y ↦
            (1 / 3) * η y t ^ 3 * (⟪u y t, spatialGrad (spatialDiv (fun z ↦ u z t)) y⟫_ℝ -
              (spatialDiv (fun z ↦ u z t) y) ^ 2) +
            (1 / 2) * η y t ^ 2 * secondDirDeriv (fun z ↦ u z t) h y) x -
          (η x t * ((1 / 2) * η x t * (⟪u x t, spatialGrad (spatialDiv (fun z ↦ u z t)) x⟫_ℝ -
              (spatialDiv (fun z ↦ u z t) x) ^ 2) +
            secondDirDeriv (fun z ↦ u z t) h x)) • spatialGrad h x := by rfl
/-- Classical solution predicate for the dimensional Serre-Green-Naghdi system on `ℝ² × ℝ`
with gravitational acceleration `gGrav` and static bathymetry `h`. -/
def IsSGNSolution : Prop := (∀ x t, η x t = h x + ζ x t) ∧
  (∀ x t, timeDerivScalar η x t + spatialDiv (fun y ↦ η y t • u y t) x = 0) ∧
  (∀ x t, timeDerivVec u x t + convectiveDeriv (fun y ↦ u y t) (fun y ↦ u y t) x +
      gGrav • spatialGrad (fun y ↦ ζ y t) x = (η x t)⁻¹ • spatialGrad (fun y ↦
        (1 / 3) * η y t ^ 3 * sgnScalarG u y t + (1 / 2) * η y t ^ 2 * sgnScalarF h u y t) x -
      ((1 / 2) * η x t * sgnScalarG u x t + sgnScalarF h u x t) • spatialGrad h x)
/-- Definitional characterization of `IsSGNSolution`. -/
@[simp] theorem isSGNSolution_iff : IsSGNSolution gGrav h η ζ u ↔ (∀ x t, η x t = h x + ζ x t) ∧
      (∀ x t, timeDerivScalar η x t + spatialDiv (fun y ↦ η y t • u y t) x = 0) ∧
      (∀ x t, timeDerivVec u x t + convectiveDeriv (fun y ↦ u y t) (fun y ↦ u y t) x +
          gGrav • spatialGrad (fun y ↦ ζ y t) x = (η x t)⁻¹ • spatialGrad (fun y ↦
            (1 / 3) * η y t ^ 3 * sgnScalarG u y t + (1 / 2) * η y t ^ 2 * sgnScalarF h u y t) x -
          ((1 / 2) * η x t * sgnScalarG u x t + sgnScalarF h u x t) • spatialGrad h x) := by rfl
/-- Classical solution predicate for the non-dimensionalized (`g = 1`) index-1 constraint form of
the Serre-Green-Naghdi system on `ℝ² × ℝ`. -/
def IsSGNConstraintSolution : Prop := (∀ x t, η x t = h x + ζ x t) ∧
  (∀ x t, timeDerivScalar η x t + spatialDiv (fun y ↦ η y t • u y t) x = 0) ∧
  (∀ x t, timeDerivVec U x t + η x t • spatialGrad (fun y ↦ ζ y t) x +
      momentumFluxDiv (fun y ↦ η y t) (fun y ↦ u y t) x =
    sgnConstraintForcing (fun y ↦ η y t) h (fun y ↦ u y t) x) ∧
  (∀ x t, U x t - sgnStrongOp (fun y ↦ η y t) h (fun y ↦ u y t) x = 0)
/-- Definitional characterization of `IsSGNConstraintSolution`. -/
@[simp] theorem isSGNConstraintSolution_iff : IsSGNConstraintSolution h η ζ u U ↔
      (∀ x t, η x t = h x + ζ x t) ∧
      (∀ x t, timeDerivScalar η x t + spatialDiv (fun y ↦ η y t • u y t) x = 0) ∧
      (∀ x t, timeDerivVec U x t + η x t • spatialGrad (fun y ↦ ζ y t) x +
          momentumFluxDiv (fun y ↦ η y t) (fun y ↦ u y t) x =
        sgnConstraintForcing (fun y ↦ η y t) h (fun y ↦ u y t) x) ∧
      (∀ x t, U x t - sgnStrongOp (fun y ↦ η y t) h (fun y ↦ u y t) x = 0) := by rfl
end SGNSys

private theorem slice_diffAt {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Vec2 → ℝ → G} (hF : ContDiff ℝ 1 (Function.uncurry F)) (x : Vec2) (t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ F y t) x :=
  (show (fun y ↦ F y t) = Function.uncurry F ∘ fun y ↦ (y, t) from rfl) ▸
    ((hF.differentiable one_ne_zero).differentiableAt (x := (x, t))).comp x
      ((differentiableAt_id : DifferentiableAt ℝ id x).prodMk (differentiableAt_const t))
private theorem contDiff_secondDirDeriv_slice {h : Vec2 → ℝ} {u : Vec2 → ℝ → Vec2}
    (hh : ContDiff ℝ 3 h) (hu : ContDiff ℝ 3 (Function.uncurry u)) :
    ContDiff ℝ 1 (Function.uncurry fun x t ↦ secondDirDeriv (fun y ↦ u y t) h x) := by
  have hg : ContDiff ℝ 2 (fun p : Vec2 × ℝ ↦ fderiv ℝ h p.1 (u p.1 p.2)) :=
    ((hh.fderiv_right (m := 2) (by norm_num)).comp contDiff_fst).clm_apply (hu.of_le (by norm_num))
  have heq : (Function.uncurry fun x t ↦ secondDirDeriv (fun y ↦ u y t) h x) =
      fun p ↦ fderiv ℝ (fun q : Vec2 × ℝ ↦ fderiv ℝ h q.1 (u q.1 q.2)) p (u p.1 p.2, 0) :=
    funext fun ⟨x, t⟩ ↦ by
      have hd := (hg.differentiable (by norm_num)).differentiableAt (x := (x, t)) |>.hasFDerivAt
      have hfd := (hd.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) t x))).fderiv
      exact congr_arg (· (u x t)) hfd
  exact heq ▸ (hg.fderiv_right (m := 1) (by norm_num)).clm_apply
    ((hu.of_le (by norm_num)).prodMk contDiff_const)
private theorem cd1_grad_static {h : Vec2 → ℝ} (hh : ContDiff ℝ 3 h) :
    ContDiff ℝ 1 (Function.uncurry fun x (_ : ℝ) ↦ spatialGrad h x) :=
  (((InnerProductSpace.toDual ℝ Vec2).symm.contDiff.comp
    (hh.fderiv_right (m := 2) (by norm_num))).of_le (by norm_num)).comp contDiff_fst
private theorem cd1_convective_bracket {u : Vec2 → ℝ → Vec2}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) : ContDiff ℝ 1 (Function.uncurry fun y t ↦
      ⟪u y t, spatialGrad (spatialDiv (fun z ↦ u z t)) y⟫_ℝ -
        (spatialDiv (fun z ↦ u z t) y) ^ 2) := let hd := contDiff_uncurry_spatialDiv hu
  ((hu.of_le (by norm_num)).inner ℝ (contDiff_uncurry_spatialGrad hd)).sub
    ((hd.of_le (by norm_num)).pow 2)

section SGNEquiv
variable {h : EuclideanSpace ℝ (Fin 2) → ℝ} {η ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
  {u U : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- Pointwise equivalence between the non-dimensionalized (`g = 1`) Serre-Green-Naghdi velocity
equation and `sgnMomentumEq` for positive-depth `C³` fields. -/
theorem sgnVelocityEq_iff_sgnMomentumEq (hh : ContDiff ℝ 3 h)
    (hη : ContDiff ℝ 3 (Function.uncurry η)) (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hpos : ∀ x t, 0 < η x t) :
    (∀ x t, timeDerivVec u x t + convectiveDeriv (fun y ↦ u y t) (fun y ↦ u y t) x +
        (1 : ℝ) • spatialGrad (fun y ↦ ζ y t) x = (η x t)⁻¹ • spatialGrad (fun y ↦
          (1 / 3) * η y t ^ 3 * sgnScalarG u y t + (1 / 2) * η y t ^ 2 * sgnScalarF h u y t) x -
        ((1 / 2) * η x t * sgnScalarG u x t + sgnScalarF h u x t) • spatialGrad h x) ↔
      sgnMomentumEq h η ζ u := by
  have hut := contDiff_uncurry_timeDeriv hu
  have hη1 : ContDiff ℝ 1 (Function.uncurry η) := hη.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 (Function.uncurry fun y t ↦
      (1 / 3 : ℝ) * η y t ^ 3 * spatialDiv (fun z ↦ timeDerivVec u z t) y) :=
    (contDiff_const.mul (hη1.pow 3)).mul (contDiff_uncurry_spatialDiv hut)
  have hφ2 : ContDiff ℝ 1 (Function.uncurry fun y t ↦
      (1 / 2 : ℝ) * η y t ^ 2 * ⟪spatialGrad h y, timeDerivVec u y t⟫_ℝ) :=
    (contDiff_const.mul (hη1.pow 2)).mul ((cd1_grad_static hh).inner ℝ (hut.of_le (by norm_num)))
  have hφ3 : ContDiff ℝ 1 (Function.uncurry fun y t ↦
      (1 / 3) * η y t ^ 3 * (⟪u y t, spatialGrad (spatialDiv (fun z ↦ u z t)) y⟫_ℝ -
        (spatialDiv (fun z ↦ u z t) y) ^ 2) +
      (1 / 2) * η y t ^ 2 * secondDirDeriv (fun z ↦ u z t) h y) :=
    ((contDiff_const.mul (hη1.pow 3)).mul (cd1_convective_bracket hu)).add
      ((contDiff_const.mul (hη1.pow 2)).mul (contDiff_secondDirDeriv_slice hh hu))
  rw [sgnMomentumEq_iff]; refine forall₂_congr fun x t ↦ ?_; have hη_ne := (hpos x t).ne'
  rw [show (fun y ↦ (1 / 3) * η y t ^ 3 * sgnScalarG u y t +
        (1 / 2) * η y t ^ 2 * sgnScalarF h u y t) = fun y ↦
        ((1 / 3) * η y t ^ 3 * spatialDiv (fun z ↦ timeDerivVec u z t) y +
          (1 / 2) * η y t ^ 2 * ⟪spatialGrad h y, timeDerivVec u y t⟫_ℝ) +
        ((1 / 3) * η y t ^ 3 * (⟪u y t, spatialGrad (spatialDiv (fun z ↦ u z t)) y⟫_ℝ -
          (spatialDiv (fun z ↦ u z t) y) ^ 2) +
          (1 / 2) * η y t ^ 2 * secondDirDeriv (fun z ↦ u z t) h y) from funext fun y ↦ by
          simp only [sgnScalarG_apply, sgnScalarF_apply, real_inner_comm (timeDerivVec u y t)]
          ring,
      spatialGrad_add ((slice_diffAt hφ1 x t).fun_add (slice_diffAt hφ2 x t))
        (slice_diffAt hφ3 x t), spatialGrad_add (slice_diffAt hφ1 x t) (slice_diffAt hφ2 x t),
      ← (smul_right_injective Vec2 hη_ne).eq_iff, smul_add, smul_add, one_smul, smul_sub,
      smul_inv_smul₀ hη_ne, smul_smul]; constructor <;> intro heq <;> ext i <;>
    (have hi := congr_arg (fun v : Vec2 ↦ v.ofLp i) heq;
     simp only [sgnStrongOp_apply, sgnScalarG_apply, sgnScalarF_apply,
       real_inner_comm (timeDerivVec u x t), WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
       Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith)

/-- Commutation formula expressing `∂_t (G_{η, h} u)` in terms of `G_{η, h} (∂_t u)` and `∂_t η`
for static bathymetry `h` and `C³` fields `(h, η, u)`. -/
theorem timeDerivVec_sgnStrongOp (hh : ContDiff ℝ 3 h) (hη : ContDiff ℝ 3 (Function.uncurry η))
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    timeDerivVec (fun y s ↦ sgnStrongOp (fun z ↦ η z s) h (fun z ↦ u z s) y) x t =
      sgnStrongOp (fun y ↦ η y t) h (fun y ↦ timeDerivVec u y t) x +
        timeDerivScalar η x t • u x t -
        spatialGrad (fun y ↦ η y t ^ 2 * timeDerivScalar η y t * spatialDiv (fun z ↦ u z t) y) x -
        spatialGrad (fun y ↦ η y t * timeDerivScalar η y t * ⟪spatialGrad h y, u y t⟫_ℝ) x +
        (η x t * timeDerivScalar η x t * spatialDiv (fun z ↦ u z t) x +
          timeDerivScalar η x t * ⟪spatialGrad h x, u x t⟫_ℝ) • spatialGrad h x := by
  let Ψ₁ : Vec2 → ℝ → ℝ := fun y s ↦ (1 / 3) * η y s ^ 3 * spatialDiv (fun z ↦ u z s) y
  let Ψ₂ : Vec2 → ℝ → ℝ := fun y s ↦ (1 / 2) * η y s ^ 2 * ⟪spatialGrad h y, u y s⟫_ℝ
  have hdiv_u := contDiff_uncurry_spatialDiv hu; have hΨ₁ : ContDiff ℝ 2 (Function.uncurry Ψ₁) :=
    (contDiff_const.mul ((hη.of_le (by norm_num)).pow 3)).mul hdiv_u
  have hΨ₂ : ContDiff ℝ 2 (Function.uncurry Ψ₂) :=
    (contDiff_const.mul ((hη.of_le (by norm_num)).pow 2)).mul
      ((((InnerProductSpace.toDual ℝ Vec2).symm.contDiff.comp
        (hh.fderiv_right (m := 2) (by norm_num))).comp contDiff_fst).inner ℝ
        (hu.of_le (by norm_num)))
  have hη_d := fun y ↦ hasDerivAt_time_slice (hη.of_le (by norm_num)) y t
  have hu_d := fun y ↦ hasDerivAt_time_slice (hu.of_le (by norm_num)) y t
  have hdiv_d : ∀ y, HasDerivAt (fun s ↦ spatialDiv (fun z ↦ u z s) y)
      (spatialDiv (fun z ↦ timeDerivVec u z t) y) t := fun y ↦ by
    rw [← timeDerivScalar_spatialDiv_comm (hu.of_le (by norm_num)) y t]
    exact hasDerivAt_time_slice (hdiv_u.of_le (by norm_num)) y t
  have h_in_x : HasDerivAt (fun s ↦ ⟪spatialGrad h x, u x s⟫_ℝ)
      ⟪spatialGrad h x, deriv (fun s ↦ u x s) t⟫_ℝ t :=
    (innerSL ℝ (spatialGrad h x)).hasFDerivAt.comp_hasDerivAt t (hu_d x)
  have hd_all : HasDerivAt (fun s ↦ sgnStrongOp (fun z ↦ η z s) h (fun z ↦ u z s) x) _ t :=
    ((((((hη_d x).smul (hu_d x)).sub (hasDerivAt_spatialGrad_slice hΨ₁ x t)).sub
      (hasDerivAt_spatialGrad_slice hΨ₂ x t)).add
      (((hasDerivAt_half_sq_fn (hη_d x)).mul (hdiv_d x)).smul_const (spatialGrad h x))).add
      (((hη_d x).mul h_in_x).smul_const (spatialGrad h x))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hη_x := slice_diffAt (hη.of_le (by norm_num)) x t
  have hη_tx := slice_diffAt ((contDiff_uncurry_timeDeriv hη).of_le (m := 1) (by norm_num)) x t
  have hdiv_x := slice_diffAt (hdiv_u.of_le (m := 1) (by norm_num)) x t
  have hdivt_x := slice_diffAt (contDiff_uncurry_spatialDiv (contDiff_uncurry_timeDeriv hu)) x t
  have hh_x := slice_diffAt (cd1_grad_static hh) x t
  have hu_x := slice_diffAt (hu.of_le (by norm_num)) x t
  have hut_x := slice_diffAt ((contDiff_uncurry_timeDeriv hu).of_le (m := 1) (by norm_num)) x t
  rw [timeDerivVec_apply, hd_all.deriv]; simp_rw [← timeDerivScalar_apply, ← timeDerivVec_apply]
  have hΨ₁_t : (fun y ↦ timeDerivScalar Ψ₁ y t) = fun y ↦ η y t ^ 2 * timeDerivScalar η y t *
      spatialDiv (fun z ↦ u z t) y +
      (1 / 3) * η y t ^ 3 * spatialDiv (fun z ↦ timeDerivVec u z t) y :=
    funext fun y ↦ ((hasDerivAt_third_cube_fn (hη_d y)).mul (hdiv_d y)).deriv
  have hΨ₂_t : (fun y ↦ timeDerivScalar Ψ₂ y t) = fun y ↦ η y t * timeDerivScalar η y t *
      ⟪spatialGrad h y, u y t⟫_ℝ +
      (1 / 2) * η y t ^ 2 * ⟪spatialGrad h y, timeDerivVec u y t⟫_ℝ :=
    funext fun y ↦ ((hasDerivAt_half_sq_fn (hη_d y)).mul
      ((innerSL ℝ (spatialGrad h y)).hasFDerivAt.comp_hasDerivAt t (hu_d y))).deriv
  have hsg₁ := spatialGrad_add (((hη_x.fun_pow 2).fun_mul hη_tx).fun_mul hdiv_x)
    (((hη_x.fun_pow 3).const_mul (1 / 3 : ℝ)).fun_mul hdivt_x)
  have hsg₂ := spatialGrad_add ((hη_x.fun_mul hη_tx).fun_mul (hh_x.inner ℝ hu_x))
    (((hη_x.fun_pow 2).const_mul (1 / 2 : ℝ)).fun_mul (hh_x.inner ℝ hut_x))
  simp_rw [← timeDerivScalar_apply, ← timeDerivVec_apply] at hsg₁ hsg₂
  rw [hΨ₁_t, hΨ₂_t, hsg₁, hsg₂]
  ext i; simp only [sgnStrongOp_apply, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Classical equivalence between the non-dimensionalized (`g = 1`) Serre-Green-Naghdi system
paired with `U = G_{η, h} u` and `IsSGNConstraintSolution` for positive-depth `C³` fields. -/
theorem isSGNSolution_and_eq_sgnStrongOp_iff_isSGNConstraintSolution
    (hh : ContDiff ℝ 3 h) (hη : ContDiff ℝ 3 (Function.uncurry η))
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (hpos : ∀ x t, 0 < η x t) :
    (IsSGNSolution 1 h η ζ u ∧ ∀ x t, U x t = sgnStrongOp (fun y ↦ η y t) h (fun y ↦ u y t) x) ↔
      IsSGNConstraintSolution h η ζ u U := by
  rw [isSGNSolution_iff, isSGNConstraintSolution_iff,
    sgnVelocityEq_iff_sgnMomentumEq hh hη hu hpos, sgnMomentumEq_iff]
  have hη1 : ContDiff ℝ 1 (Function.uncurry η) := hη.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by norm_num)
  have hdiv_u1 := (contDiff_uncurry_spatialDiv hu).of_le (m := 1) (by norm_num)
  have hdiv_ηu1 := contDiff_uncurry_spatialDiv (n := 1) (u := fun y t ↦ η y t • u y t)
    (show ContDiff ℝ (↑1 + 1) (Function.uncurry fun y t ↦ η y t • u y t) from
      (hη.of_le (by norm_num)).smul (hu.of_le (by norm_num)))
  have hA1 : ContDiff ℝ 1 (Function.uncurry fun y t ↦ (1 / 3 : ℝ) * η y t ^ 3 *
      (⟪u y t, spatialGrad (spatialDiv (fun z ↦ u z t)) y⟫_ℝ -
        (spatialDiv (fun z ↦ u z t) y) ^ 2)) :=
    (contDiff_const.mul (hη1.pow 3)).mul (cd1_convective_bracket hu)
  have hC1 : ContDiff ℝ 1 (Function.uncurry fun y t ↦
      (1 / 2 : ℝ) * η y t ^ 2 * secondDirDeriv (fun z ↦ u z t) h y) :=
    (contDiff_const.mul (hη1.pow 2)).mul (contDiff_secondDirDeriv_slice hh hu)
  have hstep (hmass : ∀ x t, timeDerivScalar η x t + spatialDiv (fun y ↦ η y t • u y t) x = 0)
      (hU : ∀ x t, U x t = sgnStrongOp (fun y ↦ η y t) h (fun y ↦ u y t) x) (x : Vec2) (t : ℝ) :
      (sgnStrongOp (fun y ↦ η y t) h (fun y ↦ timeDerivVec u y t) x +
          η x t • convectiveDeriv (fun y ↦ u y t) (fun y ↦ u y t) x +
          η x t • spatialGrad (fun y ↦ ζ y t) x =
        spatialGrad (fun y ↦ (1 / 3) * η y t ^ 3 * (⟪u y t, spatialGrad (spatialDiv
              (fun z ↦ u z t)) y⟫_ℝ - (spatialDiv (fun z ↦ u z t) y) ^ 2) +
            (1 / 2) * η y t ^ 2 * secondDirDeriv (fun z ↦ u z t) h y) x -
          (η x t * ((1 / 2) * η x t * (⟪u x t, spatialGrad (spatialDiv (fun z ↦ u z t)) x⟫_ℝ -
              (spatialDiv (fun z ↦ u z t) x) ^ 2) +
            secondDirDeriv (fun z ↦ u z t) h x)) • spatialGrad h x) ↔
      (timeDerivVec U x t + η x t • spatialGrad (fun y ↦ ζ y t) x +
          momentumFluxDiv (fun y ↦ η y t) (fun y ↦ u y t) x =
        sgnConstraintForcing (fun y ↦ η y t) h (fun y ↦ u y t) x) := by
    have hη_t : ∀ y, timeDerivScalar η y t = -spatialDiv (fun z ↦ η z t • u z t) y := fun y ↦
      eq_neg_of_add_eq_zero_left (hmass y t)
    have hη_x := slice_diffAt hη1 x t; have hu_x := slice_diffAt hu1 x t
    have hdivηu_x := slice_diffAt hdiv_ηu1 x t; have hA_x := slice_diffAt hA1 x t
    have hB_x := ((hη_x.fun_pow 2).fun_mul hdivηu_x).fun_mul (slice_diffAt hdiv_u1 x t)
    have hC_x := slice_diffAt hC1 x t; have hD_x := (hη_x.fun_mul hdivηu_x).fun_mul
      ((slice_diffAt (cd1_grad_static hh) x t).inner ℝ hu_x)
    rw [show timeDerivVec U x t = timeDerivVec (fun y s ↦ sgnStrongOp (fun z ↦ η z s) h
          (fun z ↦ u z s) y) x t from by simp only [timeDerivVec_apply, hU],
      timeDerivVec_sgnStrongOp hh hη hu x t, momentumFluxDiv_eq hη_x hu_x,
      show (fun y ↦ η y t ^ 2 * timeDerivScalar η y t * spatialDiv (fun z ↦ u z t) y) =
        fun y ↦ -(η y t ^ 2 * spatialDiv (fun z ↦ η z t • u z t) y *
          spatialDiv (fun z ↦ u z t) y) from funext fun y ↦ by rw [hη_t y]; ring, spatialGrad_neg,
      show (fun y ↦ η y t * timeDerivScalar η y t * ⟪spatialGrad h y, u y t⟫_ℝ) =
        fun y ↦ -(η y t * spatialDiv (fun z ↦ η z t • u z t) y *
          ⟪spatialGrad h y, u y t⟫_ℝ) from funext fun y ↦ by rw [hη_t y]; ring, spatialGrad_neg,
      sgnConstraintForcing_apply, spatialGrad_add ((hA_x.fun_add hB_x).fun_add hC_x) hD_x,
      spatialGrad_add (hA_x.fun_add hB_x) hC_x, spatialGrad_add hA_x hB_x,
      spatialGrad_add hA_x hC_x, hη_t x]; constructor <;> intro heq <;> ext i <;>
      (have hi := congr_arg (fun v : Vec2 ↦ v.ofLp i) heq;
       simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_smul,
         Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith)
  exact ⟨fun ⟨⟨hζ, hmass, hmom⟩, hU⟩ ↦ ⟨hζ, hmass, fun x t ↦ (hstep hmass hU x t).mp (hmom x t),
      fun x t ↦ sub_eq_zero.mpr (hU x t)⟩, fun ⟨hζ, hmass, hmom, hUsub⟩ ↦
    have hU := fun x t ↦ sub_eq_zero.mp (hUsub x t)
    ⟨⟨hζ, hmass, fun x t ↦ (hstep hmass hU x t).mpr (hmom x t)⟩, hU⟩⟩
end SGNEquiv

/-! ## Flat-Bathymetry Conservative System and Doubly-Periodic Conservation Laws -/

/-- Scalar dispersive potential `W(η, u)` such that `sgnConstraintForcing` reduces to `∇W` over
flat bathymetry. -/
noncomputable def sgnFlatPotential (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 3) * η x ^ 3 * (⟪u x, spatialGrad (spatialDiv u) x⟫_ℝ - (spatialDiv u x) ^ 2) +
    η x ^ 2 * spatialDiv (fun y ↦ η y • u y) x * spatialDiv u x
/-- Unapplied definitional formula for `sgnFlatPotential`. -/
theorem sgnFlatPotential_def (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : sgnFlatPotential η u = fun x ↦
    (1 / 3) * η x ^ 3 * (⟪u x, spatialGrad (spatialDiv u) x⟫_ℝ - (spatialDiv u x) ^ 2) +
      η x ^ 2 * spatialDiv (fun y ↦ η y • u y) x * spatialDiv u x := by rfl
/-- Pointwise evaluation formula for `sgnFlatPotential`. -/
@[simp] theorem sgnFlatPotential_apply (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    sgnFlatPotential η u x = (1 / 3) * η x ^ 3 * (⟪u x, spatialGrad (spatialDiv u) x⟫_ℝ -
        (spatialDiv u x) ^ 2) +
      η x ^ 2 * spatialDiv (fun y ↦ η y • u y) x * spatialDiv u x := by rfl
/-- Whenever `spatialGrad h = 0`, `sgnConstraintForcing` equals `∇(sgnFlatPotential)`. -/
theorem sgnConstraintForcing_of_spatialGrad_eq_zero (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hh : ∀ y, spatialGrad h y = 0) (x : EuclideanSpace ℝ (Fin 2)) :
    sgnConstraintForcing η h u x = spatialGrad (sgnFlatPotential η u) x := by
  have h2 : ∀ y, secondDirDeriv u h y = 0 := fun y ↦ secondDirDeriv_of_spatialGrad_eq_zero u y hh
  simp only [sgnConstraintForcing_apply, sgnFlatPotential_def, hh, h2, inner_zero_left,
    mul_zero, add_zero, smul_zero, sub_zero]
/-- Over constant bathymetry `h(x) = h₀`, `sgnConstraintForcing` reduces to
`∇(sgnFlatPotential)`. -/
theorem sgnConstraintForcing_const_bathymetry (η : EuclideanSpace ℝ (Fin 2) → ℝ) (h₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    sgnConstraintForcing η (fun _ ↦ h₀) u x = spatialGrad (sgnFlatPotential η u) x :=
  sgnConstraintForcing_of_spatialGrad_eq_zero η u (fun y ↦ spatialGrad_const y h₀) x
private theorem spatialGrad_half_sq {f : Vec2 → ℝ} {x : Vec2} (hf : DifferentiableAt ℝ f x) :
    spatialGrad (fun y ↦ (1 / 2) * f y ^ 2) x = f x • spatialGrad f x := by
  ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, spatialGrad_ofLp]
  rw [((hf.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).fderiv]; simp [smul_eq_mul]; ring
private theorem spatialDiv_add {u v : Vec2 → Vec2} {x : Vec2}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialDiv (fun y ↦ u y + v y) x = spatialDiv u x + spatialDiv v x := by
  rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y ↦ (u y + v y).ofLp i) = ⇑(proj2 i) ∘ u + ⇑(proj2 i) ∘ v from rfl,
    fderiv_add ((proj2 i).differentiableAt.comp x hu) ((proj2 i).differentiableAt.comp x hv),
    add_apply]; rfl
/-- Over constant bathymetry `h(x) = h₀`, any `C¹`-depth solution of `IsSGNConstraintSolution`
satisfies the conservative momentum equation `∂_t U + ∇((1/2) η²) + ∇(η u ⊗ u) - ∇W = 0`. -/
theorem sgnConservativeMomentum_of_const_bathymetry {h₀ : ℝ}
    {η ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {u U : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hη : ContDiff ℝ 1 (Function.uncurry η))
    (hsol : IsSGNConstraintSolution (fun _ ↦ h₀) η ζ u U)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : timeDerivVec U x t +
      (spatialGrad (fun y ↦ (1 / 2) * η y t ^ 2) x +
        momentumFluxDiv (fun y ↦ η y t) (fun y ↦ u y t) x -
        spatialGrad (sgnFlatPotential (fun y ↦ η y t) (fun y ↦ u y t)) x) = 0 := by
  have hη_d := slice_diffAt hη x t
  have hgrad_ζ : spatialGrad (fun y ↦ ζ y t) x = spatialGrad (fun y ↦ η y t) x := by
    rw [show (fun y ↦ ζ y t) = fun y ↦ η y t + (-h₀) from funext fun y ↦ by linarith [hsol.1 y t],
      spatialGrad_add hη_d (differentiableAt_const (-h₀)), spatialGrad_const, add_zero]
  have hmom := hsol.2.2.1 x t
  rw [sgnConstraintForcing_const_bathymetry, hgrad_ζ, ← spatialGrad_half_sq hη_d] at hmom
  ext i; have hi := congr_arg (fun v : Vec2 ↦ v.ofLp i) hmom
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_zero, Pi.add_apply, Pi.sub_apply,
    Pi.zero_apply] at hi ⊢; linarith

section PeriodicDefs
variable (L : Fin 2 → ℝ) [∀ i, Fact (0 < L i)] (η ζ : PeriodicHDiv.RectTorus 2 L → ℝ → ℝ)
  (u U : PeriodicHDiv.RectTorus 2 L → ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ)
/-- Total mass (integrated surface elevation) on the rectangular 2-torus `RectTorus 2 L`. -/
noncomputable def sgnPeriodicMass : ℝ := ∫ z : PeriodicHDiv.RectTorus 2 L, ζ z t
/-- Unapplied definitional formula for `sgnPeriodicMass`. -/
theorem sgnPeriodicMass_def :
    sgnPeriodicMass L ζ = fun t ↦ ∫ z : PeriodicHDiv.RectTorus 2 L, ζ z t := by rfl
/-- Pointwise evaluation formula for `sgnPeriodicMass`. -/
@[simp] theorem sgnPeriodicMass_apply :
    sgnPeriodicMass L ζ t = ∫ z : PeriodicHDiv.RectTorus 2 L, ζ z t := by rfl
/-- Total horizontal momentum `∫ U` on the rectangular 2-torus `RectTorus 2 L`. -/
noncomputable def sgnPeriodicMomentum : EuclideanSpace ℝ (Fin 2) :=
  ∫ z : PeriodicHDiv.RectTorus 2 L, U z t
/-- Unapplied definitional formula for `sgnPeriodicMomentum`. -/
theorem sgnPeriodicMomentum_def :
    sgnPeriodicMomentum L U = fun t ↦ ∫ z : PeriodicHDiv.RectTorus 2 L, U z t := by rfl
/-- Pointwise evaluation formula for `sgnPeriodicMomentum`. -/
@[simp] theorem sgnPeriodicMomentum_apply :
    sgnPeriodicMomentum L U t = ∫ z : PeriodicHDiv.RectTorus 2 L, U z t := by rfl
/-- Total mechanical and dispersive energy on the rectangular 2-torus `RectTorus 2 L`. -/
noncomputable def sgnPeriodicEnergy : ℝ := (1 / 2) * ∫ z : PeriodicHDiv.RectTorus 2 L,
  (ζ z t ^ 2 + η z t * ‖u z t‖ ^ 2 +
    (1 / 3) * η z t ^ 3 * (PeriodicHDiv.periodicDiv L (fun w ↦ u w t) z) ^ 2)
/-- Unapplied definitional formula for `sgnPeriodicEnergy`. -/
theorem sgnPeriodicEnergy_def : sgnPeriodicEnergy L η ζ u = fun t ↦ (1 / 2) *
    ∫ z : PeriodicHDiv.RectTorus 2 L, (ζ z t ^ 2 + η z t * ‖u z t‖ ^ 2 +
      (1 / 3) * η z t ^ 3 * (PeriodicHDiv.periodicDiv L (fun w ↦ u w t) z) ^ 2) := by rfl
/-- Pointwise evaluation formula for `sgnPeriodicEnergy`. -/
@[simp] theorem sgnPeriodicEnergy_apply : sgnPeriodicEnergy L η ζ u t = (1 / 2) *
    ∫ z : PeriodicHDiv.RectTorus 2 L, (ζ z t ^ 2 + η z t * ‖u z t‖ ^ 2 +
      (1 / 3) * η z t ^ 3 * (PeriodicHDiv.periodicDiv L (fun w ↦ u w t) z) ^ 2) := by rfl
end PeriodicDefs

private abbrev Tor2 (L : Fin 2 → ℝ) := PeriodicHDiv.RectTorus 2 L
private abbrev qT (L : Fin 2 → ℝ) := PeriodicHDiv.toRectTorus L
private theorem smooth_to_c {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {n : ℕ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ n f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
private theorem smooth_diffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : E) : DifferentiableAt ℝ f x :=
  (hf.differentiable (by simp)).differentiableAt
private theorem smooth_slice_torus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Fin 2 → ℝ} {F : Tor2 L → ℝ → E}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun x s ↦ F (qT L x) s)) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) ((fun z ↦ F z t) ∘ qT L) :=
  hF.comp (contDiff_id.prodMk (contDiff_const (c := t)))
private theorem eq_init_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ s, HasDerivAt f 0 s) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t 0
private local instance instIsFiniteMeasureRectTorus (L : Fin 2 → ℝ) [∀ i, Fact (0 < L i)] :
    IsFiniteMeasure (volume : Measure (Tor2 L)) :=
  ⟨by rw [PeriodicHDiv.volume_rectTorus_univ, Fin.prod_univ_two]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
private theorem integrable_of_continuous_torus {E : Type*} [NormedAddCommGroup E]
    {L : Fin 2 → ℝ} [∀ i, Fact (0 < L i)] {f : Tor2 L → E} (hf : Continuous f) :
    Integrable f volume := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact (MemLp.of_bound (p := 1) hf.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun z ↦ hM z (Set.mem_univ z))).integrable le_rfl
private theorem integral_periodicDiv_eq_zero {L : Fin 2 → ℝ} [∀ i, Fact (0 < L i)]
    {v : Tor2 L → Vec2} (hv : ContDiff ℝ 1 (v ∘ qT L)) :
    ∫ z : Tor2 L, PeriodicHDiv.periodicDiv L v z = 0 := by
  have hibp := PeriodicHDiv.integral_inner_periodicGrad_add_periodicDiv_mul_eq_zero hv
    (PeriodicHDiv.isSmoothPeriodic_const L (1 : ℝ))
  have hgrad0 : ∀ z, PeriodicHDiv.periodicGrad L (fun _ ↦ (1 : ℝ)) z = 0 := fun z ↦ by
    obtain ⟨xz, rfl⟩ := PeriodicHDiv.surjective_toRectTorus L z
    rw [PeriodicHDiv.periodicGrad_toRectTorus]; exact spatialGrad_const xz 1
  simpa [hgrad0] using hibp
private theorem hasDerivAt_torus_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Fin 2 → ℝ} [∀ i, Fact (0 < L i)] {F : Tor2 L → ℝ → E}
    (hF : ContDiff ℝ 1 (Function.uncurry fun x t ↦ F (qT L x) t)) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ z : Tor2 L, F z t) (∫ z : Tor2 L, deriv (fun s ↦ F z s) t₀) t₀ := by
  have hq : Topology.IsQuotientMap (Prod.map (qT L) (id : ℝ → ℝ)) :=
    ((PeriodicHDiv.isOpenMap_toRectTorus L).prodMap IsOpenMap.id).isQuotientMap
      ((PeriodicHDiv.continuous_toRectTorus L).prodMap continuous_id)
      ((PeriodicHDiv.surjective_toRectTorus L).prodMap Function.surjective_id)
  have hF_c : Continuous (Function.uncurry F) := hq.continuous_iff.mpr hF.continuous
  let F' : Tor2 L → ℝ → E := fun z t ↦ deriv (fun s ↦ F z s) t
  have hF'_c : Continuous (Function.uncurry F') := hq.continuous_iff.mpr
    ((show Function.uncurry F' ∘ Prod.map (qT L) id = fun p ↦
        fderiv ℝ (Function.uncurry fun x t ↦ F (qT L x) t) p (0, 1) from funext fun ⟨x, t⟩ ↦
        timeDeriv_eq_fderiv_inr (hF.differentiable one_ne_zero).differentiableAt).symm ▸
      (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)))
    |>.exists_bound_of_continuousOn hF'_c.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t z ↦ F z t)
    (F' := fun t z ↦ F' z t) (Icc_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun _ ↦
      (hF_c.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (integrable_of_continuous_torus (hF_c.comp (continuous_id.prodMk continuous_const)))
    (hF'_c.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z t ht ↦ hC (z, t) ⟨Set.mem_univ z, ht⟩) (integrable_const C)
    (Filter.Eventually.of_forall fun z t _ ↦ by
      obtain ⟨xz, rfl⟩ := PeriodicHDiv.surjective_toRectTorus L z
      exact hasDerivAt_time_slice hF xz t)).2
private theorem spatialDiv_smul_eq {η : Vec2 → ℝ} {u : Vec2 → Vec2} {x : Vec2}
    (hη : DifferentiableAt ℝ η x) (hu : DifferentiableAt ℝ u x) :
    spatialDiv (fun y ↦ η y • u y) x = ⟪u x, spatialGrad η x⟫_ℝ + η x * spatialDiv u x := by
  rw [spatialDiv_apply, spatialDiv_apply, PiLp.inner_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y ↦ (η y • u y).ofLp i) = η * (⇑(proj2 i) ∘ u) from funext fun y ↦ by simp,
    (hη.hasFDerivAt.mul ((proj2 i).differentiableAt.comp x hu).hasFDerivAt).fderiv,
    spatialGrad_ofLp, show ⇑(proj2 i) ∘ u = fun y ↦ (u y).ofLp i from rfl]
  change (η x • fderiv ℝ (fun y ↦ (u y).ofLp i) x + (u x).ofLp i • fderiv ℝ η x)
    (EuclideanSpace.single i 1) = _
  simp only [add_apply, smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]; ring
private theorem inner_spatialGrad_half_norm_sq {u : Vec2 → Vec2} {x : Vec2}
    (hu : DifferentiableAt ℝ u x) :
    ⟪u x, spatialGrad (fun y ↦ (1 / 2) * ‖u y‖ ^ 2) x⟫_ℝ = ⟪u x, convectiveDeriv u u x⟫_ℝ := by
  have hfd : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) _ x :=
    ((hu.hasFDerivAt.inner ℝ hu.hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp only [real_inner_self_eq_norm_sq])
  rw [spatialGrad_apply, inner_gradient_right, conj_trivial, hfd.fderiv, convectiveDeriv_apply]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, smul_eq_mul, real_inner_comm (fderiv ℝ u x (u x))]; ring
private theorem inner_spatialGrad_sixth_cube_sq {η D : Vec2 → ℝ} {u : Vec2} {x : Vec2}
    (hη : DifferentiableAt ℝ η x) (hD : DifferentiableAt ℝ D x) :
    ⟪u, spatialGrad (fun y ↦ (1 / 6) * η y ^ 3 * D y ^ 2) x⟫_ℝ =
      (1 / 2) * η x ^ 2 * D x ^ 2 * ⟪u, spatialGrad η x⟫_ℝ +
        (1 / 3) * η x ^ 3 * D x * ⟪u, spatialGrad D x⟫_ℝ := by
  have hfd : HasFDerivAt (fun y ↦ (1 / 6 : ℝ) * η y ^ 3 * D y ^ 2) _ x :=
    ((hη.hasFDerivAt.pow 3).const_mul (1 / 6 : ℝ)).mul (hD.hasFDerivAt.pow 2)
  rw [spatialGrad_apply, inner_gradient_right, conj_trivial, hfd.fderiv, spatialGrad_apply,
    spatialGrad_apply, inner_gradient_right, inner_gradient_right, conj_trivial, conj_trivial]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring
private theorem hasDerivAt_normSq_e2 {f : ℝ → Vec2} {f' : Vec2} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * ⟪f t, f'⟫_ℝ) t :=
  ((hf.inner ℝ hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    (real_inner_self_eq_norm_sq (f s)).symm)).congr_deriv (by rw [real_inner_comm f']; ring)

section PeriodicConservation
variable {L : Fin 2 → ℝ} [∀ i, Fact (0 < L i)] {h₀ : ℝ}
  {η ζ : PeriodicHDiv.RectTorus 2 L → ℝ → ℝ}
  {u U : PeriodicHDiv.RectTorus 2 L → ℝ → EuclideanSpace ℝ (Fin 2)}
  (hη : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun x t ↦ η (PeriodicHDiv.toRectTorus L x) t))
  (hu : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun x t ↦ u (PeriodicHDiv.toRectTorus L x) t))
  (hsol : IsSGNConstraintSolution (fun _ ↦ h₀)
    (fun x t ↦ η (PeriodicHDiv.toRectTorus L x) t) (fun x t ↦ ζ (PeriodicHDiv.toRectTorus L x) t)
    (fun x t ↦ u (PeriodicHDiv.toRectTorus L x) t) (fun x t ↦ U (PeriodicHDiv.toRectTorus L x) t))
include hη hu hsol

private theorem hasDerivAt_sgnPeriodicMass_zero (t : ℝ) :
    HasDerivAt (sgnPeriodicMass L ζ) 0 t := by
  have hζ_eq : ∀ x s, ζ (qT L x) s = η (qT L x) s - h₀ := fun x s ↦ by linarith [hsol.1 x s]
  have hζ1 : ContDiff ℝ 1 (Function.uncurry fun x s ↦ ζ (qT L x) s) :=
    (show (Function.uncurry fun x s ↦ ζ (qT L x) s) = fun p ↦ η (qT L p.1) p.2 - h₀ from
      funext fun ⟨x, s⟩ ↦ hζ_eq x s) ▸ (smooth_to_c hη).sub contDiff_const
  have hd := hasDerivAt_torus_integral hζ1 t; rw [← sgnPeriodicMass_def] at hd
  have hpt : (fun z : Tor2 L ↦ deriv (fun s ↦ ζ z s) t) =
      fun z ↦ -PeriodicHDiv.periodicDiv L (fun w ↦ η w t • u w t) z := funext fun z ↦ by
    obtain ⟨xz, rfl⟩ := PeriodicHDiv.surjective_toRectTorus L z
    rw [show (fun s ↦ ζ (qT L xz) s) = fun s ↦ η (qT L xz) s - h₀ from funext (hζ_eq xz),
      ((hasDerivAt_time_slice (smooth_to_c hη) xz t).sub_const h₀).deriv,
      PeriodicHDiv.periodicDiv_toRectTorus]; exact eq_neg_of_add_eq_zero_left (hsol.2.1 xz t)
  exact (show ∫ z : Tor2 L, deriv (fun s ↦ ζ z s) t = 0 by
    have hηu1 : ContDiff ℝ 1 ((fun z ↦ η z t • u z t) ∘ qT L) := smooth_to_c
      ((smooth_slice_torus hη t).smul (smooth_slice_torus hu t) : ContDiff ℝ (⊤ : ℕ∞) _)
    rw [hpt, integral_neg, integral_periodicDiv_eq_zero hηu1, neg_zero]) ▸ hd
/-- Time-derivative form of doubly-periodic mass conservation for smooth flat-bathymetry solutions
of the Serre-Green-Naghdi constraint system. -/
theorem deriv_sgnPeriodicMass_eq_zero (t : ℝ) : deriv (sgnPeriodicMass L ζ) t = 0 :=
  (hasDerivAt_sgnPeriodicMass_zero hη hu hsol t).deriv
/-- Doubly-periodic mass conservation `m(t) = m(0)` for smooth flat-bathymetry solutions of the
Serre-Green-Naghdi constraint system. -/
theorem sgnPeriodicMass_eq_init (t : ℝ) : sgnPeriodicMass L ζ t = sgnPeriodicMass L ζ 0 :=
  eq_init_of_hasDerivAt_zero (hasDerivAt_sgnPeriodicMass_zero hη hu hsol) t

private theorem hasDerivAt_sgnPeriodicMomentum_zero (t : ℝ) :
    HasDerivAt (sgnPeriodicMomentum L U) 0 t := by
  let ηE : Vec2 → ℝ → ℝ := fun x s ↦ η (qT L x) s
  let uE : Vec2 → ℝ → Vec2 := fun x s ↦ u (qT L x) s
  let UE : Vec2 → ℝ → Vec2 := fun x s ↦ U (qT L x) s
  have hη1 : ContDiff ℝ 1 (Function.uncurry ηE) := smooth_to_c hη
  have hUE1 : ContDiff ℝ 1 (Function.uncurry UE) :=
    (show Function.uncurry UE = fun p ↦ ηE p.1 p.2 • uE p.1 p.2 - Function.uncurry (fun x s ↦
        spatialGrad (fun y ↦ (1 / 3) * ηE y s ^ 3 * spatialDiv (fun z ↦ uE z s) y) x) p from
      funext fun ⟨x, s⟩ ↦ by
        have hU := sub_eq_zero.mp (hsol.2.2.2 x s); dsimp only [Function.uncurry, UE, ηE, uE] at *
        rw [hU, sgnStrongOp_const_bathymetry]) ▸
      (hη1.smul (smooth_to_c hu)).sub (contDiff_uncurry_spatialGrad (n := 1)
        ((contDiff_const.mul ((smooth_to_c (n := 2) hη).pow 3)).mul
          (contDiff_uncurry_spatialDiv (n := 2) (smooth_to_c hu))))
  have hd := hasDerivAt_torus_integral hUE1 t; rw [← sgnPeriodicMomentum_def] at hd
  have hUt_c : Continuous (fun z : Tor2 L ↦ deriv (fun s ↦ U z s) t) :=
    (PeriodicHDiv.isQuotientMap_toRectTorus L).continuous_iff.mpr ((show (fun z ↦
        deriv (fun s ↦ U z s) t) ∘ qT L = fun x ↦
        fderiv ℝ (Function.uncurry UE) (x, t) (0, 1) from funext fun x ↦
        timeDeriv_eq_fderiv_inr (hUE1.differentiable one_ne_zero).differentiableAt) ▸
      ((hUE1.continuous_fderiv one_ne_zero).comp
        (continuous_id.prodMk continuous_const)).clm_apply continuous_const)
  have hη_s := smooth_slice_torus hη t; have hu_s := smooth_slice_torus hu t
  have hu_per := PeriodicHDiv.isSmoothPeriodic_iff.mpr hu_s
  have hηu_per : PeriodicHDiv.IsSmoothPeriodic L (fun z ↦ η z t • u z t) :=
    PeriodicHDiv.isSmoothPeriodic_iff.mpr (hη_s.smul hu_s : ContDiff ℝ (⊤ : ℕ∞) _)
  let Dt := PeriodicHDiv.periodicDiv L (fun w ↦ u w t)
  let Wt : Tor2 L → ℝ := fun z ↦ (1 / 3) * η z t ^ 3 *
    (⟪u z t, PeriodicHDiv.periodicGrad L Dt z⟫_ℝ - Dt z ^ 2) +
    η z t ^ 2 * PeriodicHDiv.periodicDiv L (fun w ↦ η w t • u w t) z * Dt z
  have hWt_eq : Wt ∘ qT L = sgnFlatPotential (fun y ↦ ηE y t) (fun y ↦ uE y t) :=
    funext fun y ↦ by
      dsimp only [Function.comp_apply, Wt, Dt]
      rw [PeriodicHDiv.periodicDiv_toRectTorus, PeriodicHDiv.periodicDiv_toRectTorus,
        PeriodicHDiv.periodicGrad_toRectTorus, show (PeriodicHDiv.periodicDiv L fun w ↦ u w t) ∘
          qT L = spatialDiv (fun q ↦ uE q t) from
          funext fun q ↦ PeriodicHDiv.periodicDiv_toRectTorus L (fun w ↦ u w t) q]; rfl
  have hWt_s : ContDiff ℝ (⊤ : ℕ∞) (Wt ∘ qT L) :=
    ((contDiff_const.mul (hη_s.pow 3)).mul ((hu_s.inner ℝ
      (PeriodicHDiv.isSmoothPeriodic_iff.mp hu_per.periodicDiv.periodicGrad)).sub
      ((PeriodicHDiv.isSmoothPeriodic_iff.mp hu_per.periodicDiv).pow 2))).add
      (((hη_s.pow 2).mul (PeriodicHDiv.isSmoothPeriodic_iff.mp hηu_per.periodicDiv)).mul
        (PeriodicHDiv.isSmoothPeriodic_iff.mp hu_per.periodicDiv))
  refine (show ∫ z : Tor2 L, deriv (fun s ↦ U z s) t = 0 by
    ext i; rw [show (∫ z : Tor2 L, deriv (fun s ↦ U z s) t).ofLp i =
        ∫ z : Tor2 L, (proj2 i) (deriv (fun s ↦ U z s) t) from
      ((proj2 i).integral_comp_comm (integrable_of_continuous_torus hUt_c)).symm]
    let fluxRow : Tor2 L → Vec2 := fun z ↦
      ((1 / 2) * η z t ^ 2 - Wt z) • EuclideanSpace.single i 1 + (η z t * (u z t).ofLp i) • u z t
    have hflux1 : ContDiff ℝ 1 (fluxRow ∘ qT L) := smooth_to_c
      ((((contDiff_const.mul (hη_s.pow 2)).sub hWt_s).smul contDiff_const).add
        ((hη_s.mul ((proj2 i).contDiff.comp hu_s)).smul hu_s) : ContDiff ℝ (⊤ : ℕ∞) _)
    have hpt : (fun z : Tor2 L ↦ (proj2 i) (deriv (fun s ↦ U z s) t)) =
        fun z ↦ -PeriodicHDiv.periodicDiv L fluxRow z := funext fun z ↦ by
      obtain ⟨xz, rfl⟩ := PeriodicHDiv.surjective_toRectTorus L z
      have hcons := congr_arg (fun v : Vec2 ↦ v.ofLp i)
        (sgnConservativeMomentum_of_const_bathymetry hη1 hsol xz t)
      have hη_dx := smooth_diffAt hη_s xz; have hu_dx := smooth_diffAt hu_s xz
      have hfl : fluxRow ∘ qT L = fun y ↦
          ((1 / 2) * ηE y t ^ 2 - sgnFlatPotential (fun q ↦ ηE q t) (fun q ↦ uE q t) y) •
            EuclideanSpace.single i 1 + (ηE y t * (uE y t).ofLp i) • uE y t := funext fun y ↦ by
        change ((1 / 2) * ηE y t ^ 2 - Wt (qT L y)) • _ + _ = _
        rw [show Wt (qT L y) = _ from congr_fun hWt_eq y]
      have hW_d : DifferentiableAt ℝ (sgnFlatPotential (fun y ↦ ηE y t) (fun y ↦ uE y t)) xz :=
        hWt_eq ▸ smooth_diffAt hWt_s xz
      have hη_sq_d : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * ηE y t ^ 2) xz :=
        (hη_dx.fun_pow 2).const_mul (1 / 2 : ℝ); rw [PeriodicHDiv.periodicDiv_toRectTorus]
      change (timeDerivVec UE xz t).ofLp i = -spatialDiv (fluxRow ∘ qT L) xz
      rw [hfl, spatialDiv_add
          (u := fun y ↦ ((1 / 2) * ηE y t ^ 2 - sgnFlatPotential (fun q ↦ ηE q t)
            (fun q ↦ uE q t) y) • EuclideanSpace.single i 1)
          (v := fun y ↦ (ηE y t * (uE y t).ofLp i) • uE y t)
          ((hη_sq_d.fun_sub hW_d).smul_const (EuclideanSpace.single i (1 : ℝ)))
          ((hη_dx.fun_mul ((proj2 i).differentiableAt.comp xz hu_dx)).fun_smul hu_dx),
        show spatialDiv (fun y ↦ ((1 / 2) * ηE y t ^ 2 - sgnFlatPotential (fun q ↦ ηE q t)
            (fun q ↦ uE q t) y) • EuclideanSpace.single i 1) xz = (spatialGrad (fun y ↦
            (1 / 2) * ηE y t ^ 2 - sgnFlatPotential (fun q ↦ ηE q t)
            (fun q ↦ uE q t) y) xz).ofLp i
          from by rw [spatialDiv_apply, spatialGrad_ofLp, Fin.sum_univ_two]; fin_cases i <;> simp,
        congr_arg (fun v : Vec2 ↦ v.ofLp i) (spatialGrad_sub (f := fun y ↦ (1 / 2) * ηE y t ^ 2)
          (g := sgnFlatPotential (fun q ↦ ηE q t) (fun q ↦ uE q t)) hη_sq_d hW_d)]
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, WithLp.ofLp_zero,
        Pi.zero_apply, momentumFluxDiv_ofLp] at hcons ⊢; linarith
    rw [hpt, integral_neg, integral_periodicDiv_eq_zero hflux1, neg_zero]; rfl) ▸ hd
/-- Time-derivative form of doubly-periodic horizontal momentum conservation for smooth
flat-bathymetry solutions of the Serre-Green-Naghdi constraint system. -/
theorem deriv_sgnPeriodicMomentum_eq_zero (t : ℝ) : deriv (sgnPeriodicMomentum L U) t = 0 :=
  (hasDerivAt_sgnPeriodicMomentum_zero hη hu hsol t).deriv
/-- Doubly-periodic horizontal momentum conservation `M(t) = M(0)` for smooth flat-bathymetry
solutions of the Serre-Green-Naghdi constraint system. -/
theorem sgnPeriodicMomentum_eq_init (t : ℝ) :
    sgnPeriodicMomentum L U t = sgnPeriodicMomentum L U 0 :=
  eq_init_of_hasDerivAt_zero (hasDerivAt_sgnPeriodicMomentum_zero hη hu hsol) t

private theorem hasDerivAt_sgnPeriodicEnergy_zero (hpos : ∀ z t, 0 < η z t) (t : ℝ) :
    HasDerivAt (sgnPeriodicEnergy L η ζ u) 0 t := by
  let ηE : Vec2 → ℝ → ℝ := fun x s ↦ η (qT L x) s; let ζE : Vec2 → ℝ → ℝ := fun x s ↦ ζ (qT L x) s
  let uE : Vec2 → ℝ → Vec2 := fun x s ↦ u (qT L x) s
  have hη1 : ContDiff ℝ 1 (Function.uncurry ηE) := smooth_to_c hη
  have hu1 : ContDiff ℝ 1 (Function.uncurry uE) := smooth_to_c hu
  have hsgn : IsSGNSolution 1 (fun _ ↦ h₀) ηE ζE uE :=
    ((isSGNSolution_and_eq_sgnStrongOp_iff_isSGNConstraintSolution (U := fun x s ↦ U (qT L x) s)
      contDiff_const (smooth_to_c hη) (smooth_to_c hu) (fun x s ↦ hpos (qT L x) s)).mpr hsol).1
  have hζ_eq : ∀ x s, ζE x s = ηE x s - h₀ := fun x s ↦ by linarith [hsgn.1 x s]
  let eDens : Tor2 L → ℝ → ℝ := fun z s ↦ ζ z s ^ 2 + η z s * ‖u z s‖ ^ 2 +
    (1 / 3) * η z s ^ 3 * (PeriodicHDiv.periodicDiv L (fun w ↦ u w s) z) ^ 2
  have heDens1 : ContDiff ℝ 1 (Function.uncurry fun x s ↦ eDens (qT L x) s) :=
    (show (Function.uncurry fun x s ↦ eDens (qT L x) s) = fun p ↦ (ηE p.1 p.2 - h₀) ^ 2 +
        ηE p.1 p.2 * ⟪uE p.1 p.2, uE p.1 p.2⟫_ℝ + (1 / 3) * ηE p.1 p.2 ^ 3 *
          (Function.uncurry (fun x s ↦ spatialDiv (fun y ↦ uE y s) x) p) ^ 2 from
      funext fun ⟨x, s⟩ ↦ by dsimp only [Function.uncurry, eDens, ηE, uE]; rw [show ζ (qT L x) s =
        ηE x s - h₀ from hζ_eq x s, real_inner_self_eq_norm_sq,
        PeriodicHDiv.periodicDiv_toRectTorus, ← spatialDiv_apply]) ▸
      ((((hη1.sub contDiff_const).pow 2).add (hη1.mul (hu1.inner ℝ hu1))).add
        ((contDiff_const.mul (hη1.pow 3)).mul
          ((contDiff_uncurry_spatialDiv (n := 1) (smooth_to_c hu)).pow 2)))
  have hE_d := (hasDerivAt_torus_integral heDens1 t).const_mul (1 / 2 : ℝ)
  rw [← sgnPeriodicEnergy_def] at hE_d
  have hη_s := smooth_slice_torus hη t; have hu_s := smooth_slice_torus hu t
  have hu_per := PeriodicHDiv.isSmoothPeriodic_iff.mpr hu_s
  have hD_s := PeriodicHDiv.isSmoothPeriodic_iff.mp hu_per.periodicDiv
  let VA : Tor2 L → Vec2 := fun z ↦ η z t • u z t
  let φA : Tor2 L → ℝ := fun z ↦ ζ z t + (1 / 2) * ‖u z t‖ ^ 2
  let Dt := PeriodicHDiv.periodicDiv L (fun w ↦ u w t)
  let Gt : Tor2 L → ℝ := fun z ↦ PeriodicHDiv.periodicDiv L (fun w ↦ deriv (fun s ↦ u w s) t) z +
    ⟪u z t, PeriodicHDiv.periodicGrad L Dt z⟫_ℝ - Dt z ^ 2
  let φB : Tor2 L → ℝ := fun z ↦ (1 / 3) * η z t ^ 3 * Gt z - (1 / 6) * η z t ^ 3 * Dt z ^ 2
  have hVA_per : PeriodicHDiv.IsSmoothPeriodic L VA :=
    PeriodicHDiv.isSmoothPeriodic_iff.mpr (hη_s.smul hu_s : ContDiff ℝ (⊤ : ℕ∞) _)
  have hut_per : PeriodicHDiv.IsSmoothPeriodic L (fun w ↦ deriv (fun s ↦ u w s) t) :=
    PeriodicHDiv.isSmoothPeriodic_iff.mpr
      ((contDiff_infty.mpr fun n ↦ contDiff_uncurry_timeDeriv (contDiff_infty.mp hu (n + 1))).comp
        (contDiff_id.prodMk (contDiff_const (c := t))))
  have hφA_per : PeriodicHDiv.IsSmoothPeriodic L φA := PeriodicHDiv.isSmoothPeriodic_iff.mpr
    ((show φA ∘ qT L = fun x ↦ (ηE x t - h₀) + (1 / 2) * ⟪uE x t, uE x t⟫_ℝ from funext fun x ↦ by
      change ζE x t + (1 / 2) * ‖uE x t‖ ^ 2 = _; rw [hζ_eq x t, real_inner_self_eq_norm_sq]) ▸
      ((hη_s.sub contDiff_const).add (contDiff_const.mul (hu_s.inner ℝ hu_s))))
  have hGt_eq : Gt ∘ qT L = fun x ↦ sgnScalarG uE x t := funext fun x ↦ by
    dsimp only [Function.comp_apply, Gt, Dt]
    rw [PeriodicHDiv.periodicDiv_toRectTorus, PeriodicHDiv.periodicGrad_toRectTorus,
      PeriodicHDiv.periodicDiv_toRectTorus, show (PeriodicHDiv.periodicDiv L fun w ↦ u w t) ∘
        qT L = spatialDiv (fun q ↦ uE q t) from
        funext fun q ↦ PeriodicHDiv.periodicDiv_toRectTorus L (fun w ↦ u w t) q]; rfl
  have hGt_per : PeriodicHDiv.IsSmoothPeriodic L Gt := PeriodicHDiv.isSmoothPeriodic_iff.mpr
    (((PeriodicHDiv.isSmoothPeriodic_iff.mp hut_per.periodicDiv).add (hu_s.inner ℝ
      (PeriodicHDiv.isSmoothPeriodic_iff.mp hu_per.periodicDiv.periodicGrad))).sub (hD_s.pow 2))
  have hφB_per : PeriodicHDiv.IsSmoothPeriodic L φB := PeriodicHDiv.isSmoothPeriodic_iff.mpr
    (((contDiff_const.mul (hη_s.pow 3)).mul (PeriodicHDiv.isSmoothPeriodic_iff.mp hGt_per)).sub
      ((contDiff_const.mul (hη_s.pow 3)).mul (hD_s.pow 2)))
  have hpt : ∀ z : Tor2 L, deriv (fun s ↦ eDens z s) t = 2 *
      ((⟪u z t, PeriodicHDiv.periodicGrad L φB z⟫_ℝ + Dt z * φB z) - (⟪VA z,
        PeriodicHDiv.periodicGrad L φA z⟫_ℝ + PeriodicHDiv.periodicDiv L VA z * φA z)) := by
    intro z; obtain ⟨x, rfl⟩ := PeriodicHDiv.surjective_toRectTorus L z
    have hη_t := hasDerivAt_time_slice hη1 x t; have hu_t := hasDerivAt_time_slice hu1 x t
    have hζ_t : HasDerivAt (fun s ↦ ζE x s) (timeDerivScalar ηE x t) t := by
      rw [show (fun s ↦ ζE x s) = fun s ↦ ηE x s - h₀ from funext (hζ_eq x)]
      simpa using hη_t.sub_const h₀
    have hD_t : HasDerivAt (fun s ↦ spatialDiv (fun y ↦ uE y s) x)
        (spatialDiv (fun y ↦ timeDerivVec uE y t) x) t := by
      rw [← timeDerivScalar_spatialDiv_comm (smooth_to_c hu) x t]
      exact hasDerivAt_time_slice (contDiff_uncurry_spatialDiv (n := 1) (smooth_to_c hu)) x t
    have he_d : HasDerivAt (fun s ↦ eDens (qT L x) s) _ t :=
      (((hasDerivAt_sq_fn hζ_t).add (hη_t.mul (hasDerivAt_normSq_e2 hu_t))).add
        ((hasDerivAt_third_cube_fn hη_t).mul (hasDerivAt_sq_fn hD_t))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by dsimp only [eDens, ηE, uE, ζE]; rw [
          PeriodicHDiv.periodicDiv_toRectTorus, ← spatialDiv_apply]; rfl)
    have hvel := congr_arg (fun v : Vec2 ↦ ⟪uE x t, ηE x t • v⟫_ℝ) (hsgn.2.2 x t)
    simp only [spatialGrad_const, smul_zero, sub_zero, sgnScalarF_apply, inner_zero_right,
      secondDirDeriv_const, add_zero, mul_zero, one_smul, smul_add, inner_add_right,
      inner_smul_right] at hvel; rw [mul_inv_cancel_left₀ (hpos (qT L x) t).ne'] at hvel
    have hη_dx := smooth_diffAt hη_s x; have hu_dx := smooth_diffAt hu_s x
    have hD_dx : DifferentiableAt ℝ (spatialDiv (fun y ↦ uE y t)) x :=
      (show spatialDiv (fun y ↦ uE y t) = Dt ∘ qT L from funext fun y ↦
        (PeriodicHDiv.periodicDiv_toRectTorus L (fun w ↦ u w t) y).symm) ▸ smooth_diffAt hD_s x
    have hG_dx : DifferentiableAt ℝ (fun y ↦ (1 / 3) * ηE y t ^ 3 * sgnScalarG uE y t) x :=
      (show (fun y ↦ (1 / 3) * ηE y t ^ 3 * sgnScalarG uE y t) = fun y ↦ (1 / 3) * ηE y t ^ 3 *
          (Gt ∘ qT L) y from funext fun y ↦ by rw [← congr_fun hGt_eq y]) ▸
        (((hη_dx.fun_pow 3).const_mul _).mul
          (smooth_diffAt (PeriodicHDiv.isSmoothPeriodic_iff.mp hGt_per) x))
    have hφB_pull : φB ∘ qT L = fun y ↦ (1 / 3) * ηE y t ^ 3 * sgnScalarG uE y t -
        (1 / 6) * ηE y t ^ 3 * spatialDiv (fun q ↦ uE q t) y ^ 2 := funext fun y ↦ by
      dsimp only [Function.comp_apply, φB, Dt]
      rw [show Gt (qT L y) = sgnScalarG uE y t from congr_fun hGt_eq y,
        PeriodicHDiv.periodicDiv_toRectTorus]; rfl
    have hφA_pull : φA ∘ qT L = fun y ↦ ζE y t + (1 / 2) * ‖uE y t‖ ^ 2 := funext fun _ ↦ rfl
    rw [he_d.deriv]; simp only [VA, Dt, PeriodicHDiv.periodicGrad_toRectTorus,
      PeriodicHDiv.periodicDiv_toRectTorus]; rw [hφA_pull, hφB_pull]
    simp_rw [← spatialGrad_apply, ← spatialDiv_apply, ← timeDerivScalar_apply,
      ← timeDerivVec_apply]
    rw [spatialGrad_add ((show (fun y ↦ ζE y t) = fun y ↦ ηE y t - h₀ from
          funext fun y ↦ hζ_eq y t) ▸ hη_dx.sub_const h₀)
        ((show (fun y ↦ (1 / 2 : ℝ) * ‖uE y t‖ ^ 2) = fun y ↦ (1 / 2 : ℝ) * ⟪uE y t, uE y t⟫_ℝ
          from funext fun y ↦ by rw [real_inner_self_eq_norm_sq]) ▸
          ((hu_dx.inner ℝ hu_dx).const_mul _)),
      spatialGrad_sub (f := fun y ↦ (1 / 3) * ηE y t ^ 3 * sgnScalarG uE y t)
        (g := fun y ↦ (1 / 6) * ηE y t ^ 3 * spatialDiv (fun q ↦ uE q t) y ^ 2)
        hG_dx (((hη_dx.fun_pow 3).const_mul (1 / 6 : ℝ)).fun_mul (hD_dx.fun_pow 2)),
      show φB (qT L x) = _ from congr_fun hφB_pull x,
      show φA (qT L x) = _ from congr_fun hφA_pull x]
    change _ = 2 * ((⟪uE x t, _⟫_ℝ + spatialDiv (fun y ↦ uE y t) x * _) -
      (⟪ηE x t • uE x t, _⟫_ℝ + spatialDiv (fun y ↦ ηE y t • uE y t) x * _))
    rw [inner_add_right, inner_smul_left, inner_smul_left, inner_sub_right, conj_trivial,
      inner_spatialGrad_half_norm_sq (u := fun y ↦ uE y t) hu_dx,
      inner_spatialGrad_sixth_cube_sq (η := fun y ↦ ηE y t)
        (D := fun q ↦ spatialDiv (fun y ↦ uE y t) q) hη_dx hD_dx,
      show ⟪uE x t, spatialGrad (fun y ↦ (1 / 3) * ηE y t ^ 3 * sgnScalarG uE y t) x⟫_ℝ =
        ηE x t * ⟪uE x t, timeDerivVec uE x t⟫_ℝ +
        ηE x t * ⟪uE x t, convectiveDeriv (fun y ↦ uE y t) (fun y ↦ uE y t) x⟫_ℝ +
        ηE x t * ⟪uE x t, spatialGrad (fun y ↦ ζE y t) x⟫_ℝ from hvel.symm,
      eq_neg_of_add_eq_zero_left (hsgn.2.1 x t),
      spatialDiv_smul_eq (η := fun y ↦ ηE y t) (u := fun y ↦ uE y t) hη_dx hu_dx,
      sgnScalarG_apply]; ring
  have hIBP {v : Tor2 L → Vec2} {φ : Tor2 L → ℝ} (hv : PeriodicHDiv.IsSmoothPeriodic L v)
      (hφ : PeriodicHDiv.IsSmoothPeriodic L φ) : Integrable (fun z ↦
        ⟪v z, PeriodicHDiv.periodicGrad L φ z⟫_ℝ + PeriodicHDiv.periodicDiv L v z * φ z) volume :=
    integrable_of_continuous_torus (((PeriodicHDiv.isSmoothPeriodic_iff.mpr
      ((PeriodicHDiv.isSmoothPeriodic_iff.mp hv).inner ℝ
        (PeriodicHDiv.isSmoothPeriodic_iff.mp hφ.periodicGrad))).add
      (hv.periodicDiv.mul hφ)).continuous)
  refine (show (1 / 2 : ℝ) * ∫ z : Tor2 L, deriv (fun s ↦ eDens z s) t = 0 by
    rw [show (fun z ↦ deriv (fun s ↦ eDens z s) t) = _ from funext hpt, integral_const_mul,
      integral_sub (hIBP hu_per hφB_per) (hIBP hVA_per hφA_per),
      PeriodicHDiv.integral_inner_periodicGrad_add_periodicDiv_mul_eq_zero (smooth_to_c hu_s)
        hφB_per, PeriodicHDiv.integral_inner_periodicGrad_add_periodicDiv_mul_eq_zero
        (smooth_to_c (hη_s.smul hu_s : ContDiff ℝ (⊤ : ℕ∞) _)) hφA_per]; ring) ▸ hE_d
/-- Time-derivative form of doubly-periodic total energy conservation for smooth positive-depth
flat-bathymetry solutions of the Serre-Green-Naghdi constraint system. -/
theorem deriv_sgnPeriodicEnergy_eq_zero (hpos : ∀ z t, 0 < η z t) (t : ℝ) :
    deriv (sgnPeriodicEnergy L η ζ u) t = 0 :=
  (hasDerivAt_sgnPeriodicEnergy_zero hη hu hsol hpos t).deriv
/-- Doubly-periodic total energy conservation `E(t) = E(0)` for smooth positive-depth
flat-bathymetry solutions of the Serre-Green-Naghdi constraint system. -/
theorem sgnPeriodicEnergy_eq_init (hpos : ∀ z t, 0 < η z t) (t : ℝ) :
    sgnPeriodicEnergy L η ζ u t = sgnPeriodicEnergy L η ζ u 0 :=
  eq_init_of_hasDerivAt_zero (hasDerivAt_sgnPeriodicEnergy_zero hη hu hsol hpos) t
end PeriodicConservation

/-! ## Exact Two-Dimensional Solitary Wave Solution -/

section SolitaryDefs
variable (h₀ a θ ξ₀ : ℝ)

/-- Propagation speed `c = √(h₀ + a)` of the Serre-Green-Naghdi solitary wave. -/
noncomputable def solitarySpeed : ℝ := Real.sqrt (h₀ + a)
/-- Unapplied definitional formula for `solitarySpeed`. -/
theorem solitarySpeed_def : solitarySpeed h₀ a = Real.sqrt (h₀ + a) := by rfl
/-- Evaluation formula for `solitarySpeed`. -/
@[simp] theorem solitarySpeed_apply : solitarySpeed h₀ a = Real.sqrt (h₀ + a) := by rfl
/-- Inverse width parameter `γ = √(3a) / (2 h₀ c)` of the Serre-Green-Naghdi solitary wave. -/
noncomputable def solitaryWidth : ℝ := Real.sqrt (3 * a) / (2 * h₀ * solitarySpeed h₀ a)
/-- Unapplied definitional formula for `solitaryWidth`. -/
theorem solitaryWidth_def :
    solitaryWidth h₀ a = Real.sqrt (3 * a) / (2 * h₀ * solitarySpeed h₀ a) := by rfl
/-- Evaluation formula for `solitaryWidth`. -/
@[simp] theorem solitaryWidth_apply :
    solitaryWidth h₀ a = Real.sqrt (3 * a) / (2 * h₀ * solitarySpeed h₀ a) := by rfl
/-- Traveling-wave phase coordinate `ξ(x, y, t) = x cos θ + y sin θ - c t + ξ₀`. -/
noncomputable def solitaryPhase (θ c ξ₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  x.ofLp 0 * Real.cos θ + x.ofLp 1 * Real.sin θ - c * t + ξ₀
/-- Unapplied definitional formula for `solitaryPhase`. -/
theorem solitaryPhase_def (θ c ξ₀ : ℝ) : solitaryPhase θ c ξ₀ = fun x t ↦
    x.ofLp 0 * Real.cos θ + x.ofLp 1 * Real.sin θ - c * t + ξ₀ := by rfl
/-- Pointwise evaluation formula for `solitaryPhase`. -/
@[simp] theorem solitaryPhase_apply (θ c ξ₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    solitaryPhase θ c ξ₀ x t =
      x.ofLp 0 * Real.cos θ + x.ofLp 1 * Real.sin θ - c * t + ξ₀ := by rfl
/-- Total water depth `η_s(x, t) = h₀ + a sech²(γ ξ(x, t))` of the solitary wave. -/
noncomputable def solitaryEta (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  h₀ + a * (Real.cosh (solitaryWidth h₀ a * solitaryPhase θ (solitarySpeed h₀ a) ξ₀ x t))⁻¹ ^ 2
/-- Unapplied definitional formula for `solitaryEta`. -/
theorem solitaryEta_def : solitaryEta h₀ a θ ξ₀ = fun x t ↦ h₀ + a *
    (Real.cosh (solitaryWidth h₀ a * solitaryPhase θ (solitarySpeed h₀ a) ξ₀ x t))⁻¹ ^ 2 := by rfl
/-- Pointwise evaluation formula for `solitaryEta`. -/
@[simp] theorem solitaryEta_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    solitaryEta h₀ a θ ξ₀ x t = h₀ + a * (Real.cosh (solitaryWidth h₀ a *
      solitaryPhase θ (solitarySpeed h₀ a) ξ₀ x t))⁻¹ ^ 2 := by rfl
/-- Free-surface elevation `ζ_s(x, t) = a sech²(γ ξ(x, t))` of the solitary wave. -/
noncomputable def solitaryZeta (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  a * (Real.cosh (solitaryWidth h₀ a * solitaryPhase θ (solitarySpeed h₀ a) ξ₀ x t))⁻¹ ^ 2
/-- Unapplied definitional formula for `solitaryZeta`. -/
theorem solitaryZeta_def : solitaryZeta h₀ a θ ξ₀ = fun x t ↦ a *
    (Real.cosh (solitaryWidth h₀ a * solitaryPhase θ (solitarySpeed h₀ a) ξ₀ x t))⁻¹ ^ 2 := by rfl
/-- Pointwise evaluation formula for `solitaryZeta`. -/
@[simp] theorem solitaryZeta_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    solitaryZeta h₀ a θ ξ₀ x t = a * (Real.cosh (solitaryWidth h₀ a *
      solitaryPhase θ (solitarySpeed h₀ a) ξ₀ x t))⁻¹ ^ 2 := by rfl
/-- Scalar directional speed `w_s(x, t) = c (1 / η_s) (η_s - h₀)` of the solitary wave. -/
noncomputable def solitaryScalarVel (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  solitarySpeed h₀ a * (solitaryEta h₀ a θ ξ₀ x t)⁻¹ * (solitaryEta h₀ a θ ξ₀ x t - h₀)
/-- Unapplied definitional formula for `solitaryScalarVel`. -/
theorem solitaryScalarVel_def : solitaryScalarVel h₀ a θ ξ₀ = fun x t ↦ solitarySpeed h₀ a *
    (solitaryEta h₀ a θ ξ₀ x t)⁻¹ * (solitaryEta h₀ a θ ξ₀ x t - h₀) := by rfl
/-- Pointwise evaluation formula for `solitaryScalarVel`. -/
@[simp] theorem solitaryScalarVel_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    solitaryScalarVel h₀ a θ ξ₀ x t = solitarySpeed h₀ a *
      (solitaryEta h₀ a θ ξ₀ x t)⁻¹ * (solitaryEta h₀ a θ ξ₀ x t - h₀) := by rfl
/-- Two-dimensional horizontal velocity vector `u_s(x, t) = w_s(x, t) (cos θ, sin θ)` of the
solitary wave. -/
noncomputable def solitaryVel (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  solitaryScalarVel h₀ a θ ξ₀ x t • WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
/-- Unapplied definitional formula for `solitaryVel`. -/
theorem solitaryVel_def : solitaryVel h₀ a θ ξ₀ = fun x t ↦
    solitaryScalarVel h₀ a θ ξ₀ x t • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl
/-- Pointwise evaluation formula for `solitaryVel`. -/
@[simp] theorem solitaryVel_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    solitaryVel h₀ a θ ξ₀ x t =
      solitaryScalarVel h₀ a θ ξ₀ x t • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl
/-- For positive amplitude `a > 0`, the solitary wave depth strictly exceeds `h₀` everywhere. -/
theorem lt_solitaryEta {h₀ a : ℝ} (ha : 0 < a) (θ ξ₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    h₀ < solitaryEta h₀ a θ ξ₀ x t := by
  rw [solitaryEta_apply]; linarith [mul_pos ha (pow_pos (inv_pos.mpr (Real.cosh_pos
    (solitaryWidth h₀ a * solitaryPhase θ (solitarySpeed h₀ a) ξ₀ x t))) 2)]
/-- For nonnegative amplitude `a ≥ 0`, the solitary wave depth is bounded below by `h₀`. -/
theorem le_solitaryEta {h₀ a : ℝ} (ha : 0 ≤ a) (θ ξ₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    h₀ ≤ solitaryEta h₀ a θ ξ₀ x t := by
  rw [solitaryEta_apply]; linarith [mul_nonneg ha (sq_nonneg
    (Real.cosh (solitaryWidth h₀ a * solitaryPhase θ (solitarySpeed h₀ a) ξ₀ x t))⁻¹)]
/-- For `h₀ > 0` and `a > 0`, the solitary wave total depth is strictly positive everywhere. -/
theorem solitaryEta_pos {h₀ a : ℝ} (hh₀ : 0 < h₀) (ha : 0 < a) (θ ξ₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : 0 < solitaryEta h₀ a θ ξ₀ x t :=
  lt_trans hh₀ (lt_solitaryEta ha θ ξ₀ x t)
/-- For nonnegative amplitude `a ≥ 0`, the solitary wave depth is bounded above by `h₀ + a`. -/
theorem solitaryEta_le {h₀ a : ℝ} (ha : 0 ≤ a) (θ ξ₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    solitaryEta h₀ a θ ξ₀ x t ≤ h₀ + a := by
  rw [solitaryEta_apply]
  set r := solitaryWidth h₀ a * solitaryPhase θ (solitarySpeed h₀ a) ξ₀ x t
  have h1 : (Real.cosh r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh r)
  have h0 : 0 ≤ (Real.cosh r)⁻¹ := inv_nonneg.mpr (Real.cosh_pos r).le
  nlinarith [show (Real.cosh r)⁻¹ ^ 2 ≤ 1 by nlinarith]
/-- Along the wave crest `solitaryPhase = 0`, the solitary wave attains its maximum depth
`h₀ + a`. -/
theorem solitaryEta_eq_add_of_solitaryPhase_eq_zero (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (hξ : solitaryPhase θ (solitarySpeed h₀ a) ξ₀ x t = 0) :
    solitaryEta h₀ a θ ξ₀ x t = h₀ + a := by rw [solitaryEta_apply, hξ]; simp
/-- Existence of a spatial crest point at `t = 0` where `solitaryEta` attains `h₀ + a`. -/
theorem exists_crest_solitaryEta :
    ∃ x : EuclideanSpace ℝ (Fin 2), solitaryEta h₀ a θ ξ₀ x 0 = h₀ + a := by
  refine ⟨(-ξ₀) • WithLp.toLp 2 ![Real.cos θ, Real.sin θ],
    solitaryEta_eq_add_of_solitaryPhase_eq_zero h₀ a θ ξ₀ _ 0 ?_⟩
  simp only [solitaryPhase_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero]
  linear_combination (-ξ₀) * Real.cos_sq_add_sin_sq θ
end SolitaryDefs

private theorem contDiff_solitaryPhase (θ c ξ₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (solitaryPhase θ c ξ₀)) :=
  ((((((proj2 0).contDiff.comp contDiff_fst).mul contDiff_const).add
    (((proj2 1).contDiff.comp contDiff_fst).mul contDiff_const)).sub
    (contDiff_const.mul contDiff_snd)).add contDiff_const)
/-- Spacetime `C^∞` smoothness of the solitary wave free-surface elevation `solitaryZeta`. -/
theorem contDiff_solitaryZeta (h₀ a θ ξ₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (solitaryZeta h₀ a θ ξ₀)) :=
  contDiff_const.mul (((Real.contDiff_cosh.comp
    (contDiff_const.mul (contDiff_solitaryPhase θ (solitarySpeed h₀ a) ξ₀))).inv
    fun _ ↦ (Real.cosh_pos _).ne').pow 2)
/-- Spacetime `C^∞` smoothness of the solitary wave total depth `solitaryEta`. -/
theorem contDiff_solitaryEta (h₀ a θ ξ₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (solitaryEta h₀ a θ ξ₀)) :=
  contDiff_const.add (contDiff_solitaryZeta h₀ a θ ξ₀)
/-- Spacetime `C^∞` smoothness of the solitary wave velocity field `solitaryVel` for `h₀ > 0`
and `a > 0`. -/
theorem contDiff_solitaryVel {h₀ a : ℝ} (hh₀ : 0 < h₀) (ha : 0 < a) (θ ξ₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (solitaryVel h₀ a θ ξ₀)) :=
  have hη := contDiff_solitaryEta h₀ a θ ξ₀
  ((contDiff_const.mul (hη.inv fun ⟨x, t⟩ ↦ (solitaryEta_pos hh₀ ha θ ξ₀ x t).ne')).mul
    (hη.sub contDiff_const)).smul contDiff_const
private theorem hasFDerivAt_solitaryPhase_space (θ c ξ₀ : ℝ) (x : Vec2) (t : ℝ) :
    HasFDerivAt (fun y ↦ solitaryPhase θ c ξ₀ y t)
      (Real.cos θ • proj2 0 + Real.sin θ • proj2 1) x :=
  (((((proj2 0).hasFDerivAt (x := x)).const_mul (Real.cos θ)).add
    (((proj2 1).hasFDerivAt (x := x)).const_mul (Real.sin θ))).sub_const (c * t) |>.add_const ξ₀)
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp only [solitaryPhase_apply, Pi.add_apply, PiLp.proj_apply]; ring)
private theorem hasDerivAt_solitaryPhase_time (θ c ξ₀ : ℝ) (x : Vec2) (t : ℝ) :
    HasDerivAt (fun s ↦ solitaryPhase θ c ξ₀ x s) (-c) t := by
  simpa using (((hasDerivAt_id t).const_mul c).const_sub
    (x.ofLp 0 * Real.cos θ + x.ofLp 1 * Real.sin θ)).add_const ξ₀
private theorem plane_timeDerivScalar {θ c ξ₀ : ℝ} {f : ℝ → ℝ} {f' : ℝ} {x : Vec2} {t : ℝ}
    (hf : HasDerivAt f f' (solitaryPhase θ c ξ₀ x t)) :
    timeDerivScalar (fun y s ↦ f (solitaryPhase θ c ξ₀ y s)) x t = -c * f' := by
  change deriv (f ∘ fun s ↦ solitaryPhase θ c ξ₀ x s) t = -c * f'
  rw [(hf.comp t (hasDerivAt_solitaryPhase_time θ c ξ₀ x t)).deriv]; ring
private theorem plane_timeDerivVec {θ c ξ₀ : ℝ} {f : ℝ → ℝ} {f' : ℝ} (k : Vec2) {x : Vec2} {t : ℝ}
    (hf : HasDerivAt f f' (solitaryPhase θ c ξ₀ x t)) :
    timeDerivVec (fun y s ↦ f (solitaryPhase θ c ξ₀ y s) • k) x t = (-c * f') • k := by
  change deriv (fun s ↦ (f ∘ fun s ↦ solitaryPhase θ c ξ₀ x s) s • k) t = (-c * f') • k
  rw [((hf.comp t (hasDerivAt_solitaryPhase_time θ c ξ₀ x t)).smul_const k).deriv]; congr 1; ring
private theorem plane_spatialGrad {θ c ξ₀ : ℝ} {f : ℝ → ℝ} {f' : ℝ} {x : Vec2} {t : ℝ}
    (hf : HasDerivAt f f' (solitaryPhase θ c ξ₀ x t)) :
    spatialGrad (fun y ↦ f (solitaryPhase θ c ξ₀ y t)) x =
      f' • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  ext i; change (spatialGrad (f ∘ fun y ↦ solitaryPhase θ c ξ₀ y t) x).ofLp i = _
  rw [spatialGrad_ofLp,
    (hf.comp_hasFDerivAt x (hasFDerivAt_solitaryPhase_space θ c ξ₀ x t)).fderiv]
  fin_cases i <;> simp [mul_comm]
private theorem plane_spatialDiv {θ c ξ₀ : ℝ} {f : ℝ → ℝ} {f' : ℝ} {x : Vec2} {t : ℝ}
    (hf : HasDerivAt f f' (solitaryPhase θ c ξ₀ x t)) :
    spatialDiv (fun y ↦ f (solitaryPhase θ c ξ₀ y t) •
        WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) x = f' := by
  have hcomp := hf.comp_hasFDerivAt x (hasFDerivAt_solitaryPhase_space θ c ξ₀ x t)
  rw [spatialDiv_apply, Fin.sum_univ_two]
  have hc (a : ℝ) (i : Fin 2) (hi : (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]).ofLp i = a)
      (hL : Real.cos θ * (EuclideanSpace.single i (1 : ℝ)).ofLp 0 +
        Real.sin θ * (EuclideanSpace.single i (1 : ℝ)).ofLp 1 = a) :
      fderiv ℝ (fun y ↦ (f (solitaryPhase θ c ξ₀ y t) •
        WithLp.toLp 2 ![Real.cos θ, Real.sin θ]).ofLp i) x (EuclideanSpace.single i 1) =
        f' * a ^ 2 := by
    change fderiv ℝ (fun y ↦ (f ∘ fun y ↦ solitaryPhase θ c ξ₀ y t) y *
      (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]).ofLp i) x (EuclideanSpace.single i 1) = _
    rw [hi, (hcomp.mul_const a).fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul, PiLp.proj_apply]
    linear_combination f' * a * hL
  rw [hc (Real.cos θ) 0 rfl (by simp), hc (Real.sin θ) 1 rfl (by simp)]
  linear_combination f' * Real.cos_sq_add_sin_sq θ
private theorem plane_convectiveDeriv {θ c ξ₀ : ℝ} {f : ℝ → ℝ} {f' : ℝ} {x : Vec2} {t : ℝ}
    (hf : HasDerivAt f f' (solitaryPhase θ c ξ₀ x t)) : convectiveDeriv
      (fun y ↦ f (solitaryPhase θ c ξ₀ y t) • WithLp.toLp 2 ![Real.cos θ, Real.sin θ])
      (fun y ↦ f (solitaryPhase θ c ξ₀ y t) • WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) x =
      (f (solitaryPhase θ c ξ₀ x t) * f') • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  let k : Vec2 := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have hcomp := (hf.comp_hasFDerivAt x (hasFDerivAt_solitaryPhase_space θ c ξ₀ x t)).smul_const k
  change fderiv ℝ (fun y ↦ (f ∘ fun y ↦ solitaryPhase θ c ξ₀ y t) y • k) x
    (f (solitaryPhase θ c ξ₀ x t) • k) = _
  rw [hcomp.fderiv, ContinuousLinearMap.smulRight_apply]
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.smul_apply, PiLp.proj_apply,
    WithLp.ofLp_smul, Matrix.cons_val_zero, Matrix.cons_val_one, k]
  congr 1; linear_combination f (solitaryPhase θ c ξ₀ x t) * f' * Real.cos_sq_add_sin_sq θ
private theorem sechSq_deriv_identities (γ r : ℝ) :
    let S : ℝ → ℝ := fun q ↦ (Real.cosh (γ * q))⁻¹ ^ 2
    let S1 : ℝ → ℝ := fun q ↦ -2 * γ * Real.sinh (γ * q) / Real.cosh (γ * q) ^ 3
    (∀ q, HasDerivAt S (S1 q) q) ∧ HasDerivAt S1 (2 * γ ^ 2 * S r * (2 - 3 * S r)) r ∧
      S1 r ^ 2 = 4 * γ ^ 2 * S r ^ 2 * (1 - S r) := by
  intro S S1
  have hc : ∀ q, HasDerivAt (fun p ↦ Real.cosh (γ * p)) (γ * Real.sinh (γ * q)) q := fun q ↦
    ((Real.hasDerivAt_cosh (γ * q)).comp q ((hasDerivAt_id q).const_mul γ)).congr_deriv (by ring)
  have hs : HasDerivAt (fun p ↦ Real.sinh (γ * p)) (γ * Real.cosh (γ * r)) r :=
    ((Real.hasDerivAt_sinh (γ * r)).comp r ((hasDerivAt_id r).const_mul γ)).congr_deriv (by ring)
  have hsinh_sq : Real.sinh (γ * r) ^ 2 = Real.cosh (γ * r) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (γ * r)]
  refine ⟨fun q ↦ (hasDerivAt_sq_fn ((hc q).inv (Real.cosh_pos (γ * q)).ne')).congr_deriv
      (by simp only [S1, Pi.inv_apply]; field_simp), ?_,
    by simp only [S1, S]; field_simp; rw [hsinh_sq]; ring⟩
  exact (((hs.const_mul (-2 * γ)).div ((hc r).pow 3)
    (pow_ne_zero 3 (Real.cosh_pos (γ * r)).ne')).congr_deriv (by
      simp only [S, Pi.pow_apply]; field_simp; rw [hsinh_sq]; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- The two-dimensional solitary wave `(solitaryEta, solitaryZeta, solitaryVel)` is a classical
solution of the non-dimensionalized (`g = 1`) Serre-Green-Naghdi equations over constant
bathymetry `h(x) = h₀` for all `h₀ > 0` and `a > 0`. -/
theorem isSGNSolution_solitary {h₀ a : ℝ} (hh₀ : 0 < h₀) (ha : 0 < a) (θ ξ₀ : ℝ) :
    IsSGNSolution 1 (fun _ ↦ h₀) (solitaryEta h₀ a θ ξ₀) (solitaryZeta h₀ a θ ξ₀)
      (solitaryVel h₀ a θ ξ₀) := by
  set c := solitarySpeed h₀ a; set γ := solitaryWidth h₀ a
  let k : Vec2 := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have hc_sq : c ^ 2 = h₀ + a := Real.sq_sqrt (by linarith)
  have hγ_rel : 4 * γ ^ 2 * c ^ 2 * h₀ ^ 2 = 3 * a := by
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
    have h1 : γ * (2 * h₀ * c) = Real.sqrt (3 * a) := div_mul_cancel₀ _ (by positivity)
    linarith [show (γ * (2 * h₀ * c)) ^ 2 = 3 * a by rw [h1, Real.sq_sqrt (by positivity)]]
  let S : ℝ → ℝ := fun q ↦ (Real.cosh (γ * q))⁻¹ ^ 2
  let S1 : ℝ → ℝ := fun q ↦ -2 * γ * Real.sinh (γ * q) / Real.cosh (γ * q) ^ 3
  let H : ℝ → ℝ := fun q ↦ h₀ + a * S q; let H1 : ℝ → ℝ := fun q ↦ a * S1 q
  let W : ℝ → ℝ := fun q ↦ c * (H q)⁻¹ * (H q - h₀)
  let W1 : ℝ → ℝ := fun q ↦ c * h₀ * H1 q / H q ^ 2; have hH_pos : ∀ q, 0 < H q := fun q ↦ by
    linarith [mul_pos ha (pow_pos (inv_pos.mpr (Real.cosh_pos (γ * q))) 2)]
  have hH_d : ∀ q, HasDerivAt H (H1 q) q := fun q ↦
    (((sechSq_deriv_identities γ q).1 q).const_mul a).const_add h₀
  have hW_eq : ∀ q, W q = c - c * h₀ * (H q)⁻¹ := fun q ↦ by
    have hne := (hH_pos q).ne'; simp only [W]; field_simp
  have hW_d : ∀ q, HasDerivAt W (W1 q) q := fun q ↦
    (((((hH_d q).inv (hH_pos q).ne').const_mul (c * h₀)).const_sub c).congr_deriv
      (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall hW_eq)
  have hkk : ⟪k, k⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [k, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]; linear_combination Real.cos_sq_add_sin_sq θ
  refine ⟨fun x t ↦ by simp [solitaryEta_apply, solitaryZeta_apply], fun x t ↦ ?_, fun x t ↦ ?_⟩
  · have hηu_eq : (fun y ↦ solitaryEta h₀ a θ ξ₀ y t • solitaryVel h₀ a θ ξ₀ y t) =
        fun y ↦ (c * (H (solitaryPhase θ c ξ₀ y t) - h₀)) • k := funext fun y ↦ by
      change H (solitaryPhase θ c ξ₀ y t) • (W (solitaryPhase θ c ξ₀ y t) • k) = _
      have hne := (hH_pos (solitaryPhase θ c ξ₀ y t)).ne'; rw [smul_smul]; congr 1
      simp only [W]; field_simp
    rw [show timeDerivScalar (solitaryEta h₀ a θ ξ₀) x t = -c * H1 (solitaryPhase θ c ξ₀ x t) from
      plane_timeDerivScalar (θ := θ) (c := c) (ξ₀ := ξ₀) (x := x)
        (hH_d (solitaryPhase θ c ξ₀ x t)), hηu_eq, plane_spatialDiv (f := fun q ↦ c * (H q - h₀))
      (((hH_d (solitaryPhase θ c ξ₀ x t)).sub_const h₀).const_mul c)]; ring
  · set r := solitaryPhase θ c ξ₀ x t; have hH0 : H r ≠ 0 := (hH_pos r).ne'
    let uFn : Vec2 → ℝ → Vec2 := fun y s ↦ W (solitaryPhase θ c ξ₀ y s) • k
    have hζ_grad : spatialGrad (fun y ↦ solitaryZeta h₀ a θ ξ₀ y t) x = H1 r • k :=
      (show (fun y ↦ solitaryZeta h₀ a θ ξ₀ y t) = fun y ↦ H (solitaryPhase θ c ξ₀ y t) - h₀ from
        funext fun y ↦ by dsimp only [H, S]; rw [solitaryZeta_apply]; ring) ▸
        plane_spatialGrad ((hH_d r).sub_const h₀); let Φ : ℝ → ℝ := fun q ↦
      (1 / 2) * H q ^ 2 - (1 / 2) * (2 * h₀ * c ^ 2 + h₀ ^ 2) + c ^ 2 * h₀ ^ 2 * (H q)⁻¹
    have hΦ_d : HasDerivAt Φ (H r * H1 r - c ^ 2 * h₀ ^ 2 * H1 r / H r ^ 2) r :=
      (((hasDerivAt_half_sq_fn (hH_d r)).sub_const _).add
        (((hH_d r).inv hH0).const_mul (c ^ 2 * h₀ ^ 2))).congr_deriv (by ring)
    have hrhs_fn : (fun y ↦ (1 / 3) * solitaryEta h₀ a θ ξ₀ y t ^ 3 * sgnScalarG uFn y t +
          (1 / 2) * solitaryEta h₀ a θ ξ₀ y t ^ 2 * sgnScalarF (fun _ ↦ h₀) uFn y t) =
        fun y ↦ Φ (solitaryPhase θ c ξ₀ y t) := funext fun y ↦ by
      simp only [sgnScalarF_apply, spatialGrad_const, inner_zero_right, secondDirDeriv_const,
        add_zero, mul_zero]
      set q := solitaryPhase θ c ξ₀ y t; have hHq0 : H q ≠ 0 := (hH_pos q).ne'
      obtain ⟨_, hS2, hS1_sq⟩ := sechSq_deriv_identities γ q
      let H2 : ℝ := a * (2 * γ ^ 2 * S q * (2 - 3 * S q))
      let W2 : ℝ := c * h₀ * (H2 * H q - 2 * H1 q ^ 2) / H q ^ 3
      have hW2_d : HasDerivAt W1 W2 q :=
        (((hS2.const_mul a).const_mul (c * h₀)).div (hasDerivAt_sq_fn (hH_d q))
          (pow_ne_zero 2 hHq0)).congr_deriv (by
            change (c * h₀ * H2 * H q ^ 2 - c * h₀ * H1 q * (2 * H q * H1 q)) / (H q ^ 2) ^ 2 = W2
            dsimp only [W2]; field_simp [hHq0])
      have hdiv_u : spatialDiv (fun z ↦ uFn z t) = fun z ↦ W1 (solitaryPhase θ c ξ₀ z t) :=
        funext fun z ↦ plane_spatialDiv (hW_d (solitaryPhase θ c ξ₀ z t))
      have hG : sgnScalarG uFn y t = -c * W2 + W q * W2 - W1 q ^ 2 := by
        rw [sgnScalarG_apply, show spatialDiv (fun z ↦ timeDerivVec uFn z t) y = -c * W2 from by
            rw [show (fun z ↦ timeDerivVec uFn z t) = fun z ↦
              (-c * W1 (solitaryPhase θ c ξ₀ z t)) • k from funext fun z ↦
                plane_timeDerivVec k (hW_d (solitaryPhase θ c ξ₀ z t))]
            exact plane_spatialDiv (hW2_d.const_mul (-c)),
          show spatialGrad (spatialDiv (fun z ↦ uFn z t)) y = W2 • k from
            hdiv_u ▸ plane_spatialGrad hW2_d, hdiv_u]
        change _ + ⟪W q • k, W2 • k⟫_ℝ - _ = _
        rw [inner_smul_left, inner_smul_right, conj_trivial, hkk, mul_one]
      have h1 : c ^ 2 * h₀ ^ 2 * H1 q ^ 2 = 3 * a ^ 3 * S q ^ 2 * (1 - S q) := by
        rw [show H1 q ^ 2 = a ^ 2 * (4 * γ ^ 2 * S q ^ 2 * (1 - S q)) by
          simp only [H1]; rw [mul_pow, hS1_sq]]
        linear_combination a ^ 2 * S q ^ 2 * (1 - S q) * hγ_rel
      have h2 : c ^ 2 * h₀ ^ 2 * (H q * H2) = (3 / 2) * a ^ 2 * H q * S q * (2 - 3 * S q) := by
        simp only [H2]; linear_combination (1 / 2) * a * H q * S q * (2 - 3 * S q) * hγ_rel
      change (1 / 3 : ℝ) * H q ^ 3 * sgnScalarG uFn y t = Φ q
      rw [hG, hW_eq q, show (1 / 3 : ℝ) * H q ^ 3 * (-c * W2 + (c - c * h₀ * (H q)⁻¹) * W2 -
            W1 q ^ 2) = (1 / 3 : ℝ) * (c ^ 2 * h₀ ^ 2 * (H1 q ^ 2 - H q * H2)) / H q by
          dsimp only [W2, W1]; field_simp [hHq0]; ring,
        show c ^ 2 * h₀ ^ 2 * (H1 q ^ 2 - H q * H2) = (3 / 2) * H q *
          (H q ^ 2 - (2 * h₀ * c ^ 2 + h₀ ^ 2)) + 3 * c ^ 2 * h₀ ^ 2 by
          rw [sub_eq_add_neg, mul_add, mul_neg, h1, h2]; simp only [H, S, hc_sq]; ring]
      dsimp only [Φ]; field_simp [hHq0]
    rw [show solitaryVel h₀ a θ ξ₀ = uFn from funext fun _ ↦ funext fun _ ↦ rfl,
      plane_timeDerivVec k (hW_d r), plane_convectiveDeriv (hW_d r), one_smul, hζ_grad, hrhs_fn,
      spatialGrad_const, smul_zero, sub_zero, plane_spatialGrad hΦ_d,
      show (-c * W1 r) • k + (W r * W1 r) • k + H1 r • k = (-c * W1 r + W r * W1 r + H1 r) • k
        from by rw [add_smul, add_smul],
      show (solitaryEta h₀ a θ ξ₀ x t)⁻¹ • ((H r * H1 r - c ^ 2 * h₀ ^ 2 * H1 r / H r ^ 2) • k) =
        ((H r)⁻¹ * (H r * H1 r - c ^ 2 * h₀ ^ 2 * H1 r / H r ^ 2)) • k from by
          change (H r)⁻¹ • _ = _; rw [smul_smul]]
    congr 1; rw [hW_eq r]; dsimp only [W1]; field_simp [hH0]; ring

/-- The two-dimensional solitary wave `(solitaryEta, solitaryZeta, solitaryVel)` paired with
`U(x, t) = G_{η, h₀} u(x, t)` is a classical solution of the Serre-Green-Naghdi constraint system
over constant bathymetry `h(x) = h₀` for all `h₀ > 0` and `a > 0`. -/
theorem isSGNConstraintSolution_solitary {h₀ a : ℝ} (hh₀ : 0 < h₀) (ha : 0 < a) (θ ξ₀ : ℝ) :
    IsSGNConstraintSolution (fun _ ↦ h₀) (solitaryEta h₀ a θ ξ₀) (solitaryZeta h₀ a θ ξ₀)
      (solitaryVel h₀ a θ ξ₀)
      (fun x t ↦ sgnStrongOp (fun y ↦ solitaryEta h₀ a θ ξ₀ y t) (fun _ ↦ h₀)
        (fun y ↦ solitaryVel h₀ a θ ξ₀ y t) x) :=
  (isSGNSolution_and_eq_sgnStrongOp_iff_isSGNConstraintSolution contDiff_const
    (smooth_to_c (contDiff_solitaryEta h₀ a θ ξ₀))
    (smooth_to_c (contDiff_solitaryVel hh₀ ha θ ξ₀))
    (solitaryEta_pos hh₀ ha θ ξ₀)).mp ⟨isSGNSolution_solitary hh₀ ha θ ξ₀, fun _ _ ↦ rfl⟩

end Papers.arxiv_2506_16045
