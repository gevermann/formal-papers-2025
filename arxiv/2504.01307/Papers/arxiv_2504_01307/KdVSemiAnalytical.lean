module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Shi, Bin Wang, Kai Liu, "A novel
   semi-analytical multiple invariants-preserving integrator for conservative PDEs",
   arXiv:2504.01307, https://arxiv.org/abs/2504.01307. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.KortewegDeVries.ConservationLaws
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2504_01307.DiscreteVariationalDerivative

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# KdV Semi-Analytical Integrators, Conservation Laws, Two-Soliton Solution, and Classical RK4

This module formalizes Section 4.1 of Wei Shi, Bin Wang, and Kai Liu (arXiv:2504.01307) under
standard Lean axioms, covering:

* the periodic Korteweg–de Vries (KdV) equation `u_t = α u u_x + ν u_{xxx}` on `SmoothPeriodic l`,
  its Hamiltonian formulation `u_t = ∂_x (δ𝒢/δu)` with Hamiltonian `𝒢[u] = ∫_{-l}^l ((α/6) u^3
  - (ν/2) u_x^2) dx` and variational derivative `δ𝒢/δu = (α/2) u^2 + ν u_{xx}`, and the exact
  bridge between smooth classical `2l`-periodic KdV solutions (`TauCeti.IsKdVSolutionOn (-ν) (-α)`)
  and `IsHamiltonianSolutionOn SmoothPeriodic.spatialDeriv (kdvEnergyVariationalDeriv α ν)` in
  the `L²([-l, l])` topology;
* the two semi-analytical discrete variational derivative (DVD) time-stepping schemes for KdV:
  the quotient DVD scheme (eq. (21)) and the average-vector-field (AVF) DVD scheme (eq. (22)),
  together with exact step-by-step and multi-step energy preservation;
* the three KdV conserved functionals — mass, momentum, and energy — their translation bridges to
  `TauCeti.periodicKdVMass`, `TauCeti.periodicKdVMomentum`, and `TauCeti.periodicKdVHamiltonian`,
  simultaneous continuous conservation along smooth periodic KdV solutions, variational derivatives,
  and AVF discrete variational derivatives bundled as 3-tuples `kdvInvariants`,
  `kdvInvariantVariationalDerivs`, and `kdvInvariantAVFDVDs`;
* the classical 4-stage, 4th-order explicit Runge–Kutta Butcher tableau `classicalRK4Tableau`
  together with all classical order-1, order-2, order-3, and order-4 tree conditions;
* Hirota's two-soliton wave `twoSolitonWave` and its explicit initial profile `twoSolitonInitial`,
  proving `TauCeti.IsKdVSolution 1 1 (twoSolitonWave k₁ k₂ x₁ x₂)` and matching the parameters
  `k₁ = 2/5`, `k₂ = 3/5`, `x₁ = 4`, `x₂ = 15`, `α = -1`, `ν = -1`.

## Main declarations

* `Papers.arxiv_2504_01307.kdvVectorField`,
  `Papers.arxiv_2504_01307.IsPeriodicKdVSolutionOn`,
  `Papers.arxiv_2504_01307.kdvEnergyDensity`,
  `Papers.arxiv_2504_01307.kdvEnergy`,
  `Papers.arxiv_2504_01307.kdvEnergyVariationalDeriv`:
  KdV Hamiltonian PDE structures and Euler–Lagrange identity on `SmoothPeriodic l`.
* `Papers.arxiv_2504_01307.kdvQuotientDVDProfile`,
  `Papers.arxiv_2504_01307.IsKdVQuotientDVDStep`,
  `Papers.arxiv_2504_01307.kdvEnergyAVFDVD`,
  `Papers.arxiv_2504_01307.IsKdVAVFDVDStep`:
  concrete KdV quotient DVD and AVF DVD integrators with exact energy conservation.
* `Papers.arxiv_2504_01307.kdvMass`, `Papers.arxiv_2504_01307.kdvMomentum`,
  `Papers.arxiv_2504_01307.kdvMassVariationalDeriv`, `Papers.arxiv_2504_01307.kdvMassAVFDVD`,
  `Papers.arxiv_2504_01307.kdvMomentumVariationalDeriv`,
  `Papers.arxiv_2504_01307.kdvMomentumAVFDVD`,
  `Papers.arxiv_2504_01307.kdvInvariants`,
  `Papers.arxiv_2504_01307.kdvInvariantVariationalDerivs`,
  `Papers.arxiv_2504_01307.kdvInvariantAVFDVDs`:
  three KdV invariants, variational derivatives, AVF DVDs, and conservation laws.
* `Papers.arxiv_2504_01307.classicalRK4Tableau`: classical 4-stage explicit RK4 Butcher tableau
  with node consistency and order-1 through order-4 conditions.
* `Papers.arxiv_2504_01307.twoSolitonInteractionCoeff`,
  `Papers.arxiv_2504_01307.twoSolitonTau`,
  `Papers.arxiv_2504_01307.twoSolitonInitial`,
  `Papers.arxiv_2504_01307.twoSolitonWave`:
  Hirota two-soliton solution of the KdV equation and its initial condition.

## Source correspondence

* Section 4.1:
  KdV equation, Hamiltonian form, and variational derivative.
* Equations (21)–(22): semi-analytical quotient DVD and AVF DVD
  schemes for KdV and their exact energy conservation.
* Equations (23)–(25):
  mass, momentum, and energy functionals with their variational derivatives and AVF DVDs.
* Numerical experiment (`\label{twosoliton}` and classical 4th-order RK Butcher tableau):
  two-soliton KdV wave and classical 4-stage explicit RK4 tableau.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Interval

namespace Papers.arxiv_2504_01307

/-! ### Periodic KdV vector field, energy Hamiltonian, and classical PDE bridge -/

section KdVHamiltonian

variable {l : ℝ}

/-- The KdV spatial operator `u ↦ α u u_x + ν u_{xxx}` on `SmoothPeriodic l`. -/
noncomputable def kdvVectorField (α ν : ℝ) (u : SmoothPeriodic l) : SmoothPeriodic l :=
  α • (u * SmoothPeriodic.spatialDeriv u) + ν • SmoothPeriodic.iteratedSpatialDeriv 3 u

/-- Unfolding identity for `kdvVectorField`. -/
theorem kdvVectorField_def (α ν : ℝ) (u : SmoothPeriodic l) :
    kdvVectorField α ν u =
      α • (u * SmoothPeriodic.spatialDeriv u) + ν • SmoothPeriodic.iteratedSpatialDeriv 3 u := rfl

/-- Pointwise evaluation of `kdvVectorField`. -/
@[simp, grind =]
theorem kdvVectorField_apply (α ν : ℝ) (u : SmoothPeriodic l) (x : ℝ) :
    kdvVectorField α ν u x = α * (u x * deriv u x) + ν * iteratedDeriv 3 u x := by
  rw [kdvVectorField_def, SmoothPeriodic.add_apply, SmoothPeriodic.smul_apply,
    SmoothPeriodic.mul_apply, SmoothPeriodic.smul_apply, SmoothPeriodic.spatialDeriv_apply,
    SmoothPeriodic.iteratedSpatialDeriv_apply]

/-- A smooth `2l`-periodic spacetime curve `u : ℝ → SmoothPeriodic l` solves the periodic KdV
equation `u_t = α u u_x + ν u_{xxx}` on a time set `I` if both its `L²([-l, l])` Fréchet curve
derivative (when `0 < l`) and its pointwise time derivatives equal `kdvVectorField α ν (u t)`
on `I`. -/
def IsPeriodicKdVSolutionOn [Fact (0 < l)] (α ν : ℝ) (u : ℝ → SmoothPeriodic l)
    (I : Set ℝ) : Prop :=
  (∀ t ∈ I, HasDerivAt u (kdvVectorField α ν (u t)) t) ∧
    ∀ t ∈ I, ∀ x : ℝ, HasDerivAt (fun s ↦ u s x) (kdvVectorField α ν (u t) x) t

/-- Unfolding identity for `IsPeriodicKdVSolutionOn`. -/
theorem isPeriodicKdVSolutionOn_def [Fact (0 < l)] (α ν : ℝ) (u : ℝ → SmoothPeriodic l)
    (I : Set ℝ) :
    IsPeriodicKdVSolutionOn α ν u I =
      ((∀ t ∈ I, HasDerivAt u (kdvVectorField α ν (u t)) t) ∧
        ∀ t ∈ I, ∀ x : ℝ, HasDerivAt (fun s ↦ u s x) (kdvVectorField α ν (u t) x) t) := rfl

/-- Characterization of `IsPeriodicKdVSolutionOn`. -/
@[simp, grind =]
theorem isPeriodicKdVSolutionOn_iff [Fact (0 < l)] {α ν : ℝ} {u : ℝ → SmoothPeriodic l}
    {I : Set ℝ} :
    IsPeriodicKdVSolutionOn α ν u I ↔
      (∀ t ∈ I, HasDerivAt u (kdvVectorField α ν (u t)) t) ∧
        ∀ t ∈ I, ∀ x : ℝ, HasDerivAt (fun s ↦ u s x) (kdvVectorField α ν (u t) x) t := Iff.rfl

/-- Pointwise KdV solution property on `I` implied by `IsPeriodicKdVSolutionOn`. -/
theorem IsPeriodicKdVSolutionOn.isKdVSolutionOn [Fact (0 < l)] {α ν : ℝ}
    {u : ℝ → SmoothPeriodic l} {I : Set ℝ} (hu : IsPeriodicKdVSolutionOn α ν u I) :
    PaperLib.PDE.IsKdVSolutionOn (-ν) (-α) (fun t x ↦ u t x) I := by
  rw [PaperLib.PDE.isKdVSolutionOn_def]
  refine ⟨fun t ht x ↦ (hu.2 t ht x).differentiableAt,
    fun t _ ↦ (u t).contDiff.of_le (by simp), fun t ht x ↦ ?_⟩
  rw [(hu.2 t ht x).deriv, kdvVectorField_apply]; ring

/-- Local energy density `G(u, u_x) = (α / 6) u^3 - (ν / 2) u_x^2` for the KdV equation. -/
noncomputable def kdvEnergyDensity (α ν : ℝ) (u ux : ℝ) : ℝ :=
  (α / 6) * u ^ 3 - (ν / 2) * ux ^ 2

/-- Unfolding identity for `kdvEnergyDensity`. -/
theorem kdvEnergyDensity_def (α ν u ux : ℝ) :
    kdvEnergyDensity α ν u ux = (α / 6) * u ^ 3 - (ν / 2) * ux ^ 2 := rfl

/-- Evaluation identity for `kdvEnergyDensity`. -/
@[simp, grind =]
theorem kdvEnergyDensity_apply (α ν u ux : ℝ) :
    kdvEnergyDensity α ν u ux = (α / 6) * u ^ 3 - (ν / 2) * ux ^ 2 := rfl

/-- Smoothness of `kdvEnergyDensity` as a function on `ℝ × ℝ`. -/
theorem contDiff_kdvEnergyDensity (α ν : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (kdvEnergyDensity α ν)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (α / 6) * p.1 ^ 3 - (ν / 2) * p.2 ^ 2); fun_prop

/-- The periodic KdV energy / Hamiltonian functional
`𝒢[u] = ∫_{-l}^l ((α / 6) u^3 - (ν / 2) u_x^2) dx` on `SmoothPeriodic l`. -/
noncomputable def kdvEnergy (l α ν : ℝ) (u : SmoothPeriodic l) : ℝ :=
  ∫ x in -l..l, ((α / 6) * u x ^ 3 - (ν / 2) * SmoothPeriodic.spatialDeriv u x ^ 2)

/-- Unfolding identity for `kdvEnergy`. -/
theorem kdvEnergy_def (l α ν : ℝ) (u : SmoothPeriodic l) :
    kdvEnergy l α ν u =
      ∫ x in -l..l, ((α / 6) * u x ^ 3 - (ν / 2) * SmoothPeriodic.spatialDeriv u x ^ 2) := rfl

/-- Evaluation identity for `kdvEnergy`. -/
@[simp, grind =]
theorem kdvEnergy_apply (l α ν : ℝ) (u : SmoothPeriodic l) :
    kdvEnergy l α ν u =
      ∫ x in -l..l, ((α / 6) * u x ^ 3 - (ν / 2) * SmoothPeriodic.spatialDeriv u x ^ 2) := rfl

/-- Identification of `kdvEnergy l α ν` with
`firstOrderIntegralFunctional l (kdvEnergyDensity α ν)`. -/
theorem kdvEnergy_eq_firstOrderIntegralFunctional (l α ν : ℝ) (u : SmoothPeriodic l) :
    kdvEnergy l α ν u = firstOrderIntegralFunctional l (kdvEnergyDensity α ν) u := by
  rw [kdvEnergy_def, firstOrderIntegralFunctional_apply]; rfl

/-- Translation-invariance bridge identifying `kdvEnergy l α ν u` with
`TauCeti.periodicKdVHamiltonian (2 * l) (-ν) (-α) u`. -/
theorem kdvEnergy_eq_periodicKdVHamiltonian (l α ν : ℝ) (u : SmoothPeriodic l) :
    kdvEnergy l α ν u = PaperLib.PDE.periodicKdVHamiltonian (2 * l) (-ν) (-α) u := by
  rw [kdvEnergy_def, PaperLib.PDE.periodicKdVHamiltonian_def]
  let f : ℝ → ℝ := fun x ↦ (α / 6) * u x ^ 3 - (ν / 2) * SmoothPeriodic.spatialDeriv u x ^ 2
  have hf_per : Function.Periodic f (2 * l) := fun x ↦ by
    simp only [f, u.periodic x, (SmoothPeriodic.spatialDeriv u).periodic x]
  have hshift := hf_per.intervalIntegral_add_eq (-l) 0
  have harg : -l + 2 * l = l := by ring
  rw [harg, zero_add] at hshift
  change ∫ x in -l..l, f x = _; rw [hshift]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [f, SmoothPeriodic.spatialDeriv_apply]; ring

/-- The KdV energy variational derivative `δ𝒢/δu = (α / 2) u^2 + ν u_{xx}` on
`SmoothPeriodic l`. -/
noncomputable def kdvEnergyVariationalDeriv (α ν : ℝ) (u : SmoothPeriodic l) :
    SmoothPeriodic l :=
  (α / 2) • (u ^ 2) + ν • SmoothPeriodic.iteratedSpatialDeriv 2 u

/-- Unfolding identity for `kdvEnergyVariationalDeriv`. -/
theorem kdvEnergyVariationalDeriv_def (α ν : ℝ) (u : SmoothPeriodic l) :
    kdvEnergyVariationalDeriv α ν u =
      (α / 2) • (u ^ 2) + ν • SmoothPeriodic.iteratedSpatialDeriv 2 u := rfl

/-- Pointwise evaluation of `kdvEnergyVariationalDeriv`. -/
@[simp, grind =]
theorem kdvEnergyVariationalDeriv_apply (α ν : ℝ) (u : SmoothPeriodic l) (x : ℝ) :
    kdvEnergyVariationalDeriv α ν u x = (α / 2) * u x ^ 2 + ν * iteratedDeriv 2 u x := by
  rw [kdvEnergyVariationalDeriv_def, SmoothPeriodic.add_apply, SmoothPeriodic.smul_apply,
    SmoothPeriodic.pow_apply, SmoothPeriodic.smul_apply, SmoothPeriodic.iteratedSpatialDeriv_apply]

/-- Identification of the Euler–Lagrange derivative of `kdvEnergyDensity α ν` with
`kdvEnergyVariationalDeriv α ν`. -/
theorem eulerLagrangeFirstOrder_kdvEnergyDensity (l α ν : ℝ) (u : SmoothPeriodic l) :
    eulerLagrangeFirstOrder l (kdvEnergyDensity α ν) (contDiff_kdvEnergyDensity α ν) u =
      kdvEnergyVariationalDeriv α ν u := by
  ext x; rw [eulerLagrangeFirstOrder_apply, kdvEnergyVariationalDeriv_apply]
  have hu_at : HasDerivAt (fun a : ℝ ↦ (α / 6) * a ^ 3 - (ν / 2) * deriv u x ^ 2)
      ((α / 2) * u x ^ 2) (u x) :=
    (((hasDerivAt_pow 3 (u x)).const_mul (α / 6)).sub_const
      ((ν / 2) * deriv u x ^ 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  have h1 : deriv (fun a : ℝ ↦ kdvEnergyDensity α ν a (SmoothPeriodic.spatialDeriv u x)) (u x) =
      (α / 2) * u x ^ 2 := by
    simpa [kdvEnergyDensity_apply, SmoothPeriodic.spatialDeriv_apply] using hu_at.deriv
  have h2 : deriv (fun y ↦ deriv (fun b ↦ kdvEnergyDensity α ν (u y) b)
      (SmoothPeriodic.spatialDeriv u y)) x = (-ν) * iteratedDeriv 2 u x := by
    have hfun2 : (fun y ↦ deriv (fun b ↦ kdvEnergyDensity α ν (u y) b)
        (SmoothPeriodic.spatialDeriv u y)) = fun y : ℝ ↦ (-ν) * deriv u y := by
      ext y
      have hq : HasDerivAt (fun b : ℝ ↦ kdvEnergyDensity α ν (u y) b)
          ((-ν) * deriv u y) (deriv u y) :=
        (((hasDerivAt_pow 2 (deriv u y)).const_mul (ν / 2)).const_sub
          ((α / 6) * u y ^ 3)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
      rw [SmoothPeriodic.spatialDeriv_apply]; exact hq.deriv
    have hderiv_mul : deriv (fun y : ℝ ↦ (-ν) * deriv u y) x = (-ν) * deriv (deriv u) x := by
      have heq_du : (deriv u : ℝ → ℝ) = (SmoothPeriodic.spatialDeriv u : ℝ → ℝ) := by
        ext y; rw [SmoothPeriodic.spatialDeriv_apply]
      have hd : DifferentiableAt ℝ (deriv u) x := by
        rw [heq_du]; exact (SmoothPeriodic.spatialDeriv u).differentiable x
      exact deriv_const_mul (-ν) hd
    rw [hfun2, hderiv_mul, congr_fun (iteratedDeriv_succ (n := 1)) x, iteratedDeriv_one]
  rw [h1, h2]; ring

/-- `kdvEnergyVariationalDeriv α ν` is the directional variational derivative of `kdvEnergy l α ν`
on `SmoothPeriodic l`. -/
theorem hasVariationalDeriv_kdvEnergy [Fact (0 < l)] (α ν : ℝ) :
    HasVariationalDeriv (kdvEnergy l α ν) (kdvEnergyVariationalDeriv α ν) := by
  have hfunc : kdvEnergy l α ν = firstOrderIntegralFunctional l (kdvEnergyDensity α ν) :=
    funext (kdvEnergy_eq_firstOrderIntegralFunctional l α ν)
  have hder : eulerLagrangeFirstOrder l (kdvEnergyDensity α ν) (contDiff_kdvEnergyDensity α ν) =
      kdvEnergyVariationalDeriv α ν := funext (eulerLagrangeFirstOrder_kdvEnergyDensity l α ν)
  rw [hfunc, ← hder]
  exact hasVariationalDeriv_firstOrderIntegralFunctional (kdvEnergyDensity α ν)
    (contDiff_kdvEnergyDensity α ν)

/-- Hamiltonian vector-field identity `∂_x (δ𝒢/δu) = α u u_x + ν u_{xxx}` on `SmoothPeriodic l`. -/
theorem spatialDeriv_kdvEnergyVariationalDeriv (α ν : ℝ) (u : SmoothPeriodic l) :
    SmoothPeriodic.spatialDeriv (kdvEnergyVariationalDeriv α ν u) = kdvVectorField α ν u := by
  ext x; rw [SmoothPeriodic.spatialDeriv_apply, kdvVectorField_apply]
  have hfun : (kdvEnergyVariationalDeriv α ν u : ℝ → ℝ) =
      fun y ↦ (α / 2) * u y ^ 2 + ν * iteratedDeriv 2 u y :=
    funext (kdvEnergyVariationalDeriv_apply α ν u)
  rw [hfun]
  have hd1 : HasDerivAt (fun y ↦ (α / 2) * u y ^ 2) (α * (u x * deriv u x)) x :=
    ((((u.differentiable x).hasDerivAt).pow 2).const_mul (α / 2)).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)
  have hd2 : HasDerivAt (fun y ↦ ν * iteratedDeriv 2 u y) (ν * iteratedDeriv 3 u x) x := by
    have hu3 : ContDiff ℝ 3 u := u.contDiff.of_le (by simp)
    have hd2_at : HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u x) x := by
      simpa [iteratedDeriv_succ] using
        (hu3.differentiable_iteratedDeriv 2 (by norm_num) x).hasDerivAt
    exact hd2_at.const_mul ν
  exact (hd1.add hd2).deriv

private lemma abs_sub_le_of_mem_uIcc {a b c : ℝ} (h : c ∈ [[a, b]]) : |c - a| ≤ |b - a| := by
  rcases mem_uIcc.mp h with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
    linarith [h.2]
  · rw [abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
    linarith [h.1]

private noncomputable def smoothPeriodicTimeSliceDeriv {l : ℝ}
    {U : ℝ × ℝ → ℝ} (hU_smooth : ContDiff ℝ ∞ U)
    (hU_per : ∀ t : ℝ, Function.Periodic (fun x ↦ U (t, x)) (2 * l)) (t : ℝ) :
    SmoothPeriodic l where
  toFun x := fderiv ℝ U (t, x) (1, 0)
  contDiff := ((hU_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp
    (contDiff_const.prodMk contDiff_id)
  periodic x := by
    have h1 := (((hU_smooth.differentiable (by simp) (t, x + 2 * l)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (x + 2 * l)))).deriv
    have h2 := (((hU_smooth.differentiable (by simp) (t, x)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
    change fderiv ℝ U (t, x + 2 * l) (1, 0) = fderiv ℝ U (t, x) (1, 0)
    rw [← h1, ← h2]; congr 1; funext s; exact hU_per s x

private lemma hasDerivAt_smoothPeriodic_L2_of_contDiff [Fact (0 < l)]
    {U : ℝ × ℝ → ℝ} (hU_smooth : ContDiff ℝ ∞ U)
    (hU_per : ∀ t : ℝ, Function.Periodic (fun x ↦ U (t, x)) (2 * l))
    {u : ℝ → SmoothPeriodic l} (hu_eq : ∀ t x, u t x = U (t, x)) (t : ℝ) :
    HasDerivAt u (smoothPeriodicTimeSliceDeriv hU_smooth hU_per t) t := by
  let ut := smoothPeriodicTimeSliceDeriv hU_smooth hU_per t
  have hl : 0 < l := Fact.out
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds]; intro ε hε
  let K : Set (ℝ × ℝ) := Icc (t - 1) (t + 1) ×ˢ Icc (-l) l
  let D2 := fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ U) p (1, 0) (1, 0)
  have hD2_cont : Continuous D2 :=
    ((((hU_smooth.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const).clm_apply contDiff_const).continuous
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.prod isCompact_Icc (t := Icc (-l) l)).exists_bound_of_continuousOn
      hD2_cont.continuousOn
  let B : ℝ := max M 0
  have hB_nonneg : 0 ≤ B := le_max_right M 0
  have hM_B : ∀ p ∈ K, ‖D2 p‖ ≤ B := fun p hp ↦ (hM p hp).trans (le_max_left M 0)
  let denom : ℝ := (B + 1) * Real.sqrt (2 * l)
  have hdenom_pos : 0 < denom := by positivity
  filter_upwards [Metric.ball_mem_nhds t (lt_min one_pos (div_pos hε hdenom_pos))] with s hs
  rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [Metric.mem_ball, Real.dist_eq] at hs
  have hs1 : |s - t| < 1 := lt_of_lt_of_le hs (min_le_left _ _)
  have hs_eps : |s - t| < ε / denom := lt_of_lt_of_le hs (min_le_right _ _)
  have hpoint : ∀ x ∈ Icc (-l) l, |u s x - u t x - (s - t) * ut x| ≤ B * |s - t| ^ 2 := by
    intro x hx
    let φ : ℝ → ℝ := fun τ ↦ U (τ, x); let ψ : ℝ → ℝ := fun τ ↦ fderiv ℝ U (τ, x) (1, 0)
    have hφ1 (τ : ℝ) : HasDerivAt φ (ψ τ) τ :=
      ((hU_smooth.differentiable (by simp) (τ, x)).hasFDerivAt).comp_hasDerivAt τ
        ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ x))
    have hψ_deriv (τ : ℝ) : HasDerivAt ψ (D2 (τ, x)) τ := by
      have hc := (((hU_smooth.fderiv_right (m := ∞) (by simp)).differentiable
        (by simp) (τ, x)).hasFDerivAt).comp_hasDerivAt τ
        ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ x))
      exact (hc.clm_apply (hasDerivAt_const τ ((1 : ℝ), (0 : ℝ)))).congr_deriv
        (by simp [D2])
    have hψ_cont : Continuous ψ :=
      ((hU_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.comp
        (continuous_id.prodMk continuous_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := s)
      (fun τ _ ↦ hφ1 τ) (hψ_cont.intervalIntegrable t s)
    have hsub : φ s - φ t - (s - t) * ψ t = ∫ τ in t..s, (ψ τ - ψ t) := by
      rw [← hftc, intervalIntegral.integral_sub (hψ_cont.intervalIntegrable t s)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    have hψ_bound : ∀ τ ∈ [[t, s]], ‖ψ τ - ψ t‖ ≤ B * |s - t| := fun τ hτ ↦ by
      have hK_seg : ∀ ξ ∈ [[t, τ]], (ξ, x) ∈ K := fun ξ hξ ↦ by
        have hξ_abs : |ξ - t| < 1 :=
          lt_of_le_of_lt (abs_sub_le_of_mem_uIcc (uIcc_subset_uIcc left_mem_uIcc hτ hξ)) hs1
        rw [abs_lt] at hξ_abs; exact ⟨⟨by linarith, by linarith⟩, hx⟩
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun ξ _ ↦ (hψ_deriv ξ).hasDerivWithinAt) (fun ξ hξ ↦ hM_B (ξ, x) (hK_seg ξ hξ))
        (convex_uIcc t τ) right_mem_uIcc left_mem_uIcc
      rw [norm_sub_rev (ψ t) (ψ τ), norm_sub_rev t τ] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using abs_sub_le_of_mem_uIcc hτ) hB_nonneg)
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s)
      (C := B * |s - t|) (fun τ hτ ↦ hψ_bound τ (uIoc_subset_uIcc hτ))
    rw [← hsub] at hint_norm
    have heq : |u s x - u t x - (s - t) * ut x| = ‖φ s - φ t - (s - t) * ψ t‖ := by
      simp only [φ, ψ, Real.norm_eq_abs, hu_eq, ut, smoothPeriodicTimeSliceDeriv]
    rw [heq]; exact hint_norm.trans_eq (by ring)
  let r : SmoothPeriodic l := u s - u t - (s - t) • ut
  have hr_sq : ‖r‖ ^ 2 ≤ (B * |s - t| ^ 2) ^ 2 * (2 * l) := by
    rw [SmoothPeriodic.norm_sq_eq_integral]
    calc
      (∫ x in -l..l, r x ^ 2)
          ≤ ∫ x in -l..l, (B * |s - t| ^ 2) ^ 2 := by
            refine intervalIntegral.integral_mono_on (by linarith)
              ((r.continuous.pow 2).intervalIntegrable (-l) l) intervalIntegrable_const
              fun x hx ↦ ?_
            have hr_x : r x = u s x - u t x - (s - t) * ut x := by
              simp [r, SmoothPeriodic.sub_apply, SmoothPeriodic.smul_apply]
            change r x ^ 2 ≤ (B * |s - t| ^ 2) ^ 2
            rw [hr_x]
            nlinarith [hpoint x hx, sq_abs (u s x - u t x - (s - t) * ut x),
              abs_nonneg (u s x - u t x - (s - t) * ut x)]
      _ = (B * |s - t| ^ 2) ^ 2 * (2 * l) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hr_norm : ‖r‖ ≤ B * |s - t| ^ 2 * Real.sqrt (2 * l) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc ‖r‖ ^ 2 ≤ (B * |s - t| ^ 2) ^ 2 * (2 * l) := hr_sq
      _ = (B * |s - t| ^ 2) ^ 2 * (Real.sqrt (2 * l)) ^ 2 := by rw [Real.sq_sqrt (by linarith)]
      _ = (B * |s - t| ^ 2 * Real.sqrt (2 * l)) ^ 2 := by ring
  change |s - t|⁻¹ * ‖r‖ < ε
  rcases eq_or_ne s t with rfl | hst
  · simp [r, hε]
  · have hs_pos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
    have hdiv : |s - t|⁻¹ * ‖r‖ ≤ B * Real.sqrt (2 * l) * |s - t| :=
      (mul_le_mul_of_nonneg_left hr_norm (by positivity)).trans_eq
        (by have := hs_pos.ne'; field_simp)
    have h2 : B * Real.sqrt (2 * l) * |s - t| < (B + 1) * Real.sqrt (2 * l) * |s - t| := by
      have : 0 < Real.sqrt (2 * l) := Real.sqrt_pos.mpr (by linarith)
      exact mul_lt_mul_of_pos_right (by linarith) hs_pos
    have h3 : (B + 1) * Real.sqrt (2 * l) * |s - t| < ε :=
      (mul_lt_mul_of_pos_left hs_eps (by positivity)).trans_eq
        (by dsimp [denom]; exact mul_div_cancel₀ _ hdenom_pos.ne')
    exact hdiv.trans_lt (h2.trans h3)

/-- Any smooth `2l`-periodic classical solution `U : ℝ × ℝ → ℝ` of `u_t = α u u_x + ν u_{xxx}`
on `I × ℝ` embeds as a `SmoothPeriodic l`-valued curve solving `IsPeriodicKdVSolutionOn` and the
Hamiltonian evolution equation `u_t = ∂_x (δ𝒢/δu)` in `L²([-l, l])`. -/
theorem isHamiltonianSolutionOn_of_classicalKdV [Fact (0 < l)] {α ν : ℝ} {I : Set ℝ}
    {U : ℝ × ℝ → ℝ} (hU_smooth : ContDiff ℝ ∞ U)
    (hU_per : ∀ t : ℝ, Function.Periodic (fun x ↦ U (t, x)) (2 * l))
    (hU_sol : PaperLib.PDE.IsKdVSolutionOn (-ν) (-α) (fun t x ↦ U (t, x)) I) :
    let u : ℝ → SmoothPeriodic l := fun t ↦
      ⟨fun x ↦ U (t, x), hU_smooth.comp (contDiff_const.prodMk contDiff_id), hU_per t⟩
    IsPeriodicKdVSolutionOn α ν u I ∧
      IsHamiltonianSolutionOn SmoothPeriodic.spatialDeriv (kdvEnergyVariationalDeriv α ν) u I := by
  intro u
  have hsol_kdv : IsPeriodicKdVSolutionOn α ν u I := by
    refine isPeriodicKdVSolutionOn_iff.mpr ⟨fun t ht ↦ ?_, fun t ht x ↦ ?_⟩
    · have hL2 := hasDerivAt_smoothPeriodic_L2_of_contDiff hU_smooth hU_per
        (u := u) (fun _ _ ↦ rfl) t
      have hut_eq : smoothPeriodicTimeSliceDeriv hU_smooth hU_per t = kdvVectorField α ν (u t) := by
        ext x
        have hdt := hU_sol.hasDerivAt_timeSlice ht x
        have hfd : HasDerivAt (fun s ↦ U (s, x)) (fderiv ℝ U (t, x) (1, 0)) t :=
          ((hU_smooth.differentiable (by simp) (t, x)).hasFDerivAt).comp_hasDerivAt t
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
        change fderiv ℝ U (t, x) (1, 0) = kdvVectorField α ν (u t) x
        rw [hfd.unique hdt, kdvVectorField_apply]
        change -(-ν * iteratedDeriv 3 (u t) x + -α * u t x * deriv (u t) x) = _; ring
      rwa [hut_eq] at hL2
    · refine (hU_sol.hasDerivAt_timeSlice ht x).congr_deriv ?_
      rw [kdvVectorField_apply]
      change -(-ν * iteratedDeriv 3 (u t) x + -α * u t x * deriv (u t) x) = _; ring
  exact ⟨hsol_kdv, isHamiltonianSolutionOn_iff.mpr fun t ht ↦ by
    rw [spatialDeriv_kdvEnergyVariationalDeriv]; exact hsol_kdv.1 t ht⟩

end KdVHamiltonian

/-! ### KdV Semi-Analytical DVD Integrators Eqs. (21) and (22) -/

section KdVDVDIntegrators

variable {l : ℝ}

/-- Smooth `2l`-periodic quotient discrete variational derivative profile
`((α / 6) * (uNext^2 + uNext * uCurr + uCurr^2) - (ν / 2) * ((uNext_x^2 - uCurr_x^2) /
(uNext - uCurr)))` when `uNext x ≠ uCurr x` everywhere. -/
noncomputable def kdvQuotientDVDProfile (α ν : ℝ) (uNext uCurr : SmoothPeriodic l)
    (hne : ∀ x : ℝ, uNext x ≠ uCurr x) : SmoothPeriodic l where
  toFun x :=
    (α / 6) * (uNext x ^ 2 + uNext x * uCurr x + uCurr x ^ 2) -
      (ν / 2) * ((SmoothPeriodic.spatialDeriv uNext x ^ 2 -
        SmoothPeriodic.spatialDeriv uCurr x ^ 2) / (uNext x - uCurr x))
  contDiff :=
    (contDiff_const.mul (((uNext.contDiff.pow 2).add (uNext.contDiff.mul uCurr.contDiff)).add
      (uCurr.contDiff.pow 2))).sub
      (contDiff_const.mul ((((SmoothPeriodic.spatialDeriv uNext).contDiff.pow 2).sub
        ((SmoothPeriodic.spatialDeriv uCurr).contDiff.pow 2)).div
        (uNext.contDiff.sub uCurr.contDiff) fun x ↦ sub_ne_zero.mpr (hne x)))
  periodic x := by
    simp only [uNext.periodic x, uCurr.periodic x,
      (SmoothPeriodic.spatialDeriv uNext).periodic x,
      (SmoothPeriodic.spatialDeriv uCurr).periodic x]

/-- Pointwise evaluation of `kdvQuotientDVDProfile`. -/
@[simp, grind =]
theorem kdvQuotientDVDProfile_apply (α ν : ℝ) (uNext uCurr : SmoothPeriodic l)
    (hne : ∀ x : ℝ, uNext x ≠ uCurr x) (x : ℝ) :
    kdvQuotientDVDProfile α ν uNext uCurr hne x =
      (α / 6) * (uNext x ^ 2 + uNext x * uCurr x + uCurr x ^ 2) -
        (ν / 2) * ((SmoothPeriodic.spatialDeriv uNext x ^ 2 -
          SmoothPeriodic.spatialDeriv uCurr x ^ 2) / (uNext x - uCurr x)) := by rfl

/-- Off-diagonal quotient identity equating `kdvQuotientDVDProfile` pointwise to the divided
difference `(G(uNext, uNext_x) - G(uCurr, uCurr_x)) / (uNext - uCurr)`. -/
theorem kdvQuotientDVDProfile_eq_div (α ν : ℝ) (uNext uCurr : SmoothPeriodic l)
    (hne : ∀ x : ℝ, uNext x ≠ uCurr x) (x : ℝ) :
    kdvQuotientDVDProfile α ν uNext uCurr hne x =
      (kdvEnergyDensity α ν (uNext x) (SmoothPeriodic.spatialDeriv uNext x) -
        kdvEnergyDensity α ν (uCurr x) (SmoothPeriodic.spatialDeriv uCurr x)) /
          (uNext x - uCurr x) := by
  have hsub : uNext x - uCurr x ≠ 0 := sub_ne_zero.mpr (hne x)
  rw [kdvQuotientDVDProfile_apply, kdvEnergyDensity_apply, kdvEnergyDensity_apply]; field_simp; ring

/-- Inner-product variational difference identity for `kdvQuotientDVDProfile`. -/
theorem inner_kdvQuotientDVDProfile [Fact (0 < l)] (α ν : ℝ) (uNext uCurr : SmoothPeriodic l)
    (hne : ∀ x : ℝ, uNext x ≠ uCurr x) :
    ⟪kdvQuotientDVDProfile α ν uNext uCurr hne, uNext - uCurr⟫_ℝ =
      kdvEnergy l α ν uNext - kdvEnergy l α ν uCurr := by
  rw [SmoothPeriodic.inner_apply, kdvEnergy_apply, kdvEnergy_apply]
  have hint (w : SmoothPeriodic l) : IntervalIntegrable
      (fun x ↦ (α / 6) * w x ^ 3 - (ν / 2) * SmoothPeriodic.spatialDeriv w x ^ 2)
      volume (-l) l :=
    ((contDiff_kdvEnergyDensity α ν).continuous.comp
      (w.continuous.prodMk (SmoothPeriodic.spatialDeriv w).continuous)).intervalIntegrable (-l) l
  rw [← intervalIntegral.integral_sub (hint uNext) (hint uCurr)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [SmoothPeriodic.sub_apply, kdvQuotientDVDProfile_eq_div α ν uNext uCurr hne x,
    kdvEnergyDensity_apply, kdvEnergyDensity_apply, div_mul_cancel₀ _ (sub_ne_zero.mpr (hne x))]

/-- Single step of the KdV semi-analytical quotient DVD integrator:
`u^{k+1} - u^k = h • ∂_x (kdvQuotientDVDProfile α ν u^{k+1} u^k)`. -/
def IsKdVQuotientDVDStep (α ν h : ℝ) (uCurr uNext : SmoothPeriodic l)
    (hne : ∀ x : ℝ, uNext x ≠ uCurr x) : Prop :=
  uNext - uCurr = h • SmoothPeriodic.spatialDeriv (kdvQuotientDVDProfile α ν uNext uCurr hne)

/-- Unfolding identity for `IsKdVQuotientDVDStep`. -/
theorem isKdVQuotientDVDStep_def (α ν h : ℝ) (uCurr uNext : SmoothPeriodic l)
    (hne : ∀ x : ℝ, uNext x ≠ uCurr x) :
    IsKdVQuotientDVDStep α ν h uCurr uNext hne =
      (uNext - uCurr =
        h • SmoothPeriodic.spatialDeriv (kdvQuotientDVDProfile α ν uNext uCurr hne)) := rfl

/-- Characterization of `IsKdVQuotientDVDStep`. -/
@[simp, grind =]
theorem isKdVQuotientDVDStep_iff {α ν h : ℝ} {uCurr uNext : SmoothPeriodic l}
    {hne : ∀ x : ℝ, uNext x ≠ uCurr x} :
    IsKdVQuotientDVDStep α ν h uCurr uNext hne ↔
      uNext - uCurr =
        h • SmoothPeriodic.spatialDeriv (kdvQuotientDVDProfile α ν uNext uCurr hne) := Iff.rfl

/-- Exact single-step KdV energy conservation for the quotient DVD integrator. -/
theorem IsKdVQuotientDVDStep.energy_eq [Fact (0 < l)] {α ν h : ℝ}
    {uCurr uNext : SmoothPeriodic l} {hne : ∀ x : ℝ, uNext x ≠ uCurr x}
    (hstep : IsKdVQuotientDVDStep α ν h uCurr uNext hne) :
    kdvEnergy l α ν uNext = kdvEnergy l α ν uCurr := by
  have hdiff : kdvEnergy l α ν uNext - kdvEnergy l α ν uCurr = 0 := by
    rw [← inner_kdvQuotientDVDProfile α ν uNext uCurr hne, isKdVQuotientDVDStep_iff.mp hstep,
      real_inner_smul_right, real_inner_comm, SmoothPeriodic.inner_spatialDeriv_self, mul_zero]
  exact sub_eq_zero.mp hdiff

/-- Average-vector-field discrete variational derivative of the KdV energy functional:
`(α / 6) • (u^2 + u * v + v^2) + (ν / 2) • (u_{xx} + v_{xx})`. -/
noncomputable def kdvEnergyAVFDVD (α ν : ℝ) (u v : SmoothPeriodic l) : SmoothPeriodic l :=
  (α / 6) • (u ^ 2 + u * v + v ^ 2) +
    (ν / 2) • (SmoothPeriodic.iteratedSpatialDeriv 2 u + SmoothPeriodic.iteratedSpatialDeriv 2 v)

/-- Unfolding identity for `kdvEnergyAVFDVD`. -/
theorem kdvEnergyAVFDVD_def (α ν : ℝ) (u v : SmoothPeriodic l) :
    kdvEnergyAVFDVD α ν u v = (α / 6) • (u ^ 2 + u * v + v ^ 2) +
      (ν / 2) •
        (SmoothPeriodic.iteratedSpatialDeriv 2 u + SmoothPeriodic.iteratedSpatialDeriv 2 v) := rfl

/-- Pointwise evaluation of `kdvEnergyAVFDVD`. -/
@[simp, grind =]
theorem kdvEnergyAVFDVD_apply (α ν : ℝ) (u v : SmoothPeriodic l) (x : ℝ) :
    kdvEnergyAVFDVD α ν u v x =
      (α / 6) * (u x ^ 2 + u x * v x + v x ^ 2) +
        (ν / 2) * (iteratedDeriv 2 u x + iteratedDeriv 2 v x) := by
  rw [kdvEnergyAVFDVD_def, SmoothPeriodic.add_apply, SmoothPeriodic.smul_apply,
    SmoothPeriodic.add_apply, SmoothPeriodic.add_apply, SmoothPeriodic.pow_apply,
    SmoothPeriodic.mul_apply, SmoothPeriodic.pow_apply, SmoothPeriodic.smul_apply,
    SmoothPeriodic.add_apply, SmoothPeriodic.iteratedSpatialDeriv_apply,
    SmoothPeriodic.iteratedSpatialDeriv_apply]

/-- Exact AVF line-integral formula
`∫_0^1 (δ𝒢/δu)(ξ u + (1 - ξ) v)(x) dξ = kdvEnergyAVFDVD α ν u v x`. -/
theorem integral_kdvEnergyVariationalDeriv_eq_kdvEnergyAVFDVD (α ν : ℝ)
    (u v : SmoothPeriodic l) (x : ℝ) :
    ∫ ξ in (0 : ℝ)..1, kdvEnergyVariationalDeriv α ν (ξ • u + (1 - ξ) • v) x =
      kdvEnergyAVFDVD α ν u v x := by
  have heq : ∀ ξ : ℝ, kdvEnergyVariationalDeriv α ν (ξ • u + (1 - ξ) • v) x =
      (α / 2) * (ξ * u x + (1 - ξ) * v x) ^ 2 +
        ν * (ξ * iteratedDeriv 2 u x + (1 - ξ) * iteratedDeriv 2 v x) := fun ξ ↦ by
    rw [kdvEnergyVariationalDeriv_apply, SmoothPeriodic.add_apply, SmoothPeriodic.smul_apply,
      SmoothPeriodic.smul_apply]
    have hid2 : iteratedDeriv 2 (ξ • u + (1 - ξ) • v) x =
        ξ * iteratedDeriv 2 u x + (1 - ξ) * iteratedDeriv 2 v x := by
      rw [← SmoothPeriodic.iteratedSpatialDeriv_apply, map_add, map_smul, map_smul,
        SmoothPeriodic.add_apply, SmoothPeriodic.smul_apply, SmoothPeriodic.smul_apply,
        SmoothPeriodic.iteratedSpatialDeriv_apply, SmoothPeriodic.iteratedSpatialDeriv_apply]
    rw [hid2]
  simp_rw [heq]
  let G : ℝ → ℝ := fun ξ ↦
    (α / 2) * ((ξ ^ 3 / 3) * u x ^ 2 + (ξ ^ 2 / 2 - ξ ^ 3 / 3) * (2 * u x * v x) -
      ((1 - ξ) ^ 3 / 3) * v x ^ 2) +
    (ν / 2) * (ξ ^ 2 * iteratedDeriv 2 u x - (1 - ξ) ^ 2 * iteratedDeriv 2 v x)
  have hderiv : ∀ ξ ∈ [[(0 : ℝ), 1]], HasDerivAt G
      ((α / 2) * (ξ * u x + (1 - ξ) * v x) ^ 2 +
        ν * (ξ * iteratedDeriv 2 u x + (1 - ξ) * iteratedDeriv 2 v x)) ξ := fun ξ _ ↦ by
    have hd1 : HasDerivAt (fun τ : ℝ ↦ τ ^ 3 / 3) (ξ ^ 2) ξ :=
      ((hasDerivAt_pow 3 ξ).div_const 3).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have hd2 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2 - τ ^ 3 / 3) (ξ - ξ ^ 2) ξ :=
      (((hasDerivAt_pow 2 ξ).div_const 2).sub ((hasDerivAt_pow 3 ξ).div_const 3)).congr_deriv
        (by simp only [Nat.cast_ofNat]; ring)
    have h1m : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) ξ := (hasDerivAt_id ξ).const_sub (1 : ℝ)
    have hd3 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) ^ 3 / 3) (-((1 - ξ) ^ 2)) ξ :=
      (((hasDerivAt_pow 3 (1 - ξ)).comp ξ h1m).div_const 3).congr_deriv
        (by simp only [Nat.cast_ofNat]; ring)
    have hd4 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * ξ) ξ := by simpa using hasDerivAt_pow 2 ξ
    have hd5 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) ^ 2) (-2 * (1 - ξ)) ξ :=
      ((hasDerivAt_pow 2 (1 - ξ)).comp ξ h1m).congr_deriv
        (by simp only [Nat.cast_ofNat]; ring)
    exact ((((hd1.mul_const (u x ^ 2)).add (hd2.mul_const (2 * u x * v x))).sub
      (hd3.mul_const (v x ^ 2))).const_mul (α / 2) |>.add
      (((hd4.mul_const (iteratedDeriv 2 u x)).sub
        (hd5.mul_const (iteratedDeriv 2 v x))).const_mul (ν / 2))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1), kdvEnergyAVFDVD_apply]
  dsimp [G]; ring

/-- Joint `C^∞` smoothness along the line segment `ξ u + (1 - ξ) v` of the KdV energy variational
derivative. -/
theorem contDiff_kdvEnergyVariationalDeriv_line (α ν : ℝ) (u v : SmoothPeriodic l) :
    ContDiff ℝ ∞
      (fun p : ℝ × ℝ ↦ kdvEnergyVariationalDeriv α ν (p.2 • u + (1 - p.2) • v) p.1) := by
  have heq :
      (fun p : ℝ × ℝ ↦ kdvEnergyVariationalDeriv α ν (p.2 • u + (1 - p.2) • v) p.1) =
        fun p : ℝ × ℝ ↦ (α / 2) * (p.2 * u p.1 + (1 - p.2) * v p.1) ^ 2 +
          ν * (p.2 * iteratedDeriv 2 u p.1 + (1 - p.2) * iteratedDeriv 2 v p.1) := by
    ext ⟨x, ξ⟩
    rw [kdvEnergyVariationalDeriv_apply, SmoothPeriodic.add_apply, SmoothPeriodic.smul_apply,
      SmoothPeriodic.smul_apply]
    have hid2 : iteratedDeriv 2 (ξ • u + (1 - ξ) • v) x =
        ξ * iteratedDeriv 2 u x + (1 - ξ) * iteratedDeriv 2 v x := by
      rw [← SmoothPeriodic.iteratedSpatialDeriv_apply, map_add, map_smul, map_smul,
        SmoothPeriodic.add_apply, SmoothPeriodic.smul_apply, SmoothPeriodic.smul_apply,
        SmoothPeriodic.iteratedSpatialDeriv_apply, SmoothPeriodic.iteratedSpatialDeriv_apply]
    rw [hid2]
  rw [heq]
  have h2 (w : SmoothPeriodic l) : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv 2 w p.1) := by
    have heq2 : (fun p : ℝ × ℝ ↦ iteratedDeriv 2 w p.1) =
        fun p : ℝ × ℝ ↦ SmoothPeriodic.iteratedSpatialDeriv 2 w p.1 := by
      ext p; rw [SmoothPeriodic.iteratedSpatialDeriv_apply]
    rw [heq2]; exact (SmoothPeriodic.iteratedSpatialDeriv 2 w).contDiff.comp contDiff_fst
  exact ((contDiff_const.mul (((contDiff_snd.mul (u.contDiff.comp contDiff_fst)).add
    ((contDiff_const.sub contDiff_snd).mul (v.contDiff.comp contDiff_fst))).pow 2))).add
    (contDiff_const.mul ((contDiff_snd.mul (h2 u)).add
      ((contDiff_const.sub contDiff_snd).mul (h2 v))))

/-- `kdvEnergyAVFDVD α ν` equals the smooth-periodic AVF operator
`avfPeriodicDVD (kdvEnergyVariationalDeriv α ν)`. -/
theorem kdvEnergyAVFDVD_eq_avfPeriodicDVD (α ν : ℝ) :
    kdvEnergyAVFDVD (l := l) α ν =
      avfPeriodicDVD (kdvEnergyVariationalDeriv α ν)
        (contDiff_kdvEnergyVariationalDeriv_line α ν) := by
  ext u v x; rw [avfPeriodicDVD_apply]
  exact (integral_kdvEnergyVariationalDeriv_eq_kdvEnergyAVFDVD α ν u v x).symm

/-- `kdvEnergyAVFDVD α ν` is a discrete variational derivative of `kdvEnergy l α ν` with
variational derivative `kdvEnergyVariationalDeriv α ν`. -/
theorem isDiscreteVariationalDeriv_kdvEnergyAVFDVD [Fact (0 < l)] (α ν : ℝ) :
    IsDiscreteVariationalDeriv (kdvEnergy l α ν) (kdvEnergyVariationalDeriv α ν)
      (kdvEnergyAVFDVD α ν) := by
  rw [kdvEnergyAVFDVD_eq_avfPeriodicDVD]
  exact isDiscreteVariationalDeriv_avfPeriodicDVD
    (contDiff_kdvEnergyVariationalDeriv_line α ν) (hasVariationalDeriv_kdvEnergy α ν)

/-- Symmetry of `kdvEnergyAVFDVD α ν` in `(u, v)`. -/
theorem isSymmetricDVD_kdvEnergyAVFDVD (α ν : ℝ) :
    IsSymmetricDVD (kdvEnergyAVFDVD (l := l) α ν) := by
  rw [kdvEnergyAVFDVD_eq_avfPeriodicDVD]; exact isSymmetricDVD_avfPeriodicDVD _ _

/-- Single step of the KdV semi-analytical AVF DVD integrator:
`u^{k+1} - u^k = h • (∂_x((α/6) ((u^{k+1})^2 + u^{k+1} u^k + (u^k)^2)) +
(ν/2) (u^{k+1}_{xxx} + u^k_{xxx}))`. -/
def IsKdVAVFDVDStep (α ν h : ℝ) (uCurr uNext : SmoothPeriodic l) : Prop :=
  uNext - uCurr =
    h • (SmoothPeriodic.spatialDeriv ((α / 6) • (uNext ^ 2 + uNext * uCurr + uCurr ^ 2)) +
      (ν / 2) • (SmoothPeriodic.iteratedSpatialDeriv 3 uNext +
        SmoothPeriodic.iteratedSpatialDeriv 3 uCurr))

/-- Unfolding identity for `IsKdVAVFDVDStep`. -/
theorem isKdVAVFDVDStep_def (α ν h : ℝ) (uCurr uNext : SmoothPeriodic l) :
    IsKdVAVFDVDStep α ν h uCurr uNext =
      (uNext - uCurr =
        h • (SmoothPeriodic.spatialDeriv ((α / 6) • (uNext ^ 2 + uNext * uCurr + uCurr ^ 2)) +
          (ν / 2) • (SmoothPeriodic.iteratedSpatialDeriv 3 uNext +
            SmoothPeriodic.iteratedSpatialDeriv 3 uCurr))) := by rfl

/-- Characterization of `IsKdVAVFDVDStep`. -/
@[simp, grind =]
theorem isKdVAVFDVDStep_iff {α ν h : ℝ} {uCurr uNext : SmoothPeriodic l} :
    IsKdVAVFDVDStep α ν h uCurr uNext ↔
      uNext - uCurr =
        h • (SmoothPeriodic.spatialDeriv ((α / 6) • (uNext ^ 2 + uNext * uCurr + uCurr ^ 2)) +
          (ν / 2) • (SmoothPeriodic.iteratedSpatialDeriv 3 uNext +
            SmoothPeriodic.iteratedSpatialDeriv 3 uCurr)) := by rfl

/-- Equivalence of `IsKdVAVFDVDStep` with the abstract DVD step
`IsDVDStep SmoothPeriodic.spatialDeriv (kdvEnergyAVFDVD α ν)`. -/
theorem isKdVAVFDVDStep_iff_isDVDStep {α ν h : ℝ} {uCurr uNext : SmoothPeriodic l} :
    IsKdVAVFDVDStep α ν h uCurr uNext ↔
      IsDVDStep SmoothPeriodic.spatialDeriv (kdvEnergyAVFDVD α ν) h uCurr uNext := by
  rw [isKdVAVFDVDStep_iff, isDVDStep_iff, kdvEnergyAVFDVD_def, map_add, map_smul]
  have hterm :
      SmoothPeriodic.spatialDeriv ((ν / 2) •
          (SmoothPeriodic.iteratedSpatialDeriv 2 uNext +
            SmoothPeriodic.iteratedSpatialDeriv 2 uCurr)) =
        (ν / 2) • (SmoothPeriodic.iteratedSpatialDeriv 3 uNext +
          SmoothPeriodic.iteratedSpatialDeriv 3 uCurr) := by
    ext x
    rw [SmoothPeriodic.smul_apply, SmoothPeriodic.add_apply, SmoothPeriodic.spatialDeriv_apply]
    have hfn : (((ν / 2) • (SmoothPeriodic.iteratedSpatialDeriv 2 uNext +
        SmoothPeriodic.iteratedSpatialDeriv 2 uCurr) : SmoothPeriodic l) : ℝ → ℝ) =
        fun y ↦ (ν / 2) * ((SmoothPeriodic.iteratedSpatialDeriv 2 uNext : ℝ → ℝ) +
          (SmoothPeriodic.iteratedSpatialDeriv 2 uCurr : ℝ → ℝ)) y := by
      ext y; rw [SmoothPeriodic.smul_apply, SmoothPeriodic.add_apply]; rfl
    rw [hfn, deriv_const_mul (ν / 2)
      (((SmoothPeriodic.iteratedSpatialDeriv 2 uNext).differentiable x).add
        ((SmoothPeriodic.iteratedSpatialDeriv 2 uCurr).differentiable x)),
      deriv_add ((SmoothPeriodic.iteratedSpatialDeriv 2 uNext).differentiable x)
        ((SmoothPeriodic.iteratedSpatialDeriv 2 uCurr).differentiable x)]
    have hdu (w : SmoothPeriodic l) :
        (SmoothPeriodic.iteratedSpatialDeriv 2 w : ℝ → ℝ) = iteratedDeriv 2 w := by
      ext y; rw [SmoothPeriodic.iteratedSpatialDeriv_apply]
    rw [hdu uNext, hdu uCurr, SmoothPeriodic.iteratedSpatialDeriv_apply,
      SmoothPeriodic.iteratedSpatialDeriv_apply, ← congr_fun (iteratedDeriv_succ (n := 2)) x,
      ← congr_fun (iteratedDeriv_succ (n := 2)) x]
  rw [hterm]

/-- Exact single-step KdV energy preservation for the AVF DVD integrator. -/
theorem IsKdVAVFDVDStep.energy_eq [Fact (0 < l)] {α ν h : ℝ} {uCurr uNext : SmoothPeriodic l}
    (hstep : IsKdVAVFDVDStep α ν h uCurr uNext) :
    kdvEnergy l α ν uNext = kdvEnergy l α ν uCurr :=
  IsDVDStep.energy_eq isSkewAdjointOp_spatialDeriv
    (isDiscreteVariationalDeriv_kdvEnergyAVFDVD α ν) (isKdVAVFDVDStep_iff_isDVDStep.mp hstep)

/-- Exact multi-step KdV energy preservation for the AVF DVD integrator. -/
theorem isKdVAVFDVDStep_energy_eq_initial [Fact (0 < l)] {α ν h : ℝ} {u : ℕ → SmoothPeriodic l}
    (hsteps : ∀ k : ℕ, IsKdVAVFDVDStep α ν h (u k) (u (k + 1))) (k : ℕ) :
    kdvEnergy l α ν (u k) = kdvEnergy l α ν (u 0) :=
  isDVDStep_energy_eq_initial isSkewAdjointOp_spatialDeriv
    (isDiscreteVariationalDeriv_kdvEnergyAVFDVD α ν)
    (fun m ↦ isKdVAVFDVDStep_iff_isDVDStep.mp (hsteps m)) k

end KdVDVDIntegrators

/-! ### Three KdV Conserved Invariants: Mass, Momentum, Energy, and AVF DVDs -/

section KdVInvariants

variable {l : ℝ}

/-- The periodic KdV mass functional `ℋ₁[u] = ∫_{-l}^l u(x) dx`. -/
noncomputable def kdvMass (l : ℝ) (u : SmoothPeriodic l) : ℝ := ∫ x in -l..l, u x

/-- Unfolding identity for `kdvMass`. -/
theorem kdvMass_def (l : ℝ) (u : SmoothPeriodic l) : kdvMass l u = ∫ x in -l..l, u x := by rfl

/-- Evaluation identity for `kdvMass`. -/
@[simp, grind =]
theorem kdvMass_apply (l : ℝ) (u : SmoothPeriodic l) : kdvMass l u = ∫ x in -l..l, u x := by rfl

/-- The periodic KdV momentum functional `ℋ₂[u] = (1 / 2) ∫_{-l}^l u(x)^2 dx`. -/
noncomputable def kdvMomentum (l : ℝ) (u : SmoothPeriodic l) : ℝ := (1 / 2) * ∫ x in -l..l, u x ^ 2

/-- Unfolding identity for `kdvMomentum`. -/
theorem kdvMomentum_def (l : ℝ) (u : SmoothPeriodic l) :
    kdvMomentum l u = (1 / 2) * ∫ x in -l..l, u x ^ 2 := by rfl

/-- Evaluation identity for `kdvMomentum`. -/
@[simp, grind =]
theorem kdvMomentum_apply (l : ℝ) (u : SmoothPeriodic l) :
    kdvMomentum l u = (1 / 2) * ∫ x in -l..l, u x ^ 2 := by rfl

/-- Identification of `kdvMomentum l u` with `(1 / 2) * ‖u‖ ^ 2` in `SmoothPeriodic l`. -/
theorem kdvMomentum_eq_half_norm_sq [Fact (0 < l)] (u : SmoothPeriodic l) :
    kdvMomentum l u = (1 / 2) * ‖u‖ ^ 2 := by
  rw [kdvMomentum_def, SmoothPeriodic.norm_sq_eq_integral]

/-- Translation-invariance bridge identifying `kdvMass l u` with
`TauCeti.periodicKdVMass (2 * l) u`. -/
theorem kdvMass_eq_periodicKdVMass (l : ℝ) (u : SmoothPeriodic l) :
    kdvMass l u = PaperLib.PDE.periodicKdVMass (2 * l) u := by
  rw [kdvMass_def, PaperLib.PDE.periodicKdVMass_def]
  have hshift := u.periodic.intervalIntegral_add_eq (-l) 0
  have harg : -l + 2 * l = l := by ring
  rwa [harg, zero_add] at hshift

/-- Translation-invariance bridge identifying `kdvMomentum l u` with
`TauCeti.periodicKdVMomentum (2 * l) u`. -/
theorem kdvMomentum_eq_periodicKdVMomentum (l : ℝ) (u : SmoothPeriodic l) :
    kdvMomentum l u = PaperLib.PDE.periodicKdVMomentum (2 * l) u := by
  rw [kdvMomentum_def, PaperLib.PDE.periodicKdVMomentum_def]
  have hper2 : Function.Periodic (fun x ↦ u x ^ 2) (2 * l) := fun x ↦ by simp [u.periodic x]
  have hshift := hper2.intervalIntegral_add_eq (-l) 0
  have harg : -l + 2 * l = l := by ring
  rw [harg, zero_add] at hshift; rw [hshift]

/-- Simultaneous global conservation of mass, momentum, and energy along any smooth `2l`-periodic
classical KdV solution `U : ℝ × ℝ → ℝ`. -/
theorem kdv_invariants_eq_along_classicalKdV {l α ν : ℝ} {U : ℝ × ℝ → ℝ}
    (hU_smooth : ContDiff ℝ ∞ U) (hU_per : ∀ t : ℝ, Function.Periodic (fun x ↦ U (t, x)) (2 * l))
    (hU_sol : PaperLib.PDE.IsKdVSolution (-ν) (-α) (fun t x ↦ U (t, x))) (t₁ t₂ : ℝ) :
    let u : ℝ → SmoothPeriodic l := fun t ↦
      ⟨fun x ↦ U (t, x), hU_smooth.comp (contDiff_const.prodMk contDiff_id), hU_per t⟩
    kdvMass l (u t₁) = kdvMass l (u t₂) ∧
      kdvMomentum l (u t₁) = kdvMomentum l (u t₂) ∧
      kdvEnergy l α ν (u t₁) = kdvEnergy l α ν (u t₂) := by
  intro u
  have hu_c1 : ContDiff ℝ 1 (Function.uncurry fun t x ↦ U (t, x)) := by
    change ContDiff ℝ 1 U; exact hU_smooth.of_le (by simp)
  have hu_c4 : ContDiff ℝ 4 (Function.uncurry fun t x ↦ U (t, x)) := by
    change ContDiff ℝ 4 U; exact hU_smooth.of_le (by simp)
  refine ⟨?_, ?_, ?_⟩
  · simp only [kdvMass_eq_periodicKdVMass]
    exact PaperLib.PDE.periodicKdVMass_eq hu_c1 hU_per hU_sol t₁ t₂
  · simp only [kdvMomentum_eq_periodicKdVMomentum]
    exact PaperLib.PDE.periodicKdVMomentum_eq hu_c1 hU_per hU_sol t₁ t₂
  · simp only [kdvEnergy_eq_periodicKdVHamiltonian]
    exact PaperLib.PDE.periodicKdVHamiltonian_eq hu_c4 hU_per hU_sol t₁ t₂

/-- Variational derivative `δℋ₁/δu = 1` of the KdV mass functional. -/
noncomputable def kdvMassVariationalDeriv (l : ℝ) (_ : SmoothPeriodic l) : SmoothPeriodic l := 1

/-- Evaluation identity for `kdvMassVariationalDeriv`. -/
@[simp, grind =]
theorem kdvMassVariationalDeriv_apply (l : ℝ) (u : SmoothPeriodic l) (x : ℝ) :
    kdvMassVariationalDeriv l u x = 1 := SmoothPeriodic.one_apply x

/-- `kdvMassVariationalDeriv l` is the variational derivative of `kdvMass l`. -/
theorem hasVariationalDeriv_kdvMass [Fact (0 < l)] :
    HasVariationalDeriv (kdvMass l) (kdvMassVariationalDeriv l) := by
  have hfunc : kdvMass l = zeroOrderIntegralFunctional l id := by
    ext u; rw [kdvMass_def, zeroOrderIntegralFunctional_apply]; rfl
  have hder : zeroOrderVariationalDeriv id contDiff_id = kdvMassVariationalDeriv l := by
    ext u x; rw [zeroOrderVariationalDeriv_apply, kdvMassVariationalDeriv_apply]; simp
  rw [hfunc, ← hder]; exact hasVariationalDeriv_zeroOrderIntegralFunctional id contDiff_id

/-- AVF discrete variational derivative `1` of the KdV mass functional. -/
noncomputable def kdvMassAVFDVD (l : ℝ) (_ _ : SmoothPeriodic l) : SmoothPeriodic l := 1

/-- Evaluation identity for `kdvMassAVFDVD`. -/
@[simp, grind =]
theorem kdvMassAVFDVD_apply (l : ℝ) (u v : SmoothPeriodic l) (x : ℝ) :
    kdvMassAVFDVD l u v x = 1 := SmoothPeriodic.one_apply x

/-- `kdvMassAVFDVD l` is a discrete variational derivative of `kdvMass l`. -/
theorem isDiscreteVariationalDeriv_kdvMassAVFDVD [Fact (0 < l)] :
    IsDiscreteVariationalDeriv (kdvMass l) (kdvMassVariationalDeriv l) (kdvMassAVFDVD l) := by
  rw [isDiscreteVariationalDeriv_iff]; refine ⟨fun u v ↦ ?_, fun u ↦ rfl⟩
  rw [kdvMass_apply, kdvMass_apply, SmoothPeriodic.inner_apply,
    ← intervalIntegral.integral_sub (u.continuous.intervalIntegrable (-l) l)
      (v.continuous.intervalIntegrable (-l) l)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp [kdvMassAVFDVD_apply, SmoothPeriodic.sub_apply]

/-- Symmetry of `kdvMassAVFDVD l`. -/
theorem isSymmetricDVD_kdvMassAVFDVD : IsSymmetricDVD (kdvMassAVFDVD l) :=
  isSymmetricDVD_iff.mpr fun _ _ ↦ rfl

/-- Variational derivative `δℋ₂/δu = u` of the KdV momentum functional. -/
def kdvMomentumVariationalDeriv (u : SmoothPeriodic l) : SmoothPeriodic l := u

/-- Evaluation identity for `kdvMomentumVariationalDeriv`. -/
@[simp, grind =]
theorem kdvMomentumVariationalDeriv_apply (u : SmoothPeriodic l) (x : ℝ) :
    kdvMomentumVariationalDeriv u x = u x := rfl

/-- `kdvMomentumVariationalDeriv` is the variational derivative of `kdvMomentum l`. -/
theorem hasVariationalDeriv_kdvMomentum [Fact (0 < l)] :
    HasVariationalDeriv (kdvMomentum l) kdvMomentumVariationalDeriv := by
  have hg : ContDiff ℝ ∞ (fun t : ℝ ↦ (1 / 2) * t ^ 2) := by fun_prop
  have hfunc : kdvMomentum l = zeroOrderIntegralFunctional l (fun t : ℝ ↦ (1 / 2) * t ^ 2) := by
    ext u
    rw [kdvMomentum_def, zeroOrderIntegralFunctional_apply, intervalIntegral.integral_const_mul]
  have hder : zeroOrderVariationalDeriv (fun t : ℝ ↦ (1 / 2) * t ^ 2) hg =
      kdvMomentumVariationalDeriv (l := l) := by
    ext u x; rw [zeroOrderVariationalDeriv_apply, kdvMomentumVariationalDeriv_apply]
    exact ((hasDerivAt_pow 2 (u x)).const_mul (1 / 2 : ℝ) |>.congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)).deriv
  rw [hfunc, ← hder]
  exact hasVariationalDeriv_zeroOrderIntegralFunctional (fun t : ℝ ↦ (1 / 2) * t ^ 2) hg

/-- AVF discrete variational derivative `(u + v) / 2` of the KdV momentum functional. -/
noncomputable def kdvMomentumAVFDVD (u v : SmoothPeriodic l) : SmoothPeriodic l :=
  (1 / 2 : ℝ) • (u + v)

/-- Unfolding identity for `kdvMomentumAVFDVD`. -/
theorem kdvMomentumAVFDVD_def (u v : SmoothPeriodic l) :
    kdvMomentumAVFDVD u v = (1 / 2 : ℝ) • (u + v) := rfl

/-- Evaluation identity for `kdvMomentumAVFDVD`. -/
@[simp, grind =]
theorem kdvMomentumAVFDVD_apply (u v : SmoothPeriodic l) (x : ℝ) :
    kdvMomentumAVFDVD u v x = (1 / 2) * (u x + v x) := by
  rw [kdvMomentumAVFDVD_def, SmoothPeriodic.smul_apply, SmoothPeriodic.add_apply]

/-- `kdvMomentumAVFDVD` is a discrete variational derivative of `kdvMomentum l`. -/
theorem isDiscreteVariationalDeriv_kdvMomentumAVFDVD [Fact (0 < l)] :
    IsDiscreteVariationalDeriv (kdvMomentum l) kdvMomentumVariationalDeriv
      kdvMomentumAVFDVD := by
  rw [isDiscreteVariationalDeriv_iff]; refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · rw [kdvMomentum_apply, kdvMomentum_apply, SmoothPeriodic.inner_apply, ← mul_sub,
      ← intervalIntegral.integral_sub (f := fun x ↦ u x ^ 2) (g := fun x ↦ v x ^ 2)
        ((u.continuous.pow 2).intervalIntegrable (-l) l)
        ((v.continuous.pow 2).intervalIntegrable (-l) l),
      ← intervalIntegral.integral_const_mul (1 / 2 : ℝ)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [kdvMomentumAVFDVD_apply, SmoothPeriodic.sub_apply]; ring
  · ext x; rw [kdvMomentumAVFDVD_apply, kdvMomentumVariationalDeriv_apply]; ring

/-- Symmetry of `kdvMomentumAVFDVD` in `(u, v)`. -/
theorem isSymmetricDVD_kdvMomentumAVFDVD : IsSymmetricDVD (kdvMomentumAVFDVD (l := l)) := by
  rw [isSymmetricDVD_iff]; intro u v; ext x
  rw [kdvMomentumAVFDVD_apply, kdvMomentumAVFDVD_apply]; ring

/-- The 3-tuple of KdV invariant functionals `(ℋ₁, ℋ₂, ℋ₃)` (mass, momentum, energy). -/
noncomputable def kdvInvariants (l α ν : ℝ) : Fin 3 → SmoothPeriodic l → ℝ
  | 0 => kdvMass l | 1 => kdvMomentum l | 2 => kdvEnergy l α ν

/-- The 3-tuple of variational derivatives `(δℋ₁/δu, δℋ₂/δu, δℋ₃/δu)`. -/
noncomputable def kdvInvariantVariationalDerivs (α ν : ℝ) :
    Fin 3 → SmoothPeriodic l → SmoothPeriodic l
  | 0 => kdvMassVariationalDeriv l | 1 => kdvMomentumVariationalDeriv
  | 2 => kdvEnergyVariationalDeriv α ν

/-- The 3-tuple of AVF discrete variational derivatives for mass, momentum, and energy. -/
noncomputable def kdvInvariantAVFDVDs (α ν : ℝ) :
    Fin 3 → SmoothPeriodic l → SmoothPeriodic l → SmoothPeriodic l
  | 0 => kdvMassAVFDVD l | 1 => kdvMomentumAVFDVD | 2 => kdvEnergyAVFDVD α ν

/-- Every component of `kdvInvariantAVFDVDs` is a discrete variational derivative of the
corresponding component of `kdvInvariants`. -/
theorem isDiscreteVariationalDeriv_kdvInvariantAVFDVDs [Fact (0 < l)] (α ν : ℝ) (i : Fin 3) :
    IsDiscreteVariationalDeriv (kdvInvariants l α ν i) (kdvInvariantVariationalDerivs α ν i)
      (kdvInvariantAVFDVDs α ν i) := by
  fin_cases i
  · exact isDiscreteVariationalDeriv_kdvMassAVFDVD
  · exact isDiscreteVariationalDeriv_kdvMomentumAVFDVD
  · exact isDiscreteVariationalDeriv_kdvEnergyAVFDVD α ν

/-- Every component of `kdvInvariantAVFDVDs` is symmetric in `(u, v)`. -/
theorem isSymmetricDVD_kdvInvariantAVFDVDs (α ν : ℝ) (i : Fin 3) :
    IsSymmetricDVD (kdvInvariantAVFDVDs (l := l) α ν i) := by
  fin_cases i
  · exact isSymmetricDVD_kdvMassAVFDVD
  · exact isSymmetricDVD_kdvMomentumAVFDVD
  · exact isSymmetricDVD_kdvEnergyAVFDVD α ν

end KdVInvariants

/-! ### Classical 4-Stage 4th-Order Runge–Kutta Butcher Tableau -/

section ClassicalRK4

/-- The classical 4-stage explicit 4th-order Runge–Kutta Butcher tableau with nodes
`(0, 1/2, 1/2, 1)`, weights `(1/6, 2/6, 2/6, 1/6)`, and strictly lower-triangular matrix
`a_{1,0} = 1/2`, `a_{2,1} = 1/2`, `a_{3,2} = 1`. -/
noncomputable def classicalRK4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 2 / 6 | 2 => 2 / 6 | _ => 1 / 6
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1

/-- Definitional unfolding of `classicalRK4Tableau`. -/
theorem classicalRK4Tableau_def : classicalRK4Tableau =
    ⟨Matrix.of fun i j ↦
      match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0,
     fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 2 / 6 | 2 => 2 / 6 | _ => 1 / 6,
     fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1⟩ := rfl

/-- The classical 4-stage RK4 tableau is explicit (strictly lower-triangular). -/
theorem classicalRK4Tableau_isExplicit : classicalRK4Tableau.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [classicalRK4Tableau]

/-- The classical 4-stage RK4 tableau is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem classicalRK4Tableau_isNodeConsistent : classicalRK4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i
  rw [Fin.sum_univ_four]; fin_cases i <;> norm_num [classicalRK4Tableau]

/-- The classical 4-stage RK4 tableau satisfies the order-1 Butcher condition. -/
theorem classicalRK4Tableau_isOrderOne : classicalRK4Tableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]; norm_num [classicalRK4Tableau]

/-- The classical 4-stage RK4 tableau satisfies the order-2 Butcher conditions. -/
theorem classicalRK4Tableau_isOrderTwo : classicalRK4Tableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four]; norm_num [classicalRK4Tableau]

/-- The classical 4-stage RK4 tableau satisfies the order-3 Butcher conditions. -/
theorem classicalRK4Tableau_isOrderThree : classicalRK4Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four]; norm_num [classicalRK4Tableau]

/-- The classical 4-stage RK4 tableau satisfies all four 4th-order Butcher rooted-tree conditions:
`∑ b_i c_i^3 = 1/4`, `∑ b_i a_{ij} c_j^2 = 1/12`, `∑ b_i c_i a_{ij} c_j = 1/8`, and
`∑ b_i a_{ij} a_{jk} c_k = 1/24`. -/
theorem classicalRK4Tableau_orderFour_conditions :
    (∑ i : Fin 4, classicalRK4Tableau.weights i * classicalRK4Tableau.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin 4, ∑ j : Fin 4,
        classicalRK4Tableau.weights i * classicalRK4Tableau.matrix i j *
          classicalRK4Tableau.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin 4, ∑ j : Fin 4,
        classicalRK4Tableau.weights i * classicalRK4Tableau.nodes i *
          classicalRK4Tableau.matrix i j * classicalRK4Tableau.nodes j) = 1 / 8 ∧
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        classicalRK4Tableau.weights i * classicalRK4Tableau.matrix i j *
          classicalRK4Tableau.matrix j k * classicalRK4Tableau.nodes k) = 1 / 24 := by
  simp only [Fin.sum_univ_four]; norm_num [classicalRK4Tableau]

end ClassicalRK4

/-! ### Hirota Two-Soliton Solution and Problem 4.1 -/

section TwoSoliton

/-- Interaction phase-shift coefficient `a² = ((k₁ - k₂) / (k₁ + k₂))²` in Hirota's two-soliton
formula. -/
noncomputable def twoSolitonInteractionCoeff (k₁ k₂ : ℝ) : ℝ := ((k₁ - k₂) / (k₁ + k₂)) ^ 2

/-- Unfolding identity for `twoSolitonInteractionCoeff`. -/
theorem twoSolitonInteractionCoeff_def (k₁ k₂ : ℝ) :
    twoSolitonInteractionCoeff k₁ k₂ = ((k₁ - k₂) / (k₁ + k₂)) ^ 2 := rfl

/-- Evaluation identity for `twoSolitonInteractionCoeff`. -/
@[simp, grind =]
theorem twoSolitonInteractionCoeff_apply (k₁ k₂ : ℝ) :
    twoSolitonInteractionCoeff k₁ k₂ = ((k₁ - k₂) / (k₁ + k₂)) ^ 2 := rfl

/-- For parameters `k₁ = 2 / 5` and `k₂ = 3 / 5`, the interaction coefficient equals `1 / 25`. -/
theorem twoSolitonInteractionCoeff_twoFifths_threeFifths :
    twoSolitonInteractionCoeff (2 / 5) (3 / 5) = 1 / 25 := by
  rw [twoSolitonInteractionCoeff_def]; norm_num

/-- Hirota's tau-function
`F(t, x) = 1 + exp(η₁) + exp(η₂) + a² exp(η₁ + η₂)` with `η_j = k_j x - k_j³ t + x_j`. -/
noncomputable def twoSolitonTau (k₁ k₂ x₁ x₂ t x : ℝ) : ℝ :=
  1 + Real.exp (k₁ * x - k₁ ^ 3 * t + x₁) + Real.exp (k₂ * x - k₂ ^ 3 * t + x₂) +
    twoSolitonInteractionCoeff k₁ k₂ * Real.exp ((k₁ + k₂) * x - (k₁ ^ 3 + k₂ ^ 3) * t + x₁ + x₂)

/-- Unfolding identity for `twoSolitonTau`. -/
theorem twoSolitonTau_def (k₁ k₂ x₁ x₂ t x : ℝ) : twoSolitonTau k₁ k₂ x₁ x₂ t x =
    1 + Real.exp (k₁ * x - k₁ ^ 3 * t + x₁) + Real.exp (k₂ * x - k₂ ^ 3 * t + x₂) +
      twoSolitonInteractionCoeff k₁ k₂ *
        Real.exp ((k₁ + k₂) * x - (k₁ ^ 3 + k₂ ^ 3) * t + x₁ + x₂) := rfl

/-- Evaluation identity for `twoSolitonTau`. -/
@[simp, grind =]
theorem twoSolitonTau_apply (k₁ k₂ x₁ x₂ t x : ℝ) : twoSolitonTau k₁ k₂ x₁ x₂ t x =
    1 + Real.exp (k₁ * x - k₁ ^ 3 * t + x₁) + Real.exp (k₂ * x - k₂ ^ 3 * t + x₂) +
      twoSolitonInteractionCoeff k₁ k₂ *
        Real.exp ((k₁ + k₂) * x - (k₁ ^ 3 + k₂ ^ 3) * t + x₁ + x₂) := rfl

/-- Strict positivity of Hirota's tau-function `twoSolitonTau` everywhere on `ℝ × ℝ`. -/
theorem twoSolitonTau_pos (k₁ k₂ x₁ x₂ t x : ℝ) : 0 < twoSolitonTau k₁ k₂ x₁ x₂ t x := by
  rw [twoSolitonTau_def]; have ha : 0 ≤ twoSolitonInteractionCoeff k₁ k₂ := sq_nonneg _; positivity

/-- Joint `C^∞` smoothness of `twoSolitonTau` on `ℝ × ℝ`. -/
theorem contDiff_twoSolitonTau (k₁ k₂ x₁ x₂ : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (twoSolitonTau k₁ k₂ x₁ x₂)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
    1 + Real.exp (k₁ * p.2 - k₁ ^ 3 * p.1 + x₁) + Real.exp (k₂ * p.2 - k₂ ^ 3 * p.1 + x₂) +
      twoSolitonInteractionCoeff k₁ k₂ *
        Real.exp ((k₁ + k₂) * p.2 - (k₁ ^ 3 + k₂ ^ 3) * p.1 + x₁ + x₂)); fun_prop

/-- The explicit rational-exponential initial condition `u₀(x)` for the two-soliton KdV wave. -/
noncomputable def twoSolitonInitial (k₁ k₂ x₁ x₂ x : ℝ) : ℝ :=
  12 / (1 + Real.exp (k₁ * x + x₁) + Real.exp (k₂ * x + x₂) +
      twoSolitonInteractionCoeff k₁ k₂ * Real.exp (k₁ * x + x₁ + (k₂ * x + x₂))) ^ 2 *
    (k₁ ^ 2 * Real.exp (k₁ * x + x₁) + k₂ ^ 2 * Real.exp (k₂ * x + x₂) +
      2 * (k₂ - k₁) ^ 2 * Real.exp (k₁ * x + x₁ + (k₂ * x + x₂)) +
      twoSolitonInteractionCoeff k₁ k₂ *
        (k₂ ^ 2 * Real.exp (k₁ * x + x₁) + k₁ ^ 2 * Real.exp (k₂ * x + x₂)) *
        Real.exp (k₁ * x + x₁ + (k₂ * x + x₂)))

/-- Unfolding identity for `twoSolitonInitial`. -/
theorem twoSolitonInitial_def (k₁ k₂ x₁ x₂ x : ℝ) :
    twoSolitonInitial k₁ k₂ x₁ x₂ x =
      12 / (1 + Real.exp (k₁ * x + x₁) + Real.exp (k₂ * x + x₂) +
          twoSolitonInteractionCoeff k₁ k₂ * Real.exp (k₁ * x + x₁ + (k₂ * x + x₂))) ^ 2 *
        (k₁ ^ 2 * Real.exp (k₁ * x + x₁) + k₂ ^ 2 * Real.exp (k₂ * x + x₂) +
          2 * (k₂ - k₁) ^ 2 * Real.exp (k₁ * x + x₁ + (k₂ * x + x₂)) +
          twoSolitonInteractionCoeff k₁ k₂ *
            (k₂ ^ 2 * Real.exp (k₁ * x + x₁) + k₁ ^ 2 * Real.exp (k₂ * x + x₂)) *
            Real.exp (k₁ * x + x₁ + (k₂ * x + x₂))) := rfl

/-- Evaluation identity for `twoSolitonInitial`. -/
@[simp, grind =]
theorem twoSolitonInitial_apply (k₁ k₂ x₁ x₂ x : ℝ) :
    twoSolitonInitial k₁ k₂ x₁ x₂ x =
      12 / (1 + Real.exp (k₁ * x + x₁) + Real.exp (k₂ * x + x₂) +
          twoSolitonInteractionCoeff k₁ k₂ * Real.exp (k₁ * x + x₁ + (k₂ * x + x₂))) ^ 2 *
        (k₁ ^ 2 * Real.exp (k₁ * x + x₁) + k₂ ^ 2 * Real.exp (k₂ * x + x₂) +
          2 * (k₂ - k₁) ^ 2 * Real.exp (k₁ * x + x₁ + (k₂ * x + x₂)) +
          twoSolitonInteractionCoeff k₁ k₂ *
            (k₂ ^ 2 * Real.exp (k₁ * x + x₁) + k₁ ^ 2 * Real.exp (k₂ * x + x₂)) *
            Real.exp (k₁ * x + x₁ + (k₂ * x + x₂))) := rfl

/-- Smoothness `ContDiff ℝ ∞` of the two-soliton initial profile `twoSolitonInitial k₁ k₂ x₁ x₂`. -/
theorem contDiff_twoSolitonInitial (k₁ k₂ x₁ x₂ : ℝ) :
    ContDiff ℝ ∞ (twoSolitonInitial k₁ k₂ x₁ x₂) := by
  have hden : ∀ x : ℝ, (1 + Real.exp (k₁ * x + x₁) + Real.exp (k₂ * x + x₂) +
      twoSolitonInteractionCoeff k₁ k₂ * Real.exp (k₁ * x + x₁ + (k₂ * x + x₂))) ^ 2 ≠ 0 :=
    fun x ↦ by
      have ha : 0 ≤ twoSolitonInteractionCoeff k₁ k₂ := sq_nonneg _
      have hpos : 0 < 1 + Real.exp (k₁ * x + x₁) + Real.exp (k₂ * x + x₂) +
          twoSolitonInteractionCoeff k₁ k₂ * Real.exp (k₁ * x + x₁ + (k₂ * x + x₂)) := by
        positivity
      exact pow_ne_zero 2 hpos.ne'
  change ContDiff ℝ ∞ (fun x : ℝ ↦ 12 / (1 + Real.exp (k₁ * x + x₁) + Real.exp (k₂ * x + x₂) +
      twoSolitonInteractionCoeff k₁ k₂ * Real.exp (k₁ * x + x₁ + (k₂ * x + x₂))) ^ 2 *
    (k₁ ^ 2 * Real.exp (k₁ * x + x₁) + k₂ ^ 2 * Real.exp (k₂ * x + x₂) +
      2 * (k₂ - k₁) ^ 2 * Real.exp (k₁ * x + x₁ + (k₂ * x + x₂)) +
      twoSolitonInteractionCoeff k₁ k₂ *
        (k₂ ^ 2 * Real.exp (k₁ * x + x₁) + k₁ ^ 2 * Real.exp (k₂ * x + x₂)) *
        Real.exp (k₁ * x + x₁ + (k₂ * x + x₂))))
  exact (contDiff_const.div (by fun_prop) hden).mul (by fun_prop)

/-- Hirota's exact two-soliton KdV wave
`u(t, x) = 12 * ∂_x^2 (log (twoSolitonTau k₁ k₂ x₁ x₂ t x))`. -/
noncomputable def twoSolitonWave (k₁ k₂ x₁ x₂ t x : ℝ) : ℝ :=
  12 * iteratedDeriv 2 (fun y ↦ Real.log (twoSolitonTau k₁ k₂ x₁ x₂ t y)) x

/-- Unfolding identity for `twoSolitonWave`. -/
theorem twoSolitonWave_def (k₁ k₂ x₁ x₂ t x : ℝ) :
    twoSolitonWave k₁ k₂ x₁ x₂ t x =
      12 * iteratedDeriv 2 (fun y ↦ Real.log (twoSolitonTau k₁ k₂ x₁ x₂ t y)) x := rfl

/-- Evaluation identity for `twoSolitonWave`. -/
@[simp, grind =]
theorem twoSolitonWave_apply (k₁ k₂ x₁ x₂ t x : ℝ) :
    twoSolitonWave k₁ k₂ x₁ x₂ t x =
      12 * iteratedDeriv 2 (fun y ↦ Real.log (twoSolitonTau k₁ k₂ x₁ x₂ t y)) x := rfl

private lemma hasDerivAt_exp_linear_x (a b c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (a * y - b + c)) (a * Real.exp (a * x - b + c)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ a * y - b + c) a x := by
    simpa using (((hasDerivAt_id x).const_mul a).sub_const b).add_const c
  exact (hlin.exp).congr_deriv (by ring)

private lemma hasDerivAt_twoSolitonTau_x (k₁ k₂ x₁ x₂ t x : ℝ) :
    let e1 := Real.exp (k₁ * x - k₁ ^ 3 * t + x₁)
    let e2 := Real.exp (k₂ * x - k₂ ^ 3 * t + x₂)
    let a2 := twoSolitonInteractionCoeff k₁ k₂
    HasDerivAt (twoSolitonTau k₁ k₂ x₁ x₂ t)
      (k₁ * e1 + k₂ * e2 + a2 * (k₁ + k₂) * (e1 * e2)) x := by
  intro e1 e2 a2
  have he1 := hasDerivAt_exp_linear_x k₁ (k₁ ^ 3 * t) x₁ x
  have he2 := hasDerivAt_exp_linear_x k₂ (k₂ ^ 3 * t) x₂ x
  have he12 : HasDerivAt (fun y : ℝ ↦ Real.exp ((k₁ + k₂) * y - (k₁ ^ 3 + k₂ ^ 3) * t + x₁ + x₂))
      ((k₁ + k₂) * (e1 * e2)) x := by
    have h := hasDerivAt_exp_linear_x (k₁ + k₂) ((k₁ ^ 3 + k₂ ^ 3) * t - x₁) x₂ x
    have hfun : (fun y : ℝ ↦ Real.exp ((k₁ + k₂) * y - ((k₁ ^ 3 + k₂ ^ 3) * t - x₁) + x₂)) =
        fun y : ℝ ↦ Real.exp ((k₁ + k₂) * y - (k₁ ^ 3 + k₂ ^ 3) * t + x₁ + x₂) := by
      ext y; congr 1; ring
    have hexp : Real.exp ((k₁ + k₂) * x - ((k₁ ^ 3 + k₂ ^ 3) * t - x₁) + x₂) = e1 * e2 := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hfun, hexp] at h; exact h
  exact ((((hasDerivAt_const x (1 : ℝ)).add he1).add he2).add
    (he12.const_mul a2)).congr_deriv (by ring)

private lemma twoSolitonTau_eq_e12 (k₁ k₂ x₁ x₂ t x : ℝ) :
    let e1 := Real.exp (k₁ * x - k₁ ^ 3 * t + x₁)
    let e2 := Real.exp (k₂ * x - k₂ ^ 3 * t + x₂)
    twoSolitonTau k₁ k₂ x₁ x₂ t x = 1 + e1 + e2 + twoSolitonInteractionCoeff k₁ k₂ * (e1 * e2) := by
  intro e1 e2; rw [twoSolitonTau_def]
  have hexp : Real.exp ((k₁ + k₂) * x - (k₁ ^ 3 + k₂ ^ 3) * t + x₁ + x₂) = e1 * e2 := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]

private lemma twoSolitonWave_eq_rational (k₁ k₂ x₁ x₂ t x : ℝ) :
    let e1 := Real.exp (k₁ * x - k₁ ^ 3 * t + x₁)
    let e2 := Real.exp (k₂ * x - k₂ ^ 3 * t + x₂)
    let a2 := twoSolitonInteractionCoeff k₁ k₂
    let F := 1 + e1 + e2 + a2 * (e1 * e2)
    let Fx := k₁ * e1 + k₂ * e2 + a2 * (k₁ + k₂) * (e1 * e2)
    let Fxx := k₁ ^ 2 * e1 + k₂ ^ 2 * e2 + a2 * (k₁ + k₂) ^ 2 * (e1 * e2)
    twoSolitonWave k₁ k₂ x₁ x₂ t x = 12 * (F * Fxx - Fx ^ 2) / F ^ 2 := by
  intro e1 e2 a2 F Fx Fxx
  rw [twoSolitonWave_def]
  have hlog_eq : deriv (fun y ↦ Real.log (twoSolitonTau k₁ k₂ x₁ x₂ t y)) =
      fun y ↦ (k₁ * Real.exp (k₁ * y - k₁ ^ 3 * t + x₁) +
          k₂ * Real.exp (k₂ * y - k₂ ^ 3 * t + x₂) +
          a2 * (k₁ + k₂) * (Real.exp (k₁ * y - k₁ ^ 3 * t + x₁) *
            Real.exp (k₂ * y - k₂ ^ 3 * t + x₂))) /
        twoSolitonTau k₁ k₂ x₁ x₂ t y := by
    ext y
    exact ((hasDerivAt_twoSolitonTau_x k₁ k₂ x₁ x₂ t y).log
      (twoSolitonTau_pos k₁ k₂ x₁ x₂ t y).ne').deriv
  have he1 := hasDerivAt_exp_linear_x k₁ (k₁ ^ 3 * t) x₁ x
  have he2 := hasDerivAt_exp_linear_x k₂ (k₂ ^ 3 * t) x₂ x
  have hnum : HasDerivAt (fun y ↦ k₁ * Real.exp (k₁ * y - k₁ ^ 3 * t + x₁) +
      k₂ * Real.exp (k₂ * y - k₂ ^ 3 * t + x₂) +
      a2 * (k₁ + k₂) * (Real.exp (k₁ * y - k₁ ^ 3 * t + x₁) *
        Real.exp (k₂ * y - k₂ ^ 3 * t + x₂))) Fxx x :=
    (((he1.const_mul k₁).add (he2.const_mul k₂)).add
      ((he1.mul he2).const_mul (a2 * (k₁ + k₂)))).congr_deriv (by dsimp [e1, e2, Fxx]; ring)
  have hdiv := hnum.div (hasDerivAt_twoSolitonTau_x k₁ k₂ x₁ x₂ t x)
    (twoSolitonTau_pos k₁ k₂ x₁ x₂ t x).ne'
  have hdiv_d : deriv (fun y ↦ (k₁ * Real.exp (k₁ * y - k₁ ^ 3 * t + x₁) +
      k₂ * Real.exp (k₂ * y - k₂ ^ 3 * t + x₂) +
      a2 * (k₁ + k₂) * (Real.exp (k₁ * y - k₁ ^ 3 * t + x₁) *
        Real.exp (k₂ * y - k₂ ^ 3 * t + x₂))) /
      twoSolitonTau k₁ k₂ x₁ x₂ t y) x = (F * Fxx - Fx ^ 2) / F ^ 2 := by
    change deriv ((fun y ↦ k₁ * Real.exp (k₁ * y - k₁ ^ 3 * t + x₁) +
        k₂ * Real.exp (k₂ * y - k₂ ^ 3 * t + x₂) +
        a2 * (k₁ + k₂) * (Real.exp (k₁ * y - k₁ ^ 3 * t + x₁) *
          Real.exp (k₂ * y - k₂ ^ 3 * t + x₂))) / twoSolitonTau k₁ k₂ x₁ x₂ t) x = _
    rw [hdiv.deriv, twoSolitonTau_eq_e12 k₁ k₂ x₁ x₂ t x]
    change (Fxx * F - Fx * (k₁ * e1 + k₂ * e2 + a2 * (k₁ + k₂) * (e1 * e2))) / F ^ 2 =
      (F * Fxx - Fx ^ 2) / F ^ 2
    have hFx_simp : k₁ * e1 + k₂ * e2 + a2 * (k₁ + k₂) * (e1 * e2) = Fx := rfl
    rw [hFx_simp]; ring
  rw [congr_fun (iteratedDeriv_succ (n := 1)) x, iteratedDeriv_one, hlog_eq, hdiv_d]; ring

/-- At `t = 0`, `twoSolitonWave k₁ k₂ x₁ x₂ 0 x` equals `twoSolitonInitial k₁ k₂ x₁ x₂ x`
whenever `k₁ + k₂ ≠ 0`. -/
theorem twoSolitonWave_zero_eq_initial {k₁ k₂ : ℝ} (hk : k₁ + k₂ ≠ 0) (x₁ x₂ x : ℝ) :
    twoSolitonWave k₁ k₂ x₁ x₂ 0 x = twoSolitonInitial k₁ k₂ x₁ x₂ x := by
  rw [twoSolitonWave_eq_rational, twoSolitonInitial_apply]
  have ha2 : twoSolitonInteractionCoeff k₁ k₂ * (k₁ + k₂) ^ 2 = (k₁ - k₂) ^ 2 := by
    rw [twoSolitonInteractionCoeff_def]; field_simp
  have hexp : Real.exp (k₁ * x + x₁ + (k₂ * x + x₂)) =
      Real.exp (k₁ * x - k₁ ^ 3 * 0 + x₁) * Real.exp (k₂ * x - k₂ ^ 3 * 0 + x₂) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : Real.exp (k₁ * x - k₁ ^ 3 * 0 + x₁) = Real.exp (k₁ * x + x₁) := by congr 1; ring
  have h2 : Real.exp (k₂ * x - k₂ ^ 3 * 0 + x₂) = Real.exp (k₂ * x + x₂) := by congr 1; ring
  rw [hexp, h1, h2]
  set e1 := Real.exp (k₁ * x + x₁); set e2 := Real.exp (k₂ * x + x₂)
  set a2 := twoSolitonInteractionCoeff k₁ k₂
  have hFpos : 0 < 1 + e1 + e2 + a2 * (e1 * e2) := by
    have : 0 ≤ a2 := sq_nonneg _; positivity
  have hFne : (1 + e1 + e2 + a2 * (e1 * e2)) ^ 2 ≠ 0 := pow_ne_zero 2 hFpos.ne'
  rw [div_mul_eq_mul_div, div_eq_div_iff hFne hFne]
  have hnum : (1 + e1 + e2 + a2 * (e1 * e2)) *
        (k₁ ^ 2 * e1 + k₂ ^ 2 * e2 + a2 * (k₁ + k₂) ^ 2 * (e1 * e2)) -
      (k₁ * e1 + k₂ * e2 + a2 * (k₁ + k₂) * (e1 * e2)) ^ 2 =
      k₁ ^ 2 * e1 + k₂ ^ 2 * e2 + 2 * (k₂ - k₁) ^ 2 * (e1 * e2) +
        a2 * (k₂ ^ 2 * e1 + k₁ ^ 2 * e2) * (e1 * e2) := by linear_combination e1 * e2 * ha2
  linear_combination 12 * (1 + e1 + e2 + a2 * (e1 * e2)) ^ 2 * hnum

/-- Joint `C^∞` smoothness of `twoSolitonWave k₁ k₂ x₁ x₂` on `ℝ × ℝ`. -/
theorem contDiff_twoSolitonWave (k₁ k₂ x₁ x₂ : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (twoSolitonWave k₁ k₂ x₁ x₂)) := by
  have heq : Function.uncurry (twoSolitonWave k₁ k₂ x₁ x₂) = fun p : ℝ × ℝ ↦
      let e1 := Real.exp (k₁ * p.2 - k₁ ^ 3 * p.1 + x₁)
      let e2 := Real.exp (k₂ * p.2 - k₂ ^ 3 * p.1 + x₂)
      let a2 := twoSolitonInteractionCoeff k₁ k₂
      let F := 1 + e1 + e2 + a2 * (e1 * e2)
      let Fx := k₁ * e1 + k₂ * e2 + a2 * (k₁ + k₂) * (e1 * e2)
      let Fxx := k₁ ^ 2 * e1 + k₂ ^ 2 * e2 + a2 * (k₁ + k₂) ^ 2 * (e1 * e2)
      12 * (F * Fxx - Fx ^ 2) / F ^ 2 := by
    ext ⟨t, x⟩; exact twoSolitonWave_eq_rational k₁ k₂ x₁ x₂ t x
  rw [heq]
  have hFne : ∀ p : ℝ × ℝ, (1 + Real.exp (k₁ * p.2 - k₁ ^ 3 * p.1 + x₁) +
      Real.exp (k₂ * p.2 - k₂ ^ 3 * p.1 + x₂) + twoSolitonInteractionCoeff k₁ k₂ *
        (Real.exp (k₁ * p.2 - k₁ ^ 3 * p.1 + x₁) *
          Real.exp (k₂ * p.2 - k₂ ^ 3 * p.1 + x₂))) ^ 2 ≠ 0 := fun p ↦ by
    have ha : 0 ≤ twoSolitonInteractionCoeff k₁ k₂ := sq_nonneg _
    have hpos : 0 < 1 + Real.exp (k₁ * p.2 - k₁ ^ 3 * p.1 + x₁) +
        Real.exp (k₂ * p.2 - k₂ ^ 3 * p.1 + x₂) + twoSolitonInteractionCoeff k₁ k₂ *
          (Real.exp (k₁ * p.2 - k₁ ^ 3 * p.1 + x₁) *
            Real.exp (k₂ * p.2 - k₂ ^ 3 * p.1 + x₂)) := by positivity
    exact pow_ne_zero 2 hpos.ne'
  exact ContDiff.div (by fun_prop) (by fun_prop) hFne

private lemma isKdVSolution_of_potential {q u : ℝ → ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ (Function.uncurry q))
    (hq_pot : ∀ t x : ℝ,
      deriv (fun s ↦ q s x) t + (1 / 2) * (deriv (q t) x) ^ 2 + iteratedDeriv 3 (q t) x = 0)
    (hu_smooth : ContDiff ℝ ∞ (Function.uncurry u))
    (hu_eq : u = fun t x ↦ deriv (q t) x) :
    PaperLib.PDE.IsKdVSolution 1 1 u := by
  rw [PaperLib.PDE.isKdVSolution_def, PaperLib.PDE.isKdVSolutionOn_def]
  refine ⟨fun t _ x ↦ ?_, fun t _ ↦ ?_, fun t _ x ↦ ?_⟩
  · exact ((hu_smooth.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).differentiableAt
  · exact (hu_smooth.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  · rw [hu_eq]
    have hpot_x : deriv (fun y ↦ deriv (fun s ↦ q s y) t +
        (1 / 2) * (deriv (q t) y) ^ 2 + iteratedDeriv 3 (q t) y) x = 0 := by
      have h : (fun y : ℝ ↦ deriv (fun s ↦ q s y) t +
          (1 / 2) * (deriv (q t) y) ^ 2 + iteratedDeriv 3 (q t) y) = 0 := funext (hq_pot t)
      rw [h]; simp
    have hqt_y : ContDiff ℝ ∞ (fun y : ℝ ↦ deriv (fun s ↦ q s y) t) := by
      have heq : (fun y : ℝ ↦ deriv (fun s ↦ q s y) t) =
          fun y : ℝ ↦ fderiv ℝ (Function.uncurry q) (t, y) (1, 0) := by
        ext y; exact (((hq_smooth.differentiable (by simp) (t, y)).hasFDerivAt).comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
      rw [heq]
      exact ((hq_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp
        (contDiff_const.prodMk contDiff_id)
    have hq_t_smooth : ContDiff ℝ ∞ (q t) := hq_smooth.comp (contDiff_const.prodMk contDiff_id)
    have hq_t4 : ContDiff ℝ 4 (q t) := hq_t_smooth.of_le (by simp)
    have hd1 : HasDerivAt (fun y : ℝ ↦ deriv (fun s ↦ q s y) t)
        (deriv (fun y ↦ deriv (fun s ↦ q s y) t) x) x :=
      (hqt_y.differentiable (by simp) x).hasDerivAt
    have hd2 : HasDerivAt (fun y : ℝ ↦ (1 / 2) * (deriv (q t) y) ^ 2)
        (deriv (q t) x * deriv (deriv (q t)) x) x := by
      have hqx_diff : DifferentiableAt ℝ (deriv (q t)) x := by
        simpa [iteratedDeriv_one] using hq_t4.differentiable_iteratedDeriv 1 (by norm_num) x
      exact (((hqx_diff.hasDerivAt).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
        (by simp only [Nat.cast_ofNat]; ring)
    have hd3 : HasDerivAt (iteratedDeriv 3 (q t)) (iteratedDeriv 4 (q t) x) x := by
      have h3_diff : DifferentiableAt ℝ (iteratedDeriv 3 (q t)) x :=
        hq_t4.differentiable_iteratedDeriv 3 (by norm_num) x
      simpa [iteratedDeriv_succ] using h3_diff.hasDerivAt
    have hsum_eq : deriv (fun y ↦ deriv (fun s ↦ q s y) t) x +
        deriv (q t) x * deriv (deriv (q t)) x + iteratedDeriv 4 (q t) x = 0 := by
      rw [← ((hd1.add hd2).add hd3).deriv]; exact hpot_x
    have hcomm : deriv (fun s ↦ deriv (q s) x) t = deriv (fun y ↦ deriv (fun s ↦ q s y) t) x :=
      deriv_deriv_comm (g := Function.uncurry q) (hq_smooth.contDiffAt.of_le (by simp))
    have hiter3 : iteratedDeriv 3 (deriv (q t)) x = iteratedDeriv 4 (q t) x := by
      rw [← iteratedDeriv_succ' (n := 3) (f := q t)]
    rw [hcomm, hiter3]; linarith [hsum_eq]

/-- **Exact Hirota Two-Soliton Theorem**: for any wavenumbers `k₁, k₂` with `k₁ + k₂ ≠ 0` and
phase shifts `x₁, x₂`, the two-soliton wave `twoSolitonWave k₁ k₂ x₁ x₂` is a global classical
solution of the normalized KdV equation `∂_t u + ∂_x^3 u + u ∂_x u = 0`
(`TauCeti.IsKdVSolution 1 1`), corresponding to `α = -1`, `ν = -1`. -/
theorem isKdVSolution_twoSolitonWave {k₁ k₂ : ℝ} (hk : k₁ + k₂ ≠ 0) (x₁ x₂ : ℝ) :
    PaperLib.PDE.IsKdVSolution 1 1 (twoSolitonWave k₁ k₂ x₁ x₂) := by
  let a2 := twoSolitonInteractionCoeff k₁ k₂
  let F := twoSolitonTau k₁ k₂ x₁ x₂
  let e1f (t y : ℝ) := Real.exp (k₁ * y - k₁ ^ 3 * t + x₁)
  let e2f (t y : ℝ) := Real.exp (k₂ * y - k₂ ^ 3 * t + x₂)
  let Fxf (t y : ℝ) := k₁ * e1f t y + k₂ * e2f t y + a2 * (k₁ + k₂) * (e1f t y * e2f t y)
  let Fxxf (t y : ℝ) :=
    k₁ ^ 2 * e1f t y + k₂ ^ 2 * e2f t y + a2 * (k₁ + k₂) ^ 2 * (e1f t y * e2f t y)
  let Fxxxf (t y : ℝ) :=
    k₁ ^ 3 * e1f t y + k₂ ^ 3 * e2f t y + a2 * (k₁ + k₂) ^ 3 * (e1f t y * e2f t y)
  let Fxxxxf (t y : ℝ) :=
    k₁ ^ 4 * e1f t y + k₂ ^ 4 * e2f t y + a2 * (k₁ + k₂) ^ 4 * (e1f t y * e2f t y)
  let q (t y : ℝ) := 12 * (Fxf t y / F t y)
  have hF_ne : ∀ t y : ℝ, F t y ≠ 0 := fun t y ↦ (twoSolitonTau_pos k₁ k₂ x₁ x₂ t y).ne'
  have hq_smooth : ContDiff ℝ ∞ (Function.uncurry q) := by
    have hF_cd : ContDiff ℝ ∞ (Function.uncurry F) := contDiff_twoSolitonTau k₁ k₂ x₁ x₂
    have hFx_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Fxf p.1 p.2) := by
      change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
        k₁ * Real.exp (k₁ * p.2 - k₁ ^ 3 * p.1 + x₁) +
        k₂ * Real.exp (k₂ * p.2 - k₂ ^ 3 * p.1 + x₂) +
        a2 * (k₁ + k₂) * (Real.exp (k₁ * p.2 - k₁ ^ 3 * p.1 + x₁) *
          Real.exp (k₂ * p.2 - k₂ ^ 3 * p.1 + x₂)))
      fun_prop
    exact contDiff_const.mul (hFx_cd.div hF_cd fun p ↦ hF_ne p.1 p.2)
  have hF_d (t y : ℝ) : HasDerivAt (F t) (Fxf t y) y := hasDerivAt_twoSolitonTau_x k₁ k₂ x₁ x₂ t y
  have hFx_d (t y : ℝ) : HasDerivAt (Fxf t) (Fxxf t y) y :=
    (((hasDerivAt_exp_linear_x k₁ (k₁ ^ 3 * t) x₁ y).const_mul k₁).add
      ((hasDerivAt_exp_linear_x k₂ (k₂ ^ 3 * t) x₂ y).const_mul k₂)).add
      (((hasDerivAt_exp_linear_x k₁ (k₁ ^ 3 * t) x₁ y).mul
        (hasDerivAt_exp_linear_x k₂ (k₂ ^ 3 * t) x₂ y)).const_mul
        (a2 * (k₁ + k₂))) |>.congr_deriv (by dsimp [Fxxf, e1f, e2f]; ring)
  have hq_potential : ∀ t x : ℝ,
      deriv (fun s ↦ q s x) t + (1 / 2) * (deriv (q t) x) ^ 2 + iteratedDeriv 3 (q t) x = 0 := by
    intro t x
    let e1 := e1f t x; let e2 := e2f t x
    have ha2 : a2 * (k₁ + k₂) ^ 2 = (k₁ - k₂) ^ 2 := by
      dsimp [a2, twoSolitonInteractionCoeff]; field_simp
    let Ft := -(k₁ ^ 3 * e1 + k₂ ^ 3 * e2 + a2 * (k₁ ^ 3 + k₂ ^ 3) * (e1 * e2))
    let Fxt := -(k₁ ^ 4 * e1 + k₂ ^ 4 * e2 + a2 * (k₁ + k₂) * (k₁ ^ 3 + k₂ ^ 3) * (e1 * e2))
    have hFval : F t x = 1 + e1 + e2 + a2 * (e1 * e2) := twoSolitonTau_eq_e12 k₁ k₂ x₁ x₂ t x
    have he1_t : HasDerivAt (fun s : ℝ ↦ e1f s x) (-(k₁ ^ 3 * e1)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ k₁ * x - k₁ ^ 3 * s + x₁) (-(k₁ ^ 3)) t := by
        simpa using ((hasDerivAt_const t (k₁ * x)).sub
          ((hasDerivAt_id t).const_mul (k₁ ^ 3))).add_const x₁
      exact (hlin.exp).congr_deriv (by simp [e1, e1f]; ring)
    have he2_t : HasDerivAt (fun s : ℝ ↦ e2f s x) (-(k₂ ^ 3 * e2)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ k₂ * x - k₂ ^ 3 * s + x₂) (-(k₂ ^ 3)) t := by
        simpa using ((hasDerivAt_const t (k₂ * x)).sub
          ((hasDerivAt_id t).const_mul (k₂ ^ 3))).add_const x₂
      exact (hlin.exp).congr_deriv (by simp [e2, e2f]; ring)
    have hFt_at : HasDerivAt (fun s ↦ F s x) Ft t := by
      have hfeq : (fun s ↦ F s x) = fun s ↦ 1 + e1f s x + e2f s x + a2 * (e1f s x * e2f s x) :=
        funext fun s ↦ twoSolitonTau_eq_e12 k₁ k₂ x₁ x₂ s x
      rw [hfeq]
      exact (((hasDerivAt_const t (1 : ℝ)).add he1_t).add he2_t).add
        ((he1_t.mul he2_t).const_mul a2) |>.congr_deriv (by dsimp [Ft]; ring)
    have hFxt_at : HasDerivAt (fun s ↦ Fxf s x) Fxt t :=
      (((he1_t.const_mul k₁).add (he2_t.const_mul k₂)).add
        ((he1_t.mul he2_t).const_mul (a2 * (k₁ + k₂)))).congr_deriv (by dsimp [Fxt]; ring)
    have hqt : HasDerivAt (fun s ↦ q s x) (12 * (Fxt * F t x - Fxf t x * Ft) / (F t x) ^ 2) t :=
      ((hFxt_at.div hFt_at (hF_ne t x)).const_mul 12).congr_deriv (by ring)
    have hF_lin_d (m : ℕ) (y : ℝ) : HasDerivAt
        (fun z ↦ k₁ ^ m * e1f t z + k₂ ^ m * e2f t z + a2 * (k₁ + k₂) ^ m * (e1f t z * e2f t z))
        (k₁ ^ (m + 1) * e1f t y + k₂ ^ (m + 1) * e2f t y +
          a2 * (k₁ + k₂) ^ (m + 1) * (e1f t y * e2f t y)) y :=
      ((((hasDerivAt_exp_linear_x k₁ (k₁ ^ 3 * t) x₁ y).const_mul (k₁ ^ m)).add
        ((hasDerivAt_exp_linear_x k₂ (k₂ ^ 3 * t) x₂ y).const_mul (k₂ ^ m))).add
        (((hasDerivAt_exp_linear_x k₁ (k₁ ^ 3 * t) x₁ y).mul
          (hasDerivAt_exp_linear_x k₂ (k₂ ^ 3 * t) x₂ y)).const_mul
          (a2 * (k₁ + k₂) ^ m))).congr_deriv (by dsimp [e1f, e2f]; ring)
    have hFxx_d (y : ℝ) : HasDerivAt (Fxxf t) (Fxxxf t y) y := hF_lin_d 2 y
    have hFxxx_d (y : ℝ) : HasDerivAt (Fxxxf t) (Fxxxxf t y) y := hF_lin_d 3 y
    have hqx (y : ℝ) : HasDerivAt (q t)
        (12 * (Fxxf t y * F t y - Fxf t y ^ 2) / (F t y) ^ 2) y :=
      (((hFx_d t y).div (hF_d t y) (hF_ne t y)).const_mul 12).congr_deriv (by ring)
    have hqx_fn : deriv (q t) = fun y ↦ 12 * (Fxxf t y * F t y - Fxf t y ^ 2) / (F t y) ^ 2 :=
      funext fun y ↦ (hqx y).deriv
    have hqxx (y : ℝ) : HasDerivAt (deriv (q t))
        (12 * (Fxxxf t y * (F t y) ^ 2 - 3 * Fxf t y * Fxxf t y * F t y +
          2 * Fxf t y ^ 3) / (F t y) ^ 3) y := by
      rw [hqx_fn]
      have hnum : HasDerivAt (fun z ↦ 12 * (Fxxf t z * F t z - Fxf t z ^ 2))
          (12 * (Fxxxf t y * F t y - Fxf t y * Fxxf t y)) y := by
        have h1 := ((hFxx_d y).mul (hF_d t y)).sub ((hFx_d t y).fun_pow 2)
        refine (h1.const_mul 12).congr_deriv ?_; simp only [Nat.cast_ofNat]; ring
      have hden : HasDerivAt (fun z ↦ (F t z) ^ 2) (2 * F t y * Fxf t y) y :=
        ((hF_d t y).fun_pow 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
      have hd := hnum.div hden (pow_ne_zero 2 (hF_ne t y)); have hne := hF_ne t y
      refine hd.congr_deriv ?_
      field_simp; ring
    have hqxx_eq : iteratedDeriv 2 (q t) = fun y ↦
        12 * (Fxxxf t y * (F t y) ^ 2 - 3 * Fxf t y * Fxxf t y * F t y + 2 * Fxf t y ^ 3) /
          (F t y) ^ 3 := by
      ext y; rw [congr_fun (iteratedDeriv_succ (n := 1)) y, iteratedDeriv_one, (hqxx y).deriv]
    have hqxxx : HasDerivAt (iteratedDeriv 2 (q t))
        (12 * ((Fxxxxf t x * (F t x) ^ 2 - Fxxxf t x * Fxf t x * F t x -
            3 * Fxxf t x ^ 2 * F t x + 3 * Fxf t x ^ 2 * Fxxf t x) * (F t x) ^ 3 -
          3 * (Fxxxf t x * (F t x) ^ 2 - 3 * Fxf t x * Fxxf t x * F t x +
            2 * Fxf t x ^ 3) * (F t x) ^ 2 * Fxf t x) / (F t x) ^ 6) x := by
      rw [hqxx_eq]
      have hnum : HasDerivAt
          (fun z ↦ 12 * (Fxxxf t z * (F t z) ^ 2 - 3 * Fxf t z * Fxxf t z * F t z +
            2 * Fxf t z ^ 3))
          (12 * ((Fxxxxf t x * (F t x) ^ 2 + Fxxxf t x * (2 * F t x * Fxf t x)) -
            3 * (Fxxf t x ^ 2 * F t x + Fxf t x * Fxxxf t x * F t x +
              Fxf t x * Fxxf t x * Fxf t x) + 6 * Fxf t x ^ 2 * Fxxf t x)) x := by
        have hF2 : HasDerivAt (fun z ↦ (F t z) ^ 2) (2 * F t x * Fxf t x) x :=
          ((hF_d t x).fun_pow 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
        have hp1 := (hFxxx_d x).mul hF2
        have hp2a : HasDerivAt (fun z ↦ Fxf t z * Fxxf t z)
            (Fxxf t x ^ 2 + Fxf t x * Fxxxf t x) x :=
          ((hFx_d t x).mul (hFxx_d x)).congr_deriv (by ring)
        have hp2 : HasDerivAt (fun z ↦ 3 * Fxf t z * Fxxf t z * F t z)
            (3 * ((Fxxf t x ^ 2 + Fxf t x * Fxxxf t x) * F t x +
              Fxf t x * Fxxf t x * Fxf t x)) x := by
          have hp2c : HasDerivAt (fun z ↦ 3 * (Fxf t z * Fxxf t z * F t z))
              (3 * ((Fxxf t x ^ 2 + Fxf t x * Fxxxf t x) * F t x +
                Fxf t x * Fxxf t x * Fxf t x)) x :=
            ((hp2a.mul (hF_d t x)).const_mul 3).congr_deriv (by ring)
          have hfn : (fun z ↦ 3 * (Fxf t z * Fxxf t z * F t z)) =
              fun z ↦ 3 * Fxf t z * Fxxf t z * F t z := by ext z; ring
          exact hfn ▸ hp2c
        have hp3 : HasDerivAt (fun z ↦ 2 * Fxf t z ^ 3) (6 * Fxf t x ^ 2 * Fxxf t x) x :=
          (((hFx_d t x).fun_pow 3).const_mul 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
        exact (((hp1.sub hp2).add hp3).const_mul 12).congr_deriv (by ring)
      have hden : HasDerivAt (fun z ↦ (F t z) ^ 3) (3 * (F t x) ^ 2 * Fxf t x) x :=
        ((hF_d t x).fun_pow 3).congr_deriv (by simp only [Nat.cast_ofNat])
      exact (hnum.div hden (pow_ne_zero 3 (hF_ne t x))).congr_deriv (by ring)
    have hhirota :
        F t x * (Fxt + Fxxxxf t x) - Fxf t x * Ft - 4 * Fxf t x * Fxxxf t x +
          3 * Fxxf t x ^ 2 = 0 := by
      rw [hFval]; dsimp [Ft, Fxt, Fxf, Fxxf, Fxxxf, Fxxxxf, e1, e2]
      linear_combination 3 * k₁ * k₂ * e1 * e2 * ha2
    rw [hqt.deriv, hqx_fn, congr_fun (iteratedDeriv_succ (n := 2)) x, hqxxx.deriv]
    have hFtx_ne : F t x ≠ 0 := hF_ne t x
    have hLHS : 12 * (Fxt * F t x - Fxf t x * Ft) / (F t x) ^ 2 +
        (1 / 2) * (12 * (Fxxf t x * F t x - Fxf t x ^ 2) / (F t x) ^ 2) ^ 2 +
        12 * ((Fxxxxf t x * (F t x) ^ 2 - Fxxxf t x * Fxf t x * F t x -
            3 * Fxxf t x ^ 2 * F t x + 3 * Fxf t x ^ 2 * Fxxf t x) * (F t x) ^ 3 -
          3 * (Fxxxf t x * (F t x) ^ 2 - 3 * Fxf t x * Fxxf t x * F t x +
            2 * Fxf t x ^ 3) * (F t x) ^ 2 * Fxf t x) / (F t x) ^ 6 =
        12 * (F t x * (Fxt + Fxxxxf t x) - Fxf t x * Ft - 4 * Fxf t x * Fxxxf t x +
          3 * Fxxf t x ^ 2) / (F t x) ^ 2 := by field_simp; ring
    rw [hLHS, hhirota]; ring
  have hwave_eq : twoSolitonWave k₁ k₂ x₁ x₂ = fun t x ↦ deriv (q t) x := by
    ext t x; rw [twoSolitonWave_eq_rational]
    have hq_d : HasDerivAt (q t) (12 * (Fxxf t x * F t x - Fxf t x ^ 2) / (F t x) ^ 2) x :=
      (((hFx_d t x).div (hF_d t x) (hF_ne t x)).const_mul 12).congr_deriv (by ring)
    rw [hq_d.deriv]
    have hFeq : F t x = 1 + e1f t x + e2f t x + a2 * (e1f t x * e2f t x) :=
      twoSolitonTau_eq_e12 k₁ k₂ x₁ x₂ t x
    dsimp [a2, Fxf, Fxxf, e1f, e2f] at hFeq ⊢; rw [hFeq]; ring
  exact isKdVSolution_of_potential hq_smooth hq_potential
    (contDiff_twoSolitonWave k₁ k₂ x₁ x₂) hwave_eq

/-- Benchmark specialization of the two-soliton KdV theorem (`k₁ = 2/5`, `k₂ = 3/5`, `x₁ = 4`,
`x₂ = 15`): the wave matches `twoSolitonInitial` at `t = 0`, has interaction coefficient `1 / 25`,
and solves the KdV equation `∂_t u + ∂_x^3 u + u ∂_x u = 0`. -/
theorem problem_4_1_twoSoliton :
    twoSolitonInteractionCoeff (2 / 5) (3 / 5) = 1 / 25 ∧
      (∀ x : ℝ, twoSolitonWave (2 / 5) (3 / 5) 4 15 0 x =
        twoSolitonInitial (2 / 5) (3 / 5) 4 15 x) ∧
      PaperLib.PDE.IsKdVSolution 1 1 (twoSolitonWave (2 / 5) (3 / 5) 4 15) := by
  have hk : (2 / 5 : ℝ) + 3 / 5 ≠ 0 := by norm_num
  exact ⟨twoSolitonInteractionCoeff_twoFifths_threeFifths,
    fun x ↦ twoSolitonWave_zero_eq_initial hk 4 15 x, isKdVSolution_twoSolitonWave hk 4 15⟩

end TwoSoliton

end Papers.arxiv_2504_01307

end
