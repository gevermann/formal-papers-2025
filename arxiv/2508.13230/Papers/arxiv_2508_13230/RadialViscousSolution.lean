module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fanchen Meng, "The vanishing viscosity process
   for an eikonal equation in the radially symmetric setting", arXiv:2508.13230 (v1, 2025-08-17),
   https://arxiv.org/abs/2508.13230. Original paper copyright (c) 2025 Fanchen Meng, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Analysis.PDE.IsotropicLandau.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Explicit Radially Symmetric Viscous and Limiting Eikonal Solutions

This module formalizes Sections 1 and 2 of Fanchen Meng, *The vanishing viscosity process for an
eikonal equation in the radially symmetric setting* (`arXiv:2508.13230v1`), constructing the
explicit radial profile and unit-ball classical solution to the viscous eikonal Dirichlet problem
`|Du^ε| - V = ε Δ u^ε` in `B(0, 1)` with `u^ε = 0` on `∂B(0, 1)`, together with the candidate
vanishing-viscosity limit `u(x) = ∫_{|x|}^1 V(s) ds`.

## Main declarations

* `Papers.arxiv_2508_13230.radialViscousDeriv`: explicit radial derivative `p^ε(r) = (u^ε)'(r)`.
* `Papers.arxiv_2508_13230.radialViscousQuot`: smooth rescaled quotient `q^ε(r)` satisfying
  `p^ε(r) = r * q^ε(r)` for `r ≥ 0` and `q^ε(0) = -V(0) / (n * ε)`.
* `Papers.arxiv_2508_13230.radialViscousSol`: explicit radial viscous profile
  `u^ε(r) = ∫_1^r p^ε(s) ds`.
* `Papers.arxiv_2508_13230.radialLimitSol`: explicit radial limiting profile
  `u(r) = ∫_r^1 V(s) ds`.
* `Papers.arxiv_2508_13230.viscousEikonalSol`: spatial viscous solution `u^ε(x) = u^ε(‖x‖)` on
  `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2508_13230.limitEikonalSol`: spatial limiting solution `u(x) = u(‖x‖)` on
  `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2508_13230.isRadiallySymmetricProfile_comp_norm`,
  `Papers.arxiv_2508_13230.isRadiallySymmetricProfile_viscousEikonalSol`,
  `Papers.arxiv_2508_13230.isRadiallySymmetricProfile_limitEikonalSol`, and
  `Papers.arxiv_2508_13230.lipschitzOnWith_comp_norm_of_lipschitzOnWith_Ico`:
  canonical radial symmetry (`TauCeti.PDE.IsRadiallySymmetricProfile`) and spatial Lipschitz
  bridges on `B(0, 1)`.
* `Papers.arxiv_2508_13230.continuousOn_and_bdd_of_lipschitzOnWith_Ico` and
  `Papers.arxiv_2508_13230.intervalIntegrable_of_continuousOn_and_bdd_Ico`: continuity,
  boundedness, and interval integrability on `[0, 1]` for potentials Lipschitz on `[0, 1)`.
* `Papers.arxiv_2508_13230.ode_radialViscousDeriv`,
  `Papers.arxiv_2508_13230.ode_radialViscousSol`,
  `Papers.arxiv_2508_13230.eq_radialViscousDeriv_add_const_of_ode`, and
  `Papers.arxiv_2508_13230.eq_radialViscousDeriv_of_ode_of_tendsto_zero`: radial first-order and
  second-order ODEs on `(0, 1)`, integrating-factor general solution, and uniqueness from
  `lim_{r → 0^+} p(r) = 0`.
* `Papers.arxiv_2508_13230.hasGradientAt_viscousEikonalSol`,
  `Papers.arxiv_2508_13230.gradient_viscousEikonalSol_zero`,
  `Papers.arxiv_2508_13230.second_partial_viscousEikonalSol_zero`,
  `Papers.arxiv_2508_13230.laplacian_viscousEikonalSol_zero`, and
  `Papers.arxiv_2508_13230.vanishingViscosity_at_zero`: spatial gradient, origin second partial
  derivatives, and verification of the viscous eikonal PDE at the origin.
* `Papers.arxiv_2508_13230.contDiffOn_two_viscousEikonalSol`,
  `Papers.arxiv_2508_13230.viscousEikonalSol_solves_vanishingViscosity`,
  `Papers.arxiv_2508_13230.viscousEikonalSol_solves_vanishingViscosity_of_lipschitzOnWith`, and
  `Papers.arxiv_2508_13230.witness_viscousEikonalSol_const_one`:
  `C^2(B(0, 1)) ∩ C(\overline{B(0, 1)})` classical solution verification and 3D non-vacuity
  witness for the viscous eikonal Dirichlet problem.

## Source correspondence

* Eq. (1.1) (`main.tex:202-210`) and Eq. (1.2) (`main.tex:215-222`, Section 1): Dirichlet problems
  for the radially symmetric eikonal equation and its vanishing-viscosity regularization on
  `B(0, 1)`, together with `Papers.arxiv_2508_13230.isRadiallySymmetricProfile_comp_norm`,
  `Papers.arxiv_2508_13230.isRadiallySymmetricProfile_viscousEikonalSol`,
  `Papers.arxiv_2508_13230.isRadiallySymmetricProfile_limitEikonalSol`,
  `Papers.arxiv_2508_13230.lipschitzOnWith_comp_norm_of_lipschitzOnWith_Ico`, and
  `Papers.arxiv_2508_13230.witness_viscousEikonalSol_const_one`.
* Eq. (2.1) (`main.tex:249-256`, Section 2): `Papers.arxiv_2508_13230.ode_radialViscousSol`.
* Eq. (2.2) (`main.tex:260-262`, Section 2):
  `Papers.arxiv_2508_13230.hasDerivAt_radialViscousDeriv`,
  `Papers.arxiv_2508_13230.ode_radialViscousDeriv`,
  `Papers.arxiv_2508_13230.eq_radialViscousDeriv_add_const_of_ode`, and
  `Papers.arxiv_2508_13230.eq_radialViscousDeriv_of_ode_of_tendsto_zero`.
* Eq. (2.3) (`main.tex:334-336`, Section 2): `Papers.arxiv_2508_13230.radialViscousDeriv`,
  `Papers.arxiv_2508_13230.radialViscousDeriv_eq_integratingFactor`,
  `Papers.arxiv_2508_13230.radialViscousSol`, and
  `Papers.arxiv_2508_13230.radialViscousSol_eq_double_integral`.
* Eq. (2.4) (`main.tex:338-340`, Section 2): `Papers.arxiv_2508_13230.radialLimitSol` and
  `Papers.arxiv_2508_13230.limitEikonalSol`.
* Origin verification and classical PDE on `B(0, 1)` (Section 2):
  `Papers.arxiv_2508_13230.tendsto_slope_viscousEikonalSol_zero`,
  `Papers.arxiv_2508_13230.tendsto_slope_partial_viscousEikonalSol_zero`,
  `Papers.arxiv_2508_13230.second_partial_viscousEikonalSol_zero`,
  `Papers.arxiv_2508_13230.laplacian_viscousEikonalSol_zero`,
  `Papers.arxiv_2508_13230.vanishingViscosity_at_zero`, and
  `Papers.arxiv_2508_13230.viscousEikonalSol_solves_vanishingViscosity_of_lipschitzOnWith`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace TauCeti.PDE

export PaperLib.Analysis.PDE.IsotropicLandau (IsRadiallySymmetricProfile)

end TauCeti.PDE

namespace Papers.arxiv_2508_13230

open Filter InnerProductSpace Laplacian MeasureTheory Set
open scoped ContDiff Gradient Interval NNReal RealInnerProductSpace Topology

/-! ### Explicit radial and spatial solution formulas -/

/-- Radial derivative `p^ε(r) = (u^ε)'(r)` of the radially symmetric viscous eikonal profile:
`p^ε(r) = -(1 / ε) * ∫ t in 0..r, (t / r) ^ (n - 1) * exp ((t - r) / ε) * V t`. -/
def radialViscousDeriv (n : ℕ) (ε : ℝ) (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 / ε) * ∫ t in (0 : ℝ)..r, (t / r) ^ (n - 1) * Real.exp ((t - r) / ε) * V t

/-- Unfolding formula for `radialViscousDeriv`. -/
theorem radialViscousDeriv_def (n : ℕ) (ε : ℝ) (V : ℝ → ℝ) (r : ℝ) :
    radialViscousDeriv n ε V r =
      -(1 / ε) * ∫ t in (0 : ℝ)..r, (t / r) ^ (n - 1) * Real.exp ((t - r) / ε) * V t := by
  rfl

@[simp, grind =]
theorem radialViscousDeriv_zero (n : ℕ) (ε : ℝ) (V : ℝ → ℝ) :
    radialViscousDeriv n ε V 0 = 0 := by
  simp [radialViscousDeriv]

/-- Integrating-factor form of `radialViscousDeriv` for `0 < r` and `ε ≠ 0`:
`p^ε(r) = -(1 / ε) * (r ^ (n - 1))⁻¹ * exp (-r / ε) * ∫ s in 0..r, s ^ (n - 1) * exp (s / ε) * V s`.
-/
theorem radialViscousDeriv_eq_integratingFactor {n : ℕ} {ε : ℝ} {V : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hε : ε ≠ 0) :
    radialViscousDeriv n ε V r =
      -(1 / ε) * (r ^ (n - 1))⁻¹ * Real.exp (-r / ε) *
        ∫ s in (0 : ℝ)..r, s ^ (n - 1) * Real.exp (s / ε) * V s := by
  have hr0 : r ^ (n - 1) ≠ 0 := pow_ne_zero _ hr.ne'
  have hfun :
      (fun t : ℝ ↦ (t / r) ^ (n - 1) * Real.exp ((t - r) / ε) * V t) =
        fun s : ℝ ↦ ((r ^ (n - 1))⁻¹ * Real.exp (-r / ε)) *
          (s ^ (n - 1) * Real.exp (s / ε) * V s) := by
    ext s
    have hexp : (s - r) / ε = -r / ε + s / ε := by
      field_simp
      ring
    rw [div_pow, hexp, Real.exp_add]
    field_simp
  rw [radialViscousDeriv_def, hfun, intervalIntegral.integral_const_mul]
  ring

/-- Smooth rescaled quotient `q^ε(r)` obtained from `radialViscousDeriv` via `t = r * τ`, satisfying
`radialViscousDeriv n ε V r = r * radialViscousQuot n ε V r` for `0 ≤ r`. -/
def radialViscousQuot (n : ℕ) (ε : ℝ) (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 / ε) * ∫ τ in (0 : ℝ)..1, τ ^ (n - 1) * Real.exp (r * (τ - 1) / ε) * V (r * τ)

/-- Unfolding formula for `radialViscousQuot`. -/
theorem radialViscousQuot_def (n : ℕ) (ε : ℝ) (V : ℝ → ℝ) (r : ℝ) :
    radialViscousQuot n ε V r =
      -(1 / ε) * ∫ τ in (0 : ℝ)..1, τ ^ (n - 1) * Real.exp (r * (τ - 1) / ε) * V (r * τ) := by
  rfl

/-- Value of the rescaled quotient `radialViscousQuot` at `r = 0` for `0 < n` and `ε ≠ 0`. -/
theorem radialViscousQuot_zero {n : ℕ} {ε : ℝ} {V : ℝ → ℝ} (hn : 0 < n) (hε : ε ≠ 0) :
    radialViscousQuot n ε V 0 = -V 0 / ((n : ℝ) * ε) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hint : ∫ τ in (0 : ℝ)..1, τ ^ (n - 1) = 1 / (n : ℝ) := by
    have hd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ n / (n : ℝ)) (τ ^ (n - 1)) τ := by
      intro τ _
      refine ((hasDerivAt_pow n τ).div_const (n : ℝ)).congr_deriv ?_
      field_simp
    have hi : IntervalIntegrable (fun τ : ℝ ↦ τ ^ (n - 1)) volume 0 1 :=
      (continuous_pow (n - 1)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, one_pow, zero_pow hn.ne', zero_div,
      sub_zero]
  rw [radialViscousQuot_def]
  simp only [zero_mul, zero_div, Real.exp_zero, mul_one, intervalIntegral.integral_mul_const, hint]
  field_simp

/-- Factorization `p^ε(r) = r * q^ε(r)` for `0 ≤ r` via the linear change of variables `t = r * τ`.
-/
theorem radialViscousDeriv_eq_mul_radialViscousQuot {n : ℕ} {ε : ℝ} {V : ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) :
    radialViscousDeriv n ε V r = r * radialViscousQuot n ε V r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · rw [radialViscousDeriv_def, radialViscousQuot_def]
    have hcomp :=
      intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (f := fun t : ℝ ↦ (t / r) ^ (n - 1) * Real.exp ((t - r) / ε) * V t) r
    rw [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hcongr :
        (∫ x in (0 : ℝ)..1, ((r * x) / r) ^ (n - 1) * Real.exp ((r * x - r) / ε) * V (r * x)) =
          ∫ τ in (0 : ℝ)..1, τ ^ (n - 1) * Real.exp (r * (τ - 1) / ε) * V (r * τ) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [mul_div_cancel_left₀ τ hr_pos.ne', show r * τ - r = r * (τ - 1) by ring]
    calc
      -(1 / ε) * ∫ t in (0 : ℝ)..r, (t / r) ^ (n - 1) * Real.exp ((t - r) / ε) * V t
          = -(1 / ε) * (r * ∫ τ in (0 : ℝ)..1,
              τ ^ (n - 1) * Real.exp (r * (τ - 1) / ε) * V (r * τ)) := by
            rw [← hcomp, hcongr]
      _ = r * (-(1 / ε) * ∫ τ in (0 : ℝ)..1,
            τ ^ (n - 1) * Real.exp (r * (τ - 1) / ε) * V (r * τ)) := by ring

/-- Radial viscous eikonal profile `u^ε(r) = ∫ s in 1..r, p^ε(s)`. -/
def radialViscousSol (n : ℕ) (ε : ℝ) (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..r, radialViscousDeriv n ε V s

/-- Unfolding formula for `radialViscousSol`. -/
theorem radialViscousSol_def (n : ℕ) (ε : ℝ) (V : ℝ → ℝ) (r : ℝ) :
    radialViscousSol n ε V r = ∫ s in (1 : ℝ)..r, radialViscousDeriv n ε V s := by
  rfl

@[simp, grind =]
theorem radialViscousSol_one (n : ℕ) (ε : ℝ) (V : ℝ → ℝ) :
    radialViscousSol n ε V 1 = 0 := by
  simp [radialViscousSol]

/-- Explicit double-integral representation of `radialViscousSol`:
`u^ε(r) = ∫ s in r..1, (1 / ε) * ∫ t in 0..s, (t / s) ^ (n - 1) * exp ((t - s) / ε) * V t`. -/
theorem radialViscousSol_eq_double_integral (n : ℕ) (ε : ℝ) (V : ℝ → ℝ) (r : ℝ) :
    radialViscousSol n ε V r =
      ∫ s in r..1, (1 / ε) *
        ∫ t in (0 : ℝ)..s, (t / s) ^ (n - 1) * Real.exp ((t - s) / ε) * V t := by
  rw [radialViscousSol_def, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [radialViscousDeriv_def]
  ring

/-- Radial limiting eikonal profile `u(r) = ∫ s in r..1, V s`. -/
def radialLimitSol (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in r..1, V s

/-- Unfolding formula for `radialLimitSol`. -/
theorem radialLimitSol_def (V : ℝ → ℝ) (r : ℝ) :
    radialLimitSol V r = ∫ s in r..1, V s := by
  rfl

@[simp, grind =]
theorem radialLimitSol_one (V : ℝ → ℝ) :
    radialLimitSol V 1 = 0 := by
  simp [radialLimitSol]

/-- Radially symmetric viscous eikonal solution `u^ε(x) = u^ε(‖x‖)` on `EuclideanSpace ℝ (Fin n)`.
-/
def viscousEikonalSol (n : ℕ) (ε : ℝ) (V : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  radialViscousSol n ε V ‖x‖

/-- Unfolding formula for `viscousEikonalSol`. -/
theorem viscousEikonalSol_def (n : ℕ) (ε : ℝ) (V : ℝ → ℝ) :
    viscousEikonalSol n ε V = fun x ↦ radialViscousSol n ε V ‖x‖ := by
  rfl

@[simp, grind =]
theorem viscousEikonalSol_apply (n : ℕ) (ε : ℝ) (V : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    viscousEikonalSol n ε V x = radialViscousSol n ε V ‖x‖ := by
  rfl

/-- Radial symmetry of `viscousEikonalSol`. -/
theorem viscousEikonalSol_of_norm_eq {n : ℕ} {ε : ℝ} {V : ℝ → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : ‖x‖ = ‖y‖) :
    viscousEikonalSol n ε V x = viscousEikonalSol n ε V y := by
  simp [hxy]

/-- Homogeneous Dirichlet boundary condition for `viscousEikonalSol` on the unit sphere. -/
theorem viscousEikonalSol_eq_zero_of_mem_sphere {n : ℕ} {ε : ℝ} {V : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    viscousEikonalSol n ε V x = 0 := by
  have hx1 : ‖x‖ = 1 := by simpa using hx
  simp [hx1]

/-- Radially symmetric limiting eikonal solution `u(x) = u(‖x‖)` on `EuclideanSpace ℝ (Fin n)`. -/
def limitEikonalSol (n : ℕ) (V : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  radialLimitSol V ‖x‖

/-- Unfolding formula for `limitEikonalSol`. -/
theorem limitEikonalSol_def (n : ℕ) (V : ℝ → ℝ) :
    limitEikonalSol n V = fun x ↦ radialLimitSol V ‖x‖ := by
  rfl

@[simp, grind =]
theorem limitEikonalSol_apply (n : ℕ) (V : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    limitEikonalSol n V x = radialLimitSol V ‖x‖ := by
  rfl

/-- Radial symmetry of `limitEikonalSol`. -/
theorem limitEikonalSol_of_norm_eq {n : ℕ} {V : ℝ → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : ‖x‖ = ‖y‖) :
    limitEikonalSol n V x = limitEikonalSol n V y := by
  simp [hxy]

/-- Homogeneous Dirichlet boundary condition for `limitEikonalSol` on the unit sphere. -/
theorem limitEikonalSol_eq_zero_of_mem_sphere {n : ℕ} {V : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    limitEikonalSol n V x = 0 := by
  have hx1 : ‖x‖ = 1 := by simpa using hx
  simp [hx1]

/-! ### Lipschitz, boundedness, and integrability helpers on `[0, 1)` -/

/-- A potential `V` that is `K`-Lipschitz on `[0, 1)` is continuous on `[0, 1)` and uniformly
bounded by `|V 0| + K` on `[0, 1)`. -/
theorem continuousOn_and_bdd_of_lipschitzOnWith_Ico {K : NNReal} {V : ℝ → ℝ}
    (hV : LipschitzOnWith K V (Set.Ico 0 1)) :
    ContinuousOn V (Set.Ico 0 1) ∧ ∀ r ∈ Set.Ico 0 1, |V r| ≤ |V 0| + (K : ℝ) := by
  refine ⟨hV.continuousOn, fun r hr ↦ ?_⟩
  have hdist := hV.dist_le_mul r hr 0 ⟨le_rfl, zero_lt_one⟩
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hr.1] at hdist
  have hsub : |V r| - |V 0| ≤ |V r - V 0| := abs_sub_abs_le_abs_sub (V r) (V 0)
  have hr1 : (K : ℝ) * r ≤ (K : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left hr.2.le K.coe_nonneg
  linarith

/-- Any function `V` that is continuous and bounded on `[0, 1)` is interval-integrable between any
endpoints `a, b ∈ [0, 1]`. -/
theorem intervalIntegrable_of_continuousOn_and_bdd_Ico {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    IntervalIntegrable V volume a b := by
  obtain ⟨M, hM⟩ := hV_bdd
  have hsub : ∀ {x y : ℝ}, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → Set.Ioo x y ⊆ Set.Ico 0 1 :=
    fun hx hy s hs ↦ ⟨hx.1.trans hs.1.le, hs.2.trans_le hy.2⟩
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (le_of_not_ge hab)).symm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  refine ⟨(hV_cont.mono (hsub ha hb)).aestronglyMeasurable measurableSet_Ioo,
    .restrict_of_bounded (C := M) measure_Ioo_lt_top ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs]
  exact hM s (hsub ha hb hs)

/-- Interval integrability on `[0, 1]` for any `K`-Lipschitz function on `[0, 1)`. -/
theorem intervalIntegrable_of_lipschitzOnWith_Ico {K : NNReal} {V : ℝ → ℝ}
    (hV : LipschitzOnWith K V (Set.Ico 0 1)) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    IntervalIntegrable V volume a b := by
  obtain ⟨hcont, hbdd⟩ := continuousOn_and_bdd_of_lipschitzOnWith_Ico hV
  exact intervalIntegrable_of_continuousOn_and_bdd_Ico hcont ⟨|V 0| + K, hbdd⟩ ha hb

/-! ### Sign, bounds, continuity, radial limits, and radial ODEs -/

/-- Nonpositivity `(u^ε)'(r) = p^ε(r) ≤ 0` on `[0, 1]` for `0 < ε` and nonnegative `V` on `[0, 1)`.
-/
theorem radialViscousDeriv_nonpos {n : ℕ} {ε : ℝ} {V : ℝ → ℝ} (hε : 0 < ε)
    (hV_nonneg : ∀ s ∈ Set.Ico 0 1, 0 ≤ V s) {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    radialViscousDeriv n ε V r ≤ 0 := by
  rcases hr.1.eq_or_lt with rfl | hr_pos
  · simp
  · rw [radialViscousDeriv_def, neg_mul, neg_nonpos]
    refine mul_nonneg (by positivity) ?_
    rw [intervalIntegral.integral_of_le hr_pos.le, ← restrict_Ioo_eq_restrict_Ioc]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_Ico : t ∈ Set.Ico 0 1 := ⟨ht.1.le, ht.2.trans_le hr.2⟩
    exact mul_nonneg
      (mul_nonneg (pow_nonneg (div_nonneg ht.1.le hr_pos.le) _) (Real.exp_nonneg _))
      (hV_nonneg t ht_Ico)

/-- Uniform bound `|p^ε(r)| ≤ M` on `[0, 1]` when `0 < ε`, `0 ≤ M`, and `|V s| ≤ M` on `[0, 1)`. -/
theorem abs_radialViscousDeriv_le {n : ℕ} {ε M : ℝ} {V : ℝ → ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hV_bdd : ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    |radialViscousDeriv n ε V r| ≤ M := by
  rcases hr.1.eq_or_lt with rfl | hr_pos
  · simpa using hM
  · rw [radialViscousDeriv_def, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hε)]
    have hae : ∀ᵐ t ∂volume, t ∈ Set.Ioc 0 r →
        ‖(t / r) ^ (n - 1) * Real.exp ((t - r) / ε) * V t‖ ≤ M * Real.exp ((t - r) / ε) := by
      have hne_r : ∀ᵐ t ∂volume, t ≠ r := ae_iff.mpr (by simp)
      filter_upwards [hne_r] with t htr ht
      have ht_lt : t < r := lt_of_le_of_ne ht.2 htr
      have ht_Ico : t ∈ Set.Ico 0 1 := ⟨ht.1.le, ht_lt.trans_le hr.2⟩
      have htr1 : |(t / r) ^ (n - 1)| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg (div_nonneg ht.1.le hr_pos.le) _)]
        exact pow_le_one₀ (div_nonneg ht.1.le hr_pos.le) ((div_le_one hr_pos).mpr ht.2)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        |(t / r) ^ (n - 1)| * Real.exp ((t - r) / ε) * |V t|
            ≤ 1 * Real.exp ((t - r) / ε) * M := by
              gcongr
              exact hV_bdd t ht_Ico
        _ = M * Real.exp ((t - r) / ε) := by ring
    have hint_exp : IntervalIntegrable (fun t : ℝ ↦ M * Real.exp ((t - r) / ε)) volume 0 r :=
      (continuous_const.mul
        (Real.continuous_exp.comp ((continuous_id.sub continuous_const).div_const ε))
        ).intervalIntegrable 0 r
    have hval_exp :
        ∫ t in (0 : ℝ)..r, M * Real.exp ((t - r) / ε) = ε * M * (1 - Real.exp (-r / ε)) := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) r,
          HasDerivAt (fun s : ℝ ↦ ε * M * Real.exp ((s - r) / ε))
            (M * Real.exp ((t - r) / ε)) t := by
        intro t _
        have hlin : HasDerivAt (fun s : ℝ ↦ (s - r) / ε) (1 / ε) t := by
          simpa using ((hasDerivAt_id t).sub_const r).div_const ε
        refine (hlin.exp.const_mul (ε * M)).congr_deriv ?_
        have : ε ≠ 0 := hε.ne'
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_exp]
      simp only [sub_self, zero_div, Real.exp_zero, zero_sub]
      ring
    have hbound := intervalIntegral.norm_integral_le_of_norm_le hr_pos.le hae hint_exp
    rw [Real.norm_eq_abs, hval_exp] at hbound
    calc
      1 / ε * |∫ t in (0 : ℝ)..r, (t / r) ^ (n - 1) * Real.exp ((t - r) / ε) * V t|
          ≤ 1 / ε * (ε * M * (1 - Real.exp (-r / ε))) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = M * (1 - Real.exp (-r / ε)) := by
            have : ε ≠ 0 := hε.ne'
            field_simp
      _ ≤ M * 1 := by
            gcongr
            linarith [Real.exp_pos (-r / ε)]
      _ = M := mul_one M

private lemma mul_mem_Ico_of_mem_Icc_Ico {r τ : ℝ} (hr : r ∈ Set.Icc 0 1) (hτ : τ ∈ Set.Ico 0 1) :
    r * τ ∈ Set.Ico 0 1 :=
  ⟨mul_nonneg hr.1 hτ.1, (mul_le_of_le_one_left hτ.1 hr.2).trans_lt hτ.2⟩

/-- Uniform bound on the rescaled quotient `|q^ε(r)| ≤ M / ε` on `[0, 1]` when `0 < ε`
and `|V s| ≤ M` on `[0, 1)`. -/
private lemma abs_radialViscousQuot_le {n : ℕ} {ε M : ℝ} {V : ℝ → ℝ} (hε : 0 < ε)
    (hV_bdd : ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    |radialViscousQuot n ε V r| ≤ M / ε := by
  rw [radialViscousQuot_def, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hε)]
  have hae : ∀ᵐ τ ∂volume, τ ∈ Set.Ioc 0 1 →
      ‖τ ^ (n - 1) * Real.exp (r * (τ - 1) / ε) * V (r * τ)‖ ≤ M := by
    have hne1 : ∀ᵐ τ ∂volume, τ ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hne1] with τ hτ1 hτ
    have hτ_lt : τ < 1 := lt_of_le_of_ne hτ.2 hτ1
    have hτ_pow : |τ ^ (n - 1)| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hτ.1.le _)]
      exact pow_le_one₀ hτ.1.le hτ.2
    have hexp_le : Real.exp (r * (τ - 1) / ε) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hr.1 (by linarith)) hε.le)
    have hV_le : |V (r * τ)| ≤ M := hV_bdd _ (mul_mem_Ico_of_mem_Icc_Ico hr ⟨hτ.1.le, hτ_lt⟩)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |τ ^ (n - 1)| * Real.exp (r * (τ - 1) / ε) * |V (r * τ)|
          ≤ 1 * 1 * M := by gcongr
      _ = M := by ring
  have hbound := intervalIntegral.norm_integral_le_of_norm_le zero_le_one hae
    intervalIntegrable_const
  rw [Real.norm_eq_abs, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hbound
  calc
    1 / ε * |∫ τ in (0 : ℝ)..1, τ ^ (n - 1) * Real.exp (r * (τ - 1) / ε) * V (r * τ)|
        ≤ 1 / ε * M := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = M / ε := by ring

/-- Continuity of the rescaled quotient `radialViscousQuot` on `[0, 1]`. -/
theorem continuousOn_radialViscousQuot {n : ℕ} {ε : ℝ} {V : ℝ → ℝ} (hε : 0 < ε)
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) :
    ContinuousOn (radialViscousQuot n ε V) (Set.Icc 0 1) := by
  obtain ⟨M, hM⟩ := hV_bdd
  set B : ℝ := max M 0
  let F : ℝ → ℝ → ℝ := fun r τ ↦ τ ^ (n - 1) * Real.exp (r * (τ - 1) / ε) * V (r * τ)
  have hne1 : ∀ᵐ τ ∂volume, τ ≠ (1 : ℝ) := ae_iff.mpr (by simp)
  have hcont_int : ContinuousOn (fun r ↦ ∫ τ in (0 : ℝ)..1, F r τ) (Set.Icc 0 1) := by
    intro r₀ hr₀
    refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ B) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hF_Ioo : ContinuousOn (F r) (Set.Ioo 0 1) := by
        refine ((continuousOn_pow (n - 1)).mul ?_).mul ?_
        · exact (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_id.sub continuous_const)).div_const ε)).continuousOn
        · exact hV_cont.comp (continuousOn_const.mul continuousOn_id)
            fun τ hτ ↦ mul_mem_Ico_of_mem_Icc_Ico hr ⟨hτ.1.le, hτ.2⟩
      rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
      exact hF_Ioo.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [hne1] with τ hτ1 hτ
      rw [uIoc_of_le zero_le_one] at hτ
      have hτ_lt : τ < 1 := lt_of_le_of_ne hτ.2 hτ1
      have hτ_pow : |τ ^ (n - 1)| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hτ.1.le _)]
        exact pow_le_one₀ hτ.1.le hτ.2
      have hexp_le : Real.exp (r * (τ - 1) / ε) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.1 (by linarith)) hε.le)
      have hV_le : |V (r * τ)| ≤ B :=
        (hM _ (mul_mem_Ico_of_mem_Icc_Ico hr ⟨hτ.1.le, hτ_lt⟩)).trans (le_max_left M 0)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        |τ ^ (n - 1)| * Real.exp (r * (τ - 1) / ε) * |V (r * τ)|
            ≤ 1 * 1 * B := by gcongr
        _ = B := by ring
    · filter_upwards [hne1] with τ hτ1 hτ
      rw [uIoc_of_le zero_le_one] at hτ
      have hτ_Ico : τ ∈ Set.Ico 0 1 := ⟨hτ.1.le, lt_of_le_of_ne hτ.2 hτ1⟩
      have hc : ContinuousOn (fun r ↦ F r τ) (Set.Icc 0 1) := by
        refine (continuousOn_const.mul ?_).mul ?_
        · exact (Real.continuous_exp.comp
            ((continuous_id.mul continuous_const).div_const ε)).continuousOn
        · exact hV_cont.comp (continuousOn_id.mul continuousOn_const)
            fun r hr ↦ mul_mem_Ico_of_mem_Icc_Ico hr hτ_Ico
      exact hc r₀ hr₀
  exact continuousOn_const.mul hcont_int

/-- Continuity of `radialViscousDeriv` on `[0, 1]`. -/
theorem continuousOn_radialViscousDeriv {n : ℕ} {ε : ℝ} {V : ℝ → ℝ} (hε : 0 < ε)
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) :
    ContinuousOn (radialViscousDeriv n ε V) (Set.Icc 0 1) :=
  (continuousOn_id.mul (continuousOn_radialViscousQuot hε hV_cont hV_bdd)).congr fun _ hr ↦
    radialViscousDeriv_eq_mul_radialViscousQuot hr.1

/-- Continuity of `radialViscousDeriv` on `[0, 1]` when `V` is Lipschitz on `[0, 1)`. -/
theorem continuousOn_radialViscousDeriv_of_lipschitzOnWith {n : ℕ} {ε : ℝ} {K : NNReal}
    {V : ℝ → ℝ} (hε : 0 < ε) (hV : LipschitzOnWith K V (Set.Ico 0 1)) :
    ContinuousOn (radialViscousDeriv n ε V) (Set.Icc 0 1) := by
  obtain ⟨hc, hb⟩ := continuousOn_and_bdd_of_lipschitzOnWith_Ico hV
  exact continuousOn_radialViscousDeriv hε hc ⟨|V 0| + K, hb⟩

/-- Derivative of `radialViscousSol` within `[0, 1]` equals `radialViscousDeriv`. -/
theorem hasDerivWithinAt_radialViscousSol {n : ℕ} {ε : ℝ} {V : ℝ → ℝ} (hε : 0 < ε)
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M)
    {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    HasDerivWithinAt (radialViscousSol n ε V) (radialViscousDeriv n ε V r) (Set.Icc 0 1) r := by
  have hc := continuousOn_radialViscousDeriv (n := n) hε hV_cont hV_bdd
  have _ : Fact (r ∈ Set.Icc 0 1) := ⟨hr⟩
  have hsub : uIcc (1 : ℝ) r ⊆ Set.Icc 0 1 :=
    uIcc_subset_Icc ⟨zero_le_one, le_rfl⟩ hr
  exact intervalIntegral.integral_hasDerivWithinAt_right (hc.mono hsub).intervalIntegrable
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hc r hr)

/-- Derivative of `radialViscousSol` at interior points `r ∈ (0, 1)` equals `radialViscousDeriv`. -/
theorem hasDerivAt_radialViscousSol {n : ℕ} {ε : ℝ} {V : ℝ → ℝ} (hε : 0 < ε)
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    HasDerivAt (radialViscousSol n ε V) (radialViscousDeriv n ε V r) r :=
  (hasDerivWithinAt_radialViscousSol hε hV_cont hV_bdd ⟨hr.1.le, hr.2.le⟩).hasDerivAt
    (Icc_mem_nhds hr.1 hr.2)

/-- Continuity of `radialViscousSol` on `[0, 1]`. -/
theorem continuousOn_radialViscousSol {n : ℕ} {ε : ℝ} {V : ℝ → ℝ} (hε : 0 < ε)
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) :
    ContinuousOn (radialViscousSol n ε V) (Set.Icc 0 1) :=
  fun _ hr ↦ (hasDerivWithinAt_radialViscousSol hε hV_cont hV_bdd hr).continuousWithinAt

/-- Continuity of `radialViscousSol` on `[0, 1]` when `V` is Lipschitz on `[0, 1)`. -/
theorem continuousOn_radialViscousSol_of_lipschitzOnWith {n : ℕ} {ε : ℝ} {K : NNReal} {V : ℝ → ℝ}
    (hε : 0 < ε) (hV : LipschitzOnWith K V (Set.Ico 0 1)) :
    ContinuousOn (radialViscousSol n ε V) (Set.Icc 0 1) := by
  obtain ⟨hc, hb⟩ := continuousOn_and_bdd_of_lipschitzOnWith_Ico hV
  exact continuousOn_radialViscousSol hε hc ⟨|V 0| + K, hb⟩

/-- Right-hand limit `lim_{r → 0^+} p^ε(r) = 0`. -/
theorem tendsto_radialViscousDeriv_nhdsGT_zero {n : ℕ} {ε : ℝ} {V : ℝ → ℝ} (hε : 0 < ε)
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) :
    Tendsto (radialViscousDeriv n ε V) (𝓝[>] 0) (𝓝 0) := by
  have hc :=
    (continuousOn_radialViscousDeriv (n := n) hε hV_cont hV_bdd 0 ⟨le_rfl, zero_le_one⟩).tendsto
  rw [radialViscousDeriv_zero] at hc
  refine hc.mono_left (nhdsWithin_le_iff.mpr ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact ⟨hr.1.le, hr.2.le⟩

/-- Right-hand difference quotient limit `lim_{h → 0^+} p^ε(h) / h = -V(0) / (n * ε)`. -/
theorem tendsto_radialViscousDeriv_div_nhdsGT_zero {n : ℕ} {ε : ℝ} {V : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) :
    Tendsto (fun h ↦ radialViscousDeriv n ε V h / h) (𝓝[>] 0) (𝓝 (-V 0 / ((n : ℝ) * ε))) := by
  have hq0 :=
    (continuousOn_radialViscousQuot (n := n) hε hV_cont hV_bdd 0 ⟨le_rfl, zero_le_one⟩).tendsto
  rw [radialViscousQuot_zero hn hε.ne'] at hq0
  have hlim : Tendsto (radialViscousQuot n ε V) (𝓝[>] 0) (𝓝 (-V 0 / ((n : ℝ) * ε))) := by
    refine hq0.mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
    exact ⟨hh.1.le, hh.2.le⟩
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [radialViscousDeriv_eq_mul_radialViscousQuot hh.le, mul_div_cancel_left₀ _ hh.ne']

/-- Differentiability and explicit derivative of `radialViscousDeriv` on `(0, 1)`. -/
theorem hasDerivAt_radialViscousDeriv {n : ℕ} {ε : ℝ} {V : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    HasDerivAt (radialViscousDeriv n ε V)
      (-((((n : ℝ) - 1) / r + 1 / ε) * radialViscousDeriv n ε V r) - V r / ε) r := by
  set m : ℕ := n - 1
  have hm_cast : (m : ℝ) = (n : ℝ) - 1 := Nat.cast_pred hn
  let A : ℝ → ℝ := fun x ↦ -(1 / ε) * (x ^ m)⁻¹ * Real.exp (-x / ε)
  let g : ℝ → ℝ := fun s ↦ s ^ m * Real.exp (s / ε) * V s
  let B : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, g s
  have hpow_inv : HasDerivAt (fun x : ℝ ↦ (x ^ m)⁻¹) (-((m : ℝ) / r * (r ^ m)⁻¹)) r := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · simp only [hm0, pow_zero, inv_one, Nat.cast_zero, zero_div, zero_mul, neg_zero]
      exact hasDerivAt_const r 1
    · refine ((hasDerivAt_pow m r).inv (pow_ne_zero m hr.1.ne')).congr_deriv ?_
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      rw [hk]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      have : r ≠ 0 := hr.1.ne'
      field_simp
      ring
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / ε)) (-(1 / ε) * Real.exp (-r / ε)) r := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -x / ε) (-(1 / ε)) r :=
      ((hasDerivAt_id r).neg.div_const ε).congr_deriv (by ring)
    exact hlin.exp.congr_deriv (by ring)
  have hA : HasDerivAt A (-(((m : ℝ) / r + 1 / ε) * A r)) r :=
    ((hpow_inv.const_mul (-(1 / ε))).mul hexp).congr_deriv (by dsimp [A]; ring)
  have hg_cont : ContinuousOn g (Set.Ico 0 1) :=
    ((continuousOn_pow m).mul
      (Real.continuous_exp.comp (continuous_id.div_const ε)).continuousOn).mul hV_cont
  have hg_sub : uIcc (0 : ℝ) r ⊆ Set.Ico 0 1 := by
    rw [uIcc_of_le hr.1.le]
    exact fun s hs ↦ ⟨hs.1, hs.2.trans_lt hr.2⟩
  have hg_nhds : Set.Ico 0 1 ∈ 𝓝 r :=
    Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) Set.Ioo_subset_Ico_self
  have hB : HasDerivAt B (g r) r :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.mono hg_sub).intervalIntegrable
      ((hg_cont.mono Set.Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
      ((hg_cont r ⟨hr.1.le, hr.2⟩).continuousAt hg_nhds)
  have hAB_eq : A r * B r = radialViscousDeriv n ε V r :=
    (radialViscousDeriv_eq_integratingFactor hr.1 hε.ne').symm
  have hAg : A r * g r = -V r / ε := by
    dsimp [A, g]
    have hr_pow : r ^ m ≠ 0 := pow_ne_zero m hr.1.ne'
    have hexp_mul : Real.exp (-r / ε) * Real.exp (r / ε) = 1 := by
      rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
    calc
      -(1 / ε) * (r ^ m)⁻¹ * Real.exp (-r / ε) * (r ^ m * Real.exp (r / ε) * V r)
          = -(1 / ε) * ((r ^ m)⁻¹ * r ^ m) * (Real.exp (-r / ε) * Real.exp (r / ε)) * V r := by
            ring
      _ = -V r / ε := by
            rw [inv_mul_cancel₀ hr_pow, hexp_mul]
            ring
  have hAB : HasDerivAt (fun x ↦ A x * B x)
      (-((((n : ℝ) - 1) / r + 1 / ε) * radialViscousDeriv n ε V r) - V r / ε) r := by
    refine (hA.mul hB).congr_deriv ?_
    calc
      -(((m : ℝ) / r + 1 / ε) * A r) * B r + A r * g r
          = -(((m : ℝ) / r + 1 / ε) * (A r * B r)) + A r * g r := by ring
      _ = -((((n : ℝ) - 1) / r + 1 / ε) * radialViscousDeriv n ε V r) - V r / ε := by
          rw [hm_cast, hAB_eq, hAg]
          ring
  refine hAB.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr.1] with x (hx : 0 < x)
  exact radialViscousDeriv_eq_integratingFactor hx hε.ne'

/-- First-order linear ODE `(p^ε)'(r) + ((n - 1) / r + 1 / ε) * p^ε(r) = -V(r) / ε` on `(0, 1)`. -/
theorem ode_radialViscousDeriv {n : ℕ} {ε : ℝ} {V : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    deriv (radialViscousDeriv n ε V) r +
      (((n : ℝ) - 1) / r + 1 / ε) * radialViscousDeriv n ε V r = -V r / ε := by
  rw [(hasDerivAt_radialViscousDeriv hn hε hV_cont hr).deriv]
  ring

/-- First-order ODE for `radialViscousDeriv` on `(0, 1)` when `V` is Lipschitz on `[0, 1)`. -/
theorem ode_radialViscousDeriv_of_lipschitzOnWith {n : ℕ} {ε : ℝ} {K : NNReal} {V : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV : LipschitzOnWith K V (Set.Ico 0 1))
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    deriv (radialViscousDeriv n ε V) r +
      (((n : ℝ) - 1) / r + 1 / ε) * radialViscousDeriv n ε V r = -V r / ε :=
  ode_radialViscousDeriv hn hε hV.continuousOn hr

/-- Radial second-order vanishing-viscosity ODE
`|(u^ε)'(r)| - V(r) = ε * ((u^ε)''(r) + ((n - 1) / r) * (u^ε)'(r))` on `(0, 1)`. -/
theorem ode_radialViscousSol {n : ℕ} {ε : ℝ} {V : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M)
    (hV_nonneg : ∀ s ∈ Set.Ico 0 1, 0 ≤ V s) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    |deriv (radialViscousSol n ε V) r| - V r =
      ε * (iteratedDeriv 2 (radialViscousSol n ε V) r +
        (((n : ℝ) - 1) / r) * deriv (radialViscousSol n ε V) r) := by
  have hderiv_eq : deriv (radialViscousSol n ε V) =ᶠ[𝓝 r] radialViscousDeriv n ε V := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact (hasDerivAt_radialViscousSol hε hV_cont hV_bdd hs).deriv
  have hd1 : deriv (radialViscousSol n ε V) r = radialViscousDeriv n ε V r :=
    hderiv_eq.eq_of_nhds
  have hd2 : iteratedDeriv 2 (radialViscousSol n ε V) r = deriv (radialViscousDeriv n ε V) r := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hderiv_eq.deriv_eq
  have hnonpos : radialViscousDeriv n ε V r ≤ 0 :=
    radialViscousDeriv_nonpos hε hV_nonneg ⟨hr.1.le, hr.2.le⟩
  rw [hd1, hd2, abs_of_nonpos hnonpos, (hasDerivAt_radialViscousDeriv hn hε hV_cont hr).deriv]
  have hε0 : ε ≠ 0 := hε.ne'
  field_simp
  ring

/-- Radial second-order ODE for `radialViscousSol` on `(0, 1)` when `V` is Lipschitz on `[0, 1)`. -/
theorem ode_radialViscousSol_of_lipschitzOnWith {n : ℕ} {ε : ℝ} {K : NNReal} {V : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV : LipschitzOnWith K V (Set.Ico 0 1))
    (hV_nonneg : ∀ s ∈ Set.Ico 0 1, 0 ≤ V s) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    |deriv (radialViscousSol n ε V) r| - V r =
      ε * (iteratedDeriv 2 (radialViscousSol n ε V) r +
        (((n : ℝ) - 1) / r) * deriv (radialViscousSol n ε V) r) := by
  obtain ⟨hc, hb⟩ := continuousOn_and_bdd_of_lipschitzOnWith_Ico hV
  exact ode_radialViscousSol hn hε hc ⟨|V 0| + K, hb⟩ hV_nonneg hr

/-! ### Spatial gradient, origin verification, and classical PDE on `B(0, 1)` -/

/-- Spatial gradient `∇ u^ε(x) = q^ε(‖x‖) • x` at every point of the open unit ball `B(0, 1)`. -/
theorem hasGradientAt_viscousEikonalSol {n : ℕ} {ε : ℝ} {V : ℝ → ℝ} (hε : 0 < ε)
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    HasGradientAt (viscousEikonalSol n ε V) (radialViscousQuot n ε V ‖x‖ • x) x := by
  have hx_lt : ‖x‖ < 1 := by simpa using hx
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [smul_zero, hasGradientAt_iff_hasFDerivAt, map_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    obtain ⟨M, hM⟩ := hV_bdd
    set B : ℝ := max M 0
    have hM' : ∀ s ∈ Set.Ico 0 1, |V s| ≤ B :=
      fun s hs ↦ (hM s hs).trans (le_max_left M 0)
    have hquad : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ < 1 →
        ‖viscousEikonalSol n ε V y - viscousEikonalSol n ε V 0‖ ≤ (B / ε) * ‖y‖ ^ 2 := by
      intro y hy
      simp only [viscousEikonalSol_apply, norm_zero, radialViscousSol_def]
      have hc := continuousOn_radialViscousDeriv (n := n) hε hV_cont ⟨B, hM'⟩
      have hi1 : IntervalIntegrable (radialViscousDeriv n ε V) volume 1 0 :=
        (hc.mono (uIcc_subset_Icc ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩)).intervalIntegrable
      have hi2 : IntervalIntegrable (radialViscousDeriv n ε V) volume 0 ‖y‖ :=
        (hc.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ⟨norm_nonneg y, hy.le⟩)).intervalIntegrable
      have hadj :
          (∫ s in (1 : ℝ)..‖y‖, radialViscousDeriv n ε V s) -
              (∫ s in (1 : ℝ)..0, radialViscousDeriv n ε V s) =
            ∫ s in (0 : ℝ)..‖y‖, radialViscousDeriv n ε V s := by
        linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      rw [hadj]
      have hae : ∀ s ∈ Ι (0 : ℝ) ‖y‖, ‖radialViscousDeriv n ε V s‖ ≤ (B / ε) * ‖y‖ := by
        intro s hs
        rw [uIoc_of_le (norm_nonneg y)] at hs
        have hs_Icc : s ∈ Set.Icc 0 1 := ⟨hs.1.le, hs.2.trans hy.le⟩
        rw [Real.norm_eq_abs, radialViscousDeriv_eq_mul_radialViscousQuot hs.1.le, abs_mul,
          abs_of_nonneg hs.1.le]
        calc
          s * |radialViscousQuot n ε V s|
              ≤ ‖y‖ * (B / ε) :=
                mul_le_mul hs.2 (abs_radialViscousQuot_le hε hM' hs_Icc)
                  (abs_nonneg _) (norm_nonneg y)
          _ = (B / ε) * ‖y‖ := mul_comm _ _
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hae
      rw [abs_of_nonneg (sub_nonneg.mpr (norm_nonneg y)), sub_zero] at hle
      exact hle.trans_eq (by ring)
    rw [Asymptotics.isLittleO_iff]
    intro c hc_pos
    have hδ : 0 < min 1 (c / (B / ε + 1)) := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ] with y hy
    rw [zero_add]
    have hy_norm : ‖y‖ < min 1 (c / (B / ε + 1)) := by simpa using hy
    have hy1 : ‖y‖ < 1 := hy_norm.trans_le (min_le_left _ _)
    have hyc : ‖y‖ ≤ c / (B / ε + 1) := (hy_norm.trans_le (min_le_right _ _)).le
    have hBe : (B / ε) * ‖y‖ ≤ c := by
      calc
        (B / ε) * ‖y‖ ≤ (B / ε + 1) * (c / (B / ε + 1)) :=
          mul_le_mul (by linarith) hyc (norm_nonneg y) (by positivity)
        _ = c := mul_div_cancel₀ c (by positivity)
    calc
      ‖viscousEikonalSol n ε V y - viscousEikonalSol n ε V 0 - 0‖
          ≤ (B / ε) * ‖y‖ ^ 2 := by simpa only [sub_zero] using hquad y hy1
      _ = ((B / ε) * ‖y‖) * ‖y‖ := by ring
      _ ≤ c * ‖y‖ := mul_le_mul_of_nonneg_right hBe (norm_nonneg y)
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hd : HasDerivAt (radialViscousSol n ε V) (radialViscousDeriv n ε V ‖x‖) ‖x‖ :=
      hasDerivAt_radialViscousSol hε hV_cont hV_bdd ⟨hx_pos, hx_lt⟩
    have hnorm : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (TauCeti.hasFDerivAt_norm_of_ne hx0).congr_fderiv ?_
      ext v
      simp
    have hcomp := hd.comp_hasGradientAt hnorm
    rwa [Function.comp_def, radialViscousDeriv_eq_mul_radialViscousQuot hx_pos.le, smul_smul,
      mul_right_comm, mul_inv_cancel₀ hx_pos.ne', one_mul] at hcomp

/-- Pointwise gradient formula `∇ u^ε(x) = q^ε(‖x‖) • x` on `B(0, 1)`. -/
theorem gradient_viscousEikonalSol_eq {n : ℕ} {ε : ℝ} {V : ℝ → ℝ} (hε : 0 < ε)
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    ∇ (viscousEikonalSol n ε V) x = radialViscousQuot n ε V ‖x‖ • x :=
  (hasGradientAt_viscousEikonalSol hε hV_cont hV_bdd hx).gradient

/-- Vanishing gradient `∇ u^ε(0) = 0` at the origin. -/
theorem gradient_viscousEikonalSol_zero {n : ℕ} {ε : ℝ} {V : ℝ → ℝ} (hε : 0 < ε)
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) :
    ∇ (viscousEikonalSol n ε V) 0 = 0 := by
  simpa using gradient_viscousEikonalSol_eq (n := n) hε hV_cont hV_bdd
    (Metric.mem_ball_self zero_lt_one)

/-- Right-hand coordinate difference quotient limit
`lim_{h → 0^+} (u^ε(h e_i) - u^ε(0)) / h = 0` at the origin. -/
theorem tendsto_slope_viscousEikonalSol_zero {n : ℕ} {ε : ℝ} {V : ℝ → ℝ} (hε : 0 < ε)
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M)
    (i : Fin n) :
    Tendsto
      (fun h : ℝ ↦
        (viscousEikonalSol n ε V (h • EuclideanSpace.single i 1) -
          viscousEikonalSol n ε V 0) / h)
      (𝓝[>] 0) (𝓝 0) := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have hf0 : HasFDerivAt (viscousEikonalSol n ε V)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ((0 : ℝ) • e) := by
    have hg := hasGradientAt_viscousEikonalSol (n := n) hε hV_cont hV_bdd
      (Metric.mem_ball_self zero_lt_one)
    rw [zero_smul]
    rwa [smul_zero, hasGradientAt_iff_hasFDerivAt, map_zero] at hg
  have hray : HasDerivAt (fun h : ℝ ↦ h • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
  have hcomp : HasDerivAt (fun h : ℝ ↦ viscousEikonalSol n ε V (h • e)) 0 0 := by
    simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hray
  have hsub_ne : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun _ hh ↦ ne_of_gt hh
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
    (nhdsWithin_mono (0 : ℝ) hsub_ne)
  refine hslope.congr fun h ↦ ?_
  simp [e, div_eq_inv_mul]

private def rqDeriv (n : ℕ) (ε : ℝ) (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(n : ℝ) * radialViscousQuot n ε V r - (V r + r * radialViscousQuot n ε V r) / ε

private lemma hasDerivAt_radialViscousQuot {n : ℕ} {ε : ℝ} {V : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    HasDerivAt (radialViscousQuot n ε V) (rqDeriv n ε V r / r) r := by
  have hp := hasDerivAt_radialViscousDeriv hn hε hV_cont hr
  have hinv := hasDerivAt_inv hr.1.ne'
  have hmul : HasDerivAt (fun s : ℝ ↦ radialViscousDeriv n ε V s * s⁻¹)
      (rqDeriv n ε V r / r) r := by
    refine (hp.mul hinv).congr_deriv ?_
    rw [radialViscousDeriv_eq_mul_radialViscousQuot hr.1.le]
    dsimp [rqDeriv]
    have hr0 : r ≠ 0 := hr.1.ne'
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp
    ring
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr.1] with s (hs : 0 < s)
  rw [radialViscousDeriv_eq_mul_radialViscousQuot hs.le, mul_comm s, mul_inv_cancel_right₀ hs.ne']

private def viscousHessianOp (n : ℕ) (ε : ℝ) (V : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  radialViscousQuot n ε V ‖x‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
    rqDeriv n ε V ‖x‖ • (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (‖x‖⁻¹ • x)

private lemma hasFDerivAt_gradient_viscousEikonalSol {n : ℕ} {ε : ℝ} {V : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    HasFDerivAt (∇ (viscousEikonalSol n ε V)) (viscousHessianOp n ε V x) x := by
  have hgrad_eq : ∇ (viscousEikonalSol n ε V) =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin n) ↦ radialViscousQuot n ε V ‖y‖ • y := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact gradient_viscousEikonalSol_eq hε hV_cont hV_bdd hy
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hgrad_eq
  rcases eq_or_ne x 0 with rfl | hx0
  · have hH0 : viscousHessianOp n ε V 0 =
        radialViscousQuot n ε V 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
      simp [viscousHessianOp]
    rw [hH0, hasFDerivAt_iff_isLittleO_nhds_zero]
    have hq_cont :=
      continuousOn_radialViscousQuot (n := n) hε hV_cont hV_bdd 0 ⟨le_rfl, zero_le_one⟩
    have hnorm0 : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.continuousAt (x := (0 : EuclideanSpace ℝ (Fin n)))).tendsto
    have hnorm_tendsto :
        Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (𝓝 0) (𝓝[Set.Icc 0 1] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hnorm0, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one] with y hy
      exact ⟨norm_nonneg y, (by simpa using hy : ‖y‖ < 1).le⟩
    have hq_tendsto :
        Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦
          radialViscousQuot n ε V ‖y‖ - radialViscousQuot n ε V 0) (𝓝 0) (𝓝 0) := by
      simpa using (hq_cont.tendsto.comp hnorm_tendsto).sub_const (radialViscousQuot n ε V 0)
    rw [Asymptotics.isLittleO_iff]
    intro c hc_pos
    filter_upwards [hq_tendsto.eventually (Metric.ball_mem_nhds 0 hc_pos)] with y hy
    have hy_abs : |radialViscousQuot n ε V ‖y‖ - radialViscousQuot n ε V 0| < c := by
      simpa [Real.dist_eq] using hy
    have hsub_y :
        radialViscousQuot n ε V ‖(0 : EuclideanSpace ℝ (Fin n)) + y‖ •
            ((0 : EuclideanSpace ℝ (Fin n)) + y) -
          radialViscousQuot n ε V ‖(0 : EuclideanSpace ℝ (Fin n))‖ •
            (0 : EuclideanSpace ℝ (Fin n)) -
          (radialViscousQuot n ε V 0 •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y =
        (radialViscousQuot n ε V ‖y‖ - radialViscousQuot n ε V 0) • y := by
      simp [sub_smul]
    rw [hsub_y, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hy_abs.le (norm_nonneg y)
  · have hx_lt : ‖x‖ < 1 := by simpa using hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hq_deriv := hasDerivAt_radialViscousQuot hn hε hV_cont ⟨hx_pos, hx_lt⟩
    have hq_fderiv :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ radialViscousQuot n ε V ‖y‖)
          ((rqDeriv n ε V ‖x‖ / ‖x‖) • (‖x‖⁻¹ • innerSL ℝ x)) x :=
      hq_deriv.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx0)
    refine (hq_fderiv.smul (hasFDerivAt_id x)).congr_fderiv ?_
    ext1 v
    simp only [viscousHessianOp, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, id_eq, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_smul_left, smul_smul, smul_eq_mul, inv_eq_one_div]
    congr 1
    congr 1
    have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
    field_simp

/-- Unmixed second partial derivative `u^ε_{x_i x_i}(0) = -V(0) / (n * ε)` at the origin. -/
theorem second_partial_viscousEikonalSol_zero {n : ℕ} {ε : ℝ} {V : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) (i : Fin n) :
    fderiv ℝ (fun x ↦ fderiv ℝ (viscousEikonalSol n ε V) x (EuclideanSpace.single i 1)) 0
      (EuclideanSpace.single i 1) = -V 0 / ((n : ℝ) * ε) := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have hH := hasFDerivAt_gradient_viscousEikonalSol (n := n) hn hε hV_cont hV_bdd
    (Metric.mem_ball_self zero_lt_one)
  have hdir_eq : (fun x ↦ fderiv ℝ (viscousEikonalSol n ε V) x e) =ᶠ[𝓝 0]
      fun x ↦ innerSL ℝ e (∇ (viscousEikonalSol n ε V) x) := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one] with x hx
    have hg := hasGradientAt_viscousEikonalSol hε hV_cont hV_bdd hx
    rw [(hasGradientAt_iff_hasFDerivAt.mp hg).fderiv, toDual_apply_apply, hg.gradient,
      innerSL_apply_apply, real_inner_comm]
  have hdir : HasFDerivAt (fun x ↦ fderiv ℝ (viscousEikonalSol n ε V) x e)
      ((innerSL ℝ e).comp (viscousHessianOp n ε V 0)) 0 :=
    ((innerSL ℝ e).hasFDerivAt.comp 0 hH).congr_of_eventuallyEq hdir_eq
  have he_norm : ⟪e, e⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp [e]
  have hH0 : viscousHessianOp n ε V 0 =
      radialViscousQuot n ε V 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    simp [viscousHessianOp]
  rw [hdir.fderiv, hH0]
  change innerSL ℝ e ((radialViscousQuot n ε V 0 •
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) e) = -V 0 / ((n : ℝ) * ε)
  rw [_root_.smul_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_right,
    he_norm, mul_one, radialViscousQuot_zero hn hε.ne']

/-- Right-hand difference quotient limit for the first partial derivative at the origin:
`lim_{h → 0^+} (u^ε_{x_i}(h e_i) - u^ε_{x_i}(0)) / h = -V(0) / (n * ε)`. -/
theorem tendsto_slope_partial_viscousEikonalSol_zero {n : ℕ} {ε : ℝ} {V : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) (i : Fin n) :
    Tendsto
      (fun h : ℝ ↦
        (fderiv ℝ (viscousEikonalSol n ε V) (h • EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) -
          fderiv ℝ (viscousEikonalSol n ε V) 0 (EuclideanSpace.single i 1)) / h)
      (𝓝[>] 0) (𝓝 (-V 0 / ((n : ℝ) * ε))) := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  have he_inner : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  refine (tendsto_radialViscousDeriv_div_nhdsGT_zero hn hε hV_cont hV_bdd).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
  have hhe_ball : h • e ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [norm_smul, abs_of_pos hh.1, he_norm, hh.2]
  have hg_h := hasGradientAt_viscousEikonalSol hε hV_cont hV_bdd hhe_ball
  have hg_0 := hasGradientAt_viscousEikonalSol (n := n) hε hV_cont hV_bdd
    (Metric.mem_ball_self zero_lt_one)
  have hf_h : fderiv ℝ (viscousEikonalSol n ε V) (h • e) e = radialViscousDeriv n ε V h := by
    rw [(hasGradientAt_iff_hasFDerivAt.mp hg_h).fderiv, toDual_apply_apply]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hh.1, he_norm, mul_one, smul_smul,
      real_inner_smul_left, he_inner, radialViscousDeriv_eq_mul_radialViscousQuot hh.1.le]
    ring
  have hf_0 : fderiv ℝ (viscousEikonalSol n ε V) 0 e = 0 := by
    rw [(hasGradientAt_iff_hasFDerivAt.mp hg_0).fderiv]
    simp
  rw [hf_h, hf_0, sub_zero]

/-- Value of the scaled Laplacian `ε * Δ u^ε(0) = -V(0)` at the origin. -/
theorem laplacian_viscousEikonalSol_zero {n : ℕ} {ε : ℝ} {V : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) :
    ε * Laplacian.laplacian (viscousEikonalSol n ε V) 0 = -V 0 := by
  have hH := hasFDerivAt_gradient_viscousEikonalSol (n := n) hn hε hV_cont hV_bdd
    (Metric.mem_ball_self zero_lt_one)
  have hfderiv_eq : fderiv ℝ (viscousEikonalSol n ε V) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
      fun x ↦ (toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
        (∇ (viscousEikonalSol n ε V) x) := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one] with x hx
    have hg := hasGradientAt_viscousEikonalSol hε hV_cont hV_bdd hx
    rw [(hasGradientAt_iff_hasFDerivAt.mp hg).fderiv, hg.gradient]
    rfl
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (viscousEikonalSol n ε V)) 0 :=
    (((toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.hasFDerivAt.comp 0
      hH).congr_of_eventuallyEq hfderiv_eq).differentiableAt
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff]
  have hsum : (∑ i : Fin n,
      fderiv ℝ (fun y ↦ fderiv ℝ (viscousEikonalSol n ε V) y
        ((EuclideanSpace.basisFun (Fin n) ℝ) i)) 0
        ((EuclideanSpace.basisFun (Fin n) ℝ) i)) =
      ∑ _i : Fin n, (-V 0 / ((n : ℝ) * ε)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [EuclideanSpace.basisFun_apply] using
      second_partial_viscousEikonalSol_zero hn hε hV_cont hV_bdd i
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hε0 : ε ≠ 0 := hε.ne'
  field_simp

/-- Classical satisfaction of the viscous eikonal equation `‖∇ u^ε(0)‖ - V(0) = ε * Δ u^ε(0)` at
the origin. -/
theorem vanishingViscosity_at_zero {n : ℕ} {ε : ℝ} {V : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) :
    ‖∇ (viscousEikonalSol n ε V) 0‖ - V 0 =
      ε * Laplacian.laplacian (viscousEikonalSol n ε V) 0 := by
  rw [gradient_viscousEikonalSol_zero hε hV_cont hV_bdd, norm_zero, zero_sub,
    laplacian_viscousEikonalSol_zero hn hε hV_cont hV_bdd]

/-- `C^2` interior regularity of `viscousEikonalSol` on the open unit ball `B(0, 1)`. -/
theorem contDiffOn_two_viscousEikonalSol {n : ℕ} {ε : ℝ} {V : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) :
    ContDiffOn ℝ 2 (viscousEikonalSol n ε V) (Metric.ball 0 1) := by
  have hq_cont := continuousOn_radialViscousQuot (n := n) hε hV_cont hV_bdd
  have hH_cont :
      ContinuousOn (viscousHessianOp n ε V) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · have hnorm0 : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_norm.continuousAt (x := (0 : EuclideanSpace ℝ (Fin n)))).tendsto
      have hnorm_Icc :
          Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (𝓝 0) (𝓝[Set.Icc 0 1] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hnorm0, ?_⟩
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one] with y hy
        exact ⟨norm_nonneg y, (by simpa using hy : ‖y‖ < 1).le⟩
      have hnorm_Ico :
          Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (𝓝 0) (𝓝[Set.Ico 0 1] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hnorm0, ?_⟩
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one] with y hy
        exact ⟨norm_nonneg y, by simpa using hy⟩
      have hq0_lim : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ radialViscousQuot n ε V ‖y‖) (𝓝 0)
          (𝓝 (radialViscousQuot n ε V 0)) :=
        (hq_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hnorm_Icc
      have hV0_lim : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ V ‖y‖) (𝓝 0) (𝓝 (V 0)) :=
        (hV_cont 0 ⟨le_rfl, zero_lt_one⟩).tendsto.comp hnorm_Ico
      have hrq0 : rqDeriv n ε V 0 = 0 := by
        dsimp [rqDeriv]
        rw [radialViscousQuot_zero hn hε.ne']
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        have hε0 : ε ≠ 0 := hε.ne'
        field_simp
        ring
      have hrq_lim :
          Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ rqDeriv n ε V ‖y‖) (𝓝 0) (𝓝 0) := by
        rw [← hrq0]
        dsimp [rqDeriv]
        exact (tendsto_const_nhds.mul hq0_lim).sub ((hV0_lim.add (hnorm0.mul hq0_lim)).div_const ε)
      have hterm1 : ContinuousAt
          (fun y : EuclideanSpace ℝ (Fin n) ↦
            radialViscousQuot n ε V ‖y‖ •
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 := by
        simpa [ContinuousAt] using
          hq0_lim.smul_const (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      have hterm2 : ContinuousAt
          (fun y : EuclideanSpace ℝ (Fin n) ↦
            rqDeriv n ε V ‖y‖ • (innerSL ℝ (‖y‖⁻¹ • y)).smulRight (‖y‖⁻¹ • y)) 0 := by
        rw [ContinuousAt]
        simp only [norm_zero, inv_zero, map_zero, ContinuousLinearMap.zero_smulRight, smul_zero]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) (by simpa using hrq_lim.abs)
        rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
          Real.norm_eq_abs]
        have hu_le : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
          rcases eq_or_ne y 0 with rfl | hy0
          · simp
          · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
        calc
          |rqDeriv n ε V ‖y‖| * (‖‖y‖⁻¹ • y‖ * ‖‖y‖⁻¹ • y‖)
              ≤ |rqDeriv n ε V ‖y‖| * (1 * 1) := by gcongr
          _ = |rqDeriv n ε V ‖y‖| := by ring
      exact hterm1.add hterm2
    · have hx_lt : ‖x‖ < 1 := by simpa using hx
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hq_at :
          ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ radialViscousQuot n ε V ‖y‖) x :=
        ((hq_cont ‖x‖ ⟨hx_pos.le, hx_lt.le⟩).continuousAt
          (Icc_mem_nhds hx_pos hx_lt)).comp continuous_norm.continuousAt
      have hV_at : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ V ‖y‖) x :=
        ((hV_cont ‖x‖ ⟨hx_pos.le, hx_lt⟩).continuousAt
          (Filter.mem_of_superset (Ioo_mem_nhds hx_pos hx_lt) Set.Ioo_subset_Ico_self)).comp
          continuous_norm.continuousAt
      have hrq_at : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ rqDeriv n ε V ‖y‖) x :=
        (continuousAt_const.mul hq_at).sub
          ((hV_at.add (continuous_norm.continuousAt.mul hq_at)).div_const ε)
      have hu_at : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹ • y) x :=
        (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx0)).smul continuousAt_id
      have hsmulR_op : ∀ u₀ : EuclideanSpace ℝ (Fin n),
          ContinuousAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (innerSL ℝ u).smulRight u) u₀ := by
        intro u₀
        rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
        have hzero : Tendsto
            (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u - u₀‖ * ‖u‖ + ‖u₀‖ * ‖u - u₀‖)
            (𝓝 u₀) (𝓝 0) := by
          have hsub0 : Tendsto (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u - u₀‖) (𝓝 u₀) (𝓝 0) := by
            simpa using
              (((continuous_id.sub (continuous_const (y := u₀))).norm).continuousAt
                (x := u₀)).tendsto
          have hnorm_u : Tendsto (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖) (𝓝 u₀) (𝓝 ‖u₀‖) :=
            (continuous_norm.continuousAt (x := u₀)).tendsto
          simpa using (hsub0.mul hnorm_u).add (tendsto_const_nhds.mul hsub0)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ ?_) hzero
        have hdecomp :
            (innerSL ℝ u).smulRight u - (innerSL ℝ u₀).smulRight u₀ =
              (innerSL ℝ (u - u₀)).smulRight u + (innerSL ℝ u₀).smulRight (u - u₀) := by
          ext1 v
          simp only [_root_.sub_apply, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
            innerSL_apply_apply, inner_sub_left, sub_smul, smul_sub]
          abel
        rw [hdecomp]
        refine (norm_add_le _ _).trans ?_
        rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
          innerSL_apply_norm, innerSL_apply_norm]
      have hsmulR : ContinuousAt
          (fun y : EuclideanSpace ℝ (Fin n) ↦ (innerSL ℝ (‖y‖⁻¹ • y)).smulRight (‖y‖⁻¹ • y)) x :=
        ContinuousAt.comp (g := fun u : EuclideanSpace ℝ (Fin n) ↦ (innerSL ℝ u).smulRight u)
          (hsmulR_op (‖x‖⁻¹ • x)) hu_at
      exact (hq_at.smul continuousAt_const).add (hrq_at.smul hsmulR)
  have hgrad_c1 : ContDiffOn ℝ 1 (∇ (viscousEikonalSol n ε V)) (Metric.ball 0 1) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun x hx ↦ (hasFDerivAt_gradient_viscousEikonalSol hn hε hV_cont hV_bdd
        hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hH_cont.congr fun x hx ↦
      (hasFDerivAt_gradient_viscousEikonalSol hn hε hV_cont hV_bdd hx).fderiv
  have hfderiv_c1 : ContDiffOn ℝ 1 (fderiv ℝ (viscousEikonalSol n ε V)) (Metric.ball 0 1) := by
    have hcle :=
      (toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.contDiff.comp_contDiffOn
        hgrad_c1
    refine hcle.congr fun x hx ↦ ?_
    have hg := hasGradientAt_viscousEikonalSol hε hV_cont hV_bdd hx
    rw [Function.comp_apply, (hasGradientAt_iff_hasFDerivAt.mp hg).fderiv, hg.gradient]
    rfl
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
  exact ⟨fun x hx ↦ (hasGradientAt_viscousEikonalSol hε hV_cont hV_bdd
      hx).differentiableAt.differentiableWithinAt, by simp, hfderiv_c1⟩

/-- Continuity of `viscousEikonalSol` up to the boundary on the closed unit ball `closedBall 0 1`.
-/
theorem continuousOn_viscousEikonalSol_closedBall {n : ℕ} {ε : ℝ} {V : ℝ → ℝ}
    (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) :
    ContinuousOn (viscousEikonalSol n ε V) (Metric.closedBall 0 1) :=
  (continuousOn_radialViscousSol hε hV_cont hV_bdd).comp continuous_norm.continuousOn
    fun x hx ↦ ⟨norm_nonneg x, by simpa using hx⟩

private lemma contDiffOn_two_radialViscousSol_Ioo {n : ℕ} {ε : ℝ} {V : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) :
    ContDiffOn ℝ 2 (radialViscousSol n ε V) (Set.Ioo 0 1) := by
  have hp_c1 : ContDiffOn ℝ 1 (radialViscousDeriv n ε V) (Set.Ioo 0 1) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun r hr ↦ (hasDerivAt_radialViscousDeriv hn hε hV_cont
        hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    have hc_rhs : ContinuousOn
        (fun r : ℝ ↦ -((((n : ℝ) - 1) / r + 1 / ε) * radialViscousDeriv n ε V r) - V r / ε)
        (Set.Ioo 0 1) := by
      have hp_Ioo := (continuousOn_radialViscousDeriv (n := n) hε hV_cont hV_bdd).mono
        Set.Ioo_subset_Icc_self
      have hV_Ioo := hV_cont.mono Set.Ioo_subset_Ico_self
      have hdiv_r : ContinuousOn (fun r : ℝ ↦ ((n : ℝ) - 1) / r) (Set.Ioo 0 1) :=
        continuousOn_const.div continuousOn_id fun r hr ↦ hr.1.ne'
      exact (((hdiv_r.add continuousOn_const).mul hp_Ioo).neg).sub (hV_Ioo.div_const ε)
    exact hc_rhs.congr fun r hr ↦ (hasDerivAt_radialViscousDeriv hn hε hV_cont hr).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun r hr ↦ (hasDerivAt_radialViscousSol hε hV_cont hV_bdd
      hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hp_c1.congr fun r hr ↦ (hasDerivAt_radialViscousSol hε hV_cont hV_bdd hr).deriv

/-- Classical solution verification for `viscousEikonalSol` on the unit ball: `u^ε` is `C^2` on
`B(0, 1)`, continuous on `closedBall 0 1`, satisfies `‖∇ u^ε(x)‖ - V ‖x‖ = ε * Δ u^ε(x)` pointwise
in `B(0, 1)`, and vanishes on `∂B(0, 1)`. -/
theorem viscousEikonalSol_solves_vanishingViscosity {n : ℕ} {ε : ℝ} {V : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M)
    (hV_nonneg : ∀ s ∈ Set.Ico 0 1, 0 ≤ V s) :
    ContDiffOn ℝ 2 (viscousEikonalSol n ε V) (Metric.ball 0 1) ∧
      ContinuousOn (viscousEikonalSol n ε V) (Metric.closedBall 0 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖∇ (viscousEikonalSol n ε V) x‖ - V ‖x‖ =
          ε * Laplacian.laplacian (viscousEikonalSol n ε V) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        viscousEikonalSol n ε V x = 0) := by
  refine ⟨contDiffOn_two_viscousEikonalSol hn hε hV_cont hV_bdd,
    continuousOn_viscousEikonalSol_closedBall hε hV_cont hV_bdd,
    fun x hx ↦ ?_, fun x hx ↦ viscousEikonalSol_eq_zero_of_mem_sphere hx⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using vanishingViscosity_at_zero hn hε hV_cont hV_bdd
  · have hx_lt : ‖x‖ < 1 := by simpa using hx
    have hx_Ioo : ‖x‖ ∈ Set.Ioo 0 1 := ⟨norm_pos_iff.mpr hx0, hx_lt⟩
    have hF : ContDiffAt ℝ 2 (radialViscousSol n ε V) ‖x‖ :=
      (contDiffOn_two_radialViscousSol_Ioo hn hε hV_cont hV_bdd ‖x‖ hx_Ioo).contDiffAt
        (Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2)
    have hlap := hF.laplacian_comp_norm hx0
    rw [finrank_euclideanSpace_fin] at hlap
    have hgrad_norm : ‖∇ (viscousEikonalSol n ε V) x‖ = |deriv (radialViscousSol n ε V) ‖x‖| := by
      rw [gradient_viscousEikonalSol_eq hε hV_cont hV_bdd hx, norm_smul, Real.norm_eq_abs,
        (hasDerivAt_radialViscousSol hε hV_cont hV_bdd hx_Ioo).deriv,
        radialViscousDeriv_eq_mul_radialViscousQuot hx_Ioo.1.le, abs_mul,
        abs_of_pos hx_Ioo.1, mul_comm]
    have hit2 : deriv (deriv (radialViscousSol n ε V)) ‖x‖ =
        iteratedDeriv 2 (radialViscousSol n ε V) ‖x‖ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hgrad_norm, ode_radialViscousSol hn hε hV_cont hV_bdd hV_nonneg hx_Ioo]
    change _ = ε * (Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ radialViscousSol n ε V ‖y‖) x)
    rw [hlap, hit2]
    ring

/-- Classical solution verification for `viscousEikonalSol` on `B(0, 1)` when `V : [0, 1) → [0, ∞)`
is nonnegative and `K`-Lipschitz on `[0, 1)`. -/
theorem viscousEikonalSol_solves_vanishingViscosity_of_lipschitzOnWith
    {n : ℕ} {ε : ℝ} {K : NNReal} {V : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV_lip : LipschitzOnWith K V (Set.Ico 0 1))
    (hV_nonneg : ∀ r ∈ Set.Ico 0 1, 0 ≤ V r) :
    ContDiffOn ℝ 2 (viscousEikonalSol n ε V) (Metric.ball 0 1) ∧
      ContinuousOn (viscousEikonalSol n ε V) (Metric.closedBall 0 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖∇ (viscousEikonalSol n ε V) x‖ - V ‖x‖ =
          ε * Laplacian.laplacian (viscousEikonalSol n ε V) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        viscousEikonalSol n ε V x = 0) := by
  obtain ⟨hc, hb⟩ := continuousOn_and_bdd_of_lipschitzOnWith_Ico hV_lip
  exact viscousEikonalSol_solves_vanishingViscosity hn hε hc ⟨|V 0| + K, hb⟩ hV_nonneg

/-! ### Canonical radial symmetry and spatial Lipschitz bridges -/

/-- Any composition `x ↦ g ‖x‖` on `EuclideanSpace ℝ (Fin n)` is radially symmetric in the sense
of `TauCeti.PDE.IsRadiallySymmetricProfile`. -/
theorem isRadiallySymmetricProfile_comp_norm (n : ℕ) (g : ℝ → ℝ) :
    TauCeti.PDE.IsRadiallySymmetricProfile (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) := by
  intro _ _ hxy
  dsimp only
  rw [hxy]

/-- Radial symmetry of `viscousEikonalSol` expressed via `TauCeti.PDE.IsRadiallySymmetricProfile`.
-/
theorem isRadiallySymmetricProfile_viscousEikonalSol (n : ℕ) (ε : ℝ) (V : ℝ → ℝ) :
    TauCeti.PDE.IsRadiallySymmetricProfile (viscousEikonalSol n ε V) := by
  intro _ _ hxy
  exact viscousEikonalSol_of_norm_eq hxy

/-- Radial symmetry of `limitEikonalSol` expressed via `TauCeti.PDE.IsRadiallySymmetricProfile`. -/
theorem isRadiallySymmetricProfile_limitEikonalSol (n : ℕ) (V : ℝ → ℝ) :
    TauCeti.PDE.IsRadiallySymmetricProfile (limitEikonalSol n V) := by
  intro _ _ hxy
  exact limitEikonalSol_of_norm_eq hxy

/-- If `V : ℝ → ℝ` is `K`-Lipschitz on `[0, 1)`, then the radial potential `x ↦ V ‖x‖` is
`K`-Lipschitz on the open unit ball `B(0, 1)`. -/
theorem lipschitzOnWith_comp_norm_of_lipschitzOnWith_Ico {n : ℕ} {K : NNReal} {V : ℝ → ℝ}
    (hV : LipschitzOnWith K V (Set.Ico 0 1)) :
    LipschitzOnWith K (fun x : EuclideanSpace ℝ (Fin n) ↦ V ‖x‖) (Metric.ball 0 1) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
  have hx' : ‖x‖ ∈ Set.Ico (0 : ℝ) 1 := ⟨norm_nonneg x, by simpa using hx⟩
  have hy' : ‖y‖ ∈ Set.Ico (0 : ℝ) 1 := ⟨norm_nonneg y, by simpa using hy⟩
  calc
    dist (V ‖x‖) (V ‖y‖) ≤ (K : ℝ) * dist ‖x‖ ‖y‖ := hV.dist_le_mul ‖x‖ hx' ‖y‖ hy'
    _ ≤ (K : ℝ) * dist x y := by
      gcongr
      rw [Real.dist_eq, dist_eq_norm]
      exact abs_norm_sub_norm_le x y

/-! ### Integrating-factor general solution and uniqueness -/

/-- Integrating-factor general solution on `(0, 1)` for the first-order radial ODE
`p'(r) + ((n - 1) / r + 1 / ε) * p(r) = -V(r) / ε`: any differentiable solution on `(0, 1)` differs
from `radialViscousDeriv n ε V` by a constant multiple of `r ^ (-(n - 1)) * exp (-r / ε)`. -/
theorem eq_radialViscousDeriv_add_const_of_ode {n : ℕ} {ε : ℝ} {V p : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hp_diff : DifferentiableOn ℝ p (Set.Ioo 0 1))
    (hp_ode : ∀ r ∈ Set.Ioo 0 1,
      deriv p r + (((n : ℝ) - 1) / r + 1 / ε) * p r = -V r / ε) :
    ∃ C : ℝ, ∀ r ∈ Set.Ioo 0 1,
      p r = radialViscousDeriv n ε V r + C * (r ^ (n - 1))⁻¹ * Real.exp (-r / ε) := by
  set m : ℕ := n - 1
  have hm_cast : (m : ℝ) = (n : ℝ) - 1 := Nat.cast_pred hn
  let μ : ℝ → ℝ := fun r ↦ r ^ m * Real.exp (r / ε)
  let h : ℝ → ℝ := fun r ↦ μ r * (p r - radialViscousDeriv n ε V r)
  have hh_deriv : ∀ r ∈ Set.Ioo 0 1, HasDerivAt h 0 r := by
    intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have hε0 : ε ≠ 0 := hε.ne'
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ m) (((m : ℝ) / r) * r ^ m) r := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · simp only [hm0, pow_zero, Nat.cast_zero, zero_div, zero_mul]
        exact hasDerivAt_const r 1
      · refine (hasDerivAt_pow m r).congr_deriv ?_
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        rw [hk]
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        field_simp
        ring
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x / ε)) ((1 / ε) * Real.exp (r / ε)) r :=
      ((hasDerivAt_id r).div_const ε).exp.congr_deriv (by simp [id_eq]; ring)
    have hμ : HasDerivAt μ (((m : ℝ) / r + 1 / ε) * μ r) r :=
      (hpow.mul hexp).congr_deriv (by dsimp [μ]; ring)
    have hp_at : HasDerivAt p (deriv p r) r :=
      ((hp_diff r hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)).hasDerivAt
    have hpε_at := hasDerivAt_radialViscousDeriv hn hε hV_cont hr
    have hdiff :
        HasDerivAt (fun x ↦ p x - radialViscousDeriv n ε V x)
          (deriv p r - (-((((n : ℝ) - 1) / r + 1 / ε) * radialViscousDeriv n ε V r) -
            V r / ε)) r :=
      hp_at.sub hpε_at
    refine (hμ.mul hdiff).congr_deriv ?_
    have hode_r := hp_ode r hr
    calc
      ((m : ℝ) / r + 1 / ε) * μ r * (p r - radialViscousDeriv n ε V r) +
          μ r * (deriv p r - (-((((n : ℝ) - 1) / r + 1 / ε) * radialViscousDeriv n ε V r) -
            V r / ε))
          = μ r * (deriv p r + (((n : ℝ) - 1) / r + 1 / ε) * p r + V r / ε) := by
              rw [hm_cast]
              ring
      _ = μ r * (-V r / ε + V r / ε) := by rw [hode_r]
      _ = 0 := by ring
  obtain ⟨C, hC⟩ :=
    isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr ↦ (hh_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hh_deriv r hr).deriv)
  refine ⟨C, fun r hr ↦ ?_⟩
  have hhr : r ^ m * Real.exp (r / ε) * (p r - radialViscousDeriv n ε V r) = C := hC r hr
  have hr_pow : r ^ m ≠ 0 := pow_ne_zero m hr.1.ne'
  have hexp_mul : Real.exp (-r / ε) * Real.exp (r / ε) = 1 := by
    rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  have hsol : p r - radialViscousDeriv n ε V r = C * (r ^ m)⁻¹ * Real.exp (-r / ε) := by
    calc
      p r - radialViscousDeriv n ε V r
          = ((r ^ m)⁻¹ * r ^ m) * (Real.exp (-r / ε) * Real.exp (r / ε)) *
              (p r - radialViscousDeriv n ε V r) := by
            rw [inv_mul_cancel₀ hr_pow, hexp_mul, one_mul, one_mul]
      _ = (r ^ m * Real.exp (r / ε) * (p r - radialViscousDeriv n ε V r)) *
            (r ^ m)⁻¹ * Real.exp (-r / ε) := by ring
      _ = C * (r ^ m)⁻¹ * Real.exp (-r / ε) := by rw [hhr]
  linarith

private lemma tendsto_radialViscousDeriv_nhdsGT_zero_of_continuousOn {n : ℕ} {ε : ℝ} {V : ℝ → ℝ}
    (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1)) :
    Tendsto (radialViscousDeriv n ε V) (𝓝[>] 0) (𝓝 0) := by
  have hsub_half : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Ico 0 1 :=
    Set.Icc_subset_Ico_right (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hV_cont.mono hsub_half)
  set B : ℝ := max M 0
  have hbound : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ‖radialViscousDeriv n ε V r‖ ≤ (1 / ε) * B * r := by
    intro r hr
    rw [Real.norm_eq_abs, radialViscousDeriv_def, abs_mul, abs_neg,
      abs_of_pos (one_div_pos.mpr hε)]
    have hae : ∀ t ∈ Ι (0 : ℝ) r,
        ‖(t / r) ^ (n - 1) * Real.exp ((t - r) / ε) * V t‖ ≤ B := by
      intro t ht
      rw [uIoc_of_le hr.1.le] at ht
      have htr1 : |(t / r) ^ (n - 1)| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg (div_nonneg ht.1.le hr.1.le) _)]
        exact pow_le_one₀ (div_nonneg ht.1.le hr.1.le) ((div_le_one hr.1).mpr ht.2)
      have hexp1 : Real.exp ((t - r) / ε) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hε.le)
      have hVt : |V t| ≤ B := by
        have ht_half : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2.trans hr.2.le⟩
        simpa only [Real.norm_eq_abs] using (hM t ht_half).trans (le_max_left M 0)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        |(t / r) ^ (n - 1)| * Real.exp ((t - r) / ε) * |V t|
            ≤ 1 * 1 * B := by gcongr
        _ = B := by ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hae
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.1.le), sub_zero] at hint_le
    calc
      1 / ε * |∫ t in (0 : ℝ)..r, (t / r) ^ (n - 1) * Real.exp ((t - r) / ε) * V t|
          ≤ 1 / ε * (B * r) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (1 / ε) * B * r := by ring
  have hlim_rhs : Tendsto (fun r : ℝ ↦ (1 / ε) * B * r) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ (1 / ε) * B * r) (𝓝 0) (𝓝 ((1 / ε) * B * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_rhs
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
  exact hbound r hr

/-- Uniqueness on `(0, 1)` for the radial viscous derivative ODE: if `p` satisfies
`p'(r) + ((n - 1) / r + 1 / ε) * p(r) = -V(r) / ε` on `(0, 1)` and `lim_{r → 0^+} p(r) = 0`, then
`p` coincides with `radialViscousDeriv n ε V` on `(0, 1)`. -/
theorem eq_radialViscousDeriv_of_ode_of_tendsto_zero {n : ℕ} {ε : ℝ} {V p : ℝ → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hp_diff : DifferentiableOn ℝ p (Set.Ioo 0 1))
    (hp_ode : ∀ r ∈ Set.Ioo 0 1,
      deriv p r + (((n : ℝ) - 1) / r + 1 / ε) * p r = -V r / ε)
    (hp_zero : Tendsto p (𝓝[>] 0) (𝓝 0)) :
    ∀ r ∈ Set.Ioo 0 1, p r = radialViscousDeriv n ε V r := by
  obtain ⟨C, hC⟩ := eq_radialViscousDeriv_add_const_of_ode hn hε hV_cont hp_diff hp_ode
  set m : ℕ := n - 1
  let h : ℝ → ℝ := fun r ↦ r ^ m * Real.exp (r / ε) * (p r - radialViscousDeriv n ε V r)
  have hh_zero : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun r : ℝ ↦ r ^ m) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ m)) :=
      ((continuous_pow m).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hexp : Tendsto (fun r : ℝ ↦ Real.exp (r / ε)) (𝓝[>] 0) (𝓝 (Real.exp ((0 : ℝ) / ε))) :=
      ((Real.continuous_exp.comp (continuous_id.div_const ε)).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hpε_zero := tendsto_radialViscousDeriv_nhdsGT_zero_of_continuousOn (n := n) hε hV_cont
    simpa [h] using (hpow.mul hexp).mul (hp_zero.sub hpε_zero)
  have hh_const : Tendsto h (𝓝[>] 0) (𝓝 C) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hr_pow : r ^ m ≠ 0 := pow_ne_zero m hr.1.ne'
    have hexp_mul : Real.exp (r / ε) * Real.exp (-r / ε) = 1 := by
      rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
    dsimp [h]
    rw [hC r hr]
    calc
      C = C * (r ^ m * (r ^ m)⁻¹) * (Real.exp (r / ε) * Real.exp (-r / ε)) := by
            rw [mul_inv_cancel₀ hr_pow, hexp_mul, mul_one, mul_one]
      _ = r ^ m * Real.exp (r / ε) *
            (radialViscousDeriv n ε V r + C * (r ^ m)⁻¹ * Real.exp (-r / ε) -
              radialViscousDeriv n ε V r) := by ring
  have hC0 : C = 0 := tendsto_nhds_unique hh_const hh_zero
  intro r hr
  rw [hC r hr, hC0, zero_mul, zero_mul, add_zero]

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness for the classical viscous eikonal Dirichlet problem in dimension `n = 3`
with viscosity `ε = 1 / 2` and constant potential `V ≡ 1`, together with strict negativity of the
radial derivative `p^{1/2}(1 / 2) < 0`. -/
theorem witness_viscousEikonalSol_const_one :
    ContDiffOn ℝ 2 (viscousEikonalSol 3 (1 / 2) (fun _ ↦ 1)) (Metric.ball 0 1) ∧
      ContinuousOn (viscousEikonalSol 3 (1 / 2) (fun _ ↦ 1)) (Metric.closedBall 0 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖∇ (viscousEikonalSol 3 (1 / 2) (fun _ ↦ 1)) x‖ - 1 =
          (1 / 2 : ℝ) * Laplacian.laplacian (viscousEikonalSol 3 (1 / 2) (fun _ ↦ 1)) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        viscousEikonalSol 3 (1 / 2) (fun _ ↦ 1) x = 0) ∧
      radialViscousDeriv 3 (1 / 2) (fun _ ↦ 1) (1 / 2) < 0 := by
  obtain ⟨hc2, hcont, hpde, hbc⟩ :=
    viscousEikonalSol_solves_vanishingViscosity (n := 3) (ε := 1 / 2) (V := fun _ ↦ 1)
      (by norm_num) (by norm_num) continuousOn_const ⟨1, fun _ _ ↦ by norm_num⟩
      (fun _ _ ↦ by norm_num)
  refine ⟨hc2, hcont, hpde, hbc, ?_⟩
  rw [radialViscousDeriv_def]
  have hint_pos :
      0 < ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        (t / (1 / 2 : ℝ)) ^ (3 - 1) * Real.exp ((t - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) * 1 := by
    refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ⟨1 / 4, by norm_num, by positivity⟩
    · exact (((continuous_id.div_const (1 / 2 : ℝ)).pow (3 - 1)).mul
        (Real.continuous_exp.comp
          ((continuous_id.sub continuous_const).div_const (1 / 2 : ℝ)))).mul
        continuous_const |>.continuousOn
    · intro t ht
      have ht0 : 0 ≤ t := ht.1.le
      positivity
  linarith

end Papers.arxiv_2508_13230
