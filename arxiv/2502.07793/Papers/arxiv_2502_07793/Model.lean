module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Oleksandr Bobrovnikov, Noah
   Palmer, Daniel Abramowicz, Efim Pelinovsky, "Separation of the initial conditions in the
   inverse problem for 1D non-linear tsunami wave run-up theory", arXiv:2502.07793,
   https://arxiv.org/abs/2502.07793. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Parabolic-Bay Shallow Water Equations and Carrier–Greenspan Transformation

Formalizes Section 2, the Carrier–Greenspan hodograph linearization and wave
equation reduction of Section 3, and the Jacobian invertibility formulas of
Section 6 of Alexei Rybkin, Oleksandr Bobrovnikov, Noah Palmer, Daniel
Abramowicz, and Efim Pelinovsky, *Separation of the initial conditions in the inverse problem for
1D non-linear tsunami wave run-up theory* (`arXiv:2502.07793`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_07793.parabolicBayBathymetry`,
  `Papers.arxiv_2502_07793.unperturbedDepth`,
  `Papers.arxiv_2502_07793.totalWaterDepth`: parabolic-bay bathymetry
  `z(x, y) = -x + |y| ^ m`, unperturbed channel depth `h(x) = x`, and total depth `x + η(x, t)`.
* `Papers.arxiv_2502_07793.baySlopeRatio`, `Papers.arxiv_2502_07793.bayFreq`:
  dimensionless bay coefficient `m / (m + 1)` and frequency `ω = √(m / (m + 1))`.
* `Papers.arxiv_2502_07793.SatisfiesShallowWaterAt`,
  `Papers.arxiv_2502_07793.SatisfiesShallowWaterOn`,
  `Papers.arxiv_2502_07793.SatisfiesInitialConditionsOn`,
  `Papers.arxiv_2502_07793.dimToDimensionless`,
  `Papers.arxiv_2502_07793.dimensionlessToDim`,
  `Papers.arxiv_2502_07793.SatisfiesDimensionalShallowWaterAt`,
  `Papers.arxiv_2502_07793.satisfiesDimensionalShallowWaterAt_iff`:
  1D non-linear Saint-Venant shallow water equations, physical initial conditions, and exact
  equivalence with the dimensional system under characteristic scaling.
* `Papers.arxiv_2502_07793.cgtForward`, `Papers.arxiv_2502_07793.cgtInverse`,
  `Papers.arxiv_2502_07793.psiFromPhys`, `Papers.arxiv_2502_07793.etaFromHodograph`,
  `Papers.arxiv_2502_07793.cgtForwardJacobian`,
  `Papers.arxiv_2502_07793.cgtInverseJacobian`:
  forward and inverse Carrier–Greenspan hodograph transformations and their Jacobians.
* `Papers.arxiv_2502_07793.SatisfiesHodographSystemAt`,
  `Papers.arxiv_2502_07793.SatisfiesHodographSystemOn`,
  `Papers.arxiv_2502_07793.SatisfiesHodographWaveAt`,
  `Papers.arxiv_2502_07793.satisfiesHodographWaveAt_of_hodographSystem`,
  `Papers.arxiv_2502_07793.cgtForwardJacobian_mul_cgtInverseJacobian_eq_one`,
  `Papers.arxiv_2502_07793.cgtInverseJacobian_eq_of_hodograph`,
  `Papers.arxiv_2502_07793.cgtInverseJacobian_pos_of_shoreline_ne_zero`,
  `Papers.arxiv_2502_07793.one_add_deriv_tau_ne_zero_of_cgtInverseJacobian_pos`,
  `Papers.arxiv_2502_07793.satisfiesShallowWaterAt_iff_satisfiesHodographSystemAt`:
  linearization of the shallow water system into the linear hyperbolic hodograph system,
  second-order wave equation reduction, and Jacobian invertibility formulas.

## Source correspondence

* Section 2, Figure 1 (`bath_xOz.tex`), `\eqref{SWE}`, `\eqref{eq:dim}`,
  `\eqref{phys_ic}`: `parabolicBayBathymetry`, `unperturbedDepth`, `totalWaterDepth`,
  `SatisfiesShallowWaterAt`, `SatisfiesDimensionalShallowWaterAt`,
  `satisfiesDimensionalShallowWaterAt_iff`, `SatisfiesInitialConditionsOn`.
* Section 3, `\eqref{CG}`, `\eqref{eq:hyp}`, `\eqref{eq:wave}`:
  `cgtForward`, `cgtInverse`, `psiFromPhys`, `etaFromHodograph`,
  `totalWaterDepth_zero_iff_cgtForward_fst_zero`, `SatisfiesHodographSystemAt`,
  `SatisfiesHodographWaveAt`, `satisfiesHodographWaveAt_of_hodographSystem`,
  `satisfiesShallowWaterAt_iff_satisfiesHodographSystemAt`.
* Section 6: `cgtForwardJacobian`, `cgtInverseJacobian`,
  `cgtForwardJacobian_mul_cgtInverseJacobian_eq_one`, `cgtInverseJacobian_eq_of_hodograph`,
  `cgtInverseJacobian_pos_of_shoreline_ne_zero`,
  `one_add_deriv_tau_ne_zero_of_cgtInverseJacobian_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_07793

open scoped ContDiff Topology

section BathymetryAndSWE

/-- Parabolic bay bathymetry `z(x, y) = -x + |y| ^ m` in dimensionless coordinates. -/
noncomputable def parabolicBayBathymetry (m x y : ℝ) : ℝ := -x + |y| ^ m

theorem parabolicBayBathymetry_def (m x y : ℝ) :
    parabolicBayBathymetry m x y = -x + |y| ^ m := rfl

/-- Unperturbed water depth `h(x) = x` along the bay centerline. -/
def unperturbedDepth (x : ℝ) : ℝ := x

theorem unperturbedDepth_def (x : ℝ) : unperturbedDepth x = x := rfl

/-- Total perturbed water depth `H(x, t) = h(x) + η(x, t)`. -/
def totalWaterDepth (η : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := unperturbedDepth x + η x t

theorem totalWaterDepth_def (η : ℝ → ℝ → ℝ) (x t : ℝ) :
    totalWaterDepth η x t = unperturbedDepth x + η x t := rfl

@[simp, grind =]
theorem totalWaterDepth_eq (η : ℝ → ℝ → ℝ) (x t : ℝ) :
    totalWaterDepth η x t = x + η x t := rfl

@[simp, grind =]
theorem parabolicBayBathymetry_neg_y (m x y : ℝ) :
    parabolicBayBathymetry m x (-y) = parabolicBayBathymetry m x y := by
  simp [parabolicBayBathymetry_def, abs_neg]

@[simp]
theorem parabolicBayBathymetry_zero_y {m : ℝ} (hm : 0 < m) (x : ℝ) :
    parabolicBayBathymetry m x 0 = -x := by
  simp [parabolicBayBathymetry_def, Real.zero_rpow hm.ne']

/-- Dimensionless bay-shape coefficient `m / (m + 1)`. -/
noncomputable def baySlopeRatio (m : ℝ) : ℝ := m / (m + 1)

theorem baySlopeRatio_def (m : ℝ) : baySlopeRatio m = m / (m + 1) := rfl

/-- Characteristic bay frequency `ω = √(m / (m + 1))`. -/
noncomputable def bayFreq (m : ℝ) : ℝ := Real.sqrt (m / (m + 1))

theorem bayFreq_def (m : ℝ) : bayFreq m = Real.sqrt (m / (m + 1)) := rfl

/-- Positivity of the bay-shape coefficient `m / (m + 1)` for `m > 0`. -/
theorem baySlopeRatio_pos {m : ℝ} (hm : 0 < m) : 0 < baySlopeRatio m := by
  rw [baySlopeRatio_def]
  positivity

/-- Positivity of the characteristic bay frequency `ω = √(m / (m + 1))` for `m > 0`. -/
theorem bayFreq_pos {m : ℝ} (hm : 0 < m) : 0 < bayFreq m := by
  rw [bayFreq_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Square of the characteristic bay frequency `ω² = m / (m + 1)` for `m > 0`. -/
@[simp]
theorem bayFreq_sq {m : ℝ} (hm : 0 < m) : bayFreq m ^ 2 = m / (m + 1) := by
  rw [bayFreq_def, Real.sq_sqrt (by positivity)]

/-- Pointwise 1D non-linear Saint-Venant shallow water equations in dimensionless variables for a
parabolic bay with exponent `m`. -/
def SatisfiesShallowWaterAt (m : ℝ) (η u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  deriv (fun t' ↦ η x t') t + u x t * deriv (fun x' ↦ x' + η x' t) x +
      (m / (m + 1)) * (x + η x t) * deriv (fun x' ↦ u x' t) x = 0 ∧
    deriv (fun t' ↦ u x t') t + u x t * deriv (fun x' ↦ u x' t) x +
      deriv (fun x' ↦ η x' t) x = 0

theorem satisfiesShallowWaterAt_def (m : ℝ) (η u : ℝ → ℝ → ℝ) (x t : ℝ) :
    SatisfiesShallowWaterAt m η u x t ↔
      deriv (fun t' ↦ η x t') t + u x t * deriv (fun x' ↦ x' + η x' t) x +
          (m / (m + 1)) * (x + η x t) * deriv (fun x' ↦ u x' t) x = 0 ∧
        deriv (fun t' ↦ u x t') t + u x t * deriv (fun x' ↦ u x' t) x +
          deriv (fun x' ↦ η x' t) x = 0 := Iff.rfl

/-- Satisfaction of the 1D non-linear Saint-Venant shallow water equations on a spacetime set
`Ω`. -/
def SatisfiesShallowWaterOn (m : ℝ) (η u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, SatisfiesShallowWaterAt m η u p.1 p.2

theorem satisfiesShallowWaterOn_def (m : ℝ) (η u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    SatisfiesShallowWaterOn m η u Ω ↔
      ∀ p ∈ Ω, SatisfiesShallowWaterAt m η u p.1 p.2 := Iff.rfl

/-- Physical initial conditions `u(x, 0) = u₀(x)` and `η(x, 0) = η₀(x)` on a spatial set `S`. -/
def SatisfiesInitialConditionsOn (η u : ℝ → ℝ → ℝ) (η₀ u₀ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, u x 0 = u₀ x ∧ η x 0 = η₀ x

theorem satisfiesInitialConditionsOn_def (η u : ℝ → ℝ → ℝ) (η₀ u₀ : ℝ → ℝ) (S : Set ℝ) :
    SatisfiesInitialConditionsOn η u η₀ u₀ S ↔ ∀ x ∈ S, u x 0 = u₀ x ∧ η x 0 = η₀ x := Iff.rfl

/-- Map from dimensional spacetime coordinates `(xd, td)` to dimensionless coordinates `(x, t)`
with characteristic wave height `H₀`, bathymetry slope `α`, and gravity `g`. -/
noncomputable def dimToDimensionless (H₀ α g : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((α / H₀) * p.1, α * Real.sqrt (g / H₀) * p.2)

/-- Map from dimensionless spacetime coordinates `(x, t)` to dimensional coordinates `(xd, td)`
with characteristic wave height `H₀`, bathymetry slope `α`, and gravity `g`. -/
noncomputable def dimensionlessToDim (H₀ α g : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((H₀ / α) * p.1, Real.sqrt (H₀ / g) * (p.2 / α))

/-- Right-inverse property of `dimensionlessToDim` with respect to `dimToDimensionless`. -/
@[simp]
theorem dimToDimensionless_dimensionlessToDim {H₀ α g : ℝ} (hH₀ : 0 < H₀) (hα : 0 < α)
    (hg : 0 < g) (p : ℝ × ℝ) :
    dimToDimensionless H₀ α g (dimensionlessToDim H₀ α g p) = p := by
  ext <;> dsimp [dimToDimensionless, dimensionlessToDim]
  · field_simp [hH₀.ne', hα.ne']
  · have hsqrt : Real.sqrt (g / H₀) * Real.sqrt (H₀ / g) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have hmul : g / H₀ * (H₀ / g) = 1 := by field_simp [hH₀.ne', hg.ne']
      rw [hmul, Real.sqrt_one]
    calc
      α * Real.sqrt (g / H₀) * (Real.sqrt (H₀ / g) * (p.2 / α))
          = (α / α) * (Real.sqrt (g / H₀) * Real.sqrt (H₀ / g)) * p.2 := by ring
      _ = 1 * 1 * p.2 := by rw [div_self hα.ne', hsqrt]
      _ = p.2 := by ring

/-- Left-inverse property of `dimensionlessToDim` with respect to `dimToDimensionless`. -/
@[simp]
theorem dimensionlessToDim_dimToDimensionless {H₀ α g : ℝ} (hH₀ : 0 < H₀) (hα : 0 < α)
    (hg : 0 < g) (p : ℝ × ℝ) :
    dimensionlessToDim H₀ α g (dimToDimensionless H₀ α g p) = p := by
  ext <;> dsimp [dimToDimensionless, dimensionlessToDim]
  · field_simp [hH₀.ne', hα.ne']
  · have hsqrt : Real.sqrt (H₀ / g) * Real.sqrt (g / H₀) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have hmul : H₀ / g * (g / H₀) = 1 := by field_simp [hH₀.ne', hg.ne']
      rw [hmul, Real.sqrt_one]
    calc
      Real.sqrt (H₀ / g) * (α * Real.sqrt (g / H₀) * p.2 / α)
          = (α / α) * (Real.sqrt (H₀ / g) * Real.sqrt (g / H₀)) * p.2 := by ring
      _ = 1 * 1 * p.2 := by rw [div_self hα.ne', hsqrt]
      _ = p.2 := by ring

/-- Pointwise dimensional 1D shallow water equations in variables `(xd, td)` for bathymetry
slope `α`, gravity `g`, and bay exponent `m`. -/
def SatisfiesDimensionalShallowWaterAt (m α g : ℝ) (ηd ud : ℝ → ℝ → ℝ) (xd td : ℝ) : Prop :=
  deriv (fun t' ↦ ηd xd t') td + ud xd td * deriv (fun x' ↦ α * x' + ηd x' td) xd +
      (m / (m + 1)) * (α * xd + ηd xd td) * deriv (fun x' ↦ ud x' td) xd = 0 ∧
    deriv (fun t' ↦ ud xd t') td + ud xd td * deriv (fun x' ↦ ud x' td) xd +
      g * deriv (fun x' ↦ ηd x' td) xd = 0

theorem satisfiesDimensionalShallowWaterAt_def
    (m α g : ℝ) (ηd ud : ℝ → ℝ → ℝ) (xd td : ℝ) :
    SatisfiesDimensionalShallowWaterAt m α g ηd ud xd td ↔
      deriv (fun t' ↦ ηd xd t') td + ud xd td * deriv (fun x' ↦ α * x' + ηd x' td) xd +
          (m / (m + 1)) * (α * xd + ηd xd td) * deriv (fun x' ↦ ud x' td) xd = 0 ∧
        deriv (fun t' ↦ ud xd t') td + ud xd td * deriv (fun x' ↦ ud x' td) xd +
          g * deriv (fun x' ↦ ηd x' td) xd = 0 := Iff.rfl

/-- Exact dimensional-to-dimensionless equivalence for the 1D Saint-Venant shallow water
equations. -/
theorem satisfiesDimensionalShallowWaterAt_iff
    {m H₀ α g : ℝ} (hH₀ : 0 < H₀) (hα : 0 < α) (hg : 0 < g)
    {η u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hηx : DifferentiableAt ℝ (fun x' ↦ η x' t) x)
    (hηt : DifferentiableAt ℝ (fun t' ↦ η x t') t)
    (hux : DifferentiableAt ℝ (fun x' ↦ u x' t) x)
    (hut : DifferentiableAt ℝ (fun t' ↦ u x t') t) :
    SatisfiesDimensionalShallowWaterAt m α g
        (fun xd td ↦
          H₀ * η ((dimToDimensionless H₀ α g (xd, td)).1)
            ((dimToDimensionless H₀ α g (xd, td)).2))
        (fun xd td ↦
          Real.sqrt (H₀ * g) * u ((dimToDimensionless H₀ α g (xd, td)).1)
            ((dimToDimensionless H₀ α g (xd, td)).2))
        ((dimensionlessToDim H₀ α g (x, t)).1)
        ((dimensionlessToDim H₀ α g (x, t)).2) ↔
      SatisfiesShallowWaterAt m η u x t := by
  let ηd : ℝ → ℝ → ℝ := fun xd td ↦
    H₀ * η ((dimToDimensionless H₀ α g (xd, td)).1) ((dimToDimensionless H₀ α g (xd, td)).2)
  let ud : ℝ → ℝ → ℝ := fun xd td ↦
    Real.sqrt (H₀ * g) *
      u ((dimToDimensionless H₀ α g (xd, td)).1) ((dimToDimensionless H₀ α g (xd, td)).2)
  change SatisfiesDimensionalShallowWaterAt m α g ηd ud
    ((dimensionlessToDim H₀ α g (x, t)).1) ((dimensionlessToDim H₀ α g (x, t)).2) ↔ _
  let xd := (dimensionlessToDim H₀ α g (x, t)).1
  let td := (dimensionlessToDim H₀ α g (x, t)).2
  have hx_eq : α / H₀ * xd = x := by
    dsimp [xd, dimensionlessToDim]
    field_simp [hH₀.ne', hα.ne']
  have ht_eq : α * Real.sqrt (g / H₀) * td = t := by
    dsimp [td, dimensionlessToDim]
    have hsqrt : Real.sqrt (g / H₀) * Real.sqrt (H₀ / g) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have hmul : g / H₀ * (H₀ / g) = 1 := by field_simp [hH₀.ne', hg.ne']
      rw [hmul, Real.sqrt_one]
    calc
      α * Real.sqrt (g / H₀) * (Real.sqrt (H₀ / g) * (t / α))
          = (α / α) * (Real.sqrt (g / H₀) * Real.sqrt (H₀ / g)) * t := by ring
      _ = t := by rw [div_self hα.ne', hsqrt]; ring
  have hηt_d : deriv (fun t' ↦ ηd xd t') td =
      H₀ * (α * Real.sqrt (g / H₀)) * deriv (fun t' ↦ η x t') t := by
    change deriv (fun t' ↦ H₀ * η (α / H₀ * xd) (α * Real.sqrt (g / H₀) * t')) td = _
    rw [hx_eq]
    have hc : HasDerivAt (fun t' ↦ α * Real.sqrt (g / H₀) * t') (α * Real.sqrt (g / H₀)) td :=
      hasDerivAt_const_mul (α * Real.sqrt (g / H₀))
    have hcomp := (hηt.hasDerivAt.comp_of_eq td hc ht_eq.symm).const_mul H₀
    simpa [mul_assoc, mul_left_comm, mul_comm] using hcomp.deriv
  have hηx_d : deriv (fun x' ↦ ηd x' td) xd = α * deriv (fun x' ↦ η x' t) x := by
    change deriv (fun x' ↦ H₀ * η (α / H₀ * x') (α * Real.sqrt (g / H₀) * td)) xd = _
    rw [ht_eq]
    have hc : HasDerivAt (fun x' ↦ α / H₀ * x') (α / H₀) xd := hasDerivAt_const_mul (α / H₀)
    have hcomp := (hηx.hasDerivAt.comp_of_eq xd hc hx_eq.symm).const_mul H₀
    have hcd : deriv (fun x' ↦ H₀ * η (α / H₀ * x') t) xd =
        H₀ * (deriv (fun x' ↦ η x' t) x * (α / H₀)) := by
      simpa using hcomp.deriv
    rw [hcd]
    field_simp [hH₀.ne']
  have hHx_d : deriv (fun x' ↦ α * x' + ηd x' td) xd =
      α * deriv (fun x' ↦ x' + η x' t) x := by
    have h1 : HasDerivAt (fun x' ↦ α * x') α xd := hasDerivAt_const_mul α
    have h2 : DifferentiableAt ℝ (fun x' ↦ ηd x' td) xd := by
      change DifferentiableAt ℝ (fun x' ↦ H₀ * η (α / H₀ * x') (α * Real.sqrt (g / H₀) * td)) xd
      rw [ht_eq]
      have hc : HasDerivAt (fun x' ↦ α / H₀ * x') (α / H₀) xd := hasDerivAt_const_mul (α / H₀)
      exact ((hηx.hasDerivAt.comp_of_eq xd hc hx_eq.symm).const_mul H₀).differentiableAt
    have hsum1 : deriv (fun x' ↦ α * x' + ηd x' td) xd = α + deriv (fun x' ↦ ηd x' td) xd := by
      rw [deriv_fun_add h1.differentiableAt h2, h1.deriv]
    have hsum2 : deriv (fun x' ↦ x' + η x' t) x = 1 + deriv (fun x' ↦ η x' t) x := by
      rw [deriv_fun_add differentiableAt_fun_id hηx, deriv_id'']
    rw [hsum1, hsum2, hηx_d]
    ring
  have hut_d : deriv (fun t' ↦ ud xd t') td =
      α * g * deriv (fun t' ↦ u x t') t := by
    change deriv (fun t' ↦ Real.sqrt (H₀ * g) *
      u (α / H₀ * xd) (α * Real.sqrt (g / H₀) * t')) td = _
    rw [hx_eq]
    have hc : HasDerivAt (fun t' ↦ α * Real.sqrt (g / H₀) * t') (α * Real.sqrt (g / H₀)) td :=
      hasDerivAt_const_mul (α * Real.sqrt (g / H₀))
    have hcomp := (hut.hasDerivAt.comp_of_eq td hc ht_eq.symm).const_mul (Real.sqrt (H₀ * g))
    have hcd : deriv (fun t' ↦ Real.sqrt (H₀ * g) * u x (α * Real.sqrt (g / H₀) * t')) td =
        Real.sqrt (H₀ * g) * (deriv (fun t' ↦ u x t') t * (α * Real.sqrt (g / H₀))) := by
      simpa using hcomp.deriv
    rw [hcd]
    have hsqrt : Real.sqrt (H₀ * g) * Real.sqrt (g / H₀) = g := by
      rw [← Real.sqrt_mul (by positivity)]
      have hmul : H₀ * g * (g / H₀) = g ^ 2 := by field_simp [hH₀.ne']
      rw [hmul, Real.sqrt_sq hg.le]
    calc
      Real.sqrt (H₀ * g) * (deriv (fun t' ↦ u x t') t * (α * Real.sqrt (g / H₀)))
          = α * (Real.sqrt (H₀ * g) * Real.sqrt (g / H₀)) * deriv (fun t' ↦ u x t') t := by ring
      _ = α * g * deriv (fun t' ↦ u x t') t := by rw [hsqrt]
  have hux_d : deriv (fun x' ↦ ud x' td) xd =
      α * Real.sqrt (g / H₀) * deriv (fun x' ↦ u x' t) x := by
    change deriv (fun x' ↦ Real.sqrt (H₀ * g) *
      u (α / H₀ * x') (α * Real.sqrt (g / H₀) * td)) xd = _
    rw [ht_eq]
    have hc : HasDerivAt (fun x' ↦ α / H₀ * x') (α / H₀) xd := hasDerivAt_const_mul (α / H₀)
    have hcomp := (hux.hasDerivAt.comp_of_eq xd hc hx_eq.symm).const_mul (Real.sqrt (H₀ * g))
    have hcd : deriv (fun x' ↦ Real.sqrt (H₀ * g) * u (α / H₀ * x') t) xd =
        Real.sqrt (H₀ * g) * (deriv (fun x' ↦ u x' t) x * (α / H₀)) := by
      simpa using hcomp.deriv
    rw [hcd]
    have hsqrt : Real.sqrt (H₀ * g) / H₀ = Real.sqrt (g / H₀) := by
      rw [Real.sqrt_div hg.le, Real.sqrt_mul hH₀.le]
      have hsq : Real.sqrt H₀ ^ 2 = H₀ := Real.sq_sqrt hH₀.le
      field_simp [(Real.sqrt_pos.mpr hH₀).ne']
      rw [hsq]
    calc
      Real.sqrt (H₀ * g) * (deriv (fun x' ↦ u x' t) x * (α / H₀))
          = α * (Real.sqrt (H₀ * g) / H₀) * deriv (fun x' ↦ u x' t) x := by ring
      _ = α * Real.sqrt (g / H₀) * deriv (fun x' ↦ u x' t) x := by rw [hsqrt]
  have hη_val : ηd xd td = H₀ * η x t := by
    dsimp [ηd, dimToDimensionless]
    rw [hx_eq, ht_eq]
  have hu_val : ud xd td = Real.sqrt (H₀ * g) * u x t := by
    dsimp [ud, dimToDimensionless]
    rw [hx_eq, ht_eq]
  have hx_val : α * xd = H₀ * x := by
    dsimp [xd, dimensionlessToDim]
    field_simp [hα.ne']
  have hscale1 :
      Real.sqrt (H₀ * g) * (α * Real.sqrt (g / H₀)) = α * g := by
    have hsqrt : Real.sqrt (H₀ * g) * Real.sqrt (g / H₀) = g := by
      rw [← Real.sqrt_mul (by positivity)]
      have hmul : H₀ * g * (g / H₀) = g ^ 2 := by field_simp [hH₀.ne']
      rw [hmul, Real.sqrt_sq hg.le]
    calc
      Real.sqrt (H₀ * g) * (α * Real.sqrt (g / H₀))
          = α * (Real.sqrt (H₀ * g) * Real.sqrt (g / H₀)) := by ring
      _ = α * g := by rw [hsqrt]
  have hscale_mass : H₀ * (α * Real.sqrt (g / H₀)) ≠ 0 := by positivity
  have hscale_mom : α * g ≠ 0 := by positivity
  rw [satisfiesDimensionalShallowWaterAt_def, satisfiesShallowWaterAt_def]
  rw [hηt_d, hHx_d, hux_d, hut_d, hηx_d, hη_val, hu_val, hx_val]
  have hmass_eq :
      H₀ * (α * Real.sqrt (g / H₀)) * deriv (fun t' ↦ η x t') t +
          Real.sqrt (H₀ * g) * u x t * (α * deriv (fun x' ↦ x' + η x' t) x) +
          m / (m + 1) * (H₀ * x + H₀ * η x t) *
            (α * Real.sqrt (g / H₀) * deriv (fun x' ↦ u x' t) x) =
        (H₀ * (α * Real.sqrt (g / H₀))) *
          (deriv (fun t' ↦ η x t') t + u x t * deriv (fun x' ↦ x' + η x' t) x +
            m / (m + 1) * (x + η x t) * deriv (fun x' ↦ u x' t) x) := by
    have hq : Real.sqrt (H₀ * g) = H₀ * Real.sqrt (g / H₀) := by
      rw [Real.sqrt_div hg.le, Real.sqrt_mul hH₀.le]
      have hsq : Real.sqrt H₀ ^ 2 = H₀ := Real.sq_sqrt hH₀.le
      field_simp [(Real.sqrt_pos.mpr hH₀).ne']
      rw [hsq]
    rw [hq]
    ring
  have hmom_eq :
      α * g * deriv (fun t' ↦ u x t') t +
          Real.sqrt (H₀ * g) * u x t * (α * Real.sqrt (g / H₀) * deriv (fun x' ↦ u x' t) x) +
          g * (α * deriv (fun x' ↦ η x' t) x) =
        (α * g) *
          (deriv (fun t' ↦ u x t') t + u x t * deriv (fun x' ↦ u x' t) x +
            deriv (fun x' ↦ η x' t) x) := by
    calc
      α * g * deriv (fun t' ↦ u x t') t +
          Real.sqrt (H₀ * g) * u x t * (α * Real.sqrt (g / H₀) * deriv (fun x' ↦ u x' t) x) +
          g * (α * deriv (fun x' ↦ η x' t) x)
          = α * g * deriv (fun t' ↦ u x t') t +
              (Real.sqrt (H₀ * g) * (α * Real.sqrt (g / H₀))) * u x t *
                deriv (fun x' ↦ u x' t) x +
              α * g * deriv (fun x' ↦ η x' t) x := by ring
      _ = α * g * deriv (fun t' ↦ u x t') t +
              (α * g) * u x t * deriv (fun x' ↦ u x' t) x +
              α * g * deriv (fun x' ↦ η x' t) x := by rw [hscale1]
      _ = (α * g) *
            (deriv (fun t' ↦ u x t') t + u x t * deriv (fun x' ↦ u x' t) x +
              deriv (fun x' ↦ η x' t) x) := by ring
  rw [hmass_eq, hmom_eq]
  simp [hscale_mass, hscale_mom]

end BathymetryAndSWE

section CarrierGreenspan

/-- Forward Carrier–Greenspan hodograph coordinate map `(x, t) ↦ (σ, τ)` given by
`σ = x + η(x, t)` and `τ = t - u(x, t)`. -/
def cgtForward (η u : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + η p.1 p.2, p.2 - u p.1 p.2)

theorem cgtForward_def (η u : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    cgtForward η u p = (p.1 + η p.1 p.2, p.2 - u p.1 p.2) := rfl

@[simp, grind =]
theorem cgtForward_fst (η u : ℝ → ℝ → ℝ) (x t : ℝ) :
    (cgtForward η u (x, t)).1 = x + η x t := rfl

@[simp, grind =]
theorem cgtForward_snd (η u : ℝ → ℝ → ℝ) (x t : ℝ) :
    (cgtForward η u (x, t)).2 = t - u x t := rfl

/-- Hodograph Bernoulli pressure potential `ψ = η + u² / 2` in physical variables `(x, t)`. -/
noncomputable def psiFromPhys (η u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  η x t + u x t ^ 2 / 2

theorem psiFromPhys_def (η u : ℝ → ℝ → ℝ) (x t : ℝ) :
    psiFromPhys η u x t = η x t + u x t ^ 2 / 2 := rfl

/-- Physical surface displacement `η = ψ - φ² / 2` expressed in hodograph variables `(σ, τ)`. -/
noncomputable def etaFromHodograph (ψ φ : ℝ → ℝ → ℝ) (σ τ : ℝ) : ℝ :=
  ψ σ τ - φ σ τ ^ 2 / 2

theorem etaFromHodograph_def (ψ φ : ℝ → ℝ → ℝ) (σ τ : ℝ) :
    etaFromHodograph ψ φ σ τ = ψ σ τ - φ σ τ ^ 2 / 2 := rfl

/-- Inverse Carrier–Greenspan hodograph coordinate map `(σ, τ) ↦ (x, t)` given by
`x = σ - ψ(σ, τ) + φ(σ, τ)² / 2` and `t = τ + φ(σ, τ)`. -/
noncomputable def cgtInverse (ψ φ : ℝ → ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 - ψ q.1 q.2 + φ q.1 q.2 ^ 2 / 2, q.2 + φ q.1 q.2)

theorem cgtInverse_def (ψ φ : ℝ → ℝ → ℝ) (q : ℝ × ℝ) :
    cgtInverse ψ φ q = (q.1 - ψ q.1 q.2 + φ q.1 q.2 ^ 2 / 2, q.2 + φ q.1 q.2) := rfl

@[simp, grind =]
theorem cgtInverse_fst (ψ φ : ℝ → ℝ → ℝ) (σ τ : ℝ) :
    (cgtInverse ψ φ (σ, τ)).1 = σ - ψ σ τ + φ σ τ ^ 2 / 2 := rfl

@[simp, grind =]
theorem cgtInverse_snd (ψ φ : ℝ → ℝ → ℝ) (σ τ : ℝ) :
    (cgtInverse ψ φ (σ, τ)).2 = τ + φ σ τ := rfl

/-- Algebraic round-trip: `cgtInverse` is a right inverse to `cgtForward` whenever `(η, u)` and
`(ψ, φ)` are linked by `φ(σ, τ) = u(x, t)` and `ψ(σ, τ) = η(x, t) + u(x, t)² / 2` at
`(x, t) = cgtInverse ψ φ (σ, τ)`. -/
theorem cgtForward_cgtInverse {η u ψ φ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hu : u (cgtInverse ψ φ (σ, τ)).1 (cgtInverse ψ φ (σ, τ)).2 = φ σ τ)
    (hη : η (cgtInverse ψ φ (σ, τ)).1 (cgtInverse ψ φ (σ, τ)).2 = etaFromHodograph ψ φ σ τ) :
    cgtForward η u (cgtInverse ψ φ (σ, τ)) = (σ, τ) := by
  ext <;> dsimp [cgtForward, cgtInverse, etaFromHodograph] at *
  · rw [hη]
    ring
  · rw [hu]
    ring

/-- Algebraic round-trip: `cgtInverse` is a left inverse to `cgtForward` whenever
`φ(cgtForward η u (x, t)) = u(x, t)` and `ψ(cgtForward η u (x, t)) = psiFromPhys η u x t`. -/
theorem cgtInverse_cgtForward {η u ψ φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hφ : φ (cgtForward η u (x, t)).1 (cgtForward η u (x, t)).2 = u x t)
    (hψ : ψ (cgtForward η u (x, t)).1 (cgtForward η u (x, t)).2 = psiFromPhys η u x t) :
    cgtInverse ψ φ (cgtForward η u (x, t)) = (x, t) := by
  ext <;> dsimp [cgtForward, cgtInverse, psiFromPhys] at *
  · rw [hψ, hφ]
    ring
  · rw [hφ]
    ring

/-- The moving wet/dry shoreline `x + η(x, t) = 0` corresponds to the fixed line `σ = 0` in the
hodograph plane. -/
theorem totalWaterDepth_zero_iff_cgtForward_fst_zero (η u : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    totalWaterDepth η p.1 p.2 = 0 ↔ (cgtForward η u p).1 = 0 := Iff.rfl

/-- Pointwise linear hyperbolic hodograph system:
`∂_τ ψ + (m / (m + 1)) * σ * ∂_σ φ + φ = 0` and `∂_τ φ + ∂_σ ψ = 0`. -/
def SatisfiesHodographSystemAt (m : ℝ) (ψ φ : ℝ → ℝ → ℝ) (σ τ : ℝ) : Prop :=
  deriv (fun τ' ↦ ψ σ τ') τ + (m / (m + 1)) * σ * deriv (fun σ' ↦ φ σ' τ) σ + φ σ τ = 0 ∧
    deriv (fun τ' ↦ φ σ τ') τ + deriv (fun σ' ↦ ψ σ' τ) σ = 0

theorem satisfiesHodographSystemAt_def (m : ℝ) (ψ φ : ℝ → ℝ → ℝ) (σ τ : ℝ) :
    SatisfiesHodographSystemAt m ψ φ σ τ ↔
      deriv (fun τ' ↦ ψ σ τ') τ + (m / (m + 1)) * σ * deriv (fun σ' ↦ φ σ' τ) σ + φ σ τ = 0 ∧
        deriv (fun τ' ↦ φ σ τ') τ + deriv (fun σ' ↦ ψ σ' τ) σ = 0 := Iff.rfl

/-- Satisfaction of the linear hyperbolic hodograph system on a hodograph domain `U`. -/
def SatisfiesHodographSystemOn (m : ℝ) (ψ φ : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ q ∈ U, SatisfiesHodographSystemAt m ψ φ q.1 q.2

theorem satisfiesHodographSystemOn_def (m : ℝ) (ψ φ : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    SatisfiesHodographSystemOn m ψ φ U ↔
      ∀ q ∈ U, SatisfiesHodographSystemAt m ψ φ q.1 q.2 := Iff.rfl

/-- Pointwise linear hodograph wave equation:
`∂_τ² ψ = (m / (m + 1)) * σ * ∂_σ² ψ + ∂_σ ψ`. -/
def SatisfiesHodographWaveAt (m : ℝ) (ψ : ℝ → ℝ → ℝ) (σ τ : ℝ) : Prop :=
  deriv (fun τ' ↦ deriv (fun τ'' ↦ ψ σ τ'') τ') τ =
    (m / (m + 1)) * σ * deriv (fun σ' ↦ deriv (fun σ'' ↦ ψ σ'' τ) σ') σ +
      deriv (fun σ' ↦ ψ σ' τ) σ

theorem satisfiesHodographWaveAt_def (m : ℝ) (ψ : ℝ → ℝ → ℝ) (σ τ : ℝ) :
    SatisfiesHodographWaveAt m ψ σ τ ↔
      deriv (fun τ' ↦ deriv (fun τ'' ↦ ψ σ τ'') τ') τ =
        (m / (m + 1)) * σ * deriv (fun σ' ↦ deriv (fun σ'' ↦ ψ σ'' τ) σ') σ +
          deriv (fun σ' ↦ ψ σ' τ) σ := Iff.rfl

private lemma partial_fst_eq_fderiv (f : ℝ × ℝ → ℝ) {x y : ℝ}
    (hf : DifferentiableAt ℝ f (x, y)) :
    deriv (fun x' ↦ f (x', y)) x = fderiv ℝ f (x, y) (1, 0) := by
  have hL : HasFDerivAt (fun x' ↦ f (x', y))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) x :=
    hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)
  simpa [ContinuousLinearMap.comp_apply] using hL.hasDerivAt.deriv

private lemma partial_snd_eq_fderiv (f : ℝ × ℝ → ℝ) {x y : ℝ}
    (hf : DifferentiableAt ℝ f (x, y)) :
    deriv (fun y' ↦ f (x, y')) y = fderiv ℝ f (x, y) (0, 1) := by
  have hL : HasFDerivAt (fun y' ↦ f (x, y'))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) y :=
    hf.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
  simpa [ContinuousLinearMap.comp_apply] using hL.hasDerivAt.deriv

private lemma mixed_partials_comm_of_contDiffAt {f : ℝ × ℝ → ℝ} {x y : ℝ}
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    deriv (fun y' ↦ deriv (fun x' ↦ f (x', y')) x) y =
      deriv (fun x' ↦ deriv (fun y' ↦ f (x', y')) y) x := by
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (x, y), DifferentiableAt ℝ f q := by
    have hev := hf.eventually (by norm_num)
    exact hev.mono fun q hq ↦ hq.differentiableAt (by norm_num)
  have hfx : (fun y' ↦ deriv (fun x' ↦ f (x', y')) x) =ᶠ[𝓝 y]
      fun y' ↦ fderiv ℝ f (x, y') (1, 0) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hnear] with y' hy'
    exact partial_fst_eq_fderiv f hy'
  have hfy : (fun x' ↦ deriv (fun y' ↦ f (x', y')) y) =ᶠ[𝓝 x]
      fun x' ↦ fderiv ℝ f (x', y) (0, 1) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hnear] with x' hx'
    exact partial_snd_eq_fderiv f hx'
  have hD : DifferentiableAt ℝ (fderiv ℝ f) (x, y) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDy : deriv (fun y' ↦ fderiv ℝ f (x, y') (1, 0)) y =
      fderiv ℝ (fderiv ℝ f) (x, y) (0, 1) (1, 0) := by
    have hL : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ f q (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) (x, y)))
        (x, y) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x, y) hD.hasFDerivAt
    have hLy := hL.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
    simpa [ContinuousLinearMap.comp_apply, Function.comp_def] using hLy.hasDerivAt.deriv
  have hDx : deriv (fun x' ↦ fderiv ℝ f (x', y) (0, 1)) x =
      fderiv ℝ (fderiv ℝ f) (x, y) (1, 0) (0, 1) := by
    have hL : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ f q (0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) (x, y)))
        (x, y) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x, y) hD.hasFDerivAt
    have hLx := hL.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
    simpa [ContinuousLinearMap.comp_apply, Function.comp_def] using hLx.hasDerivAt.deriv
  rw [hfx.deriv_eq, hfy.deriv_eq, hDy, hDx]
  exact (hf.isSymmSndFDerivAt (by norm_num)) (0, 1) (1, 0)

/-- Elimination of `φ` from the linear hyperbolic hodograph system with `C²` velocity `φ` produces
the linear hodograph wave equation for `ψ`. -/
theorem satisfiesHodographWaveAt_of_hodographSystem
    {m : ℝ} {ψ φ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {σ τ : ℝ} (hστ : (σ, τ) ∈ U)
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (σ, τ))
    (hhyp : SatisfiesHodographSystemOn m ψ φ U) :
    SatisfiesHodographWaveAt m ψ σ τ := by
  rw [satisfiesHodographWaveAt_def]
  have hU_nhds : U ∈ 𝓝 (σ, τ) := hU.mem_nhds hστ
  have hφ_diff : ∀ᶠ q : ℝ × ℝ in 𝓝 (σ, τ), DifferentiableAt ℝ (Function.uncurry φ) q :=
    (hφ.eventually (by norm_num)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
  have hσ_near : ∀ᶠ σ' in 𝓝 σ, (σ', τ) ∈ U :=
    (continuousAt_id.prodMk continuousAt_const).eventually hU_nhds
  have hτ_near : ∀ᶠ τ' in 𝓝 τ, (σ, τ') ∈ U :=
    (continuousAt_const.prodMk continuousAt_id).eventually hU_nhds
  have hτ_eq : (fun τ' ↦ deriv (fun τ'' ↦ ψ σ τ'') τ') =ᶠ[𝓝 τ]
      fun τ' ↦ -((m / (m + 1)) * σ * deriv (fun σ' ↦ φ σ' τ') σ + φ σ τ') := by
    filter_upwards [hτ_near] with τ' hτ'
    have h1 := (hhyp (σ, τ') hτ').1
    linarith
  have hσ_eq : (fun σ' ↦ deriv (fun σ'' ↦ ψ σ'' τ) σ') =ᶠ[𝓝 σ]
      fun σ' ↦ -deriv (fun τ' ↦ φ σ' τ') τ := by
    filter_upwards [hσ_near] with σ' hσ'
    have h2 := (hhyp (σ', τ) hσ').2
    linarith
  have hφ_x_diff_at : ∀ᶠ q : ℝ × ℝ in 𝓝 (σ, τ),
      DifferentiableAt ℝ (fun q' : ℝ × ℝ ↦ deriv (fun σ' ↦ φ σ' q'.2) q'.1) q := by
    have hφ2 : ∀ᶠ q in 𝓝 (σ, τ), ContDiffAt ℝ 2 (Function.uncurry φ) q :=
      hφ.eventually (by norm_num)
    filter_upwards [hφ2] with q hq
    have hD : ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry φ)) q :=
      hq.fderiv_right (m := 1) (by norm_num)
    have hev : (fun q' : ℝ × ℝ ↦ deriv (fun σ' ↦ φ σ' q'.2) q'.1) =ᶠ[𝓝 q]
        fun q' ↦ fderiv ℝ (Function.uncurry φ) q' (1, 0) := by
      filter_upwards [hq.eventually (by norm_num)] with q' hq'
      exact partial_fst_eq_fderiv (Function.uncurry φ) (hq'.differentiableAt (by norm_num))
    exact ((hD.clm_apply contDiffAt_const).differentiableAt (by norm_num)).congr_of_eventuallyEq
      hev
  have hφ_σ_diff_τ : DifferentiableAt ℝ (fun τ' ↦ deriv (fun σ' ↦ φ σ' τ') σ) τ := by
    have h_ev := (continuousAt_const.prodMk continuousAt_id).eventually hφ_x_diff_at
    have h_pt := h_ev.self_of_nhds
    have h_comp := h_pt.comp τ (hasFDerivAt_prodMk_right (𝕜 := ℝ) σ τ).differentiableAt
    simpa [Function.comp_def] using h_comp
  have hφ_τ_diff_τ : DifferentiableAt ℝ (fun τ' ↦ φ σ τ') τ := by
    have hfun : Function.uncurry φ = fun q : ℝ × ℝ ↦ φ q.1 q.2 :=
      funext fun ⟨_, _⟩ ↦ Function.uncurry_apply_pair φ _ _
    have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ φ q.1 q.2) (σ, τ) :=
      hfun ▸ hφ.differentiableAt (by norm_num)
    have h_comp := hdiff.comp τ (hasFDerivAt_prodMk_right (𝕜 := ℝ) σ τ).differentiableAt
    simpa [Function.comp_def] using h_comp
  have hφ_τ_diff_σ : DifferentiableAt ℝ (fun σ' ↦ deriv (fun τ' ↦ φ σ' τ') τ) σ := by
    have hD : ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry φ)) (σ, τ) :=
      hφ.fderiv_right (m := 1) (by norm_num)
    have hev : (fun σ' ↦ deriv (fun τ' ↦ φ σ' τ') τ) =ᶠ[𝓝 σ]
        fun σ' ↦ fderiv ℝ (Function.uncurry φ) (σ', τ) (0, 1) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hφ_diff] with σ' hσ'
      exact partial_snd_eq_fderiv (Function.uncurry φ) hσ'
    have hD0 : DifferentiableAt ℝ (fun q ↦ fderiv ℝ (Function.uncurry φ) q (0, 1)) (σ, τ) :=
      (hD.clm_apply contDiffAt_const).differentiableAt (by norm_num)
    have hD1_comp := hD0.comp σ (hasFDerivAt_prodMk_left (𝕜 := ℝ) σ τ).differentiableAt
    have hD1 : DifferentiableAt ℝ (fun σ' ↦ fderiv ℝ (Function.uncurry φ) (σ', τ) (0, 1)) σ := by
      simpa [Function.comp_def] using hD1_comp
    exact hD1.congr_of_eventuallyEq hev
  rw [hτ_eq.deriv_eq, deriv.fun_neg,
    deriv_fun_add (hφ_σ_diff_τ.const_mul ((m / (m + 1)) * σ)) hφ_τ_diff_τ,
    deriv_const_mul _ hφ_σ_diff_τ]
  rw [hσ_eq.deriv_eq, deriv.fun_neg]
  have h2_hyp := (hhyp (σ, τ) hστ).2
  have hmix1 : deriv (fun τ' ↦ deriv (fun σ' ↦ φ σ' τ') σ) τ =
      deriv (fun σ' ↦ deriv (fun τ' ↦ φ σ' τ') τ) σ :=
    mixed_partials_comm_of_contDiffAt hφ
  rw [hmix1]
  have hψ_σ_eq : deriv (fun σ' ↦ ψ σ' τ) σ = -deriv (fun τ' ↦ φ σ τ') τ := by linarith
  rw [hψ_σ_eq]
  ring

/-- Jacobian determinant `det ∂(σ, τ) / ∂(x, t)` of the forward Carrier–Greenspan map. -/
noncomputable def cgtForwardJacobian (η u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 + deriv (fun x' ↦ η x' t) x) * (1 - deriv (fun t' ↦ u x t') t) +
    deriv (fun t' ↦ η x t') t * deriv (fun x' ↦ u x' t) x

theorem cgtForwardJacobian_def (η u : ℝ → ℝ → ℝ) (x t : ℝ) :
    cgtForwardJacobian η u x t =
      (1 + deriv (fun x' ↦ η x' t) x) * (1 - deriv (fun t' ↦ u x t') t) +
        deriv (fun t' ↦ η x t') t * deriv (fun x' ↦ u x' t) x := rfl

/-- Jacobian determinant `det ∂(x, t) / ∂(σ, τ)` of the inverse Carrier–Greenspan map. -/
noncomputable def cgtInverseJacobian (ψ φ : ℝ → ℝ → ℝ) (σ τ : ℝ) : ℝ :=
  (1 - deriv (fun σ' ↦ ψ σ' τ) σ + φ σ τ * deriv (fun σ' ↦ φ σ' τ) σ) *
      (1 + deriv (fun τ' ↦ φ σ τ') τ) -
    (-deriv (fun τ' ↦ ψ σ τ') τ + φ σ τ * deriv (fun τ' ↦ φ σ τ') τ) *
      deriv (fun σ' ↦ φ σ' τ) σ

theorem cgtInverseJacobian_def (ψ φ : ℝ → ℝ → ℝ) (σ τ : ℝ) :
    cgtInverseJacobian ψ φ σ τ =
      (1 - deriv (fun σ' ↦ ψ σ' τ) σ + φ σ τ * deriv (fun σ' ↦ φ σ' τ) σ) *
          (1 + deriv (fun τ' ↦ φ σ τ') τ) -
        (-deriv (fun τ' ↦ ψ σ τ') τ + φ σ τ * deriv (fun τ' ↦ φ σ τ') τ) *
          deriv (fun σ' ↦ φ σ' τ) σ := rfl

private lemma hasFDerivAt_uncurry {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 p.2)
      (deriv (fun x' ↦ f x' y) x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (fun y' ↦ f x y') y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  have heq : fderiv ℝ (Function.uncurry f) (x, y) =
      deriv (fun x' ↦ f x' y) x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (fun y' ↦ f x y') y • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by
      have h1 := partial_fst_eq_fderiv (Function.uncurry f) hf
      have h2 := partial_snd_eq_fderiv (Function.uncurry f) hf
      have hdecomp : (dx, dy) = dx • ((1 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul]
      simp [← h1, ← h2]
      ring
  have hfun : Function.uncurry f = fun p : ℝ × ℝ ↦ f p.1 p.2 :=
    funext fun ⟨_, _⟩ ↦ Function.uncurry_apply_pair f _ _
  exact hfun ▸ heq ▸ hf.hasFDerivAt

private lemma cgtForward_hasFDerivAt {η u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hη : DifferentiableAt ℝ (Function.uncurry η) (x, t))
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t)) :
    let σ_x := 1 + deriv (fun x' ↦ η x' t) x
    let σ_t := deriv (fun t' ↦ η x t') t
    let τ_x := -deriv (fun x' ↦ u x' t) x
    let τ_t := 1 - deriv (fun t' ↦ u x t') t
    HasFDerivAt (cgtForward η u)
      ((σ_x • ContinuousLinearMap.fst ℝ ℝ ℝ + σ_t • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (τ_x • ContinuousLinearMap.fst ℝ ℝ ℝ + τ_t • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (x, t) := by
  intro σ_x σ_t τ_x τ_t
  have hη_clm := hasFDerivAt_uncurry hη
  have hu_clm := hasFDerivAt_uncurry hu
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 + η p.1 p.2)
      (σ_x • ContinuousLinearMap.fst ℝ ℝ ℝ + σ_t • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, t) := by
    have heq : ContinuousLinearMap.fst ℝ ℝ ℝ +
        (deriv (fun x' ↦ η x' t) x • ContinuousLinearMap.fst ℝ ℝ ℝ +
          deriv (fun t' ↦ η x t') t • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        σ_x • ContinuousLinearMap.fst ℝ ℝ ℝ + σ_t • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp [σ_x, σ_t]; ring
    exact heq ▸ (hasFDerivAt_fst.fun_add hη_clm)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 - u p.1 p.2)
      (τ_x • ContinuousLinearMap.fst ℝ ℝ ℝ + τ_t • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, t) := by
    have heq : ContinuousLinearMap.snd ℝ ℝ ℝ -
        (deriv (fun x' ↦ u x' t) x • ContinuousLinearMap.fst ℝ ℝ ℝ +
          deriv (fun t' ↦ u x t') t • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        τ_x • ContinuousLinearMap.fst ℝ ℝ ℝ + τ_t • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp [τ_x, τ_t]; ring
    exact heq ▸ (hasFDerivAt_snd.fun_sub hu_clm)
  exact h1.prodMk h2

private lemma cgtInverse_hasFDerivAt {ψ φ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (σ, τ))
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ)) :
    let x_σ := 1 - deriv (fun σ' ↦ ψ σ' τ) σ + φ σ τ * deriv (fun σ' ↦ φ σ' τ) σ
    let x_τ := -deriv (fun τ' ↦ ψ σ τ') τ + φ σ τ * deriv (fun τ' ↦ φ σ τ') τ
    let t_σ := deriv (fun σ' ↦ φ σ' τ) σ
    let t_τ := 1 + deriv (fun τ' ↦ φ σ τ') τ
    HasFDerivAt (cgtInverse ψ φ)
      ((x_σ • ContinuousLinearMap.fst ℝ ℝ ℝ + x_τ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (t_σ • ContinuousLinearMap.fst ℝ ℝ ℝ + t_τ • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (σ, τ) := by
  intro x_σ x_τ t_σ t_τ
  have hψ_clm := hasFDerivAt_uncurry hψ
  have hφ_clm := hasFDerivAt_uncurry hφ
  have hφ_sq : HasFDerivAt (fun q : ℝ × ℝ ↦ φ q.1 q.2 ^ 2 / 2)
      ((φ σ τ * deriv (fun σ' ↦ φ σ' τ) σ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (φ σ τ * deriv (fun τ' ↦ φ σ τ') τ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, τ) := by
    have hpow := (hasDerivAt_pow 2 (φ σ τ)).div_const 2
    have hcomp0 := hpow.comp_hasFDerivAt (σ, τ) hφ_clm
    have hcomp : HasFDerivAt (fun q : ℝ × ℝ ↦ φ q.1 q.2 ^ 2 / 2)
        (((2 : ℕ) * φ σ τ ^ (2 - 1) / 2) •
          (deriv (fun σ' ↦ φ σ' τ) σ • ContinuousLinearMap.fst ℝ ℝ ℝ +
            deriv (fun τ' ↦ φ σ τ') τ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (σ, τ) := by
      simpa [Function.comp_def] using hcomp0
    have heq : ((2 : ℕ) * φ σ τ ^ (2 - 1) / 2) •
        (deriv (fun σ' ↦ φ σ' τ) σ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          deriv (fun τ' ↦ φ σ τ') τ • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        (φ σ τ * deriv (fun σ' ↦ φ σ' τ) σ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (φ σ τ * deriv (fun τ' ↦ φ σ τ') τ) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp; ring
    exact heq ▸ hcomp
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 - ψ q.1 q.2 + φ q.1 q.2 ^ 2 / 2)
      (x_σ • ContinuousLinearMap.fst ℝ ℝ ℝ + x_τ • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, τ) := by
    have heq : ContinuousLinearMap.fst ℝ ℝ ℝ -
        (deriv (fun σ' ↦ ψ σ' τ) σ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          deriv (fun τ' ↦ ψ σ τ') τ • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        ((φ σ τ * deriv (fun σ' ↦ φ σ' τ) σ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (φ σ τ * deriv (fun τ' ↦ φ σ τ') τ) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        x_σ • ContinuousLinearMap.fst ℝ ℝ ℝ + x_τ • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp [x_σ, x_τ]; ring
    exact heq ▸ ((hasFDerivAt_fst.fun_sub hψ_clm).fun_add hφ_sq)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 + φ q.1 q.2)
      (t_σ • ContinuousLinearMap.fst ℝ ℝ ℝ + t_τ • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, τ) := by
    have heq : ContinuousLinearMap.snd ℝ ℝ ℝ +
        (deriv (fun σ' ↦ φ σ' τ) σ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          deriv (fun τ' ↦ φ σ τ') τ • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        t_σ • ContinuousLinearMap.fst ℝ ℝ ℝ + t_τ • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp [t_σ, t_τ]; ring
    exact heq ▸ (hasFDerivAt_snd.fun_add hφ_clm)
  exact h1.prodMk h2

private lemma cgt_jacobian_matrix_mul_eq_one_of_local_inverse
    {η u ψ φ : ℝ → ℝ → ℝ} {x t σ τ : ℝ}
    (hinv : ∀ᶠ q in 𝓝 (σ, τ), cgtForward η u (cgtInverse ψ φ q) = q)
    (hη : DifferentiableAt ℝ (Function.uncurry η) (x, t))
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (σ, τ))
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ))
    (hinv0 : cgtInverse ψ φ (σ, τ) = (x, t)) :
    let σ_x := 1 + deriv (fun x' ↦ η x' t) x
    let σ_t := deriv (fun t' ↦ η x t') t
    let τ_x := -deriv (fun x' ↦ u x' t) x
    let τ_t := 1 - deriv (fun t' ↦ u x t') t
    let x_σ := 1 - deriv (fun σ' ↦ ψ σ' τ) σ + φ σ τ * deriv (fun σ' ↦ φ σ' τ) σ
    let x_τ := -deriv (fun τ' ↦ ψ σ τ') τ + φ σ τ * deriv (fun τ' ↦ φ σ τ') τ
    let t_σ := deriv (fun σ' ↦ φ σ' τ) σ
    let t_τ := 1 + deriv (fun τ' ↦ φ σ τ') τ
    (σ_x * x_σ + σ_t * t_σ = 1 ∧ σ_x * x_τ + σ_t * t_τ = 0 ∧
      τ_x * x_σ + τ_t * t_σ = 0 ∧ τ_x * x_τ + τ_t * t_τ = 1) ∧
    (x_σ * σ_x + x_τ * τ_x = 1 ∧ x_σ * σ_t + x_τ * τ_t = 0 ∧
      t_σ * σ_x + t_τ * τ_x = 0 ∧ t_σ * σ_t + t_τ * τ_t = 1) := by
  intro σ_x σ_t τ_x τ_t x_σ x_τ t_σ t_τ
  have hF : HasFDerivAt (cgtForward η u)
      ((σ_x • ContinuousLinearMap.fst ℝ ℝ ℝ + σ_t • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (τ_x • ContinuousLinearMap.fst ℝ ℝ ℝ + τ_t • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (cgtInverse ψ φ (σ, τ)) := by
    rw [hinv0]
    exact cgtForward_hasFDerivAt hη hu
  have hG : HasFDerivAt (cgtInverse ψ φ)
      ((x_σ • ContinuousLinearMap.fst ℝ ℝ ℝ + x_τ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (t_σ • ContinuousLinearMap.fst ℝ ℝ ℝ + t_τ • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (σ, τ) :=
    cgtInverse_hasFDerivAt hψ hφ
  have hcomp : HasFDerivAt (fun q ↦ cgtForward η u (cgtInverse ψ φ q))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (σ, τ) :=
    (hasFDerivAt_id (σ, τ)).congr_of_eventuallyEq hinv
  have hchain := hF.comp (σ, τ) hG
  have huniq := hchain.unique hcomp
  have e1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L (1, 0)) huniq
  have e2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L (0, 1)) huniq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at e1 e2
  have eq1 : σ_x * x_σ + σ_t * t_σ = 1 := by simpa using congrArg Prod.fst e1
  have eq2 : σ_x * x_τ + σ_t * t_τ = 0 := by simpa using congrArg Prod.fst e2
  have eq3 : τ_x * x_σ + τ_t * t_σ = 0 := by simpa using congrArg Prod.snd e1
  have eq4 : τ_x * x_τ + τ_t * t_τ = 1 := by simpa using congrArg Prod.snd e2
  have hleft :
      (σ_x * x_σ + σ_t * t_σ = 1 ∧ σ_x * x_τ + σ_t * t_τ = 0 ∧
        τ_x * x_σ + τ_t * t_σ = 0 ∧ τ_x * x_τ + τ_t * t_τ = 1) :=
    ⟨eq1, eq2, eq3, eq4⟩
  let d : ℝ := σ_x * τ_t - σ_t * τ_x
  have hd_prod : d * (x_σ * t_τ - x_τ * t_σ) = 1 := by
    calc
      d * (x_σ * t_τ - x_τ * t_σ)
          = (σ_x * x_σ + σ_t * t_σ) * (τ_x * x_τ + τ_t * t_τ) -
              (σ_x * x_τ + σ_t * t_τ) * (τ_x * x_σ + τ_t * t_σ) := by dsimp [d]; ring
      _ = 1 * 1 - 0 * 0 := by rw [eq1, eq4, eq2, eq3]
      _ = 1 := by ring
  have hd : d ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hd_prod; norm_num at hd_prod
  have hdx_σ : d * x_σ = τ_t := by
    calc
      d * x_σ = τ_t * (σ_x * x_σ + σ_t * t_σ) - σ_t * (τ_x * x_σ + τ_t * t_σ) := by
        dsimp [d]; ring
      _ = τ_t * 1 - σ_t * 0 := by rw [eq1, eq3]
      _ = τ_t := by ring
  have hdx_τ : d * x_τ = -σ_t := by
    calc
      d * x_τ = τ_t * (σ_x * x_τ + σ_t * t_τ) - σ_t * (τ_x * x_τ + τ_t * t_τ) := by
        dsimp [d]; ring
      _ = τ_t * 0 - σ_t * 1 := by rw [eq2, eq4]
      _ = -σ_t := by ring
  have hdt_σ : d * t_σ = -τ_x := by
    calc
      d * t_σ = -τ_x * (σ_x * x_σ + σ_t * t_σ) + σ_x * (τ_x * x_σ + τ_t * t_σ) := by
        dsimp [d]; ring
      _ = -τ_x * 1 + σ_x * 0 := by rw [eq1, eq3]
      _ = -τ_x := by ring
  have hdt_τ : d * t_τ = σ_x := by
    calc
      d * t_τ = -τ_x * (σ_x * x_τ + σ_t * t_τ) + σ_x * (τ_x * x_τ + τ_t * t_τ) := by
        dsimp [d]; ring
      _ = -τ_x * 0 + σ_x * 1 := by rw [eq2, eq4]
      _ = σ_x := by ring
  have r1 : x_σ * σ_x + x_τ * τ_x = 1 :=
    mul_left_cancel₀ hd <| by
      calc
        d * (x_σ * σ_x + x_τ * τ_x) = (d * x_σ) * σ_x + (d * x_τ) * τ_x := by ring
        _ = τ_t * σ_x + (-σ_t) * τ_x := by rw [hdx_σ, hdx_τ]
        _ = d * 1 := by dsimp [d]; ring
  have r2 : x_σ * σ_t + x_τ * τ_t = 0 :=
    mul_left_cancel₀ hd <| by
      calc
        d * (x_σ * σ_t + x_τ * τ_t) = (d * x_σ) * σ_t + (d * x_τ) * τ_t := by ring
        _ = τ_t * σ_t + (-σ_t) * τ_t := by rw [hdx_σ, hdx_τ]
        _ = d * 0 := by ring
  have r3 : t_σ * σ_x + t_τ * τ_x = 0 :=
    mul_left_cancel₀ hd <| by
      calc
        d * (t_σ * σ_x + t_τ * τ_x) = (d * t_σ) * σ_x + (d * t_τ) * τ_x := by ring
        _ = (-τ_x) * σ_x + σ_x * τ_x := by rw [hdt_σ, hdt_τ]
        _ = d * 0 := by ring
  have r4 : t_σ * σ_t + t_τ * τ_t = 1 :=
    mul_left_cancel₀ hd <| by
      calc
        d * (t_σ * σ_t + t_τ * τ_t) = (d * t_σ) * σ_t + (d * t_τ) * τ_t := by ring
        _ = (-τ_x) * σ_t + σ_x * τ_t := by rw [hdt_σ, hdt_τ]
        _ = d * 1 := by dsimp [d]; ring
  exact ⟨hleft, ⟨r1, r2, r3, r4⟩⟩

/-- Product of forward and inverse Carrier–Greenspan Jacobian determinants equals `1` when
`cgtInverse` is locally a right inverse of `cgtForward`. -/
theorem cgtForwardJacobian_mul_cgtInverseJacobian_eq_one
    {η u ψ φ : ℝ → ℝ → ℝ} {x t σ τ : ℝ}
    (hinv0 : cgtInverse ψ φ (σ, τ) = (x, t))
    (hinv : ∀ᶠ q in 𝓝 (σ, τ), cgtForward η u (cgtInverse ψ φ q) = q)
    (hη : DifferentiableAt ℝ (Function.uncurry η) (x, t))
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (σ, τ))
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ)) :
    cgtForwardJacobian η u x t * cgtInverseJacobian ψ φ σ τ = 1 := by
  have hm := cgt_jacobian_matrix_mul_eq_one_of_local_inverse hinv hη hu hψ hφ hinv0
  rcases hm with ⟨⟨e1, e2, e3, e4⟩, _⟩
  rw [cgtForwardJacobian_def, cgtInverseJacobian_def]
  set σ_x := 1 + deriv (fun x' ↦ η x' t) x
  set σ_t := deriv (fun t' ↦ η x t') t
  set τ_x := -deriv (fun x' ↦ u x' t) x
  set τ_t := 1 - deriv (fun t' ↦ u x t') t
  set x_σ := 1 - deriv (fun σ' ↦ ψ σ' τ) σ + φ σ τ * deriv (fun σ' ↦ φ σ' τ) σ
  set x_τ := -deriv (fun τ' ↦ ψ σ τ') τ + φ σ τ * deriv (fun τ' ↦ φ σ τ') τ
  set t_σ := deriv (fun σ' ↦ φ σ' τ) σ
  set t_τ := 1 + deriv (fun τ' ↦ φ σ τ') τ
  have hdet :
      (σ_x * τ_t - σ_t * τ_x) * (x_σ * t_τ - x_τ * t_σ) =
        (σ_x * x_σ + σ_t * t_σ) * (τ_x * x_τ + τ_t * t_τ) -
          (σ_x * x_τ + σ_t * t_τ) * (τ_x * x_σ + τ_t * t_σ) := by ring
  have h1 : σ_x * τ_t - σ_t * τ_x =
      (1 + deriv (fun x' ↦ η x' t) x) * (1 - deriv (fun t' ↦ u x t') t) +
        deriv (fun t' ↦ η x t') t * deriv (fun x' ↦ u x' t) x := by
    dsimp [σ_x, σ_t, τ_x, τ_t]
    ring
  rw [← h1, hdet, e1, e2, e3, e4]
  ring

/-- Simplified formula for the inverse Carrier–Greenspan Jacobian determinant along any solution of
the linear hyperbolic hodograph system:
`det ∂(x, t) / ∂(σ, τ) = (1 + ∂_τ φ)² - (m / (m + 1)) * σ * (∂_σ φ)²`. -/
theorem cgtInverseJacobian_eq_of_hodograph
    {m : ℝ} {ψ φ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hhyp : SatisfiesHodographSystemAt m ψ φ σ τ) :
    cgtInverseJacobian ψ φ σ τ =
      (1 + deriv (fun τ' ↦ φ σ τ') τ) ^ 2 -
        (m / (m + 1)) * σ * deriv (fun σ' ↦ φ σ' τ) σ ^ 2 := by
  rw [cgtInverseJacobian_def]
  have h1 : deriv (fun τ' ↦ ψ σ τ') τ =
      -((m / (m + 1)) * σ * deriv (fun σ' ↦ φ σ' τ) σ + φ σ τ) := by
    have := hhyp.1
    linarith
  have h2 : deriv (fun σ' ↦ ψ σ' τ) σ = -deriv (fun τ' ↦ φ σ τ') τ := by
    have := hhyp.2
    linarith
  rw [h1, h2]
  ring

/-- On the wet shoreline (`σ = 0`), non-vanishing of the inverse Carrier–Greenspan Jacobian
along a solution of the linear hodograph system implies strict positivity of the Jacobian and hence
`1 + ∂_τ φ ≠ 0`. -/
theorem cgtInverseJacobian_pos_of_shoreline_ne_zero
    {m : ℝ} {ψ φ : ℝ → ℝ → ℝ} {τ : ℝ}
    (hhyp : SatisfiesHodographSystemAt m ψ φ 0 τ)
    (hjac : cgtInverseJacobian ψ φ 0 τ ≠ 0) :
    0 < cgtInverseJacobian ψ φ 0 τ ∧ 1 + deriv (fun τ' ↦ φ 0 τ') τ ≠ 0 := by
  rw [cgtInverseJacobian_eq_of_hodograph hhyp] at hjac ⊢
  simp only [mul_zero, zero_mul, sub_zero] at hjac ⊢
  have hsq : 0 < (1 + deriv (fun τ' ↦ φ 0 τ') τ) ^ 2 := lt_of_le_of_ne (sq_nonneg _) hjac.symm
  exact ⟨hsq, sq_pos_iff.mp hsq⟩

/-- On the wet region `σ ≥ 0` with `m > 0`, positive inverse Carrier–Greenspan Jacobian forces
`1 + ∂_τ φ ≠ 0` (time-monotonicity `∂_τ t > 0` or `< 0`). -/
theorem one_add_deriv_tau_ne_zero_of_cgtInverseJacobian_pos
    {m : ℝ} (hm : 0 < m) {ψ φ : ℝ → ℝ → ℝ} {σ τ : ℝ} (hσ : 0 ≤ σ)
    (hhyp : SatisfiesHodographSystemAt m ψ φ σ τ)
    (hjac : 0 < cgtInverseJacobian ψ φ σ τ) :
    1 + deriv (fun τ' ↦ φ σ τ') τ ≠ 0 := by
  rw [cgtInverseJacobian_eq_of_hodograph hhyp] at hjac
  have hnonneg : 0 ≤ (m / (m + 1)) * σ * deriv (fun σ' ↦ φ σ' τ) σ ^ 2 := by positivity
  have hsq : 0 < (1 + deriv (fun τ' ↦ φ σ τ') τ) ^ 2 := by linarith
  exact sq_pos_iff.mp hsq

/-- Carrier–Greenspan hodograph linearization equivalence: when `(η, u)` and `(ψ, φ)` are
differentiable and locally linked by `cgtForward` and `cgtInverse` with non-vanishing inverse
Jacobian, the non-linear shallow water equations at `(x, t)` hold if and only if the linear
hyperbolic hodograph system holds at `(σ, τ) = cgtForward η u (x, t)`. -/
theorem satisfiesShallowWaterAt_iff_satisfiesHodographSystemAt
    {m : ℝ} {η u ψ φ : ℝ → ℝ → ℝ} {x t σ τ : ℝ}
    (hpt : cgtForward η u (x, t) = (σ, τ))
    (hinv0 : cgtInverse ψ φ (σ, τ) = (x, t))
    (hinv : ∀ᶠ q in 𝓝 (σ, τ), cgtForward η u (cgtInverse ψ φ q) = q)
    (hlink : φ σ τ = u x t)
    (hη : DifferentiableAt ℝ (Function.uncurry η) (x, t))
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (σ, τ))
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ))
    (hjac : cgtInverseJacobian ψ φ σ τ ≠ 0) :
    SatisfiesShallowWaterAt m η u x t ↔ SatisfiesHodographSystemAt m ψ φ σ τ := by
  have hm := cgt_jacobian_matrix_mul_eq_one_of_local_inverse hinv hη hu hψ hφ hinv0
  rcases hm with ⟨⟨e1, e2, e3, e4⟩, ⟨r1, r2, r3, r4⟩⟩
  set J : ℝ := cgtInverseJacobian ψ φ σ τ
  set σ_x : ℝ := 1 + deriv (fun x' ↦ η x' t) x
  set σ_t : ℝ := deriv (fun t' ↦ η x t') t
  set τ_x : ℝ := -deriv (fun x' ↦ u x' t) x
  set τ_t : ℝ := 1 - deriv (fun t' ↦ u x t') t
  set x_σ : ℝ := 1 - deriv (fun σ' ↦ ψ σ' τ) σ + φ σ τ * deriv (fun σ' ↦ φ σ' τ) σ
  set x_τ : ℝ := -deriv (fun τ' ↦ ψ σ τ') τ + φ σ τ * deriv (fun τ' ↦ φ σ τ') τ
  set t_σ : ℝ := deriv (fun σ' ↦ φ σ' τ) σ
  set t_τ : ℝ := 1 + deriv (fun τ' ↦ φ σ τ') τ
  have hJ_eq : J = x_σ * t_τ - x_τ * t_σ := rfl
  have hσx_eq : J * σ_x = t_τ := by
    calc
      J * σ_x = (x_σ * t_τ - x_τ * t_σ) * σ_x := by rw [hJ_eq]
      _ = t_τ * (x_σ * σ_x + x_τ * τ_x) - x_τ * (t_σ * σ_x + t_τ * τ_x) := by ring
      _ = t_τ * 1 - x_τ * 0 := by rw [r1, r3]
      _ = t_τ := by ring
  have hσt_eq : J * σ_t = -x_τ := by
    calc
      J * σ_t = (x_σ * t_τ - x_τ * t_σ) * σ_t := by rw [hJ_eq]
      _ = t_τ * (x_σ * σ_t + x_τ * τ_t) - x_τ * (t_σ * σ_t + t_τ * τ_t) := by ring
      _ = t_τ * 0 - x_τ * 1 := by rw [r2, r4]
      _ = -x_τ := by ring
  have hτx_eq : J * τ_x = -t_σ := by
    calc
      J * τ_x = (x_σ * t_τ - x_τ * t_σ) * τ_x := by rw [hJ_eq]
      _ = x_σ * (t_σ * σ_x + t_τ * τ_x) - t_σ * (x_σ * σ_x + x_τ * τ_x) := by ring
      _ = x_σ * 0 - t_σ * 1 := by rw [r3, r1]
      _ = -t_σ := by ring
  have hτt_eq : J * τ_t = x_σ := by
    calc
      J * τ_t = (x_σ * t_τ - x_τ * t_σ) * τ_t := by rw [hJ_eq]
      _ = x_σ * (t_σ * σ_t + t_τ * τ_t) - t_σ * (x_σ * σ_t + x_τ * τ_t) := by ring
      _ = x_σ * 1 - t_σ * 0 := by rw [r4, r2]
      _ = x_σ := by ring
  have hη_x_eq : deriv (fun x' ↦ x' + η x' t) x = σ_x := by
    have hηx0 :=
      ((hasFDerivAt_uncurry hη).comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).differentiableAt
    have hηx : DifferentiableAt ℝ (fun x' ↦ η x' t) x := by
      simpa [Function.comp_def] using hηx0
    rw [deriv_fun_add differentiableAt_fun_id hηx, deriv_id'']
  have hσ_val : x + η x t = σ := by
    have := congrArg Prod.fst hpt
    simpa [cgtForward] using this
  have hmass_scaled :
      J * (deriv (fun t' ↦ η x t') t + u x t * deriv (fun x' ↦ x' + η x' t) x +
          (m / (m + 1)) * (x + η x t) * deriv (fun x' ↦ u x' t) x) =
        deriv (fun τ' ↦ ψ σ τ') τ + (m / (m + 1)) * σ * deriv (fun σ' ↦ φ σ' τ) σ + φ σ τ := by
    rw [hη_x_eq, hσ_val, ← hlink]
    have h1 : J * deriv (fun t' ↦ η x t') t = -x_τ := hσt_eq
    have h2 : J * deriv (fun x' ↦ u x' t) x = t_σ := by
      have : J * (-deriv (fun x' ↦ u x' t) x) = -t_σ := hτx_eq
      linarith
    have h3 : J * σ_x = t_τ := hσx_eq
    calc
      J * (σ_t + φ σ τ * σ_x + (m / (m + 1)) * σ * deriv (fun x' ↦ u x' t) x)
          = (J * σ_t) + φ σ τ * (J * σ_x) +
              (m / (m + 1)) * σ * (J * deriv (fun x' ↦ u x' t) x) := by ring
      _ = -x_τ + φ σ τ * t_τ + (m / (m + 1)) * σ * t_σ := by rw [h1, h3, h2]
      _ = -(-deriv (fun τ' ↦ ψ σ τ') τ + φ σ τ * deriv (fun τ' ↦ φ σ τ') τ) +
            φ σ τ * (1 + deriv (fun τ' ↦ φ σ τ') τ) +
            (m / (m + 1)) * σ * deriv (fun σ' ↦ φ σ' τ) σ := rfl
      _ = deriv (fun τ' ↦ ψ σ τ') τ + (m / (m + 1)) * σ * deriv (fun σ' ↦ φ σ' τ) σ +
            φ σ τ := by ring
  have hmom_scaled :
      J * (deriv (fun t' ↦ u x t') t + u x t * deriv (fun x' ↦ u x' t) x +
          deriv (fun x' ↦ η x' t) x) =
        deriv (fun τ' ↦ φ σ τ') τ + deriv (fun σ' ↦ ψ σ' τ) σ := by
    rw [← hlink]
    have h1 : J * deriv (fun t' ↦ u x t') t = J - x_σ := by
      have : J * (1 - deriv (fun t' ↦ u x t') t) = x_σ := hτt_eq
      linarith
    have h2 : J * deriv (fun x' ↦ u x' t) x = t_σ := by
      have : J * (-deriv (fun x' ↦ u x' t) x) = -t_σ := hτx_eq
      linarith
    have h3 : J * deriv (fun x' ↦ η x' t) x = t_τ - J := by
      have : J * (1 + deriv (fun x' ↦ η x' t) x) = t_τ := hσx_eq
      linarith
    calc
      J * (deriv (fun t' ↦ u x t') t + φ σ τ * deriv (fun x' ↦ u x' t) x +
          deriv (fun x' ↦ η x' t) x)
          = (J * deriv (fun t' ↦ u x t') t) + φ σ τ * (J * deriv (fun x' ↦ u x' t) x) +
              (J * deriv (fun x' ↦ η x' t) x) := by ring
      _ = (J - x_σ) + φ σ τ * t_σ + (t_τ - J) := by rw [h1, h2, h3]
      _ = -(1 - deriv (fun σ' ↦ ψ σ' τ) σ + φ σ τ * deriv (fun σ' ↦ φ σ' τ) σ) +
            φ σ τ * deriv (fun σ' ↦ φ σ' τ) σ + (1 + deriv (fun τ' ↦ φ σ τ') τ) := by
          dsimp [x_σ, t_σ, t_τ]; ring
      _ = deriv (fun τ' ↦ φ σ τ') τ + deriv (fun σ' ↦ ψ σ' τ) σ := by ring
  rw [satisfiesShallowWaterAt_def, satisfiesHodographSystemAt_def]
  constructor
  · rintro ⟨hmass, hmom⟩
    have h1 : J * (deriv (fun t' ↦ η x t') t + u x t * deriv (fun x' ↦ x' + η x' t) x +
        (m / (m + 1)) * (x + η x t) * deriv (fun x' ↦ u x' t) x) = 0 := by
      rw [hmass, mul_zero]
    have h2 : J * (deriv (fun t' ↦ u x t') t + u x t * deriv (fun x' ↦ u x' t) x +
        deriv (fun x' ↦ η x' t) x) = 0 := by
      rw [hmom, mul_zero]
    rw [hmass_scaled] at h1
    rw [hmom_scaled] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨hh1, hh2⟩
    have h1 : J * (deriv (fun t' ↦ η x t') t + u x t * deriv (fun x' ↦ x' + η x' t) x +
        (m / (m + 1)) * (x + η x t) * deriv (fun x' ↦ u x' t) x) = 0 := by
      rw [hmass_scaled, hh1]
    have h2 : J * (deriv (fun t' ↦ u x t') t + u x t * deriv (fun x' ↦ u x' t) x +
        deriv (fun x' ↦ η x' t) x) = 0 := by
      rw [hmom_scaled, hh2]
    exact ⟨(mul_eq_zero.mp h1).resolve_left hjac, (mul_eq_zero.mp h2).resolve_left hjac⟩

end CarrierGreenspan

end Papers.arxiv_2502_07793
