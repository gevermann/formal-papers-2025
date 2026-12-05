/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Gheorghe, Andrei Stan, "Stratified
   equatorial flows in cylindrical coordinates with surface tension", arXiv:2506.08016,
   https://arxiv.org/abs/2506.08016, DOI: https://doi.org/10.1007/s00605-024-02007-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.IntervalJetSpace
public import Papers.arxiv_2506_08016.FlowPressure

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Non-Dimensional Free-Surface Functional and Fréchet Linearization

This module formalizes the Bernoulli-type dynamic boundary relation, non-dimensionalization,
Banach-space functional `freeSurfaceFunctional`, equilibrium surface pressure `undisturbedPressure`,
directional Gateaux limits, and full partial Fréchet linearization in Sections 3.1 and 3.2
(lines 344–455) of *Stratified equatorial flows in cylindrical coordinates with surface tension*
(`arXiv:2506.08016v1`):

1. **Bernoulli-type dynamic boundary relation and non-dimensionalization**: defines
   `SatisfiesBernoulliRelation`, `nondimHeight`, `dimHeight`, `nondimPressure`, `dimPressure`, and
   `capillaryJetExpr`, proving equivalence with `SatisfiesDynamicBC` for `azimuthalPressure` and
   exact `1 / R` scaling of the cylindrical mean curvature under `h(θ) = R \mathcal{H}(θ)`.
2. **Non-dimensional Banach-space functional and equilibrium state**: defines the open admissible
   neighborhood `admissibleSurfaceSet ε ⊆ C^2[0, ε]`, the capillary operator `capillaryCurvatureOp`,
   the functional `freeSurfaceFunctional`, and the undisturbed pressure `undisturbedPressure`,
   proving `freeSurfaceFunctional_zero_undisturbedPressure` (`\mathcal{F}(0, \mathcal{P}_0) = 0`)
   together with counterexamples refuting the omitted `1 / P_atm` factor in `\label{eq:36}` and the
   omitted `1 / R` factor in `\label{eq:44}`.
3. **Fréchet differentiability and linearized differential operator**: establishes continuous
   partial Fréchet differentiability of `freeSurfaceFunctional` across `admissibleSurfaceSet ε` via
   fiberwise Nemytskii superposition, proves the directional derivative limits `\label{eq:40}` and
   `\label{eq:43}`, and identifies `D_{\mathcal{H}} \mathcal{F}(0, \mathcal{P}_0)` with the
   second-order linear differential operator `d \mathcal{H}'' + γ \mathcal{H}`
   (`ContDiff.ContDiffIccMap.secondOrderLinearCLM`).

## Main declarations

- `Papers.arxiv_2506_08016.SatisfiesBernoulliRelation`,
  `Papers.arxiv_2506_08016.satisfiesDynamicBC_azimuthalPressure_iff_bernoulli`,
  `Papers.arxiv_2506_08016.nondimHeight`, `Papers.arxiv_2506_08016.dimHeight`,
  `Papers.arxiv_2506_08016.nondimPressure`, `Papers.arxiv_2506_08016.dimPressure`,
  `Papers.arxiv_2506_08016.capillaryJetExpr`,
  `Papers.arxiv_2506_08016.satisfiesBernoulliRelation_dim_iff_nondim`
- `Papers.arxiv_2506_08016.admissibleSurfaceSet`,
  `Papers.arxiv_2506_08016.isOpen_admissibleSurfaceSet`,
  `Papers.arxiv_2506_08016.capillaryCurvatureOp`,
  `Papers.arxiv_2506_08016.freeSurfaceFunctional`,
  `Papers.arxiv_2506_08016.undisturbedPressure`,
  `Papers.arxiv_2506_08016.freeSurfaceFunctional_zero_undisturbedPressure`
- `Papers.arxiv_2506_08016.not_unrepaired_functional_zero_at_undisturbedPressure`,
  `Papers.arxiv_2506_08016.not_hasDerivAt_capillaryTerm_without_radius`
- `Papers.arxiv_2506_08016.capillaryCoeff`, `Papers.arxiv_2506_08016.surfacePotential`,
  `Papers.arxiv_2506_08016.hasDerivAt_hydrostatic_azimuthal_scale`,
  `Papers.arxiv_2506_08016.hasDerivAt_capillaryJetExpr_scale`,
  `Papers.arxiv_2506_08016.hasDerivAt_capillaryCurvatureOp_scale`,
  `Papers.arxiv_2506_08016.dFreeSurfaceFunctional`,
  `Papers.arxiv_2506_08016.hasFDerivAt_freeSurfaceFunctional_fst`,
  `Papers.arxiv_2506_08016.continuousOn_dFreeSurfaceFunctional`,
  `Papers.arxiv_2506_08016.continuousOn_freeSurfaceFunctional_swap`,
  `Papers.arxiv_2506_08016.dFreeSurfaceFunctional_zero_eq_secondOrderLinearCLM`

## Source correspondence

Corresponds to `formatul_revistei.tex` (lines 344–455):
- `\label{eq:34}` (lines 344–353): `SatisfiesBernoulliRelation`,
  `satisfiesDynamicBC_azimuthalPressure_iff_bernoulli`
- `\label{eq:35}` (lines 354–364): `nondimHeight`, `dimHeight`, `nondimPressure`, `dimPressure`,
  `capillaryJetExpr`, `cylindricalDiv_dimHeight_eq_div_mul_capillaryJetExpr`,
  `satisfiesBernoulliRelation_dim_iff_nondim`
- `\label{ec implicita}`, `\label{eq:36}` (lines 372–383): `admissibleSurfaceSet`,
  `capillaryCurvatureOp`, `freeSurfaceFunctional`, `freeSurfaceFunctional_apply`,
  `continuousOn_freeSurfaceFunctional_swap`
- `\label{eq:37}`, `\label{eq:38}` (lines 389–396): `undisturbedPressure`,
  `undisturbedPressure_apply`, `freeSurfaceFunctional_zero_undisturbedPressure`,
  `not_unrepaired_functional_zero_at_undisturbedPressure`
- `\label{eq:40}` (lines 399–418): `hasDerivAt_hydrostatic_azimuthal_scale`
- `\label{eq:43}` (lines 419–445): `hasDerivAt_capillaryJetExpr_scale`,
  `hasDerivAt_capillaryCurvatureOp_scale`
- `\label{eq:44}`, `\label{ec diff principala}` (lines 446–454): `capillaryCoeff`,
  `surfacePotential`, `dFreeSurfaceFunctional`, `hasFDerivAt_freeSurfaceFunctional_fst`,
  `continuousOn_dFreeSurfaceFunctional`, `dFreeSurfaceFunctional_zero_eq_secondOrderLinearCLM`,
  `dFreeSurfaceFunctional_zero_apply`, `not_hasDerivAt_capillaryTerm_without_radius`

## Formalization Notes

1. **Non-dimensional scaling factors in `\label{eq:35}` and `\label{eq:36}` (lines 356–360,
   378–380)**: Dividing `\label{eq:34}` by `P_atm` requires multiplying the second integral
   `∫ [F(y)/y + H(y, θ)] dy` by `1 / P_atm` (present in `\label{eq:38}`, line 395, and
   `\label{eq:40}`, line 415, but omitted in `\label{eq:35}` and `\label{eq:36}`), and keeping the
   linear factor `(1 + \mathcal{H}) \mathcal{H}_{θθ}` from Erratum 1 (`Kinematics.lean`). Without
   `1 / P_atm`, `\mathcal{F}(0, \mathcal{P}_0) = 0` fails whenever `P_atm ≠ 1`
   and the integral is nonzero (`not_unrepaired_functional_zero_at_undisturbedPressure`).
2. **Radius factor in linearized capillary coefficient (`\label{eq:44}` and line 450)**: Since
   `\label{eq:36}` and line 403 carry prefactor `-σ / (R P_atm)` on `J(\mathcal{H})` and
   `DJ(0)(\mathcal{H}) = -(\mathcal{H}_{θθ} + \mathcal{H})`, the capillary part
   of `D_{\mathcal{H}} \mathcal{F}(0, \mathcal{P}_0)(\mathcal{H})` is
   `(σ / (R P_atm)) (\mathcal{H}_{θθ} + \mathcal{H})`, i.e. `d = σ / (R P_atm)`, rather than
   `σ / P_atm` (`not_hasDerivAt_capillaryTerm_without_radius`).
-/

public section

noncomputable section

open ContDiff Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ContinuousMap Interval

namespace Papers.arxiv_2506_08016

/-! ### Section 1: Bernoulli Relation and Non-Dimensionalization -/

/-- Bernoulli-type free-surface pressure balance on `r = R + h(θ)` obtained by combining the exact
stratified azimuthal pressure `azimuthalPressure` with the cylindrical capillary curvature jump. -/
def SatisfiesBernoulliRelation (g a p₀ R σ : ℝ) (ρ : ℝ → ℝ → ℝ) (F h P : ℝ → ℝ) (θ : ℝ) : Prop :=
  P θ = p₀ - g * (∫ ξ in a..(R + h θ), ρ ξ θ) +
      (∫ y in (a * Real.cos θ)..((R + h θ) * Real.cos θ), (F y / y + stratifiedH g ρ y θ)) -
      (∫ ξ in (0 : ℝ)..θ, Real.tan ξ * F (a * Real.cos ξ)) -
      a * (∫ ξ in (0 : ℝ)..θ, Real.sin ξ * stratifiedH g ρ (a * Real.cos ξ) ξ) -
      σ * (((R + h θ) ^ 2 + 2 * deriv h θ ^ 2) / ((R + h θ) ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ) -
        ((R + h θ) * deriv (deriv h) θ) / ((R + h θ) ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ))

theorem satisfiesBernoulliRelation_def (g a p₀ R σ : ℝ) (ρ : ℝ → ℝ → ℝ) (F h P : ℝ → ℝ)
    (θ : ℝ) :
    SatisfiesBernoulliRelation g a p₀ R σ ρ F h P θ ↔
      P θ = p₀ - g * (∫ ξ in a..(R + h θ), ρ ξ θ) +
          (∫ y in (a * Real.cos θ)..((R + h θ) * Real.cos θ), (F y / y + stratifiedH g ρ y θ)) -
          (∫ ξ in (0 : ℝ)..θ, Real.tan ξ * F (a * Real.cos ξ)) -
          a * (∫ ξ in (0 : ℝ)..θ, Real.sin ξ * stratifiedH g ρ (a * Real.cos ξ) ξ) -
          σ * (((R + h θ) ^ 2 + 2 * deriv h θ ^ 2) /
                ((R + h θ) ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ) -
            ((R + h θ) * deriv (deriv h) θ) /
              ((R + h θ) ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ)) := by exact Iff.rfl

/-- Under `0 < R + h θ` and `DifferentiableAt ℝ (deriv h) θ`, the 3D dynamic boundary condition
`SatisfiesDynamicBC` for `azimuthalPressure` is equivalent to `SatisfiesBernoulliRelation`. -/
theorem satisfiesDynamicBC_azimuthalPressure_iff_bernoulli {g a p₀ R σ : ℝ} {ρ : ℝ → ℝ → ℝ}
    {F h P : ℝ → ℝ} {t θ z : ℝ} (hr : 0 < R + h θ) (hh : DifferentiableAt ℝ (deriv h) θ) :
    SatisfiesDynamicBC R σ (fun _ r' θ' _ ↦ azimuthalPressure g a p₀ ρ F r' θ')
        (fun θ' _ ↦ P θ') (fun θ' _ ↦ h θ') t θ z ↔
      SatisfiesBernoulliRelation g a p₀ R σ ρ F h P θ := by
  rw [satisfiesDynamicBC_azimuthal_eq_curvature_iff hr hh, satisfiesBernoulliRelation_def,
    azimuthalPressure_def]

/-- Non-dimensional free-surface height perturbation `\mathcal{H}(θ) := h(θ) / R`. -/
def nondimHeight (R : ℝ) (h : ℝ → ℝ) (θ : ℝ) : ℝ := h θ / R

theorem nondimHeight_def (R : ℝ) (h : ℝ → ℝ) : nondimHeight R h = fun θ ↦ h θ / R := by rfl
@[simp, grind =] theorem nondimHeight_apply (R : ℝ) (h : ℝ → ℝ) (θ : ℝ) :
    nondimHeight R h θ = h θ / R := by rfl

/-- Dimensional free-surface height perturbation `h(θ) := R \mathcal{H}(θ)`. -/
def dimHeight (R : ℝ) (H : ℝ → ℝ) (θ : ℝ) : ℝ := R * H θ

theorem dimHeight_def (R : ℝ) (H : ℝ → ℝ) : dimHeight R H = fun θ ↦ R * H θ := by rfl
@[simp, grind =] theorem dimHeight_apply (R : ℝ) (H : ℝ → ℝ) (θ : ℝ) :
    dimHeight R H θ = R * H θ := by rfl

@[simp] theorem nondimHeight_dimHeight {R : ℝ} (hR : R ≠ 0) (H : ℝ → ℝ) :
    nondimHeight R (dimHeight R H) = H := by ext θ; simp [mul_div_cancel_left₀ _ hR]

@[simp] theorem dimHeight_nondimHeight {R : ℝ} (hR : R ≠ 0) (h : ℝ → ℝ) :
    dimHeight R (nondimHeight R h) = h := by ext θ; simp [mul_div_cancel₀ _ hR]

/-- Non-dimensional surface pressure `\mathcal{P}(θ) := P(θ) / P_atm`. -/
def nondimPressure (P_atm : ℝ) (P : ℝ → ℝ) (θ : ℝ) : ℝ := P θ / P_atm

theorem nondimPressure_def (P_atm : ℝ) (P : ℝ → ℝ) :
    nondimPressure P_atm P = fun θ ↦ P θ / P_atm := by rfl
@[simp, grind =] theorem nondimPressure_apply (P_atm : ℝ) (P : ℝ → ℝ) (θ : ℝ) :
    nondimPressure P_atm P θ = P θ / P_atm := by rfl

/-- Dimensional surface pressure `P(θ) := P_atm \mathcal{P}(θ)`. -/
def dimPressure (P_atm : ℝ) (Pbar : ℝ → ℝ) (θ : ℝ) : ℝ := P_atm * Pbar θ

theorem dimPressure_def (P_atm : ℝ) (Pbar : ℝ → ℝ) :
    dimPressure P_atm Pbar = fun θ ↦ P_atm * Pbar θ := by rfl
@[simp, grind =] theorem dimPressure_apply (P_atm : ℝ) (Pbar : ℝ → ℝ) (θ : ℝ) :
    dimPressure P_atm Pbar θ = P_atm * Pbar θ := by rfl

@[simp] theorem nondimPressure_dimPressure {P_atm : ℝ} (hP : P_atm ≠ 0) (Pbar : ℝ → ℝ) :
    nondimPressure P_atm (dimPressure P_atm Pbar) = Pbar := by
  ext θ; simp [mul_div_cancel_left₀ _ hP]

@[simp] theorem dimPressure_nondimPressure {P_atm : ℝ} (hP : P_atm ≠ 0) (P : ℝ → ℝ) :
    dimPressure P_atm (nondimPressure P_atm P) = P := by ext θ; simp [mul_div_cancel₀ _ hP]

/-- Non-dimensional fiberwise capillary curvature expression
`((1 + y₀)^2 + 2 y₁^2) / ((1 + y₀)^2 + y₁^2)^{3/2} -
  ((1 + y₀) y₂) / ((1 + y₀)^2 + y₁^2)^{3/2}`. -/
def capillaryJetExpr (y₀ y₁ y₂ : ℝ) : ℝ :=
  ((1 + y₀) ^ 2 + 2 * y₁ ^ 2) / ((1 + y₀) ^ 2 + y₁ ^ 2) ^ (3 / 2 : ℝ) -
    ((1 + y₀) * y₂) / ((1 + y₀) ^ 2 + y₁ ^ 2) ^ (3 / 2 : ℝ)

theorem capillaryJetExpr_def (y₀ y₁ y₂ : ℝ) :
    capillaryJetExpr y₀ y₁ y₂ =
      ((1 + y₀) ^ 2 + 2 * y₁ ^ 2) / ((1 + y₀) ^ 2 + y₁ ^ 2) ^ (3 / 2 : ℝ) -
        ((1 + y₀) * y₂) / ((1 + y₀) ^ 2 + y₁ ^ 2) ^ (3 / 2 : ℝ) := by rfl

@[simp, grind =]
theorem capillaryJetExpr_zero : capillaryJetExpr 0 0 0 = 1 := by
  norm_num [capillaryJetExpr]

private lemma rpow_three_div_two_mul_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a ^ 2 * b) ^ (3 / 2 : ℝ) = a ^ 3 * b ^ (3 / 2 : ℝ) := by
  rw [Real.mul_rpow (sq_nonneg a) hb.le, ← Real.rpow_natCast_mul ha.le]
  norm_num

/-- Under `h(θ) = R \mathcal{H}(θ)` with `0 < R` and `0 < 1 + \mathcal{H}(θ)`, the cylindrical
divergence of the outward unit normal scales by `1 / R` times `capillaryJetExpr`. -/
theorem cylindricalDiv_dimHeight_eq_div_mul_capillaryJetExpr {R : ℝ} {H : ℝ → ℝ} {θ z : ℝ}
    (hR : 0 < R) (hH : 0 < 1 + H θ) (hdH : DifferentiableAt ℝ (deriv H) θ) :
    cylindricalDiv (surfaceUnitNormal fun θ' _ ↦ dimHeight R H θ')
        (R + dimHeight R H θ) θ z =
      (1 / R) * capillaryJetExpr (H θ) (deriv H θ) (deriv (deriv H) θ) := by
  have hr : 0 < R + dimHeight R H θ := by
    simpa only [dimHeight_apply, ← mul_one_add] using mul_pos hR hH
  have hd1_eq : deriv (dimHeight R H) = fun η ↦ R * deriv H η := by
    ext η; exact deriv_const_mul_field R
  have hd_dim : DifferentiableAt ℝ (deriv (dimHeight R H)) θ := by
    rw [hd1_eq]; exact hdH.const_mul R
  rw [cylindricalDiv_surfaceUnitNormal_freeSurface hr hd_dim, hd1_eq,
    deriv_const_mul_field R, dimHeight_apply]
  have hsum_pos : 0 < (1 + H θ) ^ 2 + deriv H θ ^ 2 := by positivity
  have hR_sum : (R + R * H θ) ^ 2 + (R * deriv H θ) ^ 2 =
      R ^ 2 * ((1 + H θ) ^ 2 + deriv H θ ^ 2) := by ring
  rw [hR_sum, rpow_three_div_two_mul_pos hR hsum_pos, capillaryJetExpr_def]
  have hR_ne : R ≠ 0 := hR.ne'
  have hpow_ne : ((1 + H θ) ^ 2 + deriv H θ ^ 2) ^ (3 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hsum_pos _).ne'
  field_simp

/-- Non-dimensionalized Bernoulli equivalence: for `0 < R`, `P_atm ≠ 0`, `0 < 1 + H θ`, and
`DifferentiableAt ℝ (deriv H) θ`, `SatisfiesBernoulliRelation` for `dimHeight R H` and
`dimPressure P_atm Pbar` is equivalent to the non-dimensional pressure balance. -/
theorem satisfiesBernoulliRelation_dim_iff_nondim {g a p₀ R P_atm σ : ℝ} {ρ : ℝ → ℝ → ℝ}
    {F H Pbar : ℝ → ℝ} {θ : ℝ} (hR : 0 < R) (hP : P_atm ≠ 0) (hH : 0 < 1 + H θ)
    (hdH : DifferentiableAt ℝ (deriv H) θ) :
    SatisfiesBernoulliRelation g a p₀ R σ ρ F (dimHeight R H) (dimPressure P_atm Pbar) θ ↔
      Pbar θ = -(g / P_atm) * (∫ ξ in a..((1 + H θ) * R), ρ ξ θ) +
        (1 / P_atm) *
          (∫ y in (a * Real.cos θ)..((1 + H θ) * R * Real.cos θ),
            (F y / y + stratifiedH g ρ y θ)) -
        (σ / (R * P_atm)) * capillaryJetExpr (H θ) (deriv H θ) (deriv (deriv H) θ) +
        pressureConst g a p₀ ρ F θ / P_atm := by
  have hr : 0 < R + dimHeight R H θ := by
    simpa only [dimHeight_apply, ← mul_one_add] using mul_pos hR hH
  have hd1_eq : deriv (dimHeight R H) = fun η ↦ R * deriv H η := by
    ext η; exact deriv_const_mul_field R
  have hd_dim : DifferentiableAt ℝ (deriv (dimHeight R H)) θ := by
    rw [hd1_eq]; exact hdH.const_mul R
  rw [← satisfiesDynamicBC_azimuthalPressure_iff_bernoulli (t := 0) (z := 0) hr hd_dim,
    satisfiesDynamicBC_azimuthal_iff,
    cylindricalDiv_dimHeight_eq_div_mul_capillaryJetExpr hR hH hdH,
    azimuthalPressure_eq_add_pressureConst, dimPressure_apply, dimHeight_apply]
  have hrad : R + R * H θ = (1 + H θ) * R := by ring
  rw [hrad]
  constructor <;> intro h
  · apply mul_left_cancel₀ hP
    calc P_atm * Pbar θ
        = -g * (∫ ξ in a..((1 + H θ) * R), ρ ξ θ) +
            (∫ y in (a * Real.cos θ)..((1 + H θ) * R * Real.cos θ),
              (F y / y + stratifiedH g ρ y θ)) +
            pressureConst g a p₀ ρ F θ -
            σ * (1 / R * capillaryJetExpr (H θ) (deriv H θ) (deriv (deriv H) θ)) := by linarith
      _ = P_atm * (-(g / P_atm) * (∫ ξ in a..((1 + H θ) * R), ρ ξ θ) +
            (1 / P_atm) *
              (∫ y in (a * Real.cos θ)..((1 + H θ) * R * Real.cos θ),
                (F y / y + stratifiedH g ρ y θ)) -
            (σ / (R * P_atm)) * capillaryJetExpr (H θ) (deriv H θ) (deriv (deriv H) θ) +
            pressureConst g a p₀ ρ F θ / P_atm) := by
          have hR_ne : R ≠ 0 := hR.ne'
          field_simp; ring
  · rw [h]
    have hR_ne : R ≠ 0 := hR.ne'
    field_simp; ring

/-! ### Section 2: Functional `\mathcal{F}(\mathcal{H}, \mathcal{P})` and `\mathcal{P}_0` -/

/-- Open neighborhood `{H ∈ C^2([0, ε], ℝ) | ∀ θ ∈ [0, ε], 0 < 1 + H(θ)}` of admissible
non-dimensional surface profiles avoiding radial collapse `1 + H(θ) = 0`. -/
def admissibleSurfaceSet (ε : ℝ) : Set (ContDiffIccMap 2 0 ε ℝ) :=
  {H | ∀ θ : Set.Icc 0 ε, 0 < 1 + H θ}

@[simp, grind =]
theorem mem_admissibleSurfaceSet_iff {ε : ℝ} {H : ContDiffIccMap 2 0 ε ℝ} :
    H ∈ admissibleSurfaceSet ε ↔ ∀ θ : Set.Icc 0 ε, 0 < 1 + H θ := by exact Iff.rfl

/-- `admissibleSurfaceSet ε` is open in `ContDiffIccMap 2 0 ε ℝ`. -/
theorem isOpen_admissibleSurfaceSet (ε : ℝ) : IsOpen (admissibleSurfaceSet ε) := by
  have heq : admissibleSurfaceSet ε =
      ContDiffIccMap.toContinuousMapCLM ⁻¹'
        {u : C(Set.Icc 0 ε, ℝ) | ∀ θ, u θ ∈ Set.Ioi (-1)} := by
    ext H; simp only [mem_admissibleSurfaceSet_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      ContDiffIccMap.toContinuousMapCLM_apply, ContDiffIccMap.toContinuousMap_apply, Set.mem_Ioi]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq]
  exact (ContinuousMap.isOpen_setOf_forall_mem isOpen_Ioi).preimage
    ContDiffIccMap.toContinuousMapCLM.continuous

/-- The undisturbed profile `0` lies in `admissibleSurfaceSet ε`. -/
theorem zero_mem_admissibleSurfaceSet (ε : ℝ) :
    (0 : ContDiffIccMap 2 0 ε ℝ) ∈ admissibleSurfaceSet ε := fun _ ↦ by simp

/-- Continuous linear 2-jet map sending `H ∈ C^2([0, ε], ℝ)` to `θ ↦ ((H(θ), H'(θ)), H''(θ))`. -/
def jet2CLM (ε : ℝ) :
    ContDiffIccMap 2 0 ε ℝ →L[ℝ] C(Set.Icc 0 ε, (ℝ × ℝ) × ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun H ↦
        ⟨fun θ ↦ ((H θ, ContDiffIccMap.iteratedDerivCLM 1 H θ),
            ContDiffIccMap.iteratedDerivCLM 2 H θ),
          ((H.toContinuousMap.continuous.prodMk
            (ContDiffIccMap.iteratedDerivCLM 1 H).continuous).prodMk
              (ContDiffIccMap.iteratedDerivCLM 2 H).continuous)⟩
      map_add' := fun u v ↦ by ext θ <;> simp
      map_smul' := fun c u ↦ by ext θ <;> simp }
    1 fun H ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg H)).2 fun θ ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, Prod.norm_mk, max_le_iff]
      refine ⟨⟨H.norm_apply_le θ, ?_⟩, ?_⟩
      · exact ((ContDiffIccMap.iteratedDerivCLM 1 H).norm_coe_le_norm θ).trans
          (ContDiffIccMap.iteratedDerivCLM_eq_iteratedDerivMap 1 H ▸ H.norm_iteratedDerivMap_le 1)
      · exact ((ContDiffIccMap.iteratedDerivCLM 2 H).norm_coe_le_norm θ).trans
          (ContDiffIccMap.iteratedDerivCLM_eq_iteratedDerivMap 2 H ▸ H.norm_iteratedDerivMap_le 2)

@[simp, grind =]
theorem jet2CLM_apply (ε : ℝ) (H : ContDiffIccMap 2 0 ε ℝ) (θ : Set.Icc 0 ε) :
    jet2CLM ε H θ =
      ((H θ, ContDiffIccMap.iteratedDerivCLM 1 H θ),
        ContDiffIccMap.iteratedDerivCLM 2 H θ) := by rfl

/-- Non-dimensional capillary curvature operator `J : C^2([0, ε], ℝ) → C([0, ε], ℝ)`. -/
def capillaryCurvatureOp (ε : ℝ) (H : ContDiffIccMap 2 0 ε ℝ) : C(Set.Icc 0 ε, ℝ) :=
  ContinuousMap.mkD
    (fun θ : Set.Icc 0 ε ↦
      capillaryJetExpr (H θ) (ContDiffIccMap.iteratedDerivCLM 1 H θ)
        (ContDiffIccMap.iteratedDerivCLM 2 H θ)) 0

private lemma continuous_capillaryCurvature_of_admissible {ε : ℝ}
    {H : ContDiffIccMap 2 0 ε ℝ} (hH : H ∈ admissibleSurfaceSet ε) :
    Continuous (fun θ : Set.Icc 0 ε ↦
      capillaryJetExpr (H θ) (ContDiffIccMap.iteratedDerivCLM 1 H θ)
        (ContDiffIccMap.iteratedDerivCLM 2 H θ)) := by
  have h0 : Continuous (fun θ : Set.Icc 0 ε ↦ H θ) := H.toContinuousMap.continuous
  have h1 : Continuous (fun θ : Set.Icc 0 ε ↦ ContDiffIccMap.iteratedDerivCLM 1 H θ) :=
    (ContDiffIccMap.iteratedDerivCLM 1 H).continuous
  have h2 : Continuous (fun θ : Set.Icc 0 ε ↦ ContDiffIccMap.iteratedDerivCLM 2 H θ) :=
    (ContDiffIccMap.iteratedDerivCLM 2 H).continuous
  have hbase : Continuous (fun θ : Set.Icc 0 ε ↦ (1 + H θ) ^ 2 +
      ContDiffIccMap.iteratedDerivCLM 1 H θ ^ 2) := by fun_prop
  have hden : Continuous (fun θ : Set.Icc 0 ε ↦
      ((1 + H θ) ^ 2 + ContDiffIccMap.iteratedDerivCLM 1 H θ ^ 2) ^ (3 / 2 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp hbase
  have hden_ne : ∀ θ : Set.Icc 0 ε,
      ((1 + H θ) ^ 2 + ContDiffIccMap.iteratedDerivCLM 1 H θ ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := fun θ ↦ by
    have hpos : 0 < (1 + H θ) ^ 2 + ContDiffIccMap.iteratedDerivCLM 1 H θ ^ 2 := by
      have := hH θ; positivity
    exact (Real.rpow_pos_of_pos hpos _).ne'
  have hnum1 : Continuous (fun θ : Set.Icc 0 ε ↦
      (1 + H θ) ^ 2 + 2 * ContDiffIccMap.iteratedDerivCLM 1 H θ ^ 2) := by fun_prop
  have hnum2 : Continuous (fun θ : Set.Icc 0 ε ↦
      (1 + H θ) * ContDiffIccMap.iteratedDerivCLM 2 H θ) := by fun_prop
  exact (hnum1.div hden hden_ne).sub (hnum2.div hden hden_ne)

@[simp, grind =]
theorem capillaryCurvatureOp_apply {ε : ℝ} {H : ContDiffIccMap 2 0 ε ℝ}
    (hH : H ∈ admissibleSurfaceSet ε) (θ : Set.Icc 0 ε) :
    capillaryCurvatureOp ε H θ =
      capillaryJetExpr (H θ) (ContDiffIccMap.iteratedDerivCLM 1 H θ)
        (ContDiffIccMap.iteratedDerivCLM 2 H θ) := by
  rw [capillaryCurvatureOp,
    ContinuousMap.mkD_of_continuous (continuous_capillaryCurvature_of_admissible hH)]
  rfl

@[simp]
theorem capillaryCurvatureOp_zero (ε : ℝ) :
    capillaryCurvatureOp ε 0 = 1 := by
  ext θ
  rw [capillaryCurvatureOp_apply (zero_mem_admissibleSurfaceSet ε) θ]
  simp

/-- Non-dimensional free-surface functional `\mathcal{F}(\mathcal{H}, \mathcal{P})` mapping
`C^2([0, ε], ℝ) × C([0, ε], ℝ)` into `C([0, ε], ℝ)`. -/
def freeSurfaceFunctional (ε g a p₀ R P_atm σ : ℝ) (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ContDiffIccMap 2 0 ε ℝ) (P : C(Set.Icc 0 ε, ℝ)) : C(Set.Icc 0 ε, ℝ) :=
  ContinuousMap.mkD
    (fun θ : Set.Icc 0 ε ↦
      -(g / P_atm) * (∫ ξ in a..((1 + H θ) * R), ρ ξ θ.1) +
        (1 / P_atm) *
          (∫ y in (a * Real.cos θ.1)..((1 + H θ) * R * Real.cos θ.1),
            (F y / y + stratifiedH g ρ y θ.1)) +
        pressureConst g a p₀ ρ F θ.1 / P_atm -
        (σ / (R * P_atm)) * capillaryCurvatureOp ε H θ - P θ) 0

/-- Undisturbed non-dimensional surface pressure distribution `\mathcal{P}_0 ∈ C([0, ε], ℝ)`
preserving the spherical equilibrium profile `\mathcal{H} = 0`. -/
def undisturbedPressure (ε g a p₀ R P_atm σ : ℝ) (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ) :
    C(Set.Icc 0 ε, ℝ) :=
  ContinuousMap.mkD
    (fun θ : Set.Icc 0 ε ↦
      -(g / P_atm) * (∫ ξ in a..R, ρ ξ θ.1) +
        (1 / P_atm) *
          (∫ y in (a * Real.cos θ.1)..(R * Real.cos θ.1),
            (F y / y + stratifiedH g ρ y θ.1)) +
        pressureConst g a p₀ ρ F θ.1 / P_atm - σ / (R * P_atm)) 0

private lemma theta_mem_Ioo {ε : ℝ} (hε_lt : ε < Real.pi / 2) (θ : Set.Icc 0 ε) :
    (θ : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨by linarith [Real.pi_pos, θ.2.1], lt_of_le_of_lt θ.2.2 hε_lt⟩

private lemma hasDerivAt_integral_on_open {f : ℝ → ℝ} {W : Set ℝ} {a x : ℝ}
    (hW : IsOpen W) (hWconv : Convex ℝ W) (ha : a ∈ W) (hx : x ∈ W) (hf : ContinuousOn f W) :
    HasDerivAt (fun u ↦ ∫ y in a..u, f y) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.mono (hWconv.ordConnected.uIcc_subset ha hx)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter hW x hx)
    (hf.continuousAt (hW.mem_nhds hx))

private lemma continuousOn_intervalIntegral_param {U : Set (ℝ × ℝ)} {W : Set ℝ}
    (hU : IsOpen U) (hW : Convex ℝ W) {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : ContinuousOn u₁ U) (hu₂ : ContinuousOn u₂ U)
    (hu₁W : ∀ q ∈ U, u₁ q ∈ W) (hu₂W : ∀ q ∈ U, u₂ q ∈ W)
    {Ψ : (ℝ × ℝ) → ℝ → ℝ} (hΨ : ContinuousOn (Function.uncurry Ψ) (U ×ˢ W)) :
    ContinuousOn (fun q ↦ ∫ y in u₁ q..u₂ q, Ψ q y) U := by
  set S := U ×ˢ ([[(0 : ℝ), 1]] : Set ℝ)
  have hfst : ContinuousOn (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) S := continuous_fst.continuousOn
  have hsnd : ContinuousOn (Prod.snd : (ℝ × ℝ) × ℝ → ℝ) S := continuous_snd.continuousOn
  have hlin : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ (u₂ p.1 - u₁ p.1) * p.2 + u₁ p.1) S :=
    (((hu₂.sub hu₁).comp hfst fun _ hp ↦ hp.1).mul hsnd).add (hu₁.comp hfst fun _ hp ↦ hp.1)
  have hmem : ∀ p ∈ S, (p.1, (u₂ p.1 - u₁ p.1) * p.2 + u₁ p.1) ∈ U ×ˢ W := by
    rintro ⟨q, t⟩ ⟨hq, ht0⟩
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using ht0
    refine ⟨hq, ?_⟩
    have hcomb : (1 - t) * u₁ q + t * u₂ q ∈ W := by
      simpa [smul_eq_mul] using
        hW (hu₁W q hq) (hu₂W q hq) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert hcomb using 1
    ring
  have hK : ContinuousOn
      (Function.uncurry fun (q : ℝ × ℝ) (t : ℝ) ↦ Ψ q ((u₂ q - u₁ q) * t + u₁ q)) S :=
    hΨ.comp (hfst.prodMk hlin) hmem
  have hint : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, Ψ q ((u₂ q - u₁ q) * t + u₁ q)) U :=
    contDiffOn_zero.mp ((contDiffOn_zero.mpr hK).parametric_intervalIntegral hU)
  refine ((hu₂.sub hu₁).mul hint).congr fun q _ ↦ ?_
  have hsub := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (Ψ q) (u₂ q - u₁ q) (u₁ q)
  simpa [smul_eq_mul, zero_mul, one_mul, sub_add_cancel] using hsub.symm

private lemma continuous_hydrostatic_integral {ε a R : ℝ} (hε_lt : ε < Real.pi / 2)
    (ha : 0 < a) (hR : 0 < R) {ρ : ℝ → ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    {u : C(Set.Icc 0 ε, ℝ)} (hu : ∀ θ : Set.Icc 0 ε, 0 < 1 + u θ) :
    Continuous (fun θ : Set.Icc 0 ε ↦ ∫ ξ in a..((1 + u θ) * R), ρ ξ θ.1) := by
  let V := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hΨ : ContinuousOn (Function.uncurry fun (p : ℝ × ℝ) (ξ : ℝ) ↦ ρ ξ p.1)
      ((V ×ˢ Set.Ioi (-1 : ℝ)) ×ˢ Set.Ioi 0) :=
    hρ.continuousOn.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst)).continuousOn
      fun _ hp ↦ ⟨hp.2, hp.1.1⟩
  have hu₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (1 + p.2) * R) (V ×ˢ Set.Ioi (-1 : ℝ)) := by
    fun_prop
  have hint : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ ξ in a..((1 + p.2) * R), ρ ξ p.1)
      (V ×ˢ Set.Ioi (-1 : ℝ)) :=
    continuousOn_intervalIntegral_param (isOpen_Ioo.prod isOpen_Ioi)
      (convex_Ioi 0) continuousOn_const hu₂_cont
      (fun _ _ ↦ ha) (fun p hp ↦ mul_pos (by linarith [Set.mem_Ioi.mp hp.2]) hR) hΨ
  exact hint.comp_continuous (continuous_subtype_val.prodMk u.continuous)
    fun θ ↦ ⟨theta_mem_Ioo hε_lt θ, by rw [Set.mem_Ioi]; linarith [hu θ]⟩

private lemma continuous_azimuthal_integral {ε g a R : ℝ} (hε_lt : ε < Real.pi / 2)
    (ha : 0 < a) (hR : 0 < R) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hF : ContinuousOn F (Set.Ioi 0))
    {u : C(Set.Icc 0 ε, ℝ)} (hu : ∀ θ : Set.Icc 0 ε, 0 < 1 + u θ) :
    Continuous (fun θ : Set.Icc 0 ε ↦
      ∫ y in (a * Real.cos θ.1)..((1 + u θ) * R * Real.cos θ.1),
        (F y / y + stratifiedH g ρ y θ.1)) := by
  let V := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let W := V ×ˢ Set.Ioi (-1 : ℝ)
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_Ioi
  have hsnd_W : ContinuousOn Prod.snd (W ×ˢ Set.Ioi (0 : ℝ)) := continuous_snd.continuousOn
  have hθ_W : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) (W ×ˢ Set.Ioi (0 : ℝ)) :=
    (continuous_fst.comp continuous_fst).continuousOn
  have hH_W : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ stratifiedH g ρ q.2 q.1.1)
      (W ×ˢ Set.Ioi (0 : ℝ)) :=
    (continuousOn_stratifiedH g hρ).comp (hsnd_W.prodMk hθ_W) fun _ hq ↦ ⟨hq.2, hq.1.1⟩
  have hΨ : ContinuousOn
      (Function.uncurry fun (p : ℝ × ℝ) (y : ℝ) ↦ F y / y + stratifiedH g ρ y p.1)
      (W ×ˢ Set.Ioi 0) :=
    (((hF.comp hsnd_W fun _ hq ↦ hq.2).div₀ hsnd_W fun _ hq ↦ hq.2.ne').add hH_W).congr
      fun _ _ ↦ by simp only [Function.comp_apply, Function.uncurry_def, Pi.add_apply]
  have hu₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦ a * Real.cos p.1) W := by fun_prop
  have hu₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (1 + p.2) * R * Real.cos p.1) W := by fun_prop
  have hint : ContinuousOn
      (fun p : ℝ × ℝ ↦ ∫ y in (a * Real.cos p.1)..((1 + p.2) * R * Real.cos p.1),
        (F y / y + stratifiedH g ρ y p.1)) W :=
    continuousOn_intervalIntegral_param hW (convex_Ioi 0) hu₁_cont hu₂_cont
      (fun p hp ↦ mul_pos ha (Real.cos_pos_of_mem_Ioo hp.1))
      (fun p hp ↦ mul_pos (mul_pos (by linarith [Set.mem_Ioi.mp hp.2]) hR)
        (Real.cos_pos_of_mem_Ioo hp.1)) hΨ
  exact hint.comp_continuous (continuous_subtype_val.prodMk u.continuous)
    fun θ ↦ ⟨theta_mem_Ioo hε_lt θ, by rw [Set.mem_Ioi]; linarith [hu θ]⟩

private lemma continuous_pressureConst_Icc {ε g a p₀ : ℝ} (hε_lt : ε < Real.pi / 2)
    (ha : 0 < a) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hF : ContinuousOn F (Set.Ioi 0)) :
    Continuous (fun θ : Set.Icc 0 ε ↦ pressureConst g a p₀ ρ F θ.1) := by
  have hC : ContinuousOn (pressureConst g a p₀ ρ F) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    fun θ hθ ↦ (hasDerivAt_pressureConst g p₀ ha hρ hF hθ).continuousAt.continuousWithinAt
  exact hC.comp_continuous continuous_subtype_val (theta_mem_Ioo hε_lt)

/-- Pointwise evaluation of `freeSurfaceFunctional` on `admissibleSurfaceSet ε`. -/
@[simp, grind =]
theorem freeSurfaceFunctional_apply {ε g a p₀ R P_atm σ : ℝ} (hε_lt : ε < Real.pi / 2)
    (ha : 0 < a) (hR : 0 < R) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hF : ContinuousOn F (Set.Ioi 0))
    {H : ContDiffIccMap 2 0 ε ℝ} (hH : H ∈ admissibleSurfaceSet ε)
    (P : C(Set.Icc 0 ε, ℝ)) (θ : Set.Icc 0 ε) :
    freeSurfaceFunctional ε g a p₀ R P_atm σ ρ F H P θ =
      -(g / P_atm) * (∫ ξ in a..((1 + H θ) * R), ρ ξ θ.1) +
        (1 / P_atm) *
          (∫ y in (a * Real.cos θ.1)..((1 + H θ) * R * Real.cos θ.1),
            (F y / y + stratifiedH g ρ y θ.1)) +
        pressureConst g a p₀ ρ F θ.1 / P_atm -
        (σ / (R * P_atm)) * capillaryCurvatureOp ε H θ - P θ := by
  have hc1 := continuous_hydrostatic_integral hε_lt ha hR hρ (u := H.toContinuousMap) hH
  have hc2 := continuous_azimuthal_integral (g := g) hε_lt ha hR hρ hF (u := H.toContinuousMap) hH
  have hc3 := continuous_pressureConst_Icc (g := g) (p₀ := p₀) hε_lt ha hρ hF
  have hc4 := (capillaryCurvatureOp ε H).continuous
  have hc5 := P.continuous
  have hcont : Continuous (fun η : Set.Icc 0 ε ↦
      -(g / P_atm) * (∫ ξ in a..((1 + H η) * R), ρ ξ η.1) +
        (1 / P_atm) *
          (∫ y in (a * Real.cos η.1)..((1 + H η) * R * Real.cos η.1),
            (F y / y + stratifiedH g ρ y η.1)) +
        pressureConst g a p₀ ρ F η.1 / P_atm -
        (σ / (R * P_atm)) * capillaryCurvatureOp ε H η - P η) := by fun_prop
  rw [freeSurfaceFunctional, ContinuousMap.mkD_of_continuous hcont]
  rfl

/-- Pointwise evaluation of `undisturbedPressure`. -/
@[simp, grind =]
theorem undisturbedPressure_apply {ε g a p₀ R P_atm σ : ℝ} (hε_lt : ε < Real.pi / 2)
    (ha : 0 < a) (hR : 0 < R) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hF : ContinuousOn F (Set.Ioi 0)) (θ : Set.Icc 0 ε) :
    undisturbedPressure ε g a p₀ R P_atm σ ρ F θ =
      -(g / P_atm) * (∫ ξ in a..R, ρ ξ θ.1) +
        (1 / P_atm) *
          (∫ y in (a * Real.cos θ.1)..(R * Real.cos θ.1),
            (F y / y + stratifiedH g ρ y θ.1)) +
        pressureConst g a p₀ ρ F θ.1 / P_atm - σ / (R * P_atm) := by
  have hu0 : ∀ η : Set.Icc 0 ε, 0 < 1 + (0 : C(Set.Icc 0 ε, ℝ)) η := fun _ ↦ by simp
  have hc1 := continuous_hydrostatic_integral hε_lt ha hR hρ hu0
  have hc2 := continuous_azimuthal_integral (g := g) hε_lt ha hR hρ hF hu0
  have hc3 := continuous_pressureConst_Icc (g := g) (p₀ := p₀) hε_lt ha hρ hF
  simp only [ContinuousMap.zero_apply, add_zero, one_mul] at hc1 hc2
  have hcont : Continuous (fun η : Set.Icc 0 ε ↦
      -(g / P_atm) * (∫ ξ in a..R, ρ ξ η.1) +
        (1 / P_atm) *
          (∫ y in (a * Real.cos η.1)..(R * Real.cos η.1),
            (F y / y + stratifiedH g ρ y η.1)) +
        pressureConst g a p₀ ρ F η.1 / P_atm - σ / (R * P_atm)) := by fun_prop
  rw [undisturbedPressure, ContinuousMap.mkD_of_continuous hcont]
  rfl

/-- Equilibrium identity `\mathcal{F}(0, \mathcal{P}_0) = 0` at the undisturbed spherical
surface. -/
@[simp]
theorem freeSurfaceFunctional_zero_undisturbedPressure {ε g a p₀ R P_atm σ : ℝ}
    (hε_lt : ε < Real.pi / 2) (ha : 0 < a) (hR : 0 < R) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hF : ContinuousOn F (Set.Ioi 0)) :
    freeSurfaceFunctional ε g a p₀ R P_atm σ ρ F 0
      (undisturbedPressure ε g a p₀ R P_atm σ ρ F) = 0 := by
  ext θ
  rw [freeSurfaceFunctional_apply hε_lt ha hR hρ hF (zero_mem_admissibleSurfaceSet ε),
    undisturbedPressure_apply hε_lt ha hR hρ hF, capillaryCurvatureOp_zero]
  simp only [ContDiffIccMap.zero_apply, add_zero, one_mul, ContinuousMap.one_apply, mul_one,
    ContinuousMap.zero_apply]
  ring

/-! ### Section 3: Counterexamples to Unrepaired Scaling Factors -/

/-- Counterexample refuting `\mathcal{F}(0, \mathcal{P}_0) = 0` when the `1 / P_atm` prefactor is
omitted from the azimuthal integral in `\mathcal{F}`: for `g = 1, a = 1, R = 2, P_atm = 2, σ = 1,
p₀ = 0, ε = 1 / 4`, constant density `ρ = 1`, and smooth flux `F(y) = y`, the unrepaired
expression evaluates to `1 / 2 ≠ 0` at `θ = 0`. -/
theorem not_unrepaired_functional_zero_at_undisturbedPressure :
    let ε : ℝ := 1 / 4
    let g : ℝ := 1
    let a : ℝ := 1
    let p₀ : ℝ := 0
    let R : ℝ := 2
    let P_atm : ℝ := 2
    let σ : ℝ := 1
    let ρ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let F : ℝ → ℝ := fun y ↦ y
    let θ₀ : Set.Icc 0 ε := ⟨0, by norm_num [ε]⟩
    let P₀ := undisturbedPressure ε g a p₀ R P_atm σ ρ F
    0 < ε ∧ ε < Real.pi / 2 ∧ 0 < a ∧ 0 < R ∧ 0 < P_atm ∧ 0 < σ ∧
      ContDiffOn ℝ 1 (Function.uncurry ρ)
        (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      ContinuousOn F (Set.Ioi 0) ∧
      (-(g / P_atm) * (∫ ξ in a..R, ρ ξ θ₀.1) +
        (∫ y in (a * Real.cos θ₀.1)..(R * Real.cos θ₀.1), (F y / y + stratifiedH g ρ y θ₀.1)) +
        pressureConst g a p₀ ρ F θ₀.1 / P_atm -
        (σ / (R * P_atm)) * capillaryCurvatureOp ε 0 θ₀ - P₀ θ₀ = 1 / 2) ∧
      (1 / 2 : ℝ) ≠ 0 := by
  intro ε g a p₀ R P_atm σ ρ F θ₀ P₀
  have hε_lt : ε < Real.pi / 2 := by
    have := Real.two_le_pi; dsimp [ε]; linarith
  have ha : 0 < a := by norm_num [a]
  have hR : 0 < R := by norm_num [R]
  have hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := contDiffOn_const
  have hF : ContinuousOn F (Set.Ioi 0) := continuousOn_id
  refine ⟨by norm_num [ε], hε_lt, ha, hR, by norm_num [P_atm], by norm_num [σ], hρ, hF, ?_,
    by norm_num⟩
  have hP0 := undisturbedPressure_apply (g := g) (p₀ := p₀) (P_atm := P_atm) (σ := σ)
    hε_lt ha hR hρ hF θ₀
  change P₀ θ₀ = _ at hP0
  rw [hP0, capillaryCurvatureOp_zero]
  have hθ0 : (θ₀ : ℝ) = 0 := rfl
  rw [hθ0, Real.cos_zero, mul_one, mul_one]
  have hint : (∫ y in a..R, (F y / y + stratifiedH g ρ y 0)) = 1 := by
    have hcongr : EqOn (fun y : ℝ ↦ F y / y + stratifiedH g ρ y 0) (fun _ ↦ 1)
        (Set.uIcc a R) := by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num [a, R] : a ≤ R)] at hy
      have hy_ne : y ≠ 0 := by linarith [hy.1]
      simp [F, hy_ne, stratifiedH_zero_right]
    rw [intervalIntegral.integral_congr hcongr]
    norm_num [a, R]
  rw [hint]
  simp only [ContinuousMap.one_apply, mul_one, P_atm]
  ring

/-! ### Section 4: Directional Limits and Fréchet Derivative -/

/-- Linearized capillary coefficient `d := σ / (R P_atm)`. -/
def capillaryCoeff (R P_atm σ : ℝ) : ℝ := σ / (R * P_atm)

theorem capillaryCoeff_def (R P_atm σ : ℝ) : capillaryCoeff R P_atm σ = σ / (R * P_atm) := by rfl

/-- Linearized potential function `γ ∈ C([0, ε], ℝ)` in the second-order operator
`D_{\mathcal{H}} \mathcal{F}(0, \mathcal{P}_0)(\mathcal{H}) = d \mathcal{H}'' + γ \mathcal{H}`. -/
def surfacePotential (ε Ω g R P_atm σ : ℝ) (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ) : C(Set.Icc 0 ε, ℝ) :=
  ContinuousMap.mkD
    (fun θ : Set.Icc 0 ε ↦
      (ρ R θ.1 / P_atm) *
        (-g * R + Ω * R * Real.cos θ.1 *
          (2 * azimuthalVelocity Ω g ρ F R θ.1 + Ω * R * Real.cos θ.1)) +
        σ / (R * P_atm)) 0

@[simp, grind =]
theorem surfacePotential_apply {ε Ω g R P_atm σ : ℝ} (hε_lt : ε < Real.pi / 2)
    (hΩ : Ω ≠ 0) (hR : 0 < R) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hF : ContinuousOn F (Set.Ioi 0)) (θ : Set.Icc 0 ε) :
    surfacePotential ε Ω g R P_atm σ ρ F θ =
      (ρ R θ.1 / P_atm) *
        (-g * R + Ω * R * Real.cos θ.1 *
          (2 * azimuthalVelocity Ω g ρ F R θ.1 + Ω * R * Real.cos θ.1)) +
        σ / (R * P_atm) := by
  have hmem : ∀ η : Set.Icc 0 ε, (R, η.1) ∈
      Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun η ↦ ⟨hR, theta_mem_Ioo hε_lt η⟩
  have hρP : Continuous (fun η : Set.Icc 0 ε ↦ ρ R η.1 / P_atm) :=
    (hρ.continuousOn.comp_continuous (continuous_const.prodMk continuous_subtype_val) hmem)
      |>.div_const P_atm
  have hwR : Continuous (fun η : Set.Icc 0 ε ↦ azimuthalVelocity Ω g ρ F R η.1) :=
    (continuousOn_azimuthalVelocity g hΩ hρ hρ_ne hF).comp_continuous
      (continuous_const.prodMk continuous_subtype_val) hmem
  have hcos : Continuous (fun η : Set.Icc 0 ε ↦ Real.cos η.1) :=
    Real.continuous_cos.comp continuous_subtype_val
  have hcont : Continuous (fun η : Set.Icc 0 ε ↦
      (ρ R η.1 / P_atm) *
        (-g * R + Ω * R * Real.cos η.1 *
          (2 * azimuthalVelocity Ω g ρ F R η.1 + Ω * R * Real.cos η.1)) +
        σ / (R * P_atm)) := by fun_prop
  rw [surfacePotential, ContinuousMap.mkD_of_continuous hcont]
  rfl

/-- Directional derivative of the hydrostatic and equatorial-stratification integrals along `s • H`
at `s = 0`. -/
theorem hasDerivAt_hydrostatic_azimuthal_scale {Ω g R P_atm : ℝ} {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    {θ : ℝ} (hΩ : Ω ≠ 0) (hR : 0 < R)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρR : ρ R θ ≠ 0) (hF : ContinuousOn F (Set.Ioi 0)) (hval : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        -(g / P_atm) * (∫ ξ in R..((1 + s * hval) * R), ρ ξ θ) +
          (1 / P_atm) *
            (∫ y in (R * Real.cos θ)..((1 + s * hval) * R * Real.cos θ),
              (F y / y + stratifiedH g ρ y θ)))
      ((ρ R θ / P_atm) *
        (-g * R + Ω * R * Real.cos θ *
          (2 * azimuthalVelocity Ω g ρ F R θ + Ω * R * Real.cos θ)) * hval) 0 := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  have hρ_slice : ContinuousOn (fun ξ ↦ ρ ξ θ) (Set.Ioi 0) :=
    (hρ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun ξ hξ ↦ ⟨hξ, hθ⟩).congr fun _ _ ↦ rfl
  have hψ : ContinuousOn (fun y ↦ F y / y + stratifiedH g ρ y θ) (Set.Ioi 0) :=
    (hF.div₀ continuousOn_id fun y hy ↦ hy.ne').add
      ((continuousOn_stratifiedH g hρ).comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ ⟨hy, hθ⟩)
  have hu1 : HasDerivAt (fun s : ℝ ↦ (1 + s * hval) * R) (hval * R) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const hval).const_add 1).mul_const R
  have hu2 : HasDerivAt (fun s : ℝ ↦ (1 + s * hval) * R * Real.cos θ)
      (hval * R * Real.cos θ) 0 := by
    simpa [mul_assoc] using hu1.mul_const (Real.cos θ)
  have hd1_in : HasDerivAt (fun r' ↦ ∫ ξ in R..r', ρ ξ θ) (ρ R θ) ((1 + 0 * hval) * R) := by
    rw [show (1 + (0 : ℝ) * hval) * R = R by ring]
    exact hasDerivAt_integral_on_open isOpen_Ioi (convex_Ioi 0) hR hR hρ_slice
  have hd2_in : HasDerivAt (fun r' ↦ ∫ y in (R * Real.cos θ)..r',
      (F y / y + stratifiedH g ρ y θ))
      (F (R * Real.cos θ) / (R * Real.cos θ) + stratifiedH g ρ (R * Real.cos θ) θ)
      ((1 + 0 * hval) * R * Real.cos θ) := by
    rw [show (1 + (0 : ℝ) * hval) * R * Real.cos θ = R * Real.cos θ by ring]
    exact hasDerivAt_integral_on_open isOpen_Ioi (convex_Ioi 0) (mul_pos hR hcos)
      (mul_pos hR hcos) hψ
  have hd1 : HasDerivAt (fun s : ℝ ↦ ∫ ξ in R..((1 + s * hval) * R), ρ ξ θ)
      (ρ R θ * (hval * R)) 0 := by
    simpa [Function.comp_def] using hd1_in.comp (0 : ℝ) hu1
  have hd2 : HasDerivAt (fun s : ℝ ↦ ∫ y in (R * Real.cos θ)..((1 + s * hval) * R * Real.cos θ),
      (F y / y + stratifiedH g ρ y θ))
      ((F (R * Real.cos θ) / (R * Real.cos θ) + stratifiedH g ρ (R * Real.cos θ) θ) *
        (hval * R * Real.cos θ)) 0 := by
    simpa [Function.comp_def] using hd2_in.comp (0 : ℝ) hu2
  have hU := mul_modifiedVel_azimuthalVelocity (g := g) (F := F) hΩ hρR
  rw [modifiedVel_def] at hU
  refine ((hd1.const_mul (-(g / P_atm))).fun_add (hd2.const_mul (1 / P_atm))).congr_deriv ?_
  rw [← hU]
  ring

/-- Directional derivative `d/ds|_{s=0} capillaryJetExpr (s y₀) (s y₁) (s y₂) = -y₀ - y₂`. -/
theorem hasDerivAt_capillaryJetExpr_scale (y₀ y₁ y₂ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ capillaryJetExpr (s * y₀) (s * y₁) (s * y₂)) (-y₀ - y₂) 0 := by
  have hd_u : HasDerivAt (fun s : ℝ ↦ 1 + s * y₀) y₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y₀).const_add 1
  have hd_v : HasDerivAt (fun s : ℝ ↦ s * y₁) y₁ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const y₁
  have hd_w : HasDerivAt (fun s : ℝ ↦ s * y₂) y₂ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const y₂
  have hd_base : HasDerivAt (fun s : ℝ ↦ (1 + s * y₀) ^ 2 + (s * y₁) ^ 2) (2 * y₀) 0 := by
    simpa using (hd_u.fun_pow 2).fun_add (hd_v.fun_pow 2)
  have hd_den : HasDerivAt (fun s : ℝ ↦ ((1 + s * y₀) ^ 2 + (s * y₁) ^ 2) ^ (3 / 2 : ℝ))
      (3 * y₀) 0 := by
    have hr := hd_base.rpow_const (p := (3 / 2 : ℝ)) (Or.inr (by norm_num))
    refine hr.congr_deriv ?_
    norm_num
    ring
  have hd_num1 : HasDerivAt (fun s : ℝ ↦ (1 + s * y₀) ^ 2 + 2 * (s * y₁) ^ 2) (2 * y₀) 0 := by
    simpa using (hd_u.fun_pow 2).fun_add ((hd_v.fun_pow 2).const_mul 2)
  have hd_num2 : HasDerivAt (fun s : ℝ ↦ (1 + s * y₀) * (s * y₂)) y₂ 0 := by
    simpa using hd_u.fun_mul hd_w
  have hden0 : (((1 + (0 : ℝ) * y₀) ^ 2 + ((0 : ℝ) * y₁) ^ 2) ^ (3 / 2 : ℝ)) ≠ 0 := by norm_num
  have hq1 := hd_num1.fun_div hd_den hden0
  have hq2 := hd_num2.fun_div hd_den hden0
  refine (hq1.fun_sub hq2).congr_deriv ?_
  norm_num
  ring

/-- Counterexample refuting omission of the `1 / R` factor from the linearized capillary
prefactor `σ / (R P_atm)`: for `R = 2`, `P_atm = 1`, `σ = 1`, `ε = 1 / 2`, and `H(θ) = θ^2`, the
directional derivative of `-(σ / (R P_atm)) J(s H)(0)` at `s = 0` equals `1`, whereas
`(σ / P_atm) (H''(0) + H(0))` gives `2 ≠ 1`. -/
theorem not_hasDerivAt_capillaryTerm_without_radius :
    let ε : ℝ := 1 / 2
    let R : ℝ := 2
    let P_atm : ℝ := 1
    let σ : ℝ := 1
    let H : ContDiffIccMap 2 0 ε ℝ := ContDiffIccMap.quadZeroJetWitness 0 ε
    let θ₀ : Set.Icc 0 ε := ⟨0, by norm_num [ε]⟩
    0 < ε ∧ 0 < R ∧ 0 < P_atm ∧ 0 < σ ∧ H ∈ ContDiffIccMap.zeroJetSubspace 0 ε ∧
      HasDerivAt (fun s : ℝ ↦ -(σ / (R * P_atm)) * capillaryCurvatureOp ε (s • H) θ₀) 1 0 ∧
      (σ / P_atm) * (ContDiffIccMap.iteratedDerivCLM 2 H θ₀ + H θ₀) = 2 ∧
      ¬ HasDerivAt (fun s : ℝ ↦ -(σ / (R * P_atm)) * capillaryCurvatureOp ε (s • H) θ₀)
          ((σ / P_atm) * (ContDiffIccMap.iteratedDerivCLM 2 H θ₀ + H θ₀)) 0 := by
  intro ε R P_atm σ H θ₀
  have hε : 0 < ε := by norm_num [ε]
  have hmem : H ∈ ContDiffIccMap.zeroJetSubspace 0 ε :=
    ContDiffIccMap.quadZeroJetWitness_mem_zeroJetSubspace 0 ε
  have hH0 : H θ₀ = 0 := by simp [H, θ₀]
  have hH2 : ContDiffIccMap.iteratedDerivCLM 2 H θ₀ = 2 := by
    let J : ℕ → ℝ → ℝ
      | 0 => fun x ↦ (x - 0) ^ 2
      | 1 => fun x ↦ 2 * (x - 0)
      | _ + 2 => fun _ ↦ 2
    have hc : ∀ j ≤ 2, ContinuousOn (J j) (Set.Icc 0 ε) := fun j hj ↦ by
      interval_cases j <;> fun_prop
    have hd : ∀ j < 2, ∀ x ∈ Set.Ioo 0 ε, HasDerivAt (J j) (J (j + 1) x) x := fun j hj x _ ↦ by
      interval_cases j
      · simpa [J] using ((hasDerivAt_id' x).sub_const 0).fun_pow 2
      · simpa [J] using ((hasDerivAt_id' x).sub_const 0).const_mul 2
    rw [ContDiffIccMap.iteratedDerivCLM_apply_eq_iteratedDerivWithin 2 H
        (f := J 0) (fun y ↦ by simp [J, H]) θ₀,
      Fin.val_two, TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hε (eqOn_refl _ _) hc hd
        le_rfl θ₀.2]
  have hev : (fun s : ℝ ↦ -(σ / (R * P_atm)) * capillaryCurvatureOp ε (s • H) θ₀) =ᶠ[𝓝 0]
      fun s : ℝ ↦ -(σ / (R * P_atm)) *
        capillaryJetExpr (s * H θ₀) (s * ContDiffIccMap.iteratedDerivCLM 1 H θ₀)
          (s * ContDiffIccMap.iteratedDerivCLM 2 H θ₀) := by
    have hsmul_cont : Continuous (fun s : ℝ ↦ s • H) := continuous_id.smul continuous_const
    have h0_mem : (0 : ℝ) • H ∈ admissibleSurfaceSet ε := by simp
    filter_upwards [hsmul_cont.continuousAt.preimage_mem_nhds
      ((isOpen_admissibleSurfaceSet ε).mem_nhds h0_mem)] with s hs
    rw [capillaryCurvatureOp_apply hs θ₀]
    simp
  have hd_true : HasDerivAt
      (fun s : ℝ ↦ -(σ / (R * P_atm)) * capillaryCurvatureOp ε (s • H) θ₀) 1 0 := by
    have hd := ((hasDerivAt_capillaryJetExpr_scale (H θ₀)
      (ContDiffIccMap.iteratedDerivCLM 1 H θ₀)
      (ContDiffIccMap.iteratedDerivCLM 2 H θ₀)).const_mul
        (-(σ / (R * P_atm)))).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    rw [hH0, hH2]
    norm_num [R, P_atm, σ]
  have hrhs : (σ / P_atm) * (ContDiffIccMap.iteratedDerivCLM 2 H θ₀ + H θ₀) = 2 := by
    rw [hH0, hH2]; norm_num [P_atm, σ]
  refine ⟨hε, by norm_num [R], by norm_num [P_atm], by norm_num [σ], hmem, hd_true, hrhs,
    fun hbad ↦ ?_⟩
  have heq := hd_true.unique hbad
  linarith [heq, hrhs]

/-! ### Section 5: Fiberwise Nemytskii Fréchet Differentiability on `admissibleSurfaceSet ε` -/

private def jetOpenDomain : Set ((ℝ × ℝ) × ℝ) := {z | 0 < 1 + z.1.1}

private lemma isOpen_jetOpenDomain : IsOpen jetOpenDomain :=
  isOpen_lt continuous_const (continuous_const.add (continuous_fst.comp continuous_fst))

private def jetCapillaryFun (z : (ℝ × ℝ) × ℝ) : ℝ :=
  capillaryJetExpr z.1.1 z.1.2 z.2

private lemma contDiffOn_jetCapillaryFun : ContDiffOn ℝ 2 jetCapillaryFun jetOpenDomain := by
  have hy0 : ContDiffOn ℝ 2 (fun z : (ℝ × ℝ) × ℝ ↦ 1 + z.1.1) jetOpenDomain :=
    contDiffOn_const.add (contDiff_fst.comp contDiff_fst).contDiffOn
  have hy1 : ContDiffOn ℝ 2 (fun z : (ℝ × ℝ) × ℝ ↦ z.1.2) jetOpenDomain :=
    (contDiff_snd.comp contDiff_fst).contDiffOn
  have hy2 : ContDiffOn ℝ 2 (fun z : (ℝ × ℝ) × ℝ ↦ z.2) jetOpenDomain :=
    contDiff_snd.contDiffOn
  have hbase : ContDiffOn ℝ 2 (fun z : (ℝ × ℝ) × ℝ ↦ (1 + z.1.1) ^ 2 + z.1.2 ^ 2)
      jetOpenDomain := (hy0.pow 2).add (hy1.pow 2)
  have hbase_ne : ∀ z ∈ jetOpenDomain, (1 + z.1.1) ^ 2 + z.1.2 ^ 2 ≠ 0 := fun z hz ↦ by
    have : 0 < 1 + z.1.1 := hz
    positivity
  have hden : ContDiffOn ℝ 2
      (fun z : (ℝ × ℝ) × ℝ ↦ ((1 + z.1.1) ^ 2 + z.1.2 ^ 2) ^ (3 / 2 : ℝ)) jetOpenDomain :=
    hbase.rpow_const_of_ne hbase_ne
  have hden_ne : ∀ z ∈ jetOpenDomain,
      ((1 + z.1.1) ^ 2 + z.1.2 ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := fun z hz ↦ by
    have hpos : 0 < (1 + z.1.1) ^ 2 + z.1.2 ^ 2 := by
      have : 0 < 1 + z.1.1 := hz
      positivity
    exact (Real.rpow_pos_of_pos hpos _).ne'
  have hnum1 : ContDiffOn ℝ 2 (fun z : (ℝ × ℝ) × ℝ ↦ (1 + z.1.1) ^ 2 + 2 * z.1.2 ^ 2)
      jetOpenDomain := (hy0.pow 2).add (contDiffOn_const.mul (hy1.pow 2))
  have hnum2 : ContDiffOn ℝ 2 (fun z : (ℝ × ℝ) × ℝ ↦ (1 + z.1.1) * z.2) jetOpenDomain :=
    hy0.mul hy2
  exact (hnum1.div hden hden_ne).sub (hnum2.div hden hden_ne)

/-- Fréchet derivative operator of `capillaryCurvatureOp ε` at `H`. -/
def dCapillaryCurvatureOp (ε : ℝ) (H : ContDiffIccMap 2 0 ε ℝ) :
    ContDiffIccMap 2 0 ε ℝ →L[ℝ] C(Set.Icc 0 ε, ℝ) :=
  (ContinuousMap.nemytskiiFDeriv (fun (_ : Set.Icc 0 ε) ↦ fderiv ℝ jetCapillaryFun)
    (jet2CLM ε H)).comp (jet2CLM ε)

/-- `capillaryCurvatureOp ε` is Fréchet differentiable at every `H ∈ admissibleSurfaceSet ε`. -/
theorem hasFDerivAt_capillaryCurvatureOp {ε : ℝ} {H : ContDiffIccMap 2 0 ε ℝ}
    (hH : H ∈ admissibleSurfaceSet ε) :
    HasFDerivAt (capillaryCurvatureOp ε) (dCapillaryCurvatureOp ε H) H := by
  let N : C(Set.Icc 0 ε, (ℝ × ℝ) × ℝ) → C(Set.Icc 0 ε, ℝ) := fun u ↦
    ContinuousMap.mkD (fun θ ↦ jetCapillaryFun (u θ)) 0
  let G' : Set.Icc 0 ε → ((ℝ × ℝ) × ℝ) → (((ℝ × ℝ) × ℝ) →L[ℝ] ℝ) :=
    fun _ z ↦ fderiv ℝ jetCapillaryFun z
  have hfderiv_cont : ContinuousOn (fderiv ℝ jetCapillaryFun) jetOpenDomain :=
    contDiffOn_jetCapillaryFun.continuousOn_fderiv_of_isOpen isOpen_jetOpenDomain one_le_two
  have hG' : ContinuousOn (fun p : Set.Icc 0 ε × ((ℝ × ℝ) × ℝ) ↦ G' p.1 p.2)
      (Set.univ ×ˢ jetOpenDomain) :=
    hfderiv_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  have hG : ∀ (θ : Set.Icc 0 ε) (z : (ℝ × ℝ) × ℝ), z ∈ jetOpenDomain →
      HasFDerivAt jetCapillaryFun (G' θ z) z := fun _ z hz ↦
    ((contDiffOn_jetCapillaryFun.contDiffAt
      (isOpen_jetOpenDomain.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hu₀ : ∀ θ : Set.Icc 0 ε, jet2CLM ε H θ ∈ jetOpenDomain := hH
  have hN_ev : ∀ᶠ u in 𝓝 (jet2CLM ε H), ∀ θ, N u θ = jetCapillaryFun (u θ) := by
    filter_upwards [(ContinuousMap.isOpen_setOf_forall_mem isOpen_jetOpenDomain).mem_nhds hu₀]
      with u hu
    have hcont : Continuous (fun θ : Set.Icc 0 ε ↦ jetCapillaryFun (u θ)) :=
      contDiffOn_jetCapillaryFun.continuousOn.comp_continuous u.continuous hu
    intro θ
    dsimp only [N]
    rw [ContinuousMap.mkD_of_continuous hcont]
    rfl
  have hdN := ContinuousMap.hasFDerivAt_nemytskiiFDeriv_of_eventually_apply_eq
    (G := fun _ ↦ jetCapillaryFun) (G' := G') isOpen_jetOpenDomain hG' hG hu₀ hN_ev
  exact (hdN.comp H (jet2CLM ε).hasFDerivAt).congr_of_eventuallyEq
    (EventuallyEq.of_eq (funext fun H' ↦ rfl))

/-- Operator-norm continuity of `dCapillaryCurvatureOp ε` across `admissibleSurfaceSet ε`. -/
theorem continuousOn_dCapillaryCurvatureOp (ε : ℝ) :
    ContinuousOn (dCapillaryCurvatureOp ε) (admissibleSurfaceSet ε) := by
  let G' : Set.Icc 0 ε → ((ℝ × ℝ) × ℝ) → (((ℝ × ℝ) × ℝ) →L[ℝ] ℝ) :=
    fun _ z ↦ fderiv ℝ jetCapillaryFun z
  have hfderiv_cont : ContinuousOn (fderiv ℝ jetCapillaryFun) jetOpenDomain :=
    contDiffOn_jetCapillaryFun.continuousOn_fderiv_of_isOpen isOpen_jetOpenDomain one_le_two
  have hG' : ContinuousOn (fun p : Set.Icc 0 ε × ((ℝ × ℝ) × ℝ) ↦ G' p.1 p.2)
      (Set.univ ×ˢ jetOpenDomain) :=
    hfderiv_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  have hnem := ContinuousMap.continuousOn_nemytskiiFDeriv (G' := G') isOpen_jetOpenDomain hG'
  have hcompL : Continuous
      (fun L : C(Set.Icc 0 ε, (ℝ × ℝ) × ℝ) →L[ℝ] C(Set.Icc 0 ε, ℝ) ↦ L.comp (jet2CLM ε)) :=
    (ContinuousLinearMap.compL ℝ (ContDiffIccMap 2 0 ε ℝ)
      C(Set.Icc 0 ε, (ℝ × ℝ) × ℝ) C(Set.Icc 0 ε, ℝ)).flip (jet2CLM ε) |>.continuous
  exact hcompL.comp_continuousOn
    (hnem.comp (jet2CLM ε).continuous.continuousOn fun _ hH ↦ hH)

/-- At `H = 0`, `dCapillaryCurvatureOp ε 0 = -toContinuousMapCLM - iteratedDerivCLM 2`. -/
theorem dCapillaryCurvatureOp_zero (ε : ℝ) :
    dCapillaryCurvatureOp ε 0 =
      -ContDiffIccMap.toContinuousMapCLM - ContDiffIccMap.iteratedDerivCLM 2 := by
  ext v θ
  have hlin : HasDerivAt (fun s : ℝ ↦ s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h0_at : HasFDerivAt (capillaryCurvatureOp ε) (dCapillaryCurvatureOp ε 0) ((0 : ℝ) • v) := by
    rw [zero_smul]
    exact hasFDerivAt_capillaryCurvatureOp (zero_mem_admissibleSurfaceSet ε)
  have hd_frechet := ((ContinuousMap.evalCLM ℝ θ).hasFDerivAt.comp (0 : ℝ)
    (h0_at.comp (0 : ℝ) hlin.hasFDerivAt)).hasDerivAt
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousMap.evalCLM_apply] at hd_frechet
  have hev : (fun s : ℝ ↦ capillaryCurvatureOp ε (s • v) θ) =ᶠ[𝓝 0]
      fun s : ℝ ↦ capillaryJetExpr (s * v θ) (s * ContDiffIccMap.iteratedDerivCLM 1 v θ)
        (s * ContDiffIccMap.iteratedDerivCLM 2 v θ) := by
    have hsmul_cont : Continuous (fun s : ℝ ↦ s • v) := continuous_id.smul continuous_const
    have h0_mem : (0 : ℝ) • v ∈ admissibleSurfaceSet ε := by simp
    filter_upwards [hsmul_cont.continuousAt.preimage_mem_nhds
      ((isOpen_admissibleSurfaceSet ε).mem_nhds h0_mem)] with s hs
    rw [capillaryCurvatureOp_apply hs θ]
    simp
  have hd_1d := (hasDerivAt_capillaryJetExpr_scale (v θ)
    (ContDiffIccMap.iteratedDerivCLM 1 v θ)
    (ContDiffIccMap.iteratedDerivCLM 2 v θ)).congr_of_eventuallyEq hev
  simpa using hd_frechet.unique hd_1d

/-- Norm-topology directional derivative of `capillaryCurvatureOp ε` along `s • H` at `s = 0`. -/
theorem hasDerivAt_capillaryCurvatureOp_scale (ε : ℝ) (H : ContDiffIccMap 2 0 ε ℝ) :
    HasDerivAt (fun s : ℝ ↦ capillaryCurvatureOp ε (s • H))
      (-H.toContinuousMap - ContDiffIccMap.iteratedDerivCLM 2 H) 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s • H) H 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const H
  have h0_at : HasFDerivAt (capillaryCurvatureOp ε) (dCapillaryCurvatureOp ε 0) ((0 : ℝ) • H) := by
    rw [zero_smul]
    exact hasFDerivAt_capillaryCurvatureOp (zero_mem_admissibleSurfaceSet ε)
  have hd := (h0_at.comp (0 : ℝ) hlin.hasFDerivAt).hasDerivAt
  simpa [Function.comp_def, dCapillaryCurvatureOp_zero] using hd

private def integralFDerivKernel (ε g R P_atm : ℝ) (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (θ : Set.Icc 0 ε) (y : ℝ) : ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    ((-(g / P_atm) * R) * ρ ((1 + y) * R) θ.1 +
      (1 / P_atm) *
        (F ((1 + y) * R * Real.cos θ.1) / ((1 + y) * R * Real.cos θ.1) +
          stratifiedH g ρ ((1 + y) * R * Real.cos θ.1) θ.1) *
        (R * Real.cos θ.1))

/-- Partial Fréchet derivative operator `D_{\mathcal{H}} \mathcal{F}(\mathcal{H}, \mathcal{P})` on
`ContDiffIccMap 2 0 ε ℝ`. -/
def dFreeSurfaceFunctional (ε g R P_atm σ : ℝ) (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ContDiffIccMap 2 0 ε ℝ) :
    ContDiffIccMap 2 0 ε ℝ →L[ℝ] C(Set.Icc 0 ε, ℝ) :=
  (ContinuousMap.nemytskiiFDeriv (integralFDerivKernel ε g R P_atm ρ F)
    (ContDiffIccMap.toContinuousMapCLM H)).comp ContDiffIccMap.toContinuousMapCLM -
    (σ / (R * P_atm)) • dCapillaryCurvatureOp ε H

private lemma continuousOn_integralFDerivKernel {ε g R P_atm : ℝ} (hε_lt : ε < Real.pi / 2)
    (hR : 0 < R) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hF : ContinuousOn F (Set.Ioi 0)) :
    ContinuousOn
      (fun p : Set.Icc 0 ε × ℝ ↦ integralFDerivKernel ε g R P_atm ρ F p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (-1 : ℝ)) := by
  let S := (Set.univ : Set (Set.Icc 0 ε)) ×ˢ Set.Ioi (-1 : ℝ)
  have hθ_cont : ContinuousOn (fun p : Set.Icc 0 ε × ℝ ↦ p.1.1) S :=
    (continuous_subtype_val.comp continuous_fst).continuousOn
  have hcos_cont : ContinuousOn (fun p : Set.Icc 0 ε × ℝ ↦ Real.cos p.1.1) S :=
    (Real.continuous_cos.comp (continuous_subtype_val.comp continuous_fst)).continuousOn
  have hr_cont : ContinuousOn (fun p : Set.Icc 0 ε × ℝ ↦ (1 + p.2) * R) S :=
    ((continuous_const.add continuous_snd).mul continuous_const).continuousOn
  have hy_cont : ContinuousOn (fun p : Set.Icc 0 ε × ℝ ↦ (1 + p.2) * R * Real.cos p.1.1) S :=
    hr_cont.mul hcos_cont
  have hr_pos : ∀ p ∈ S, 0 < (1 + p.2) * R := fun p hp ↦
    mul_pos (by linarith [Set.mem_Ioi.mp hp.2]) hR
  have hy_pos : ∀ p ∈ S, 0 < (1 + p.2) * R * Real.cos p.1.1 := fun p hp ↦
    mul_pos (hr_pos p hp) (Real.cos_pos_of_mem_Ioo (theta_mem_Ioo hε_lt p.1))
  have hρ_comp : ContinuousOn (fun p : Set.Icc 0 ε × ℝ ↦ ρ ((1 + p.2) * R) p.1.1) S :=
    hρ.continuousOn.comp (hr_cont.prodMk hθ_cont)
      fun p hp ↦ ⟨hr_pos p hp, theta_mem_Ioo hε_lt p.1⟩
  have hF_comp : ContinuousOn
      (fun p : Set.Icc 0 ε × ℝ ↦ F ((1 + p.2) * R * Real.cos p.1.1)) S :=
    hF.comp hy_cont fun p hp ↦ hy_pos p hp
  have hH_comp : ContinuousOn
      (fun p : Set.Icc 0 ε × ℝ ↦ stratifiedH g ρ ((1 + p.2) * R * Real.cos p.1.1) p.1.1) S :=
    (continuousOn_stratifiedH g hρ).comp (hy_cont.prodMk hθ_cont)
      fun p hp ↦ ⟨hy_pos p hp, theta_mem_Ioo hε_lt p.1⟩
  have hscalar : ContinuousOn
      (fun p : Set.Icc 0 ε × ℝ ↦
        (-(g / P_atm) * R) * ρ ((1 + p.2) * R) p.1.1 +
          (1 / P_atm) *
            (F ((1 + p.2) * R * Real.cos p.1.1) / ((1 + p.2) * R * Real.cos p.1.1) +
              stratifiedH g ρ ((1 + p.2) * R * Real.cos p.1.1) p.1.1) *
            (R * Real.cos p.1.1)) S :=
    (continuousOn_const.mul hρ_comp).add
      ((continuousOn_const.mul
        ((hF_comp.div₀ hy_cont fun p hp ↦ (hy_pos p hp).ne').add hH_comp)).mul
        (continuousOn_const.mul hcos_cont))
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp_continuousOn hscalar

/-- Partial Fréchet differentiability of `freeSurfaceFunctional` with respect to `\mathcal{H}` at
every `H ∈ admissibleSurfaceSet ε`. -/
theorem hasFDerivAt_freeSurfaceFunctional_fst {ε g a p₀ R P_atm σ : ℝ}
    (hε_lt : ε < Real.pi / 2) (ha : 0 < a) (hR : 0 < R) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hF : ContinuousOn F (Set.Ioi 0))
    {H : ContDiffIccMap 2 0 ε ℝ} (hH : H ∈ admissibleSurfaceSet ε)
    (P : C(Set.Icc 0 ε, ℝ)) :
    HasFDerivAt (fun H' ↦ freeSurfaceFunctional ε g a p₀ R P_atm σ ρ F H' P)
      (dFreeSurfaceFunctional ε g R P_atm σ ρ F H) H := by
  let G : Set.Icc 0 ε → ℝ → ℝ := fun θ y ↦
    -(g / P_atm) * (∫ ξ in a..((1 + y) * R), ρ ξ θ.1) +
      (1 / P_atm) *
        (∫ z in (a * Real.cos θ.1)..((1 + y) * R * Real.cos θ.1),
          (F z / z + stratifiedH g ρ z θ.1))
  let G' := integralFDerivKernel ε g R P_atm ρ F
  have hG' : ContinuousOn (fun p : Set.Icc 0 ε × ℝ ↦ G' p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (-1 : ℝ)) :=
    continuousOn_integralFDerivKernel hε_lt hR hρ hF
  have hG : ∀ (θ : Set.Icc 0 ε) (y : ℝ), y ∈ Set.Ioi (-1 : ℝ) →
      HasFDerivAt (G θ) (G' θ y) y := by
    intro θ y hy
    have hθ : θ.1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := theta_mem_Ioo hε_lt θ
    have hcos : 0 < Real.cos θ.1 := Real.cos_pos_of_mem_Ioo hθ
    have hy_pos : 0 < 1 + y := by linarith [Set.mem_Ioi.mp hy]
    have hρ_slice : ContinuousOn (fun ξ ↦ ρ ξ θ.1) (Set.Ioi 0) :=
      (hρ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun ξ hξ ↦ ⟨hξ, hθ⟩).congr fun _ _ ↦ rfl
    have hψ : ContinuousOn (fun z ↦ F z / z + stratifiedH g ρ z θ.1) (Set.Ioi 0) :=
      (hF.div₀ continuousOn_id fun z hz ↦ hz.ne').add
        ((continuousOn_stratifiedH g hρ).comp (continuous_id.prodMk continuous_const).continuousOn
          fun z hz ↦ ⟨hz, hθ⟩)
    have hd1_in : HasDerivAt (fun r' ↦ ∫ ξ in a..r', ρ ξ θ.1) (ρ ((1 + y) * R) θ.1)
        ((1 + y) * R) :=
      hasDerivAt_integral_on_open isOpen_Ioi (convex_Ioi 0) ha (mul_pos hy_pos hR) hρ_slice
    have hd2_in : HasDerivAt
        (fun r' ↦ ∫ z in (a * Real.cos θ.1)..r', (F z / z + stratifiedH g ρ z θ.1))
        (F ((1 + y) * R * Real.cos θ.1) / ((1 + y) * R * Real.cos θ.1) +
          stratifiedH g ρ ((1 + y) * R * Real.cos θ.1) θ.1)
        ((1 + y) * R * Real.cos θ.1) :=
      hasDerivAt_integral_on_open isOpen_Ioi (convex_Ioi 0) (mul_pos ha hcos)
        (mul_pos (mul_pos hy_pos hR) hcos) hψ
    have hu1 : HasDerivAt (fun y' : ℝ ↦ (1 + y') * R) R y := by
      simpa using ((hasDerivAt_id y).const_add 1).mul_const R
    have hu2 : HasDerivAt (fun y' : ℝ ↦ (1 + y') * R * Real.cos θ.1) (R * Real.cos θ.1) y := by
      simpa [mul_assoc] using hu1.mul_const (Real.cos θ.1)
    have hd1 := (hd1_in.comp y hu1).const_mul (-(g / P_atm))
    have hd2 := (hd2_in.comp y hu2).const_mul (1 / P_atm)
    refine (hd1.fun_add hd2).hasFDerivAt.congr_fderiv ?_
    ext1
    simp only [G', integralFDerivKernel, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
    ring
  let Θ : C(Set.Icc 0 ε, ℝ) → C(Set.Icc 0 ε, ℝ) := fun u ↦
    ContinuousMap.mkD (fun θ ↦ G θ (u θ)) 0
  have hu₀ : ∀ θ : Set.Icc 0 ε, ContDiffIccMap.toContinuousMapCLM H θ ∈ Set.Ioi (-1 : ℝ) :=
    fun θ ↦ by rw [Set.mem_Ioi]; simp only [ContDiffIccMap.toContinuousMapCLM_apply,
      ContDiffIccMap.toContinuousMap_apply]; linarith [hH θ]
  have hΘ_ev : ∀ᶠ u in 𝓝 (ContDiffIccMap.toContinuousMapCLM H), ∀ θ, Θ u θ = G θ (u θ) := by
    filter_upwards [(ContinuousMap.isOpen_setOf_forall_mem isOpen_Ioi).mem_nhds hu₀] with u hu
    have hu_pos : ∀ θ : Set.Icc 0 ε, 0 < 1 + u θ := fun θ ↦ by linarith [Set.mem_Ioi.mp (hu θ)]
    have hc1 := continuous_hydrostatic_integral hε_lt ha hR hρ hu_pos
    have hc2 := continuous_azimuthal_integral (g := g) hε_lt ha hR hρ hF hu_pos
    have hcont : Continuous (fun θ : Set.Icc 0 ε ↦ G θ (u θ)) :=
      (continuous_const.mul hc1).add (continuous_const.mul hc2)
    intro θ
    dsimp only [Θ]
    rw [ContinuousMap.mkD_of_continuous hcont]
    rfl
  have hd_int := (ContinuousMap.hasFDerivAt_nemytskiiFDeriv_of_eventually_apply_eq
    (G := G) (G' := G') isOpen_Ioi hG' hG hu₀ hΘ_ev).comp H
      (ContDiffIccMap.toContinuousMapCLM (n := 2) (a := 0) (b := ε) (F := ℝ)).hasFDerivAt
  have hd_cap := (hasFDerivAt_capillaryCurvatureOp hH).const_smul (σ / (R * P_atm))
  let C_map : C(Set.Icc 0 ε, ℝ) :=
    ⟨fun θ ↦ pressureConst g a p₀ ρ F θ.1 / P_atm - P θ,
      ((continuous_pressureConst_Icc hε_lt ha hρ hF).div_const P_atm).sub P.continuous⟩
  have hd_full := (hd_int.sub hd_cap).add_const C_map
  refine hd_full.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_admissibleSurfaceSet ε).mem_nhds hH] with H' hH'
  ext θ
  have hc1 := continuous_hydrostatic_integral hε_lt ha hR hρ (u := H'.toContinuousMap) hH'
  have hc2 := continuous_azimuthal_integral (g := g) hε_lt ha hR hρ hF (u := H'.toContinuousMap) hH'
  have hcontG : Continuous (fun η : Set.Icc 0 ε ↦ G η (H' η)) :=
    (continuous_const.mul hc1).add (continuous_const.mul hc2)
  rw [freeSurfaceFunctional_apply hε_lt ha hR hρ hF hH' P θ]
  dsimp only [Θ]
  simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, ContinuousMap.add_apply,
    ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, C_map, ContinuousMap.coe_mk,
    ContDiffIccMap.toContinuousMapCLM_apply, ContDiffIccMap.toContinuousMap_apply,
    ContinuousMap.mkD_of_continuous hcontG, G]
  ring

/-- Operator-norm continuity of `dFreeSurfaceFunctional` across `admissibleSurfaceSet ε`. -/
theorem continuousOn_dFreeSurfaceFunctional {ε g R P_atm σ : ℝ} (hε_lt : ε < Real.pi / 2)
    (hR : 0 < R) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hF : ContinuousOn F (Set.Ioi 0)) :
    ContinuousOn (dFreeSurfaceFunctional ε g R P_atm σ ρ F) (admissibleSurfaceSet ε) := by
  let G' := integralFDerivKernel ε g R P_atm ρ F
  have hG' := continuousOn_integralFDerivKernel (g := g) (P_atm := P_atm) hε_lt hR hρ hF
  have hnem := ContinuousMap.continuousOn_nemytskiiFDeriv (G' := G') isOpen_Ioi hG'
  have hcompL : Continuous
      (fun L : C(Set.Icc 0 ε, ℝ) →L[ℝ] C(Set.Icc 0 ε, ℝ) ↦
        L.comp (ContDiffIccMap.toContinuousMapCLM (n := 2) (a := 0) (b := ε) (F := ℝ))) :=
    (ContinuousLinearMap.compL ℝ (ContDiffIccMap 2 0 ε ℝ)
      C(Set.Icc 0 ε, ℝ) C(Set.Icc 0 ε, ℝ)).flip ContDiffIccMap.toContinuousMapCLM |>.continuous
  have hc_int : ContinuousOn
      (fun H : ContDiffIccMap 2 0 ε ℝ ↦
        (ContinuousMap.nemytskiiFDeriv G' (ContDiffIccMap.toContinuousMapCLM H)).comp
          ContDiffIccMap.toContinuousMapCLM)
      (admissibleSurfaceSet ε) :=
    hcompL.comp_continuousOn
      (hnem.comp ContDiffIccMap.toContinuousMapCLM.continuous.continuousOn
        fun H hH θ ↦ by
          rw [Set.mem_Ioi]
          simp only [ContDiffIccMap.toContinuousMapCLM_apply, ContDiffIccMap.toContinuousMap_apply]
          linarith [hH θ])
  exact hc_int.sub ((continuousOn_dCapillaryCurvatureOp ε).const_smul (σ / (R * P_atm)))

/-- Joint continuity of `(P, H) ↦ freeSurfaceFunctional ... H P` on
`Set.univ ×ˢ admissibleSurfaceSet ε`. -/
theorem continuousOn_freeSurfaceFunctional_swap {ε g a p₀ R P_atm σ : ℝ}
    (hε_lt : ε < Real.pi / 2) (ha : 0 < a) (hR : 0 < R) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hF : ContinuousOn F (Set.Ioi 0)) :
    ContinuousOn
      (fun q : C(Set.Icc 0 ε, ℝ) × ContDiffIccMap 2 0 ε ℝ ↦
        freeSurfaceFunctional ε g a p₀ R P_atm σ ρ F q.2 q.1)
      (Set.univ ×ˢ admissibleSurfaceSet ε) := by
  have hc_H0 : ContinuousOn
      (fun H : ContDiffIccMap 2 0 ε ℝ ↦ freeSurfaceFunctional ε g a p₀ R P_atm σ ρ F H 0)
      (admissibleSurfaceSet ε) :=
    fun H hH ↦ (hasFDerivAt_freeSurfaceFunctional_fst hε_lt ha hR hρ hF hH 0)
      |>.continuousAt.continuousWithinAt
  have hsnd_mem : Set.MapsTo
      (Prod.snd : C(Set.Icc 0 ε, ℝ) × ContDiffIccMap 2 0 ε ℝ → ContDiffIccMap 2 0 ε ℝ)
      (Set.univ ×ˢ admissibleSurfaceSet ε) (admissibleSurfaceSet ε) :=
    fun _ hq ↦ hq.2
  refine ((hc_H0.comp continuous_snd.continuousOn hsnd_mem).sub
    continuous_fst.continuousOn).congr ?_
  rintro ⟨P, H⟩ ⟨-, hH⟩
  ext θ
  rw [Pi.sub_apply, ContinuousMap.sub_apply, Function.comp_apply,
    freeSurfaceFunctional_apply hε_lt ha hR hρ hF hH P θ,
    freeSurfaceFunctional_apply hε_lt ha hR hρ hF hH 0 θ]
  simp

/-- Exact identification of `D_{\mathcal{H}} \mathcal{F}(0, \mathcal{P}_0)` with the bounded
second-order scalar linear differential operator
`ContDiffIccMap.secondOrderLinearCLM 0 ε (capillaryCoeff R P_atm σ) (surfacePotential ...)`. -/
theorem dFreeSurfaceFunctional_zero_eq_secondOrderLinearCLM {ε Ω g R P_atm σ : ℝ}
    (hε_lt : ε < Real.pi / 2) (hΩ : Ω ≠ 0) (hR : 0 < R) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hF : ContinuousOn F (Set.Ioi 0)) :
    dFreeSurfaceFunctional ε g R P_atm σ ρ F 0 =
      ContDiffIccMap.secondOrderLinearCLM 0 ε (capillaryCoeff R P_atm σ)
        (surfacePotential ε Ω g R P_atm σ ρ F) := by
  ext v θ
  have hθ : θ.1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := theta_mem_Ioo hε_lt θ
  let G' := integralFDerivKernel ε g R P_atm ρ F
  have hG' : ContinuousOn (fun p : Set.Icc 0 ε × ℝ ↦ G' p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (-1 : ℝ)) :=
    continuousOn_integralFDerivKernel hε_lt hR hρ hF
  let z₀ : ContDiffIccMap 2 0 ε ℝ := 0
  have hu₀ : ∀ η : Set.Icc 0 ε, ContDiffIccMap.toContinuousMapCLM z₀ η ∈ Set.Ioi (-1 : ℝ) :=
    fun _ ↦ by simp [z₀]
  have hnem_val :
      ContinuousMap.nemytskiiFDeriv G' (ContDiffIccMap.toContinuousMapCLM z₀)
        (ContDiffIccMap.toContinuousMapCLM v) θ =
      G' θ 0 (v θ) := by
    simpa [z₀] using
      ContinuousMap.nemytskiiFDeriv_apply hG' hu₀ (ContDiffIccMap.toContinuousMapCLM v) θ
  change dFreeSurfaceFunctional ε g R P_atm σ ρ F z₀ v θ = _
  rw [dFreeSurfaceFunctional, dCapillaryCurvatureOp_zero]
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
  change ContinuousMap.nemytskiiFDeriv G' (ContDiffIccMap.toContinuousMapCLM z₀)
      (ContDiffIccMap.toContinuousMapCLM v) θ -
      σ / (R * P_atm) * (-ContDiffIccMap.toContinuousMapCLM v θ -
        ContDiffIccMap.iteratedDerivCLM 2 v θ) = _
  rw [hnem_val, ContDiffIccMap.toContinuousMapCLM_apply, ContDiffIccMap.toContinuousMap_apply,
    ContDiffIccMap.secondOrderLinearCLM_apply,
    surfacePotential_apply hε_lt hΩ hR hρ hρ_ne hF θ, capillaryCoeff_def]
  dsimp only [G', integralFDerivKernel]
  simp only [add_zero, one_mul, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul]
  have hU := mul_modifiedVel_azimuthalVelocity (g := g) (F := F) hΩ (hρ_ne R hR θ.1 hθ)
  rw [modifiedVel_def] at hU
  rw [← hU]
  ring

/-- Pointwise evaluation of `D_{\mathcal{H}} \mathcal{F}(0, \mathcal{P}_0)(\mathcal{H})` with
repaired capillary prefactor `σ / (R P_atm)`. -/
theorem dFreeSurfaceFunctional_zero_apply {ε Ω g R P_atm σ : ℝ} (hε_lt : ε < Real.pi / 2)
    (hΩ : Ω ≠ 0) (hR : 0 < R) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hF : ContinuousOn F (Set.Ioi 0)) (H : ContDiffIccMap 2 0 ε ℝ) (θ : Set.Icc 0 ε) :
    dFreeSurfaceFunctional ε g R P_atm σ ρ F 0 H θ =
      (ρ R θ.1 / P_atm) *
        (-g * R + Ω * R * Real.cos θ.1 *
          (2 * azimuthalVelocity Ω g ρ F R θ.1 + Ω * R * Real.cos θ.1)) * H θ +
        (σ / (R * P_atm)) * (ContDiffIccMap.iteratedDerivCLM 2 H θ + H θ) := by
  rw [dFreeSurfaceFunctional_zero_eq_secondOrderLinearCLM hε_lt hΩ hR hρ hρ_ne hF,
    ContDiffIccMap.secondOrderLinearCLM_apply, surfacePotential_apply hε_lt hΩ hR hρ hρ_ne hF θ,
    capillaryCoeff_def]
  ring

end Papers.arxiv_2506_08016
