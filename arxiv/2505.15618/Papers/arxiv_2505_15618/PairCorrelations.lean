module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2505_15618.DensityLargeDeviations
public import Papers.arxiv_2505_15618.SSEPTransport
public import Papers.arxiv_2505_15618.ZeroRangeProcess

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steady-State Profile and Long-Range Pair Correlations (`arXiv:2505.15618v1`)

Formalization of Section 10 (Subsections 10.1 and 10.2) of Bernard Derrida, *Lecture notes on large
deviations in non-equilibrium diffusive systems* (`arXiv:2505.15618v1`,
SciPost Phys. Lect. Notes 106 (2025), DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under
standard Lean axioms.

## Main declarations

- Section 10.1 (General transport coefficients, `\label{steady-state}`–`\label{cor-2pt}`):
  `hydroSteadyCurrent`, `IsHydroSteadyProfile`, `hydroSteadyProfile_implicit_integral`,
  `isHydroSteadyProfile_of_implicit_integral`, `hydroLocalVarCoeff`,
  `hydroLocalVarCoeff_eq_inv_deriv2_of_einstein`, `hydroLongRangeCorr`, `green_spatial_noise_ibp`,
  `hydroLongRangeCorr_eq_zero_of_eq`, `hydroLongRangeCorr_eq_zero_of_deriv_mobility_eq`,
  `hydroLongRangeCorr_eq_zero_rw`.
- Section 10.2 (The case of the SSEP, `\label{j-ssep}`–`\label{ssep-cor1}` & particle-number
  variance Remark): `ssepGreenIntegrated`, `ssepGreenMode_spatial_orthog`,
  `ssepGreenMode_time_integral`, `integral_ssepGreenIntegrated_mul_sin`,
  `isHydroSteadyProfile_ssep_affine`, `hydroLongRangeCorr_ssep_eq`,
  `tendsto_ssepSteadyProfile_macro`, `tendsto_mul_ssepSteadyConn2Pt_macro`,
  `occCount_var_eq_diag_add_two_offDiag`, `ssepTotalVarFormula`, `tendsto_inv_mul_ssepDiagVar`,
  `tendsto_inv_mul_ssepOffDiagVar`, `tendsto_inv_mul_ssepTotalVarFormula`.

## Source correspondence

- `main.tex` (`arXiv:2505.15618v1`):
  - Section 10.1 (`\label{steady-state}`, Remark 1, lines 1252–1317).
  - Section 10.2 (`\label{j-ssep}`,
    and Remark on `<N^2> - <N>^2`, lines 1319–1357).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

private lemma int_unit_on {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable f volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one hf

private lemma ibp_unit_zero_right {u u' v v' : ℝ → ℝ} (hv0 : v 0 = 0) (hv1 : v 1 = 0)
    (hu : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' z) z)
    (hv : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivAt v (v' z) z)
    (hu' : ContinuousOn u' (Icc 0 1)) (hv' : ContinuousOn v' (Icc 0 1)) :
    ∫ z in (0 : ℝ)..1, u z * v' z = -∫ z in (0 : ℝ)..1, u' z * v z := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact hu)
    (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact hv)
    (int_unit_on hu') (int_unit_on hv')
  simpa [hv0, hv1] using h

/-! ### Section 10.1: Steady-State Profile and General Green-Function Pair Correlations -/

/-- Macroscopic steady-state current `j^* = ∫_{ρ₂}^{ρ₁} D(r) dr`. -/
def hydroSteadyCurrent (D : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) : ℝ :=
  ∫ r in ρ₂..ρ₁, D r

theorem hydroSteadyCurrent_def :
    hydroSteadyCurrent = fun (D : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) ↦ ∫ r in ρ₂..ρ₁, D r := rfl

@[simp, grind =]
theorem hydroSteadyCurrent_apply (D : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) :
    hydroSteadyCurrent D ρ₁ ρ₂ = ∫ r in ρ₂..ρ₁, D r := rfl

/-- Hydrodynamic steady-state density profile predicate on `[0, 1]` with reservoir densities
`ρ₁` at `x = 0` and `ρ₂` at `x = 1`, solving `-D(ρ^*(x)) ∂_x ρ^*(x) = j^*`
(`\label{steady-state}`, `main.tex` line 1259). -/
def IsHydroSteadyProfile (D : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (ρStar : ℝ → ℝ) : Prop :=
  ρStar 0 = ρ₁ ∧ ρStar 1 = ρ₂ ∧
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt ρStar (deriv ρStar x) x) ∧
    ContinuousOn (deriv ρStar) (Icc 0 1) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, -D (ρStar x) * deriv ρStar x = hydroSteadyCurrent D ρ₁ ρ₂

theorem isHydroSteadyProfile_def (D : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (ρStar : ℝ → ℝ) :
    IsHydroSteadyProfile D ρ₁ ρ₂ ρStar ↔
      ρStar 0 = ρ₁ ∧ ρStar 1 = ρ₂ ∧
        (∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt ρStar (deriv ρStar x) x) ∧
        ContinuousOn (deriv ρStar) (Icc 0 1) ∧
        ∀ x ∈ Icc (0 : ℝ) 1, -D (ρStar x) * deriv ρStar x = hydroSteadyCurrent D ρ₁ ρ₂ := Iff.rfl

/-- Implicit integral equation `x * j^* = ∫_{ρ^*(x)}^{ρ₁} D(r) dr` and stationary conservation law
`∂_x (D(ρ^*(x)) ∂_x ρ^*(x)) = 0` on `(0, 1)` for any hydrodynamic steady profile
(`\label{steady-state}`, `main.tex` lines 1254–1260). -/
theorem hydroSteadyProfile_implicit_integral {D ρStar : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} (hD : Continuous D)
    (hprof : IsHydroSteadyProfile D ρ₁ ρ₂ ρStar) :
    (∀ x ∈ Ioo (0 : ℝ) 1, deriv (fun z ↦ D (ρStar z) * deriv ρStar z) x = 0) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, x * hydroSteadyCurrent D ρ₁ ρ₂ = ∫ r in ρStar x..ρ₁, D r := by
  obtain ⟨h0, _, hdiff, hd_c, hflux⟩ := hprof
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hev : (fun z ↦ D (ρStar z) * deriv ρStar z) =ᶠ[𝓝 x]
        fun _ ↦ -hydroSteadyCurrent D ρ₁ ρ₂ := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz
      linarith [hflux z hz]
    rw [hev.deriv_eq, deriv_const']
  · have hsub : (∫ y in (0 : ℝ)..x, D (ρStar y) * deriv ρStar y) = ∫ r in ρStar 0..ρStar x, D r :=
      intervalIntegral.integral_comp_mul_deriv'
        (fun y hy ↦ hdiff y (by rw [uIcc_of_le hx.1] at hy; exact ⟨hy.1, hy.2.trans hx.2⟩))
        (by rw [uIcc_of_le hx.1]; exact hd_c.mono (Icc_subset_Icc_right hx.2))
        hD.continuousOn
    have hconst : (∫ y in (0 : ℝ)..x, D (ρStar y) * deriv ρStar y) =
        -x * hydroSteadyCurrent D ρ₁ ρ₂ := by
      have hc : (∫ y in (0 : ℝ)..x, D (ρStar y) * deriv ρStar y) =
          ∫ _ in (0 : ℝ)..x, (-hydroSteadyCurrent D ρ₁ ρ₂) := by
        refine intervalIntegral.integral_congr ?_
        rw [uIcc_of_le hx.1]
        intro y hy; linarith [hflux y ⟨hy.1, hy.2.trans hx.2⟩]
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [h0, intervalIntegral.integral_symm (ρStar x) ρ₁] at hsub
    linarith

/-- Converse of `hydroSteadyProfile_implicit_integral`: any `C^1` profile satisfying `ρ^*(0) = ρ₁`,
`ρ^*(1) = ρ₂`, and `x * j^* = ∫_{ρ^*(x)}^{ρ₁} D(r) dr` on `[0, 1]` solves `IsHydroSteadyProfile`. -/
theorem isHydroSteadyProfile_of_implicit_integral {D ρStar : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} (hD : Continuous D)
    (h0 : ρStar 0 = ρ₁) (h1 : ρStar 1 = ρ₂)
    (hdiff : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt ρStar (deriv ρStar x) x)
    (hd_c : ContinuousOn (deriv ρStar) (Icc 0 1))
    (himp : ∀ x ∈ Icc (0 : ℝ) 1, x * hydroSteadyCurrent D ρ₁ ρ₂ = ∫ r in ρStar x..ρ₁, D r) :
    IsHydroSteadyProfile D ρ₁ ρ₂ ρStar := by
  refine ⟨h0, h1, hdiff, hd_c, fun x hx ↦ ?_⟩
  let g : ℝ → ℝ := fun z ↦ z * hydroSteadyCurrent D ρ₁ ρ₂ + ∫ r in ρ₁..ρStar z, D r
  have hg0 : ∀ z ∈ Icc (0 : ℝ) 1, g z = 0 := fun z hz ↦ by
    dsimp only [g]; rw [intervalIntegral.integral_symm (ρStar z) ρ₁, ← himp z hz]; ring
  have hgd : ∀ z ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (hydroSteadyCurrent D ρ₁ ρ₂ + D (ρStar z) * deriv ρStar z) z := fun z hz ↦ by
    have hint := ((hD.integral_hasStrictDerivAt ρ₁ (ρStar z)).hasDerivAt.comp z
      (hdiff z hz)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact (((hasDerivAt_id z).mul_const (hydroSteadyCurrent D ρ₁ ρ₂)).add hint)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  have hderiv_within : HasDerivWithinAt g 0 (Icc 0 1) x :=
    (hasDerivWithinAt_const x (Icc 0 1) (0 : ℝ)).congr (fun z hz ↦ hg0 z hz) (hg0 x hx)
  have hunique := UniqueDiffWithinAt.eq_deriv (Icc (0 : ℝ) 1) (uniqueDiffOn_Icc_zero_one x hx)
    (hgd x hx).hasDerivWithinAt hderiv_within
  linarith

/-- Local fluctuating-hydrodynamics variance prefactor `σ(r) / (2 D(r))` (`main.tex` line 1290). -/
def hydroLocalVarCoeff (D σ : ℝ → ℝ) (r : ℝ) : ℝ :=
  σ r / (2 * D r)

theorem hydroLocalVarCoeff_def :
    hydroLocalVarCoeff = fun (D σ : ℝ → ℝ) (r : ℝ) ↦ σ r / (2 * D r) := rfl

@[simp, grind =]
theorem hydroLocalVarCoeff_apply (D σ : ℝ → ℝ) (r : ℝ) :
    hydroLocalVarCoeff D σ r = σ r / (2 * D r) := rfl

/-- Under the macroscopic Einstein relation `2 D(r) = σ(r) f''(r)`, the
local variance prefactor `σ(r) / (2 D(r))` equals `1 / f''(r)` (`\label{cor-2pt}`, line 1300). -/
theorem hydroLocalVarCoeff_eq_inv_deriv2_of_einstein {D σ f : ℝ → ℝ} {r : ℝ}
    (hD : D r ≠ 0) (heinst : 2 * D r = σ r * deriv (deriv f) r) :
    hydroLocalVarCoeff D σ r = (deriv (deriv f) r)⁻¹ := by
  have hf2 : deriv (deriv f) r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at heinst; exact mul_ne_zero two_ne_zero hD heinst
  rw [hydroLocalVarCoeff_apply, heinst]
  have hσ : σ r ≠ 0 := by
    intro h0; rw [h0, zero_mul] at heinst; exact mul_ne_zero two_ne_zero hD heinst
  field_simp [hf2, hσ]

/-- Long-range pair-correlation integral functional (`\label{Bxy}`, `main.tex` line 1294):
`C = -j^* ∫_0^1 d/dz (σ'(ρ^*(z)) / (2 D(ρ^*(z)))) * K(z) dz` for time-integrated Green product `K`.
-/
def hydroLongRangeCorr (D σ ρStar : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (K : ℝ → ℝ) : ℝ :=
  -hydroSteadyCurrent D ρ₁ ρ₂ *
    ∫ z in (0 : ℝ)..1, deriv (fun w ↦ deriv σ (ρStar w) / (2 * D (ρStar w))) z * K z

theorem hydroLongRangeCorr_def :
    hydroLongRangeCorr = fun (D σ ρStar : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (K : ℝ → ℝ) ↦
      -hydroSteadyCurrent D ρ₁ ρ₂ *
        ∫ z in (0 : ℝ)..1, deriv (fun w ↦ deriv σ (ρStar w) / (2 * D (ρStar w))) z * K z := rfl

@[simp, grind =]
theorem hydroLongRangeCorr_apply (D σ ρStar : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (K : ℝ → ℝ) :
    hydroLongRangeCorr D σ ρStar ρ₁ ρ₂ K =
      -hydroSteadyCurrent D ρ₁ ρ₂ *
        ∫ z in (0 : ℝ)..1, deriv (fun w ↦ deriv σ (ρStar w) / (2 * D (ρStar w))) z * K z := rfl

/-- Spatial integration-by-parts identity underlying `\label{Bxy}` (`main.tex` lines 1288–1295,
Sadhu–Derrida eqs. (17)–(23)): for any steady profile `ρ^*` solving `-D(ρ^*) ∂_z ρ^* = j^*` and
Dirichlet Green slices `gx, gy` vanishing at `z = 0, 1`, the white-noise covariance pairing
`∫_0^1 σ(ρ^*) g_x' g_y'` plus `(1 / 2) ∫_0^1 σ(ρ^*) (g_x'' g_y + g_x g_y'')` equals
`hydroLongRangeCorr D σ ρStar ρ₁ ρ₂ (fun z ↦ gx z * gy z)`. -/
theorem green_spatial_noise_ibp {D σ ρStar gx gy : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hD : ContDiff ℝ 1 D) (hσ : ContDiff ℝ 2 σ) (hρ : ContDiff ℝ 2 ρStar)
    (hD_ne : ∀ z ∈ Icc (0 : ℝ) 1, D (ρStar z) ≠ 0)
    (hprof : IsHydroSteadyProfile D ρ₁ ρ₂ ρStar)
    (hgx : ContDiff ℝ 2 gx) (hgy : ContDiff ℝ 2 gy)
    (hgx0 : gx 0 = 0) (hgx1 : gx 1 = 0) (hgy0 : gy 0 = 0) (hgy1 : gy 1 = 0) :
    (∫ z in (0 : ℝ)..1, σ (ρStar z) * deriv gx z * deriv gy z) +
        (1 / 2) * (∫ z in (0 : ℝ)..1,
          σ (ρStar z) * (deriv (deriv gx) z * gy z + gx z * deriv (deriv gy) z)) =
      hydroLongRangeCorr D σ ρStar ρ₁ ρ₂ (fun z ↦ gx z * gy z) := by
  have hσ1_cd : ContDiff ℝ 1 (deriv σ) := (contDiff_succ_iff_deriv.mp hσ).2.2
  have hρ1_cd : ContDiff ℝ 1 (deriv ρStar) := (contDiff_succ_iff_deriv.mp hρ).2.2
  have hgx1_cd : ContDiff ℝ 1 (deriv gx) := (contDiff_succ_iff_deriv.mp hgx).2.2
  have hgy1_cd : ContDiff ℝ 1 (deriv gy) := (contDiff_succ_iff_deriv.mp hgy).2.2
  have hD_d := hD.differentiable one_ne_zero
  have hσ_d := hσ.differentiable (by decide)
  have hσ'_d := hσ1_cd.differentiable one_ne_zero
  have hρ_d := hρ.differentiable (by decide)
  have hgx_d := hgx.differentiable (by decide)
  have hgx'_d := hgx1_cd.differentiable one_ne_zero
  have hgy_d := hgy.differentiable (by decide)
  have hgy'_d := hgy1_cd.differentiable one_ne_zero
  let P : ℝ → ℝ := fun z ↦ gx z * gy z
  let P' : ℝ → ℝ := fun z ↦ deriv gx z * gy z + gx z * deriv gy z
  let P'' : ℝ → ℝ := fun z ↦
    deriv (deriv gx) z * gy z + 2 * deriv gx z * deriv gy z + gx z * deriv (deriv gy) z
  have hP0 : P 0 = 0 := by simp [P, hgx0]
  have hP1 : P 1 = 0 := by simp [P, hgx1]
  have hP'0 : P' 0 = 0 := by simp [P', hgx0, hgy0]
  have hP'1 : P' 1 = 0 := by simp [P', hgx1, hgy1]
  have hdP : ∀ z, HasDerivAt P (P' z) z := fun z ↦
    ((hgx_d z).hasDerivAt.mul (hgy_d z).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hdP' : ∀ z, HasDerivAt P' (P'' z) z := fun z ↦ by
    have h1 := (hgx'_d z).hasDerivAt.mul (hgy_d z).hasDerivAt
    have h2 := (hgx_d z).hasDerivAt.mul (hgy'_d z).hasDerivAt
    exact (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv (by dsimp [P'']; ring)
  have hP'_c : Continuous P' :=
    (hgx1_cd.continuous.mul hgy.continuous).add (hgx.continuous.mul hgy1_cd.continuous)
  have hP''_c : Continuous P'' :=
    (((contDiff_one_iff_deriv.mp hgx1_cd).2.mul hgy.continuous).add
      ((continuous_const.mul hgx1_cd.continuous).mul hgy1_cd.continuous)).add
      (hgx.continuous.mul (contDiff_one_iff_deriv.mp hgy1_cd).2)
  let Q : ℝ → ℝ := fun w ↦ deriv σ (ρStar w) / (2 * D (ρStar w))
  have hd_halfσ : ∀ z ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun w ↦ σ (ρStar w) / 2) (-hydroSteadyCurrent D ρ₁ ρ₂ * Q z) z := fun z hz ↦ by
    have hc := (((hσ_d (ρStar z)).hasDerivAt.comp z (hρ_d z).hasDerivAt).div_const 2)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine hc.congr_deriv ?_
    dsimp only [Q]
    have hfl := hprof.2.2.2.2 z hz
    have hne := hD_ne z hz
    have hρ' : deriv ρStar z = -hydroSteadyCurrent D ρ₁ ρ₂ / D (ρStar z) := by
      field_simp [hne]; linarith
    rw [hρ']; field_simp [hne]
  have hdQ : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivAt Q (deriv Q z) z := fun z hz ↦ by
    have hnum := (hσ'_d (ρStar z)).hasDerivAt.comp z (hρ_d z).hasDerivAt
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hden := (((hD_d (ρStar z)).hasDerivAt.comp z (hρ_d z).hasDerivAt).const_mul 2)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact ((hnum.div hden (mul_ne_zero two_ne_zero (hD_ne z hz))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).differentiableAt.hasDerivAt
  have hQ'_c : ContinuousOn (deriv Q) (Icc 0 1) := by
    let num' : ℝ → ℝ := fun z ↦ deriv (deriv σ) (ρStar z) * deriv ρStar z
    let den : ℝ → ℝ := fun z ↦ 2 * D (ρStar z)
    let den' : ℝ → ℝ := fun z ↦ 2 * (deriv D (ρStar z) * deriv ρStar z)
    let formula : ℝ → ℝ := fun z ↦ (num' z * den z - deriv σ (ρStar z) * den' z) / (den z) ^ 2
    have hf_c : ContinuousOn formula (Icc 0 1) := by
      have hn_c : Continuous num' :=
        ((contDiff_one_iff_deriv.mp hσ1_cd).2.comp hρ.continuous).mul hρ1_cd.continuous
      have hd_c : Continuous den := continuous_const.mul (hD.continuous.comp hρ.continuous)
      have hd'_c : Continuous den' := continuous_const.mul
        (((contDiff_one_iff_deriv.mp hD).2.comp hρ.continuous).mul hρ1_cd.continuous)
      exact (((hn_c.mul hd_c).sub ((hσ1_cd.continuous.comp hρ.continuous).mul hd'_c)).continuousOn)
        |>.div (hd_c.continuousOn.pow 2)
        fun z hz ↦ pow_ne_zero 2 (mul_ne_zero two_ne_zero (hD_ne z hz))
    refine hf_c.congr fun z hz ↦ ?_
    have hnum := ((hσ'_d (ρStar z)).hasDerivAt.comp z (hρ_d z).hasDerivAt)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hden := (((hD_d (ρStar z)).hasDerivAt.comp z (hρ_d z).hasDerivAt).const_mul 2)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact ((hnum.div hden (mul_ne_zero two_ne_zero (hD_ne z hz))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).deriv
  have hQ_c : ContinuousOn Q (Icc 0 1) :=
    ((hσ1_cd.continuous.comp hρ.continuous).continuousOn).div
      (continuousOn_const.mul (hD.continuous.comp hρ.continuous).continuousOn)
      fun z hz ↦ mul_ne_zero two_ne_zero (hD_ne z hz)
  have hibp1 := ibp_unit_zero_right hP'0 hP'1 hd_halfσ (fun z _ ↦ hdP' z)
    (continuousOn_const.mul hQ_c) hP''_c.continuousOn
  have hibp2 := ibp_unit_zero_right hP0 hP1 (fun z hz ↦ (hdQ z hz).const_mul
    (-hydroSteadyCurrent D ρ₁ ρ₂)) (fun z _ ↦ hdP z)
    (continuousOn_const.mul hQ'_c) hP'_c.continuousOn
  have halg : (∫ z in (0 : ℝ)..1, σ (ρStar z) * deriv gx z * deriv gy z) +
      (1 / 2) * (∫ z in (0 : ℝ)..1,
        σ (ρStar z) * (deriv (deriv gx) z * gy z + gx z * deriv (deriv gy) z)) =
      ∫ z in (0 : ℝ)..1, (σ (ρStar z) / 2) * P'' z := by
    have i1 : IntervalIntegrable (fun z ↦ σ (ρStar z) * deriv gx z * deriv gy z) volume 0 1 :=
      int_unit_on ((((hσ.continuous.comp hρ.continuous).mul hgx1_cd.continuous).mul
        hgy1_cd.continuous).continuousOn.congr fun _ _ ↦ rfl)
    have i2 : IntervalIntegrable
        (fun z ↦ 1 / 2 * (σ (ρStar z) * (deriv (deriv gx) z * gy z + gx z * deriv (deriv gy) z)))
        volume 0 1 :=
      int_unit_on ((continuous_const.mul ((hσ.continuous.comp hρ.continuous).mul
        ((((contDiff_one_iff_deriv.mp hgx1_cd).2.mul hgy.continuous).add
          (hgx.continuous.mul (contDiff_one_iff_deriv.mp hgy1_cd).2))))).continuousOn.congr
        fun _ _ ↦ rfl)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 i2]
    exact intervalIntegral.integral_congr fun z _ ↦ by dsimp [P'']; ring
  rw [halg, hibp1, hibp2, neg_neg, hydroLongRangeCorr_apply]
  have hpull : (∫ z in (0 : ℝ)..1, (-hydroSteadyCurrent D ρ₁ ρ₂ * deriv Q z) * P z) =
      -hydroSteadyCurrent D ρ₁ ρ₂ * ∫ z in (0 : ℝ)..1, deriv Q z * P z := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ ↦ by ring
  exact hpull

/-- **Remark 1 (`main.tex:1305`, equilibrium)**: at `ρ₁ = ρ₂`, `hydroSteadyCurrent D ρ₁ ρ₁ = 0`, so
`hydroLongRangeCorr` vanishes identically for any kernel `K`. -/
theorem hydroLongRangeCorr_eq_zero_of_eq (D σ ρStar : ℝ → ℝ) (ρ₁ : ℝ) (K : ℝ → ℝ) :
    hydroLongRangeCorr D σ ρStar ρ₁ ρ₁ K = 0 := by
  simp [hydroLongRangeCorr_apply, hydroSteadyCurrent_apply]

/-- **Remark 1 (`main.tex:1306`, ZRP and free particles)**: whenever `σ'(r) = 2 D(r)` and `D ≠ 0`
everywhere, `σ'(ρ^*(z)) / (2 D(ρ^*(z))) = 1` is constant, so `hydroLongRangeCorr` vanishes even out
of equilibrium (`ρ₁ ≠ ρ₂`). -/
theorem hydroLongRangeCorr_eq_zero_of_deriv_mobility_eq {D σ : ℝ → ℝ}
    (hrel : ∀ r : ℝ, deriv σ r = 2 * D r) (hD_ne : ∀ r : ℝ, D r ≠ 0)
    (ρStar : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (K : ℝ → ℝ) :
    hydroLongRangeCorr D σ ρStar ρ₁ ρ₂ K = 0 := by
  have hconst : (fun w : ℝ ↦ deriv σ (ρStar w) / (2 * D (ρStar w))) = fun _ ↦ (1 : ℝ) :=
    funext fun w ↦ by rw [hrel (ρStar w)]; exact div_self (mul_ne_zero two_ne_zero (hD_ne _))
  simp [hydroLongRangeCorr_apply, hconst]

/-- Specialization of Remark 1 to non-interacting particles (`rwDiffusivity`, `rwMobility`). -/
theorem hydroLongRangeCorr_eq_zero_rw (ρStar : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (K : ℝ → ℝ) :
    hydroLongRangeCorr rwDiffusivity rwMobility ρStar ρ₁ ρ₂ K = 0 := by
  refine hydroLongRangeCorr_eq_zero_of_deriv_mobility_eq (fun r ↦ ?_)
    (fun _ ↦ by simp [rwDiffusivity_apply]) ρStar ρ₁ ρ₂ K
  have hd : HasDerivAt rwMobility 2 r :=
    ((hasDerivAt_id r).const_mul 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (mul_one _)
  rw [hd.deriv, rwDiffusivity_apply]; ring

/-! ### Section 10.2: The Case of the SSEP (`main.tex:1319–1357`) -/

/-- Integrated SSEP Dirichlet heat-kernel product `min x y * (1 - max x y) / 2` (`= x (1 - y) / 2`
for `x ≤ y`, `main.tex` line 1323). -/
def ssepGreenIntegrated (x y : ℝ) : ℝ :=
  min x y * (1 - max x y) / 2

theorem ssepGreenIntegrated_def :
    ssepGreenIntegrated = fun (x y : ℝ) ↦ min x y * (1 - max x y) / 2 := rfl

@[simp, grind =]
theorem ssepGreenIntegrated_apply (x y : ℝ) :
    ssepGreenIntegrated x y = min x y * (1 - max x y) / 2 := rfl

/-- Ordered evaluation of `ssepGreenIntegrated`: for `x ≤ y`,
`ssepGreenIntegrated x y = x * (1 - y) / 2` (`main.tex` line 1323). -/
theorem ssepGreenIntegrated_of_le {x y : ℝ} (hxy : x ≤ y) :
    ssepGreenIntegrated x y = x * (1 - y) / 2 := by
  rw [ssepGreenIntegrated_apply, min_eq_left hxy, max_eq_right hxy]

/-- Spatial orthogonality of the Dirichlet sine eigenmodes `φ_n(z) = √2 sin(n π z)` on `[0, 1]`:
`∫_0^1 (2 sin(m π z) sin(n π z)) dz = 1` when `m = n ≥ 1` and `0` when `m ≠ n`. -/
theorem ssepGreenMode_spatial_orthog {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ z in (0 : ℝ)..1, 2 * Real.sin ((m : ℝ) * Real.pi * z) * Real.sin ((n : ℝ) * Real.pi * z) =
      if m = n then 1 else 0 := by
  have hprod : (fun z : ℝ ↦
      2 * Real.sin ((m : ℝ) * Real.pi * z) * Real.sin ((n : ℝ) * Real.pi * z)) =
      fun z ↦ Real.cos (((m : ℝ) - (n : ℝ)) * Real.pi * z) -
        Real.cos (((m : ℝ) + (n : ℝ)) * Real.pi * z) := funext fun z ↦ by
    have h := Real.two_mul_sin_mul_sin ((m : ℝ) * Real.pi * z) ((n : ℝ) * Real.pi * z)
    rw [show (m : ℝ) * Real.pi * z - (n : ℝ) * Real.pi * z =
          ((m : ℝ) - (n : ℝ)) * Real.pi * z by ring,
      show (m : ℝ) * Real.pi * z + (n : ℝ) * Real.pi * z =
        ((m : ℝ) + (n : ℝ)) * Real.pi * z by ring] at h
    linarith
  have hsum_int : ∀ k : ℤ, k ≠ 0 →
      ∫ z in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * z) = 0 := fun k hk ↦ by
    have hkne : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_pos.ne'
    have hd : ∀ z ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun w ↦ Real.sin ((k : ℝ) * Real.pi * w) / ((k : ℝ) * Real.pi))
          (Real.cos ((k : ℝ) * Real.pi * z)) z := fun z _ ↦ by
      have hlin : HasDerivAt (fun w ↦ (k : ℝ) * Real.pi * w) ((k : ℝ) * Real.pi) z :=
        ((hasDerivAt_id z).const_mul ((k : ℝ) * Real.pi)).congr_deriv (mul_one _)
      exact (((Real.hasDerivAt_sin _).comp z hlin).div_const ((k : ℝ) * Real.pi))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        |>.congr_deriv (by field_simp [hkne])
    have ick : IntervalIntegrable (fun z ↦ Real.cos ((k : ℝ) * Real.pi * z)) volume 0 1 :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.congr
        fun _ _ ↦ rfl).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ick]
    simp [Real.sin_int_mul_pi]
  have ic1 : IntervalIntegrable (fun z ↦ Real.cos (((m : ℝ) - (n : ℝ)) * Real.pi * z)) volume 0 1 :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.congr
      fun _ _ ↦ rfl).intervalIntegrable
  have ic2 : IntervalIntegrable (fun z ↦ Real.cos (((m : ℝ) + (n : ℝ)) * Real.pi * z)) volume 0 1 :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.congr
      fun _ _ ↦ rfl).intervalIntegrable
  rw [hprod, intervalIntegral.integral_sub ic1 ic2]
  have h2 := hsum_int ((m : ℤ) + (n : ℤ)) (by omega)
  push_cast at h2
  rw [h2, sub_zero]
  split_ifs with hmn
  · subst hmn; simp
  · have h1 := hsum_int ((m : ℤ) - (n : ℤ)) (by omega)
    push_cast at h1; exact h1

/-- Mode-`n` time integral over `(0, ∞)`:
`∫_{s > 0} exp(-n^2 π^2 s) * exp(-n^2 π^2 s) ds = 1 / (2 n^2 π^2)` (`n ≥ 1`, `main.tex` line 1323).
-/
theorem ssepGreenMode_time_integral {n : ℕ} (hn : 1 ≤ n) :
    (∫ s in Ioi (0 : ℝ),
      Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2) * s) * Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2) * s)) =
      1 / (2 * (n : ℝ) ^ 2 * Real.pi ^ 2) := by
  have ha : 0 < 2 * (n : ℝ) ^ 2 * Real.pi ^ 2 := by
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have heq : EqOn
      (fun s : ℝ ↦ Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2) * s) *
        Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2) * s))
      (fun s : ℝ ↦ Real.exp (-(2 * (n : ℝ) ^ 2 * Real.pi ^ 2) * s ^ (1 : ℝ))) (Ioi 0) :=
    fun s _ ↦ by dsimp only; rw [Real.rpow_one, ← Real.exp_add]; congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_exp_neg_mul_rpow zero_lt_one ha,
    show (-1 / (1 : ℝ)) = -1 by norm_num, show (1 / (1 : ℝ) + 1) = (1 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, mul_one, Real.rpow_neg_one, one_div]

/-- Fourier sine coefficients of `ssepGreenIntegrated x`: for every `x ∈ [0, 1]` and `n ≥ 1`,
`2 * ∫_0^1 ssepGreenIntegrated x z * sin(n π z) dz = sin(n π x) / (n^2 π^2)`, matching the mode-`n`
space-time integral `2 sin(n π x) / (2 n^2 π^2)` of `G` in `main.tex` lines 1321–1323. -/
theorem integral_ssepGreenIntegrated_mul_sin {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) :
    2 * (∫ z in (0 : ℝ)..1, ssepGreenIntegrated x z * Real.sin ((n : ℝ) * Real.pi * z)) =
      Real.sin ((n : ℝ) * Real.pi * x) / ((n : ℝ) ^ 2 * Real.pi ^ 2) := by
  let ω : ℝ := (n : ℝ) * Real.pi
  have hω : ω ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_pos.ne'
  have hf_c : Continuous (fun z : ℝ ↦ ssepGreenIntegrated x z * Real.sin (ω * z)) :=
    (((continuous_const.min continuous_id).mul
      (continuous_const.sub (continuous_const.max continuous_id))).div_const 2).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x)
    (hf_c.intervalIntegrable 0 x) (hf_c.intervalIntegrable x 1)]
  have hl : (∫ z in (0 : ℝ)..x, ssepGreenIntegrated x z * Real.sin (ω * z)) =
      ((1 - x) / 2) * (-x * Real.cos (ω * x) / ω + Real.sin (ω * x) / ω ^ 2) := by
    have hcongr : (∫ z in (0 : ℝ)..x, ssepGreenIntegrated x z * Real.sin (ω * z)) =
        ((1 - x) / 2) * ∫ z in (0 : ℝ)..x, z * Real.sin (ω * z) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le hx.1]; intro z hz; dsimp only
      rw [ssepGreenIntegrated_apply, min_eq_right hz.2, max_eq_left hz.2]; ring
    have hd : ∀ z ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun w ↦ -w * Real.cos (ω * w) / ω + Real.sin (ω * w) / ω ^ 2)
          (z * Real.sin (ω * z)) z := fun z _ ↦ by
      have hlin : HasDerivAt (fun w ↦ ω * w) ω z :=
        ((hasDerivAt_id z).const_mul ω).congr_deriv (mul_one _)
      have h1 := (((hasDerivAt_id z).neg.mul ((Real.hasDerivAt_cos _).comp z hlin)).div_const ω)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have h2 := (((Real.hasDerivAt_sin _).comp z hlin).div_const (ω ^ 2))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      exact (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        |>.congr_deriv (by
          dsimp only [id_eq, Function.comp_apply, Pi.neg_apply]; field_simp [hω]; ring)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_id.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
        |>.continuousOn.congr fun _ _ ↦ rfl).intervalIntegrable)]
    simp
  have hr : (∫ z in x..1, ssepGreenIntegrated x z * Real.sin (ω * z)) =
      (x / 2) * ((1 - x) * Real.cos (ω * x) / ω + Real.sin (ω * x) / ω ^ 2) := by
    have hcongr : (∫ z in x..1, ssepGreenIntegrated x z * Real.sin (ω * z)) =
        (x / 2) * ∫ z in x..1, (1 - z) * Real.sin (ω * z) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le hx.2]; intro z hz; dsimp only
      rw [ssepGreenIntegrated_apply, min_eq_left hz.1, max_eq_right hz.1]; ring
    have hd : ∀ z ∈ uIcc x 1,
        HasDerivAt (fun w ↦ -(1 - w) * Real.cos (ω * w) / ω - Real.sin (ω * w) / ω ^ 2)
          ((1 - z) * Real.sin (ω * z)) z := fun z _ ↦ by
      have hlin : HasDerivAt (fun w ↦ ω * w) ω z :=
        ((hasDerivAt_id z).const_mul ω).congr_deriv (mul_one _)
      have hsub1 : HasDerivAt (fun w ↦ -(1 - w)) 1 z :=
        (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).neg).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
      have h1 := ((hsub1.mul ((Real.hasDerivAt_cos _).comp z hlin)).div_const ω)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have h2 := (((Real.hasDerivAt_sin _).comp z hlin).div_const (ω ^ 2))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      exact (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        |>.congr_deriv (by dsimp only [Function.comp_apply]; field_simp [hω]; ring)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((((continuous_const.sub continuous_id).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn.congr
        fun _ _ ↦ rfl).intervalIntegrable)]
    have hsinω : Real.sin ω = 0 := Real.sin_nat_mul_pi n
    simp only [mul_one, hsinω, sub_self, neg_zero, zero_mul, zero_div]
    ring
  rw [hl, hr]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [ω]; field_simp; ring

/-- For SSEP (`D(ρ) = 1`), `hydroSteadyCurrent ssepDiffusivity ρ₁ ρ₂ = ρ₁ - ρ₂` and the affine
profile `ρ^*(x) = (1 - x) ρ₁ + x ρ₂` satisfies `IsHydroSteadyProfile`. -/
theorem isHydroSteadyProfile_ssep_affine (ρ₁ ρ₂ : ℝ) :
    hydroSteadyCurrent ssepDiffusivity ρ₁ ρ₂ = ρ₁ - ρ₂ ∧
      IsHydroSteadyProfile ssepDiffusivity ρ₁ ρ₂ (fun x ↦ (1 - x) * ρ₁ + x * ρ₂) := by
  have hj : hydroSteadyCurrent ssepDiffusivity ρ₁ ρ₂ = ρ₁ - ρ₂ := by
    simp [hydroSteadyCurrent_apply, ssepDiffusivity_apply]
  have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ (1 - y) * ρ₁ + y * ρ₂) (ρ₂ - ρ₁) x := fun x ↦
    ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul_const ρ₁).add
      ((hasDerivAt_id x).mul_const ρ₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  have hderiv : deriv (fun y ↦ (1 - y) * ρ₁ + y * ρ₂) = fun _ ↦ ρ₂ - ρ₁ :=
    funext fun x ↦ (hd x).deriv
  refine ⟨hj, by simp, by simp, fun x _ ↦ hderiv ▸ hd x, ?_, fun x _ ↦ ?_⟩
  · rw [hderiv]; exact continuousOn_const
  · rw [hderiv, hj, ssepDiffusivity_apply]; ring

/-- Evaluating `hydroLongRangeCorr` on SSEP (`D = 1`, `σ(ρ) = 2 ρ (1 - ρ)`,
`ρ^*(z) = (1 - z) ρ₁ + z ρ₂`) for any kernel `K` with `∫_0^1 K(z) dz = ssepGreenIntegrated x y`
yields `ssepCorrKernel ρ₁ ρ₂ x y = -(ρ₁ - ρ₂)^2 * min x y * (1 - max x y)`. -/
theorem hydroLongRangeCorr_ssep_eq (ρ₁ ρ₂ x y : ℝ) {K : ℝ → ℝ}
    (hK : ∫ z in (0 : ℝ)..1, K z = ssepGreenIntegrated x y) :
    hydroLongRangeCorr ssepDiffusivity ssepMobility (fun z ↦ (1 - z) * ρ₁ + z * ρ₂) ρ₁ ρ₂ K =
      ssepCorrKernel ρ₁ ρ₂ x y := by
  have hdσ : deriv ssepMobility = fun r ↦ 2 - 4 * r := funext fun r ↦
    ((((hasDerivAt_id r).const_mul 2).sub ((hasDerivAt_pow 2 r).const_mul 2))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        dsimp only [Pi.sub_apply, id_eq]; rw [ssepMobility_apply]; ring)
      |>.congr_deriv (by ring)).deriv
  have hQ : (fun w : ℝ ↦ deriv ssepMobility ((1 - w) * ρ₁ + w * ρ₂) /
      (2 * ssepDiffusivity ((1 - w) * ρ₁ + w * ρ₂))) =
      fun w ↦ (1 - 2 * ρ₁) + 2 * (ρ₁ - ρ₂) * w := funext fun w ↦ by
    rw [hdσ, ssepDiffusivity_apply]; ring
  have hdQ : ∀ z : ℝ, deriv (fun w : ℝ ↦ (1 - 2 * ρ₁) + 2 * (ρ₁ - ρ₂) * w) z = 2 * (ρ₁ - ρ₂) :=
    fun z ↦ (((hasDerivAt_const z (1 - 2 * ρ₁)).add
      ((hasDerivAt_id z).const_mul (2 * (ρ₁ - ρ₂)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)).deriv
  rw [hydroLongRangeCorr_apply, (isHydroSteadyProfile_ssep_affine ρ₁ ρ₂).1, hQ]
  simp_rw [hdQ, intervalIntegral.integral_const_mul, hK, ssepGreenIntegrated_apply,
    ssepCorrKernel_def]
  ring

/-- Macroscopic scaling limit of `ssepSteadyProfile` and single-site variance (`\label{ssep-cor0}`,
`main.tex` line 1338): along `idx L = ⌊L x⌋` for `x ∈ [0, 1)`, `<n_i> → (1 - x) ρ₁ + x ρ₂` and
`<n_i>(1 - <n_i>) → ρ^*(x)(1 - ρ^*(x))` as `L → ∞`. -/
theorem tendsto_ssepSteadyProfile_macro (a b ρ₁ ρ₂ : ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    let ρStar := (1 - x) * ρ₁ + x * ρ₂
    Tendsto (fun L : ℕ ↦
      if h : Nat.floor ((L : ℝ) * x) < L then
        ssepSteadyProfile L a b ρ₁ ρ₂ ⟨Nat.floor ((L : ℝ) * x), h⟩
      else 0) atTop (𝓝 ρStar) ∧
    Tendsto (fun L : ℕ ↦
      if h : Nat.floor ((L : ℝ) * x) < L then
        let m := ssepSteadyProfile L a b ρ₁ ρ₂ ⟨Nat.floor ((L : ℝ) * x), h⟩
        m * (1 - m)
      else 0) atTop (𝓝 (ρStar * (1 - ρStar))) := by
  intro ρStar
  have hfloor : Tendsto (fun L : ℕ ↦ (Nat.floor ((L : ℝ) * x) : ℝ) / (L : ℝ)) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun L : ℕ ↦ x - (L : ℝ)⁻¹) (h := fun _ : ℕ ↦ x) ?_ tendsto_const_nhds ?_ ?_
    · simpa using (tendsto_const_nhds (x := x)).sub
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)
    · filter_upwards [eventually_ge_atTop 1] with L hL
      have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      have hlt := (Nat.lt_floor_add_one ((L : ℝ) * x)).le
      calc x - (L : ℝ)⁻¹ = ((L : ℝ) * x - 1) / (L : ℝ) := by field_simp [hL0.ne']
        _ ≤ (Nat.floor ((L : ℝ) * x) : ℝ) / (L : ℝ) := by gcongr; linarith
    · filter_upwards [eventually_ge_atTop 1] with L hL
      have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      calc (Nat.floor ((L : ℝ) * x) : ℝ) / (L : ℝ) ≤ ((L : ℝ) * x) / (L : ℝ) := by
            gcongr; exact Nat.floor_le (mul_nonneg hL0.le hx0)
        _ = x := mul_div_cancel_left₀ x hL0.ne'
  have hinv : Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun L : ℕ ↦ ρ₁ * (1 - (Nat.floor ((L : ℝ) * x) : ℝ) / (L : ℝ) +
        (b - 1) * (L : ℝ)⁻¹) +
      ρ₂ * ((Nat.floor ((L : ℝ) * x) : ℝ) / (L : ℝ) + a * (L : ℝ)⁻¹)) atTop (𝓝 ρStar) := by
    have t1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hfloor).add (hinv.const_mul (b - 1))
      |>.const_mul ρ₁
    have t2 := (hfloor.add (hinv.const_mul a)).const_mul ρ₂
    simpa [ρStar, mul_comm ρ₁, mul_comm ρ₂, add_zero, mul_zero] using t1.add t2
  have hden : Tendsto (fun L : ℕ ↦ (1 : ℝ) + (a + b - 1) * (L : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul (a + b - 1))
  have hquot := (hnum.div hden one_ne_zero)
  rw [div_one] at hquot
  have hm_lim : Tendsto (fun L : ℕ ↦
      if h : Nat.floor ((L : ℝ) * x) < L then
        ssepSteadyProfile L a b ρ₁ ρ₂ ⟨Nat.floor ((L : ℝ) * x), h⟩
      else 0) atTop (𝓝 ρStar) := by
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-(a + b - 1)))] with L hL hLd
    have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hlt_L : Nat.floor ((L : ℝ) * x) < L := by
      rw [Nat.floor_lt (mul_nonneg hL0.le hx0)]; nlinarith
    dsimp only [Pi.div_apply]
    simp only [hlt_L, ↓reduceDIte]
    rw [ssepSteadyProfile_def]
    have hL_ne : (L : ℝ) ≠ 0 := hL0.ne'
    have hden_ne : (L : ℝ) + a + b - 1 ≠ 0 := by linarith
    have h1_eq : 1 + (a + b - 1) * (L : ℝ)⁻¹ = ((L : ℝ) + a + b - 1) / (L : ℝ) := by
      field_simp; ring
    rw [h1_eq, inv_eq_one_div]
    field_simp; ring
  refine ⟨hm_lim, ?_⟩
  have hvar := hm_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hm_lim)
  refine hvar.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hlt_L : Nat.floor ((L : ℝ) * x) < L := by
    rw [Nat.floor_lt (mul_nonneg hL0.le hx0)]; nlinarith
  dsimp only [Pi.mul_apply, Pi.sub_apply]
  simp only [hlt_L, ↓reduceDIte]

/-- Macroscopic scaling limit of `L * ssepSteadyConn2Pt` (`\label{ssep-cor1}`, `main.tex` line
1340): for `0 ≤ x < y < 1`, along `i = ⌊L x⌋ < j = ⌊L y⌋`, `L * <n_i n_j>_c →
-(ρ₁ - ρ₂)^2 * x * (1 - y) = ssepCorrKernel ρ₁ ρ₂ x y`. -/
theorem tendsto_mul_ssepSteadyConn2Pt_macro (a b ρ₁ ρ₂ : ℝ) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x < y) (hy1 : y < 1) :
    Tendsto (fun L : ℕ ↦
      if h : Nat.floor ((L : ℝ) * x) < L ∧ Nat.floor ((L : ℝ) * y) < L then
        (L : ℝ) * ssepSteadyConn2Pt L a b ρ₁ ρ₂
          ⟨Nat.floor ((L : ℝ) * x), h.1⟩ ⟨Nat.floor ((L : ℝ) * y), h.2⟩
      else 0) atTop (𝓝 (ssepCorrKernel ρ₁ ρ₂ x y)) := by
  have hy0 : 0 ≤ y := hx0.trans hxy.le
  have hfl : ∀ z : ℝ, 0 ≤ z → Tendsto (fun L : ℕ ↦ (Nat.floor ((L : ℝ) * z) : ℝ) / (L : ℝ))
      atTop (𝓝 z) := fun z hz ↦ by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun L : ℕ ↦ z - (L : ℝ)⁻¹) (h := fun _ : ℕ ↦ z) ?_ tendsto_const_nhds ?_ ?_
    · simpa using (tendsto_const_nhds (x := z)).sub
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)
    · filter_upwards [eventually_ge_atTop 1] with L hL
      have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      have hlt := (Nat.lt_floor_add_one ((L : ℝ) * z)).le
      calc z - (L : ℝ)⁻¹ = ((L : ℝ) * z - 1) / (L : ℝ) := by field_simp [hL0.ne']
        _ ≤ (Nat.floor ((L : ℝ) * z) : ℝ) / (L : ℝ) := by gcongr; linarith
    · filter_upwards [eventually_ge_atTop 1] with L hL
      have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      calc (Nat.floor ((L : ℝ) * z) : ℝ) / (L : ℝ) ≤ ((L : ℝ) * z) / (L : ℝ) := by
            gcongr; exact Nat.floor_le (mul_nonneg hL0.le hz)
        _ = z := mul_div_cancel_left₀ z hL0.ne'
  have hinv : Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum := (tendsto_const_nhds (x := -(ρ₁ - ρ₂) ^ 2)).mul
    (((hfl x hx0).add (hinv.const_mul a)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hfl y hy0)).add (hinv.const_mul (b - 1))))
  have hden := (((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (a + b - 1))).pow 2).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (a + b - 2)))
  have hquot := hnum.div hden (by norm_num)
  have hlim_val : (-(ρ₁ - ρ₂) ^ 2 * ((x + 0) * (1 - y + 0))) / ((1 + 0) ^ 2 * (1 + 0)) =
      ssepCorrKernel ρ₁ ρ₂ x y := by
    rw [ssepCorrKernel_def, min_eq_left hxy.le, max_eq_right hxy.le]; ring
  rw [mul_zero, mul_zero, mul_zero, mul_zero, hlim_val] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-(a + b - 1))),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-(a + b - 2)))] with L hL hd1 hd2
  have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hxL : Nat.floor ((L : ℝ) * x) < L := by
    rw [Nat.floor_lt (mul_nonneg hL0.le hx0)]; nlinarith
  have hyL : Nat.floor ((L : ℝ) * y) < L := by
    rw [Nat.floor_lt (mul_nonneg hL0.le hy0)]; nlinarith
  dsimp only [Pi.div_apply]
  simp only [hxL, hyL, and_self, ↓reduceDIte]
  rw [ssepSteadyConn2Pt_def]
  have hL_ne : (L : ℝ) ≠ 0 := hL0.ne'
  have hn1 : (L : ℝ) + a + b - 1 ≠ 0 := by linarith
  have hn2 : (L : ℝ) + a + b - 2 ≠ 0 := by linarith
  have h1_eq : 1 + (a + b - 1) * (L : ℝ)⁻¹ = ((L : ℝ) + a + b - 1) / (L : ℝ) := by
    field_simp; ring
  have h2_eq : 1 + (a + b - 2) * (L : ℝ)⁻¹ = ((L : ℝ) + a + b - 2) / (L : ℝ) := by
    field_simp; ring
  rw [h1_eq, h2_eq, inv_eq_one_div]
  field_simp; ring

/-- Exact finite-`L` variance identity for total particle number `occCount` (`main.tex` line 1350):
for any normalized distribution `p : (Fin L → Bool) → ℝ` (`∑ c, p c = 1`),
`<N^2> - <N>^2 = ∑_i <n_i>(1 - <n_i>) + 2 ∑_{i < j} <n_i n_j>_c`. -/
theorem occCount_var_eq_diag_add_two_offDiag {L : ℕ} {p : (Fin L → Bool) → ℝ}
    (hp : ∑ c : Fin L → Bool, p c = 1) :
    (∑ c : Fin L → Bool, (occCount c) ^ 2 * p c) - (∑ c : Fin L → Bool, occCount c * p c) ^ 2 =
      (∑ i : Fin L, siteOccMean p i * (1 - siteOccMean p i)) +
        2 * ∑ i : Fin L, ∑ j : Fin L, if i.1 < j.1 then twoSiteConnCorr p i j else 0 := by
  have hmean : (∑ c : Fin L → Bool, occCount c * p c) = ∑ i : Fin L, siteOccMean p i := by
    simp only [occCount_def, Finset.sum_mul, siteOccMean_def]
    exact Finset.sum_comm
  have hsq_exp : (∑ c : Fin L → Bool, (occCount c) ^ 2 * p c) =
      ∑ i : Fin L, ∑ j : Fin L, twoSiteOccMean p i j := by
    have hc : ∀ c : Fin L → Bool, (occCount c) ^ 2 * p c =
        ∑ i : Fin L, ∑ j : Fin L, occInd (c i) * occInd (c j) * p c := fun c ↦ by
      rw [occCount_def, sq, Finset.sum_mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
    simp_rw [hc, twoSiteOccMean_def]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  have hmean_sq : (∑ i : Fin L, siteOccMean p i) ^ 2 =
      ∑ i : Fin L, ∑ j : Fin L, siteOccMean p i * siteOccMean p j := by
    rw [sq, Finset.sum_mul_sum]
  have hdiag : ∀ i : Fin L, twoSiteConnCorr p i i = siteOccMean p i * (1 - siteOccMean p i) :=
    fun i ↦ by
      rw [twoSiteConnCorr_def, twoSiteOccMean_def, siteOccMean_def]
      have h2 : ∀ c : Fin L → Bool, occInd (c i) * occInd (c i) = occInd (c i) := fun c ↦ by
        cases c i <;> simp
      simp_rw [h2]; ring
  have hsymm : ∀ i j : Fin L, twoSiteConnCorr p j i = twoSiteConnCorr p i j := fun i j ↦ by
    simp only [twoSiteConnCorr_def, twoSiteOccMean_def]
    have hc : (∑ c : Fin L → Bool, occInd (c j) * occInd (c i) * p c) =
        ∑ c : Fin L → Bool, occInd (c i) * occInd (c j) * p c :=
      Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hc]; ring
  rw [hmean, hsq_exp, hmean_sq, ← Finset.sum_sub_distrib]
  have hsub : ∀ i : Fin L, (∑ j : Fin L, twoSiteOccMean p i j) -
      (∑ j : Fin L, siteOccMean p i * siteOccMean p j) = ∑ j : Fin L, twoSiteConnCorr p i j :=
    fun i ↦ by simp only [← Finset.sum_sub_distrib, twoSiteConnCorr_def]
  simp_rw [hsub]
  have htri : ∀ i j : Fin L, twoSiteConnCorr p i j =
      (if i = j then twoSiteConnCorr p i i else 0) +
        (if i.1 < j.1 then twoSiteConnCorr p i j else 0) +
        (if j.1 < i.1 then twoSiteConnCorr p i j else 0) := fun i j ↦ by
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have hij : i ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
      have hnge : ¬ j.1 < i.1 := by omega
      simp [hij, hlt, hnge]
    · have hij : i = j := Fin.ext heq
      subst hij; simp
    · have hij : i ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hgt
      have hnle : ¬ i.1 < j.1 := by omega
      simp [hij, hgt, hnle]
  have hsum_all : (∑ i : Fin L, ∑ j : Fin L, twoSiteConnCorr p i j) =
      (∑ i : Fin L, ∑ j : Fin L, if i = j then twoSiteConnCorr p i i else 0) +
      (∑ i : Fin L, ∑ j : Fin L, if i.1 < j.1 then twoSiteConnCorr p i j else 0) +
      (∑ i : Fin L, ∑ j : Fin L, if j.1 < i.1 then twoSiteConnCorr p i j else 0) := by
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ htri i j]
    simp only [Finset.sum_add_distrib]
  have hd_sum : (∑ i : Fin L, ∑ j : Fin L, if i = j then twoSiteConnCorr p i i else 0) =
      ∑ i : Fin L, siteOccMean p i * (1 - siteOccMean p i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hdiag i]
  have hoff_swap : (∑ i : Fin L, ∑ j : Fin L, if j.1 < i.1 then twoSiteConnCorr p i j else 0) =
      ∑ i : Fin L, ∑ j : Fin L, if i.1 < j.1 then twoSiteConnCorr p i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · exact hsymm j i
    · rfl
  have _ := hp
  rw [hsum_all, hd_sum, hoff_swap]; ring

/-- Exact steady-state open-SSEP total particle number variance sum
`∑_i m_i(1 - m_i) + 2 ∑_{i < j} ssepSteadyConn2Pt L a b ρ₁ ρ₂ i j` (`main.tex` line 1350). -/
def ssepTotalVarFormula (L : ℕ) (a b ρ₁ ρ₂ : ℝ) : ℝ :=
  (∑ i : Fin L, ssepSteadyProfile L a b ρ₁ ρ₂ i * (1 - ssepSteadyProfile L a b ρ₁ ρ₂ i)) +
    2 * ∑ i : Fin L, ∑ j : Fin L, if i.1 < j.1 then ssepSteadyConn2Pt L a b ρ₁ ρ₂ i j else 0

theorem ssepTotalVarFormula_def (L : ℕ) (a b ρ₁ ρ₂ : ℝ) :
    ssepTotalVarFormula L a b ρ₁ ρ₂ =
      (∑ i : Fin L, ssepSteadyProfile L a b ρ₁ ρ₂ i * (1 - ssepSteadyProfile L a b ρ₁ ρ₂ i)) +
        2 * ∑ i : Fin L, ∑ j : Fin L,
          if i.1 < j.1 then ssepSteadyConn2Pt L a b ρ₁ ρ₂ i j else 0 := rfl

private lemma sum_range_pow_one (L : ℕ) :
    ∑ k ∈ Finset.range L, (k : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_pow_two (L : ℕ) :
    ∑ k ∈ Finset.range L, (k : ℝ) ^ 2 = (L : ℝ) * ((L : ℝ) - 1) * (2 * (L : ℝ) - 1) / 6 := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_pow_three (L : ℕ) :
    ∑ k ∈ Finset.range L, (k : ℝ) ^ 3 = ((L : ℝ) * ((L : ℝ) - 1) / 2) ^ 2 := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Large-`L` limit of the diagonal local-variance contribution `(1 / L) ∑_i m_i(1 - m_i)` for open
SSEP: converges to `(ρ₁ + ρ₂) / 2 - (ρ₁^2 + ρ₁ ρ₂ + ρ₂^2) / 3` (`main.tex` line 1354). -/
theorem tendsto_inv_mul_ssepDiagVar (a b ρ₁ ρ₂ : ℝ) :
    Tendsto (fun L : ℕ ↦ (1 / (L : ℝ)) *
      ∑ i : Fin L, ssepSteadyProfile L a b ρ₁ ρ₂ i * (1 - ssepSteadyProfile L a b ρ₁ ρ₂ i))
      atTop (𝓝 ((ρ₁ + ρ₂) / 2 - (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2) / 3)) := by
  have hinv : Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let A : ℕ → ℝ := fun L ↦ ρ₁ * (1 + (b - 1) * (L : ℝ)⁻¹) + ρ₂ * a * (L : ℝ)⁻¹
  let B : ℝ := ρ₂ - ρ₁
  let Dden : ℕ → ℝ := fun L ↦ 1 + (a + b - 1) * (L : ℝ)⁻¹
  have hA : Tendsto A atTop (𝓝 ρ₁) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (b - 1))).const_mul ρ₁
    have h2 := hinv.const_mul (ρ₂ * a)
    simpa [A, mul_assoc] using h1.add h2
  have hDden : Tendsto Dden atTop (𝓝 1) := by
    simpa [Dden] using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (a + b - 1))
  let S1 : ℕ → ℝ := fun L ↦ (1 - (L : ℝ)⁻¹) / 2
  let S2 : ℕ → ℝ := fun L ↦ (1 - (L : ℝ)⁻¹) * (2 - (L : ℝ)⁻¹) / 6
  have hS1 : Tendsto S1 atTop (𝓝 (1 / 2)) := by
    simpa [S1] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).div_const 2
  have hS2 : Tendsto S2 atTop (𝓝 (1 / 3)) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul
      ((tendsto_const_nhds (x := (2 : ℝ))).sub hinv)).div_const 6
    rw [show ((1 : ℝ) - 0) * (2 - 0) / 6 = 1 / 3 by norm_num] at h
    exact h
  let F : ℕ → ℝ := fun L ↦ (A L * Dden L - (A L) ^ 2 + (B * Dden L - 2 * A L * B) * S1 L -
    B ^ 2 * S2 L) / (Dden L) ^ 2
  have hF : Tendsto F atTop (𝓝 ((ρ₁ + ρ₂) / 2 - (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2) / 3)) := by
    have hn := ((((hA.mul hDden).sub (hA.pow 2)).add
      ((((tendsto_const_nhds (x := B)).mul hDden).sub ((hA.const_mul 2).mul_const B)).mul hS1)).sub
      (hS2.const_mul (B ^ 2)))
    have hq := hn.div (hDden.pow 2) (by norm_num)
    have hlim : (ρ₁ * 1 - ρ₁ ^ 2 + (B * 1 - 2 * ρ₁ * B) * (1 / 2) - B ^ 2 * (1 / 3)) / 1 ^ 2 =
        (ρ₁ + ρ₂) / 2 - (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2) / 3 := by dsimp [B]; ring
    rw [hlim] at hq
    exact hq
  refine hF.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-(a + b - 1)))] with L hL hd1
  have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hL_ne : (L : ℝ) ≠ 0 := hL0.ne'
  have hden_ne : (L : ℝ) + a + b - 1 ≠ 0 := by linarith
  have hDden_eq : Dden L = ((L : ℝ) + a + b - 1) / (L : ℝ) := by
    dsimp [Dden]; field_simp; ring
  have hDden_ne : Dden L ≠ 0 := by rw [hDden_eq]; exact div_ne_zero hden_ne hL0.ne'
  simp_rw [ssepSteadyProfile_def]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ (ρ₁ * ((L : ℝ) - 1 - (k : ℝ) + b) + ρ₂ * ((k : ℝ) + a)) / ((L : ℝ) + a + b - 1) *
      (1 - (ρ₁ * ((L : ℝ) - 1 - (k : ℝ) + b) + ρ₂ * ((k : ℝ) + a)) / ((L : ℝ) + a + b - 1))) L]
  have hterm : ∀ k : ℕ,
      (ρ₁ * ((L : ℝ) - 1 - (k : ℝ) + b) + ρ₂ * ((k : ℝ) + a)) / ((L : ℝ) + a + b - 1) *
        (1 - (ρ₁ * ((L : ℝ) - 1 - (k : ℝ) + b) + ρ₂ * ((k : ℝ) + a)) / ((L : ℝ) + a + b - 1)) =
      ((A L * Dden L - (A L) ^ 2) + (B * Dden L - 2 * A L * B) * ((k : ℝ) / (L : ℝ)) -
        B ^ 2 * ((k : ℝ) ^ 2 / (L : ℝ) ^ 2)) / (Dden L) ^ 2 := fun k ↦ by
    have hD_mul : (L : ℝ) + a + b - 1 = Dden L * (L : ℝ) := by rw [hDden_eq]; field_simp
    have hA_eq : A L = (ρ₁ * ((L : ℝ) + b - 1) + ρ₂ * a) / (L : ℝ) := by
      dsimp only [A]; field_simp; ring
    rw [hD_mul, hA_eq]; dsimp only [B]; field_simp; ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv (b := (L : ℝ)),
    div_eq_mul_inv (b := (L : ℝ) ^ 2), ← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_range_pow_one, sum_range_pow_two]
  dsimp only [F, S1, S2]
  field_simp

/-- Large-`L` limit of the long-range off-diagonal pair-correlation sum
`(1 / L) * (2 ∑_{i < j} <n_i n_j>_c)` for open SSEP: converges to `-(ρ₁ - ρ₂)^2 / 12` (`main.tex`
lines 1354–1356). -/
theorem tendsto_inv_mul_ssepOffDiagVar (a b ρ₁ ρ₂ : ℝ) :
    Tendsto (fun L : ℕ ↦ (1 / (L : ℝ)) *
      (2 * ∑ i : Fin L, ∑ j : Fin L, if i.1 < j.1 then ssepSteadyConn2Pt L a b ρ₁ ρ₂ i j else 0))
      atTop (𝓝 (-(ρ₁ - ρ₂) ^ 2 / 12)) := by
  have hinv : Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let D1 : ℕ → ℝ := fun L ↦ 1 + (a + b - 1) * (L : ℝ)⁻¹
  let D2 : ℕ → ℝ := fun L ↦ 1 + (a + b - 2) * (L : ℝ)⁻¹
  let S1 : ℕ → ℝ := fun L ↦ (1 - (L : ℝ)⁻¹) / 2
  let S2 : ℕ → ℝ := fun L ↦ (1 - (L : ℝ)⁻¹) * (2 - (L : ℝ)⁻¹) / 6
  let S3 : ℕ → ℝ := fun L ↦ ((1 - (L : ℝ)⁻¹) / 2) ^ 2
  let G : ℕ → ℝ := fun L ↦ -2 * (ρ₁ - ρ₂) ^ 2 *
    ((a - 1 / 2) * (1 + (b - 1) * (L : ℝ)⁻¹) * (L : ℝ)⁻¹ * S1 L +
      ((1 + (b - 1) * (L : ℝ)⁻¹) / 2 - (a - 1 / 2) * (L : ℝ)⁻¹) * S2 L -
      (1 / 2 : ℝ) * S3 L) / ((D1 L) ^ 2 * D2 L)
  have hD1 : Tendsto D1 atTop (𝓝 1) := by
    simpa [D1] using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (a + b - 1))
  have hD2 : Tendsto D2 atTop (𝓝 1) := by
    simpa [D2] using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (a + b - 2))
  have hS1 : Tendsto S1 atTop (𝓝 (1 / 2)) := by
    simpa [S1] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).div_const 2
  have hS2 : Tendsto S2 atTop (𝓝 (1 / 3)) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul
      ((tendsto_const_nhds (x := (2 : ℝ))).sub hinv)).div_const 6
    rw [show ((1 : ℝ) - 0) * (2 - 0) / 6 = 1 / 3 by norm_num] at h
    exact h
  have hS3 : Tendsto S3 atTop (𝓝 (1 / 4)) := by
    have h := hS1.pow 2
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at h
    exact h
  have hG : Tendsto G atTop (𝓝 (-(ρ₁ - ρ₂) ^ 2 / 12)) := by
    have ht1 := (((tendsto_const_nhds (x := a - 1 / 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (b - 1)))).mul hinv).mul hS1
    have ht2 := (((((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (b - 1))).div_const 2)
      |>.sub (hinv.const_mul (a - 1 / 2)))).mul hS2
    have ht3 := hS3.const_mul (1 / 2 : ℝ)
    have hnum := ((ht1.add ht2).sub ht3).const_mul (-2 * (ρ₁ - ρ₂) ^ 2)
    have hq := hnum.div ((hD1.pow 2).mul hD2) (by norm_num)
    have hlim : -2 * (ρ₁ - ρ₂) ^ 2 *
        ((a - 1 / 2) * (1 + (b - 1) * 0) * 0 * (1 / 2) +
          ((1 + (b - 1) * 0) / 2 - (a - 1 / 2) * 0) * (1 / 3) -
          (1 / 2 : ℝ) * (1 / 4)) / (1 ^ 2 * 1) = -(ρ₁ - ρ₂) ^ 2 / 12 := by ring
    rw [hlim] at hq
    exact hq
  refine hG.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-(a + b - 1))),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-(a + b - 2)))] with L hL hd1 hd2
  have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hL_ne : (L : ℝ) ≠ 0 := hL0.ne'
  have hn1 : (L : ℝ) + a + b - 1 ≠ 0 := by linarith
  have hn2 : (L : ℝ) + a + b - 2 ≠ 0 := by linarith
  have hD1_eq : D1 L = ((L : ℝ) + a + b - 1) / (L : ℝ) := by
    dsimp [D1]; field_simp; ring
  have hD2_eq : D2 L = ((L : ℝ) + a + b - 2) / (L : ℝ) := by
    dsimp [D2]; field_simp; ring
  have hD1_ne : D1 L ≠ 0 := by rw [hD1_eq]; exact div_ne_zero hn1 hL0.ne'
  have hD2_ne : D2 L ≠ 0 := by rw [hD2_eq]; exact div_ne_zero hn2 hL0.ne'
  have hswap : (∑ i : Fin L, ∑ j : Fin L,
      if i.1 < j.1 then ssepSteadyConn2Pt L a b ρ₁ ρ₂ i j else 0) =
      ∑ j ∈ Finset.range L, ∑ i ∈ Finset.range j,
        (-(ρ₁ - ρ₂) ^ 2 * (((i : ℝ) + a) * ((L : ℝ) - 1 - (j : ℝ) + b)) /
          (((L : ℝ) + a + b - 1) ^ 2 * ((L : ℝ) + a + b - 2))) := by
    simp_rw [ssepSteadyConn2Pt_def]
    rw [Finset.sum_comm]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∑ i : Fin L,
      if i.1 < j then -(ρ₁ - ρ₂) ^ 2 * (((i.1 : ℝ) + a) * ((L : ℝ) - 1 - (j : ℝ) + b)) /
        (((L : ℝ) + a + b - 1) ^ 2 * ((L : ℝ) + a + b - 2)) else 0) L]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjL : j < L := Finset.mem_range.mp hj
    rw [Fin.sum_univ_eq_sum_range (fun i ↦
      if i < j then -(ρ₁ - ρ₂) ^ 2 * (((i : ℝ) + a) * ((L : ℝ) - 1 - (j : ℝ) + b)) /
        (((L : ℝ) + a + b - 1) ^ 2 * ((L : ℝ) + a + b - 2)) else 0) L]
    rw [← Finset.sum_subset (Finset.range_mono hjL.le)]
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
    · intro i _ hij; simp [mt Finset.mem_range.mpr hij]
  rw [hswap]
  have hinner : ∀ j : ℕ, (∑ i ∈ Finset.range j,
      (-(ρ₁ - ρ₂) ^ 2 * (((i : ℝ) + a) * ((L : ℝ) - 1 - (j : ℝ) + b)) /
        (((L : ℝ) + a + b - 1) ^ 2 * ((L : ℝ) + a + b - 2)))) =
      (-(ρ₁ - ρ₂) ^ 2 / (((L : ℝ) + a + b - 1) ^ 2 * ((L : ℝ) + a + b - 2))) *
        ((a - 1 / 2) * ((L : ℝ) + b - 1) * (j : ℝ) +
          (((L : ℝ) + b - 1) / 2 - (a - 1 / 2)) * (j : ℝ) ^ 2 - (1 / 2 : ℝ) * (j : ℝ) ^ 3) :=
    fun j ↦ by
      have hc : ∀ i : ℕ, -(ρ₁ - ρ₂) ^ 2 * (((i : ℝ) + a) * ((L : ℝ) - 1 - (j : ℝ) + b)) /
          (((L : ℝ) + a + b - 1) ^ 2 * ((L : ℝ) + a + b - 2)) =
          (-(ρ₁ - ρ₂) ^ 2 * ((L : ℝ) - 1 - (j : ℝ) + b) /
            (((L : ℝ) + a + b - 1) ^ 2 * ((L : ℝ) + a + b - 2))) * ((i : ℝ) + a) := fun i ↦ by ring
      simp_rw [hc, ← Finset.mul_sum, Finset.sum_add_distrib, sum_range_pow_one, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      field_simp; ring
  simp_rw [hinner, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_range_pow_one, sum_range_pow_two, sum_range_pow_three]
  have h1_mul : (L : ℝ) + a + b - 1 = D1 L * (L : ℝ) := by rw [hD1_eq]; field_simp
  have h2_mul : (L : ℝ) + a + b - 2 = D2 L * (L : ℝ) := by rw [hD2_eq]; field_simp
  rw [h1_mul, h2_mul]
  dsimp only [G, S1, S2, S3]
  field_simp; ring

/-- Combined large-`L` total particle number variance limit for open SSEP (`main.tex` line 1354):
`(1 / L) * ssepTotalVarFormula L a b ρ₁ ρ₂ → (ρ₁ + ρ₂) / 2 - (ρ₁^2 + ρ₁ ρ₂ + ρ₂^2) / 3 -
(ρ₁ - ρ₂)^2 / 12`, which for `ρ₁ ≠ ρ₂` equals `(ρ₁^2 - ρ₂^2) / (2 (ρ₁ - ρ₂)) -
(ρ₁^3 - ρ₂^3) / (3 (ρ₁ - ρ₂)) - (ρ₁ - ρ₂)^2 / 12`. -/
theorem tendsto_inv_mul_ssepTotalVarFormula (a b ρ₁ ρ₂ : ℝ) :
    Tendsto (fun L : ℕ ↦ (1 / (L : ℝ)) * ssepTotalVarFormula L a b ρ₁ ρ₂) atTop
      (𝓝 ((ρ₁ + ρ₂) / 2 - (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2) / 3 - (ρ₁ - ρ₂) ^ 2 / 12)) ∧
    (ρ₁ ≠ ρ₂ →
      (ρ₁ + ρ₂) / 2 - (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2) / 3 - (ρ₁ - ρ₂) ^ 2 / 12 =
        (ρ₁ ^ 2 - ρ₂ ^ 2) / (2 * (ρ₁ - ρ₂)) - (ρ₁ ^ 3 - ρ₂ ^ 3) / (3 * (ρ₁ - ρ₂)) -
          (ρ₁ - ρ₂) ^ 2 / 12) := by
  refine ⟨?_, fun hne ↦ ?_⟩
  · have hsum := (tendsto_inv_mul_ssepDiagVar a b ρ₁ ρ₂).add
      (tendsto_inv_mul_ssepOffDiagVar a b ρ₁ ρ₂)
    rw [show (ρ₁ + ρ₂) / 2 - (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2) / 3 + -(ρ₁ - ρ₂) ^ 2 / 12 =
        (ρ₁ + ρ₂) / 2 - (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2) / 3 - (ρ₁ - ρ₂) ^ 2 / 12 by ring] at hsum
    exact hsum.congr fun L ↦ by rw [ssepTotalVarFormula_def, mul_add]
  · have hsub : ρ₁ - ρ₂ ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hsub]; ring

end

end Papers.arxiv_2505_15618
