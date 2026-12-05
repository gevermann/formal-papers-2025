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

public import Papers.arxiv_2505_15618.MacroscopicFluctuation
public import Papers.arxiv_2505_15618.PairCorrelations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MFT Density Rate Functional: Equilibrium and Zero-Range Trajectories (`arXiv:2505.15618v1`)

Formalization of Section 14 (Preamble and Subsections 14.1 and 14.2) of Bernard Derrida, *Lecture
notes on large deviations in non-equilibrium diffusive systems* (`arXiv:2505.15618v1`,
SciPost Phys. Lect. Notes 106 (2025), DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under
standard Lean axioms. (Subsection 14.3 on the non-local SSEP density rate functional is formalized
in `Papers.arxiv_2505_15618.SSEPDensityMFT`.)

## Main declarations

- Section 14 Preamble (`\label{E149}`, time-translation invariance):
  `mftAction_comp_sub_time`, `mftReducedAction_comp_sub_time`.
- Section 14.1 (Optimal profiles at equilibrium):
  `eqExcitationFromRelax`, `eqExcitationFromRelax_terminal_and_pde`,
  `satisfiesMFTHamilton1D_equilibrium`, `mftReducedAction_equilibrium_eq_sub`.
- Section 14.2 (Optimal profile for the Zero Range Process): `localBregmanRate`,
  `localBregmanRate_const`,
  `localBregmanRate_self`, `isHydroSteadyProfile_zrp_of_exp_affine`,
  `satisfiesMFTHamilton1D_zrp`, `mftReducedAction_zrp_eq_sub`,
  `zrpExcitatoryDrift_rw_ne_zero`.

## Source correspondence

- `main.tex` (`arXiv:2505.15618v1`):
  - Section 14 (`\label{MFT-density}`, lines 1630–1649).
  - Subsection 14.1 (`\label{ex-eq}`, lines 1650–1668).
  - Subsection 14.2 (`\label{zrp-profile}`, lines 1670–1691).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Internal Integration-by-Parts and Fubini Helpers -/

private lemma int_unit {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable f volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one hf

private lemma ibp_unit_zero_left {u u' v v' : ℝ → ℝ} (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt v (v' x) x)
    (hu' : ContinuousOn u' (Icc 0 1)) (hv' : ContinuousOn v' (Icc 0 1)) :
    ∫ x in (0 : ℝ)..1, u x * v' x = -∫ x in (0 : ℝ)..1, u' x * v x := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact hu)
    (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact hv)
    (int_unit hu') (int_unit hv')
  simpa [hu0, hu1] using h

private lemma integrableOn_uIoc_swap_unit (F : ℝ → ℝ → ℝ) {τ₀ τ : ℝ} (hτ : τ₀ ≤ τ)
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ Icc τ₀ τ)) :
    IntegrableOn (Function.uncurry fun t x ↦ F x t) (uIoc τ₀ τ ×ˢ uIoc (0 : ℝ) 1) := by
  refine ((hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_).swap
  rw [uIoc_of_le zero_le_one, uIoc_of_le hτ]
  exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

/-! ### Section 14 Preamble: Time-Translation Invariance of MFT Actions -/

/-- Time-shift invariance of `mftAction` (`\label{E149}`, `main.tex` line 1637): translating
`(ρ, j)` by `Δ` in time on `[τ₀ + Δ, τ + Δ]` leaves `mftAction` unchanged. -/
theorem mftAction_comp_sub_time (D σ : ℝ → ℝ) (τ₀ τ Δ : ℝ) (ρ j : ℝ → ℝ → ℝ) :
    mftAction D σ (τ₀ + Δ) (τ + Δ) (fun x t ↦ ρ x (t - Δ)) (fun x t ↦ j x (t - Δ)) =
      mftAction D σ τ₀ τ ρ j := by
  rw [mftAction_apply, mftAction_apply]
  have h := intervalIntegral.integral_comp_sub_right
    (fun s ↦ ∫ x in (0 : ℝ)..1, mftLagrangian D σ (ρ x s) (deriv (fun y ↦ ρ y s) x) (j x s)) Δ
    (a := τ₀ + Δ) (b := τ + Δ)
  simpa using h

/-- Time-shift invariance of `mftReducedAction` (`\label{E150}`, `main.tex` line 1641): translating
`(ρ, H)` by `Δ` in time on `[τ₀ + Δ, τ + Δ]` leaves `mftReducedAction` unchanged. -/
theorem mftReducedAction_comp_sub_time (σ : ℝ → ℝ) (τ₀ τ Δ : ℝ) (ρ H : ℝ → ℝ → ℝ) :
    mftReducedAction σ (τ₀ + Δ) (τ + Δ) (fun x t ↦ ρ x (t - Δ)) (fun x t ↦ H x (t - Δ)) =
      mftReducedAction σ τ₀ τ ρ H := by
  rw [mftReducedAction_def, mftReducedAction_def]
  have h := intervalIntegral.integral_comp_sub_right
    (fun s ↦ ∫ x in (0 : ℝ)..1, (σ (ρ x s) / 2) * (deriv (fun y ↦ H y s) x) ^ 2) Δ
    (a := τ₀ + Δ) (b := τ + Δ)
  simpa using h

/-! ### Section 14.1: Optimal Profiles at Equilibrium -/

/-- Equilibrium excitation trajectory `ρ(x, τ') = φ(x, 2 τ - τ')` obtained by time-reversing a
forward diffusive relaxation trajectory `φ` around terminal time `τ` (`\label{excit-traj}`,
`main.tex` line 1656). -/
def eqExcitationFromRelax (τ : ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  φ x (2 * τ - t)

theorem eqExcitationFromRelax_def (τ : ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    eqExcitationFromRelax τ φ x t = φ x (2 * τ - t) := rfl

@[simp, grind =]
theorem eqExcitationFromRelax_apply (τ : ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    eqExcitationFromRelax τ φ x t = φ x (2 * τ - t) := rfl

/-- Time-reversal correspondence (`\label{ex-eq}` ↔ `\label{excit-traj}`, `main.tex` lines
1651–1665): if `φ(x, s)` solves forward nonlinear diffusion `∂_s φ = ∂_x(D(φ) ∂_x φ)` for
`s ∈ (τ, 2 τ - τ₀)`, then `ρ(x, t) = eqExcitationFromRelax τ φ x t` agrees with `φ` at `t = τ` and
solves backward anti-diffusion `∂_t ρ = -∂_x(D(ρ) ∂_x ρ)` on `(0, 1) × (τ₀, τ)`. -/
theorem eqExcitationFromRelax_terminal_and_pde {D : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {τ₀ τ : ℝ}
    (hφ_t : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo τ (2 * τ - τ₀), DifferentiableAt ℝ (φ x) s)
    (hpde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo τ (2 * τ - τ₀),
      deriv (φ x) s = deriv (fun y ↦ D (φ y s) * deriv (fun z ↦ φ z s) y) x) :
    (∀ x : ℝ, eqExcitationFromRelax τ φ x τ = φ x τ) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
        deriv (eqExcitationFromRelax τ φ x) t =
          -deriv (fun y ↦ D (eqExcitationFromRelax τ φ y t) *
            deriv (fun z ↦ eqExcitationFromRelax τ φ z t) y) x := by
  refine ⟨fun x ↦ by simp [show 2 * τ - τ = τ by ring], fun x hx t ht ↦ ?_⟩
  have hs : 2 * τ - t ∈ Ioo τ (2 * τ - τ₀) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hlin : HasDerivAt (fun t' ↦ 2 * τ - t') (-1) t :=
    ((hasDerivAt_const t (2 * τ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hdt : HasDerivAt (eqExcitationFromRelax τ φ x) (-deriv (φ x) (2 * τ - t)) t :=
    (((hφ_t x hx (2 * τ - t) hs).hasDerivAt.comp t hlin).congr_deriv (by ring))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hdt.deriv, hpde x hx (2 * τ - t) hs]; rfl

/-- Exact solution of the coupled MFT Hamilton PDEs `\label{Hrho}` at equilibrium (`main.tex` lines
1651–1652): when `2 D = σ f''` on an open domain `U`, `ρ` solves `∂_t ρ = -∂_x(D(ρ) ∂_x ρ)`, and
`H(x, t) = f'(ρ(x, t)) - f'(ρStar)`, `(ρ, H)` satisfies `SatisfiesMFTHamilton1D D σ ρ H τ₀ τ`. -/
theorem satisfiesMFTHamilton1D_equilibrium {D σ f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (ρStar : ℝ) {ρ : ℝ → ℝ → ℝ} {τ₀ τ : ℝ}
    (hf2 : ∀ r ∈ U, HasDerivAt (deriv f) (deriv (deriv f) r) r)
    (hf3 : ∀ r ∈ U, HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) r) r)
    (hD : ∀ r ∈ U, HasDerivAt D (deriv D r) r)
    (hσ : ∀ r ∈ U, HasDerivAt σ (deriv σ r) r)
    (heinst : ∀ r ∈ U, 2 * D r = σ r * deriv (deriv f) r)
    (hmem : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ, ρ x t ∈ U)
    (hρ_t : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ, HasDerivAt (ρ x) (deriv (ρ x) t) t)
    (hρ_x : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
      HasDerivAt (fun y ↦ ρ y t) (deriv (fun y ↦ ρ y t) x) x)
    (hρ_xx : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
      HasDerivAt (fun y ↦ deriv (fun z ↦ ρ z t) y) (deriv (fun y ↦ deriv (fun z ↦ ρ z t) y) x) x)
    (hpde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
      deriv (ρ x) t = -deriv (fun y ↦ D (ρ y t) * deriv (fun z ↦ ρ z t) y) x) :
    SatisfiesMFTHamilton1D D σ ρ (fun x t ↦ deriv f (ρ x t) - deriv f ρStar) τ₀ τ := by
  intro x hx t ht
  let H : ℝ → ℝ → ℝ := fun y s ↦ deriv f (ρ y s) - deriv f ρStar
  have hr₀ : ρ x t ∈ U := hmem x hx t ht
  have heinst_d : 2 * deriv D (ρ x t) =
      deriv σ (ρ x t) * deriv (deriv f) (ρ x t) +
        σ (ρ x t) * deriv (deriv (deriv f)) (ρ x t) := by
    have hdL : HasDerivAt (fun r ↦ 2 * D r) (2 * deriv D (ρ x t)) (ρ x t) :=
      ((hD (ρ x t) hr₀).const_mul 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hdR : HasDerivAt (fun r ↦ σ r * deriv (deriv f) r)
        (deriv σ (ρ x t) * deriv (deriv f) (ρ x t) +
          σ (ρ x t) * deriv (deriv (deriv f)) (ρ x t)) (ρ x t) :=
      ((hσ (ρ x t) hr₀).mul (hf3 (ρ x t) hr₀)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hev : (fun r ↦ 2 * D r) =ᶠ[𝓝 (ρ x t)] fun r ↦ σ r * deriv (deriv f) r := by
      filter_upwards [hU.mem_nhds hr₀] with r hr; exact heinst r hr
    exact hdL.unique (hdR.congr_of_eventuallyEq hev)
  have hHx_on : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun z ↦ H z t) (deriv (deriv f) (ρ y t) * deriv (fun z ↦ ρ z t) y) y :=
    fun y hy ↦ (((hf2 (ρ y t) (hmem y hy t ht)).comp y (hρ_x y hy t ht)).sub_const
      (deriv f ρStar)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hHx_eq : ∀ᶠ y in 𝓝 x,
      deriv (fun z ↦ H z t) y = deriv (deriv f) (ρ y t) * deriv (fun z ↦ ρ z t) y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact (hHx_on y hy).deriv
  have hflux_ev : (fun y ↦ σ (ρ y t) * deriv (fun z ↦ H z t) y) =ᶠ[𝓝 x]
      fun y ↦ 2 * (D (ρ y t) * deriv (fun z ↦ ρ z t) y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [(hHx_on y hy).deriv]
    linear_combination -deriv (fun z ↦ ρ z t) y * heinst (ρ y t) (hmem y hy t ht)
  have hd_Dflux : HasDerivAt (fun y ↦ D (ρ y t) * deriv (fun z ↦ ρ z t) y)
      (deriv D (ρ x t) * (deriv (fun z ↦ ρ z t) x) ^ 2 +
        D (ρ x t) * deriv (fun y ↦ deriv (fun z ↦ ρ z t) y) x) x :=
    ((((hD (ρ x t) hr₀).comp x (hρ_x x hx t ht)).mul (hρ_xx x hx t ht)).congr_deriv
      (by dsimp only [Function.comp_apply]; ring))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hpde1 : deriv (ρ x) t = deriv (fun y ↦ D (ρ y t) * deriv (fun z ↦ ρ z t) y) x -
      deriv (fun y ↦ σ (ρ y t) * deriv (fun z ↦ H z t) y) x := by
    have h2 : deriv (fun y ↦ σ (ρ y t) * deriv (fun z ↦ H z t) y) x =
        2 * deriv (fun y ↦ D (ρ y t) * deriv (fun z ↦ ρ z t) y) x := by
      rw [hflux_ev.deriv_eq]
      exact ((hd_Dflux.const_mul 2).congr_deriv (by rw [hd_Dflux.deriv])).deriv
    rw [hpde x hx t ht, h2]; ring
  have hd_Ht : HasDerivAt (fun s ↦ H x s) (deriv (deriv f) (ρ x t) * deriv (ρ x) t) t :=
    (((hf2 (ρ x t) hr₀).comp t (hρ_t x hx t ht)).sub_const (deriv f ρStar))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd_Hxx : HasDerivAt (fun y ↦ deriv (fun z ↦ H z t) y)
      (deriv (deriv (deriv f)) (ρ x t) * (deriv (fun z ↦ ρ z t) x) ^ 2 +
        deriv (deriv f) (ρ x t) * deriv (fun y ↦ deriv (fun z ↦ ρ z t) y) x) x := by
    have hd_prod : HasDerivAt (fun y ↦ deriv (deriv f) (ρ y t) * deriv (fun z ↦ ρ z t) y)
        (deriv (deriv (deriv f)) (ρ x t) * (deriv (fun z ↦ ρ z t) x) ^ 2 +
          deriv (deriv f) (ρ x t) * deriv (fun y ↦ deriv (fun z ↦ ρ z t) y) x) x :=
      ((((hf3 (ρ x t) hr₀).comp x (hρ_x x hx t ht)).mul (hρ_xx x hx t ht)).congr_deriv
        (by dsimp only [Function.comp_apply]; ring))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hd_prod.congr_of_eventuallyEq hHx_eq
  refine ⟨hpde1, ?_⟩
  change deriv (fun s ↦ H x s) t =
    -D (ρ x t) * deriv (fun y ↦ deriv (fun z ↦ H z t) y) x -
      (deriv σ (ρ x t) / 2) * (deriv (fun z ↦ H z t) x) ^ 2
  rw [hd_Ht.deriv, hpde x hx t ht, hd_Dflux.deriv, hd_Hxx.deriv, (hHx_on x hx).deriv]
  linear_combination
    -(deriv (deriv f) (ρ x t) / 2) * (deriv (fun z ↦ ρ z t) x) ^ 2 * heinst_d +
      (deriv (deriv (deriv f)) (ρ x t) / 2) * (deriv (fun z ↦ ρ z t) x) ^ 2 * heinst (ρ x t) hr₀

/-- Reduced MFT action evaluation at equilibrium (`\label{E150}` → `\label{F-eq}`, `main.tex` lines
1641–1653): along any equilibrium excitation trajectory with reservoir boundary conditions
`ρ(0, t) = ρ(1, t) = ρStar`, `mftReducedAction` equals the change in `eqDensityRate f ρStar`. -/
theorem mftReducedAction_equilibrium_eq_sub {D σ f : ℝ → ℝ} {U : Set ℝ} {ρStar τ₀ τ : ℝ}
    {ρ : ℝ → ℝ → ℝ} (hτ : τ₀ ≤ τ)
    (hf1 : ∀ r ∈ U, HasDerivAt f (deriv f r) r)
    (hf2 : ∀ r ∈ U, HasDerivAt (deriv f) (deriv (deriv f) r) r)
    (heinst : ∀ r ∈ U, 2 * D r = σ r * deriv (deriv f) r)
    (hmem : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc τ₀ τ, ρ x t ∈ U)
    (hbc : ∀ t ∈ Icc τ₀ τ, ρ 0 t = ρStar ∧ ρ 1 t = ρStar)
    (hρ_x : ∀ t ∈ Icc τ₀ τ, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ ρ y t) (deriv (fun y ↦ ρ y t) x) x)
    (hDflux_x : ∀ t ∈ Icc τ₀ τ, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ D (ρ y t) * deriv (fun z ↦ ρ z t) y)
        (deriv (fun y ↦ D (ρ y t) * deriv (fun z ↦ ρ z t) y) x) x)
    (hρ_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc τ₀ τ, HasDerivAt (ρ x) (deriv (ρ x) t) t)
    (hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc τ₀ τ,
      deriv (ρ x) t = -deriv (fun y ↦ D (ρ y t) * deriv (fun z ↦ ρ z t) y) x)
    (hH_c : ContinuousOn (Function.uncurry fun x t ↦ deriv f (ρ x t) - deriv f ρStar)
      (Icc (0 : ℝ) 1 ×ˢ Icc τ₀ τ))
    (hHx_c : ContinuousOn (Function.uncurry fun x t ↦
      deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x) (Icc (0 : ℝ) 1 ×ˢ Icc τ₀ τ))
    (hρt_c : ContinuousOn (Function.uncurry fun x t ↦ deriv (ρ x) t)
      (Icc (0 : ℝ) 1 ×ˢ Icc τ₀ τ)) :
    mftReducedAction σ τ₀ τ ρ (fun x t ↦ deriv f (ρ x t) - deriv f ρStar) =
      eqDensityRate f ρStar (fun x ↦ ρ x τ) - eqDensityRate f ρStar (fun x ↦ ρ x τ₀) := by
  let H : ℝ → ℝ → ℝ := fun x t ↦ deriv f (ρ x t) - deriv f ρStar
  have hHx : ∀ t ∈ Icc τ₀ τ, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ H y t) (deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x) x :=
    fun t ht x hx ↦ (((hf2 (ρ x t) (hmem x hx t ht)).comp x (hρ_x t ht x hx)).sub_const
      (deriv f ρStar)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hslice : ∀ t ∈ Icc τ₀ τ,
      (∫ x in (0 : ℝ)..1, (σ (ρ x t) / 2) * (deriv (fun y ↦ H y t) x) ^ 2) =
        ∫ x in (0 : ℝ)..1, H x t * deriv (ρ x) t := fun t ht ↦ by
    have hH0 : H 0 t = 0 := by dsimp [H]; rw [(hbc t ht).1, sub_self]
    have hH1 : H 1 t = 0 := by dsimp [H]; rw [(hbc t ht).2, sub_self]
    have hHx_t : ContinuousOn (fun x ↦ deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x)
        (Icc 0 1) :=
      (hHx_c.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, ht⟩).congr fun _ _ ↦ rfl
    have hDxx_t : ContinuousOn (fun x ↦ deriv (fun y ↦ D (ρ y t) * deriv (fun z ↦ ρ z t) y) x)
        (Icc 0 1) := by
      have hc : ContinuousOn (fun x ↦ -deriv (ρ x) t) (Icc 0 1) :=
        ((hρt_c.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, ht⟩).neg).congr fun _ _ ↦ rfl
      exact hc.congr fun x hx ↦ by dsimp; linarith [hpde x hx t ht]
    have hibp := ibp_unit_zero_left hH0 hH1 (hHx t ht) (hDflux_x t ht) hHx_t hDxx_t
    have hlhs : (∫ x in (0 : ℝ)..1, (σ (ρ x t) / 2) * (deriv (fun y ↦ H y t) x) ^ 2) =
        ∫ x in (0 : ℝ)..1, (deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x) *
          (D (ρ x t) * deriv (fun z ↦ ρ z t) x) := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      intro x hx; dsimp only
      rw [(hHx t ht x hx).deriv]
      linear_combination -(1 / 2) * deriv (deriv f) (ρ x t) * (deriv (fun y ↦ ρ y t) x) ^ 2 *
        heinst (ρ x t) (hmem x hx t ht)
    have hrhs : -∫ x in (0 : ℝ)..1, H x t * deriv (fun y ↦ D (ρ y t) * deriv (fun z ↦ ρ z t) y) x =
        ∫ x in (0 : ℝ)..1, H x t * deriv (ρ x) t := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      intro x hx; dsimp only; rw [hpde x hx t ht]; ring
    linarith [hibp, hlhs, hrhs]
  rw [mftReducedAction_def]
  have hcongr_t : (∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1,
      (σ (ρ x t) / 2) * (deriv (fun y ↦ H y t) x) ^ 2) =
      ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1, H x t * deriv (ρ x) t := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hτ]
    intro t ht; exact hslice t ht
  rw [hcongr_t, intervalIntegral_intervalIntegral_swap
    (integrableOn_uIoc_swap_unit _ hτ ((hH_c.mul hρt_c).congr fun ⟨_, _⟩ _ ↦ rfl))]
  have hftc : ∀ x ∈ Icc (0 : ℝ) 1,
      (∫ t in τ₀..τ, H x t * deriv (ρ x) t) =
        bregmanDensity f ρStar (ρ x τ) - bregmanDensity f ρStar (ρ x τ₀) := fun x hx ↦ by
    have hd : ∀ t ∈ uIcc τ₀ τ,
        HasDerivAt (fun s ↦ bregmanDensity f ρStar (ρ x s)) (H x t * deriv (ρ x) t) t := by
      rw [uIcc_of_le hτ]; intro t ht
      have hft : HasDerivAt (fun s ↦ f (ρ x s)) (deriv f (ρ x t) * deriv (ρ x) t) t :=
        ((hf1 (ρ x t) (hmem x hx t ht)).comp t (hρ_t x hx t ht)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hlin : HasDerivAt (fun s ↦ (ρ x s - ρStar) * deriv f ρStar)
          (deriv (ρ x) t * deriv f ρStar) t :=
        (((hρ_t x hx t ht).sub_const ρStar).mul_const (deriv f ρStar)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      exact (((hft.sub_const (f ρStar)).sub hlin).congr_deriv
        (by dsimp [H]; ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hint : IntervalIntegrable (fun t ↦ H x t * deriv (ρ x) t) volume τ₀ τ :=
      ContinuousOn.intervalIntegrable_of_Icc hτ
        (((hH_c.mul hρt_c).comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht ↦ ⟨hx, ht⟩).congr fun _ _ ↦ rfl)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have hcongr_x : (∫ x in (0 : ℝ)..1, ∫ t in τ₀..τ, H x t * deriv (ρ x) t) =
      ∫ x in (0 : ℝ)..1, (bregmanDensity f ρStar (ρ x τ) - bregmanDensity f ρStar (ρ x τ₀)) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    intro x hx; exact hftc x hx
  have hb_c : ∀ s ∈ Icc τ₀ τ, ContinuousOn (fun x ↦ bregmanDensity f ρStar (ρ x s)) (Icc 0 1) :=
    fun s hs ↦ by
      have hρ_s : ContinuousOn (fun x ↦ ρ x s) (Icc 0 1) :=
        fun x hx ↦ (hρ_x s hs x hx).continuousAt.continuousWithinAt
      have hf_s : ContinuousOn (fun x ↦ f (ρ x s)) (Icc 0 1) := fun x hx ↦
        (ContinuousAt.comp (g := f) (f := fun y ↦ ρ y s)
          (hf1 (ρ x s) (hmem x hx s hs)).continuousAt
          (hρ_x s hs x hx).continuousAt).continuousWithinAt
      exact (((hf_s.sub continuousOn_const).sub
        ((hρ_s.sub continuousOn_const).mul continuousOn_const)).congr fun _ _ ↦ rfl)
  rw [hcongr_x, intervalIntegral.integral_sub (int_unit (hb_c τ ⟨hτ, le_rfl⟩))
    (int_unit (hb_c τ₀ ⟨le_rfl, hτ⟩)), eqDensityRate_def, eqDensityRate_def]

/-! ### Section 14.2: Optimal Profile for the Zero Range Process -/

/-- Spatially inhomogeneous local Bregman rate functional `∫_{0..1} bregmanDensity f (ρ*(x)) (ρ(x))`
for the Zero Range Process out of equilibrium (`\label{F-zrp}`, `main.tex` line 1687). -/
def localBregmanRate (f ρStar ρ : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, bregmanDensity f (ρStar x) (ρ x)

theorem localBregmanRate_def (f ρStar ρ : ℝ → ℝ) :
    localBregmanRate f ρStar ρ = ∫ x in (0 : ℝ)..1, bregmanDensity f (ρStar x) (ρ x) := rfl

/-- For a spatially constant steady profile `ρStar ≡ r₀`, `localBregmanRate` reduces to
`eqDensityRate f r₀ ρ`. -/
@[simp]
theorem localBregmanRate_const (f : ℝ → ℝ) (r₀ : ℝ) (ρ : ℝ → ℝ) :
    localBregmanRate f (fun _ ↦ r₀) ρ = eqDensityRate f r₀ ρ := rfl

/-- At `ρ = ρStar`, `localBregmanRate` vanishes identically. -/
@[simp]
theorem localBregmanRate_self (f ρStar : ℝ → ℝ) :
    localBregmanRate f ρStar ρStar = 0 := by
  simp [localBregmanRate_def]

/-- Steady-state ZRP profile (`\label{zrp-profile}`, `main.tex` lines 1673–1678): for
`D(r) = f''(r) exp(f'(r))`, any `C^1` profile `ρStar` satisfying
`exp(f'(ρStar(x))) = (1 - x) exp(f'(ρ₁)) + x exp(f'(ρ₂))` solves `IsHydroSteadyProfile D ρ₁ ρ₂`
with steady current `exp(f'(ρ₁)) - exp(f'(ρ₂))`. -/
theorem isHydroSteadyProfile_zrp_of_exp_affine {f ρStar : ℝ → ℝ} {U : Set ℝ} {ρ₁ ρ₂ : ℝ}
    (hf2 : ∀ r ∈ U, HasDerivAt (deriv f) (deriv (deriv f) r) r)
    (hf2_c : ContinuousOn (deriv (deriv f)) U)
    (huIcc : uIcc ρ₂ ρ₁ ⊆ U)
    (hmem : ∀ x ∈ Icc (0 : ℝ) 1, ρStar x ∈ U)
    (h0 : ρStar 0 = ρ₁) (h1 : ρStar 1 = ρ₂)
    (hρ_d : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt ρStar (deriv ρStar x) x)
    (hρ'_c : ContinuousOn (deriv ρStar) (Icc 0 1))
    (hexp : ∀ x ∈ Icc (0 : ℝ) 1,
      Real.exp (deriv f (ρStar x)) =
        (1 - x) * Real.exp (deriv f ρ₁) + x * Real.exp (deriv f ρ₂)) :
    let D : ℝ → ℝ := fun r ↦ deriv (deriv f) r * Real.exp (deriv f r)
    hydroSteadyCurrent D ρ₁ ρ₂ = Real.exp (deriv f ρ₁) - Real.exp (deriv f ρ₂) ∧
      IsHydroSteadyProfile D ρ₁ ρ₂ ρStar := by
  intro D
  have hj : hydroSteadyCurrent D ρ₁ ρ₂ = Real.exp (deriv f ρ₁) - Real.exp (deriv f ρ₂) := by
    rw [hydroSteadyCurrent_apply]
    have hd : ∀ r ∈ uIcc ρ₂ ρ₁, HasDerivAt (fun s ↦ Real.exp (deriv f s)) (D r) r :=
      fun r hr ↦ (((hf2 r (huIcc hr)).exp).congr_deriv
        (by dsimp [D]; ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hf1_c : ContinuousOn (deriv f) U :=
      fun r hr ↦ (hf2 r hr).continuousAt.continuousWithinAt
    have hD_c : ContinuousOn D (uIcc ρ₂ ρ₁) :=
      ((hf2_c.mul (Real.continuous_exp.comp_continuousOn hf1_c)).mono huIcc).congr fun _ _ ↦ rfl
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hD_c.intervalIntegrable
  refine ⟨hj, h0, h1, hρ_d, hρ'_c, fun x hx ↦ ?_⟩
  have hd_lhs : HasDerivAt (fun y ↦ Real.exp (deriv f (ρStar y))) (D (ρStar x) * deriv ρStar x) x :=
    ((((hf2 (ρStar x) (hmem x hx)).comp x (hρ_d x hx)).exp).congr_deriv
      (by dsimp [D]; ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd_rhs : HasDerivAt
      (fun y ↦ (1 - y) * Real.exp (deriv f ρ₁) + y * Real.exp (deriv f ρ₂))
      (Real.exp (deriv f ρ₂) - Real.exp (deriv f ρ₁)) x :=
    (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul_const (Real.exp (deriv f ρ₁))).add
      ((hasDerivAt_id x).mul_const (Real.exp (deriv f ρ₂)))).congr_deriv (by ring))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have heq : D (ρStar x) * deriv ρStar x = Real.exp (deriv f ρ₂) - Real.exp (deriv f ρ₁) :=
    UniqueDiffWithinAt.eq_deriv (Icc (0 : ℝ) 1) (uniqueDiffOn_Icc_zero_one x hx)
      hd_lhs.hasDerivWithinAt
      (hd_rhs.hasDerivWithinAt.congr hexp (hexp x hx))
  rw [hj]; linarith

/-- Exact solution of `\label{Hrho}` for the Zero Range Process out of equilibrium
(`\label{excitatory}`, `main.tex` lines 1679–1685): for `D(r) = f''(r) e^{f'(r)}`,
`σ(r) = 2 e^{f'(r)}`, steady profile `\label{zrp-profile}`, and `ρ` solving `\label{excitatory}`,
`H(x, t) = f'(ρ(x, t)) - f'(ρStar(x))` solves `SatisfiesMFTHamilton1D D σ ρ H τ₀ τ`. -/
theorem satisfiesMFTHamilton1D_zrp {f ρStar : ℝ → ℝ} {U : Set ℝ} {ρ₁ ρ₂ τ₀ τ : ℝ}
    {ρ : ℝ → ℝ → ℝ}
    (hf2 : ∀ r ∈ U, HasDerivAt (deriv f) (deriv (deriv f) r) r)
    (hf3 : ∀ r ∈ U, HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) r) r)
    (hmemS : ∀ x ∈ Ioo (0 : ℝ) 1, ρStar x ∈ U)
    (hmem : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ, ρ x t ∈ U)
    (hρS_x : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt ρStar (deriv ρStar x) x)
    (hρS_xx : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv ρStar) (deriv (deriv ρStar) x) x)
    (hexp : ∀ x ∈ Ioo (0 : ℝ) 1,
      Real.exp (deriv f (ρStar x)) =
        (1 - x) * Real.exp (deriv f ρ₁) + x * Real.exp (deriv f ρ₂))
    (hρ_t : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ, HasDerivAt (ρ x) (deriv (ρ x) t) t)
    (hρ_x : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
      HasDerivAt (fun y ↦ ρ y t) (deriv (fun y ↦ ρ y t) x) x)
    (hρ_xx : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
      HasDerivAt (fun y ↦ deriv (fun z ↦ ρ z t) y) (deriv (fun y ↦ deriv (fun z ↦ ρ z t) y) x) x)
    (hpde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
      deriv (ρ x) t =
        -deriv (fun y ↦ (deriv (deriv f) (ρ y t) * Real.exp (deriv f (ρ y t))) *
            deriv (fun z ↦ ρ z t) y) x +
          deriv (fun y ↦ (2 * Real.exp (deriv f (ρ y t))) * deriv (deriv f) (ρStar y) *
            deriv ρStar y) x) :
    let D : ℝ → ℝ := fun r ↦ deriv (deriv f) r * Real.exp (deriv f r)
    let σ : ℝ → ℝ := fun r ↦ 2 * Real.exp (deriv f r)
    SatisfiesMFTHamilton1D D σ ρ (fun x t ↦ deriv f (ρ x t) - deriv f (ρStar x)) τ₀ τ := by
  intro D σ x hx t ht
  let H : ℝ → ℝ → ℝ := fun y s ↦ deriv f (ρ y s) - deriv f (ρStar y)
  let μ' : ℝ → ℝ := fun y ↦ deriv (deriv f) (ρ y t) * deriv (fun z ↦ ρ z t) y
  let μS' : ℝ → ℝ := fun y ↦ deriv (deriv f) (ρStar y) * deriv ρStar y
  have hr₀ : ρ x t ∈ U := hmem x hx t ht
  have hd_σ : HasDerivAt σ (2 * D (ρ x t)) (ρ x t) :=
    ((((hf2 (ρ x t) hr₀).exp).const_mul 2).congr_deriv (by dsimp [D]; ring))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hHx_on : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun z ↦ H z t) (μ' y - μS' y) y := fun y hy ↦
    (((hf2 (ρ y t) (hmem y hy t ht)).comp y (hρ_x y hy t ht)).sub
      ((hf2 (ρStar y) (hmemS y hy)).comp y (hρS_x y hy))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hd_μ' : HasDerivAt μ'
      (deriv (deriv (deriv f)) (ρ x t) * (deriv (fun z ↦ ρ z t) x) ^ 2 +
        deriv (deriv f) (ρ x t) * deriv (fun y ↦ deriv (fun z ↦ ρ z t) y) x) x :=
    ((((hf3 (ρ x t) hr₀).comp x (hρ_x x hx t ht)).mul (hρ_xx x hx t ht)).congr_deriv
      (by dsimp only [Function.comp_apply]; ring))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd_μS' : HasDerivAt μS' (-(μS' x) ^ 2) x := by
    have hd_raw : HasDerivAt μS'
        (deriv (deriv (deriv f)) (ρStar x) * (deriv ρStar x) ^ 2 +
          deriv (deriv f) (ρStar x) * deriv (deriv ρStar) x) x :=
      ((((hf3 (ρStar x) (hmemS x hx)).comp x (hρS_x x hx)).mul (hρS_xx x hx)).congr_deriv
        (by dsimp only [Function.comp_apply]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hexp_d1 : ∀ y ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun z ↦ Real.exp (deriv f (ρStar z)))
          (Real.exp (deriv f (ρStar y)) * μS' y) y := fun y hy ↦
      ((((hf2 (ρStar y) (hmemS y hy)).comp y (hρS_x y hy)).exp).congr_deriv
        (by dsimp only [Function.comp_apply, μS'])).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hconst_d : (fun y ↦ Real.exp (deriv f (ρStar y)) * μS' y) =ᶠ[𝓝 x]
        fun _ ↦ Real.exp (deriv f ρ₂) - Real.exp (deriv f ρ₁) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have hev : (fun z ↦ Real.exp (deriv f (ρStar z))) =ᶠ[𝓝 y]
          fun z ↦ (1 - z) * Real.exp (deriv f ρ₁) + z * Real.exp (deriv f ρ₂) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz; exact hexp z hz
      have hd_aff : HasDerivAt
          (fun z ↦ (1 - z) * Real.exp (deriv f ρ₁) + z * Real.exp (deriv f ρ₂))
          (Real.exp (deriv f ρ₂) - Real.exp (deriv f ρ₁)) y :=
        (((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).mul_const
          (Real.exp (deriv f ρ₁))).add ((hasDerivAt_id y).mul_const
          (Real.exp (deriv f ρ₂)))).congr_deriv (by ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      exact (hexp_d1 y hy).unique (hd_aff.congr_of_eventuallyEq hev)
    have hd_prod : HasDerivAt (fun y ↦ Real.exp (deriv f (ρStar y)) * μS' y)
        (Real.exp (deriv f (ρStar x)) *
          ((μS' x) ^ 2 + (deriv (deriv (deriv f)) (ρStar x) * (deriv ρStar x) ^ 2 +
            deriv (deriv f) (ρStar x) * deriv (deriv ρStar) x))) x :=
      (((hexp_d1 x hx).mul hd_raw).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hzero : Real.exp (deriv f (ρStar x)) *
        ((μS' x) ^ 2 + (deriv (deriv (deriv f)) (ρStar x) * (deriv ρStar x) ^ 2 +
          deriv (deriv f) (ρStar x) * deriv (deriv ρStar) x)) = 0 :=
      hd_prod.unique ((hasDerivAt_const x (Real.exp (deriv f ρ₂) - Real.exp (deriv f ρ₁)))
        |>.congr_of_eventuallyEq hconst_d)
    have hsum0 := (mul_eq_zero.mp hzero).resolve_left (Real.exp_pos _).ne'
    exact hd_raw.congr_deriv (by linarith)
  have hd_exp : HasDerivAt (fun y ↦ Real.exp (deriv f (ρ y t)))
      (Real.exp (deriv f (ρ x t)) * μ' x) x :=
    ((((hf2 (ρ x t) hr₀).comp x (hρ_x x hx t ht)).exp).congr_deriv
      (by dsimp only [Function.comp_apply, μ']))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd_Dflux : HasDerivAt (fun y ↦ D (ρ y t) * deriv (fun z ↦ ρ z t) y)
      (Real.exp (deriv f (ρ x t)) * ((μ' x) ^ 2 + deriv μ' x)) x :=
    (((hd_exp.mul hd_μ').congr_deriv (by rw [hd_μ'.deriv]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp [D, μ']; ring))
  have hd_drift : HasDerivAt (fun y ↦ σ (ρ y t) * deriv (deriv f) (ρStar y) * deriv ρStar y)
      (2 * Real.exp (deriv f (ρ x t)) * (μ' x * μS' x - (μS' x) ^ 2)) x :=
    ((((hd_exp.const_mul 2).mul hd_μS').congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp [σ, μS']; ring))
  have hd_σHx : HasDerivAt (fun y ↦ σ (ρ y t) * deriv (fun z ↦ H z t) y)
      (2 * deriv (fun y ↦ D (ρ y t) * deriv (fun z ↦ ρ z t) y) x -
        deriv (fun y ↦ σ (ρ y t) * deriv (deriv f) (ρStar y) * deriv ρStar y) x) x := by
    have hev : (fun y ↦ σ (ρ y t) * deriv (fun z ↦ H z t) y) =ᶠ[𝓝 x]
        fun y ↦ 2 * (D (ρ y t) * deriv (fun z ↦ ρ z t) y) -
          σ (ρ y t) * deriv (deriv f) (ρStar y) * deriv ρStar y := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [(hHx_on y hy).deriv]; dsimp [D, σ, μ', μS']; ring
    exact (((hd_Dflux.const_mul 2).sub hd_drift).congr_deriv
      (by rw [hd_Dflux.deriv, hd_drift.deriv])).congr_of_eventuallyEq hev
  have hpde1 : deriv (ρ x) t = deriv (fun y ↦ D (ρ y t) * deriv (fun z ↦ ρ z t) y) x -
      deriv (fun y ↦ σ (ρ y t) * deriv (fun z ↦ H z t) y) x := by
    rw [hd_σHx.deriv, hpde x hx t ht]; dsimp [D, σ]; ring
  have hd_Ht : HasDerivAt (fun s ↦ H x s) (deriv (deriv f) (ρ x t) * deriv (ρ x) t) t :=
    (((hf2 (ρ x t) hr₀).comp t (hρ_t x hx t ht)).sub_const (deriv f (ρStar x)))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd_Hxx : HasDerivAt (fun y ↦ deriv (fun z ↦ H z t) y) (deriv μ' x + (μS' x) ^ 2) x := by
    have hev : deriv (fun z ↦ H z t) =ᶠ[𝓝 x] fun y ↦ μ' y - μS' y := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact (hHx_on y hy).deriv
    exact (((hd_μ'.sub hd_μS').congr_deriv (by rw [hd_μ'.deriv]; ring)).congr_of_eventuallyEq hev)
  refine ⟨hpde1, ?_⟩
  change deriv (fun s ↦ H x s) t =
    -D (ρ x t) * deriv (fun y ↦ deriv (fun z ↦ H z t) y) x -
      (deriv σ (ρ x t) / 2) * (deriv (fun z ↦ H z t) x) ^ 2
  have hpde_xt : deriv (ρ x) t = -deriv (fun y ↦ D (ρ y t) * deriv (fun z ↦ ρ z t) y) x +
      deriv (fun y ↦ σ (ρ y t) * deriv (deriv f) (ρStar y) * deriv ρStar y) x := hpde x hx t ht
  rw [hd_Ht.deriv, hpde_xt, hd_Dflux.deriv, hd_drift.deriv, hd_Hxx.deriv, hd_σ.deriv,
    (hHx_on x hx).deriv]
  dsimp [D]; ring

/-- Evaluation of `mftReducedAction` for the non-equilibrium ZRP (`\label{F-zrp}`, `main.tex` lines
1686–1689): when `ρ(0, t) = ρ₁` and `ρ(1, t) = ρ₂`, `mftReducedAction` along `\label{excitatory}`
equals `localBregmanRate f ρStar (ρ · τ) - localBregmanRate f ρStar (ρ · τ₀)`. -/
theorem mftReducedAction_zrp_eq_sub {f ρStar : ℝ → ℝ} {U : Set ℝ} {ρ₁ ρ₂ τ₀ τ : ℝ}
    {ρ : ℝ → ℝ → ℝ} (hτ : τ₀ ≤ τ)
    (hf1 : ∀ r ∈ U, HasDerivAt f (deriv f r) r)
    (hf2 : ∀ r ∈ U, HasDerivAt (deriv f) (deriv (deriv f) r) r)
    (hf3 : ∀ r ∈ U, HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) r) r)
    (hmemS : ∀ x ∈ Icc (0 : ℝ) 1, ρStar x ∈ U)
    (hmem : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc τ₀ τ, ρ x t ∈ U)
    (hS_bc : ρStar 0 = ρ₁ ∧ ρStar 1 = ρ₂)
    (hbc : ∀ t ∈ Icc τ₀ τ, ρ 0 t = ρ₁ ∧ ρ 1 t = ρ₂)
    (hρS_x : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt ρStar (deriv ρStar x) x)
    (hρS_xx : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (deriv ρStar) (deriv (deriv ρStar) x) x)
    (hexp : ∀ x ∈ Icc (0 : ℝ) 1,
      Real.exp (deriv f (ρStar x)) =
        (1 - x) * Real.exp (deriv f ρ₁) + x * Real.exp (deriv f ρ₂))
    (hρ_x : ∀ t ∈ Icc τ₀ τ, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ ρ y t) (deriv (fun y ↦ ρ y t) x) x)
    (hflux_x : ∀ t ∈ Icc τ₀ τ, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ Real.exp (deriv f (ρ y t)) *
          (deriv (deriv f) (ρ y t) * deriv (fun z ↦ ρ z t) y -
            2 * deriv (deriv f) (ρStar y) * deriv ρStar y))
        (deriv (fun y ↦ Real.exp (deriv f (ρ y t)) *
          (deriv (deriv f) (ρ y t) * deriv (fun z ↦ ρ z t) y -
            2 * deriv (deriv f) (ρStar y) * deriv ρStar y)) x) x)
    (hρ_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc τ₀ τ, HasDerivAt (ρ x) (deriv (ρ x) t) t)
    (hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc τ₀ τ,
      deriv (ρ x) t = -deriv (fun y ↦ Real.exp (deriv f (ρ y t)) *
        (deriv (deriv f) (ρ y t) * deriv (fun z ↦ ρ z t) y -
          2 * deriv (deriv f) (ρStar y) * deriv ρStar y)) x)
    (hH_c : ContinuousOn (Function.uncurry fun x t ↦ deriv f (ρ x t) - deriv f (ρStar x))
      (Icc (0 : ℝ) 1 ×ˢ Icc τ₀ τ))
    (hHx_c : ContinuousOn (Function.uncurry fun x t ↦
      deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x -
        deriv (deriv f) (ρStar x) * deriv ρStar x) (Icc (0 : ℝ) 1 ×ˢ Icc τ₀ τ))
    (hexp_c : ContinuousOn (Function.uncurry fun x t ↦ Real.exp (deriv f (ρ x t)))
      (Icc (0 : ℝ) 1 ×ˢ Icc τ₀ τ))
    (hμS'_c : ContinuousOn (fun x ↦ deriv (deriv f) (ρStar x) * deriv ρStar x) (Icc 0 1))
    (hρt_c : ContinuousOn (Function.uncurry fun x t ↦ deriv (ρ x) t)
      (Icc (0 : ℝ) 1 ×ˢ Icc τ₀ τ)) :
    mftReducedAction (fun r ↦ 2 * Real.exp (deriv f r)) τ₀ τ ρ
        (fun x t ↦ deriv f (ρ x t) - deriv f (ρStar x)) =
      localBregmanRate f ρStar (fun x ↦ ρ x τ) - localBregmanRate f ρStar (fun x ↦ ρ x τ₀) := by
  let H : ℝ → ℝ → ℝ := fun x t ↦ deriv f (ρ x t) - deriv f (ρStar x)
  let μS' : ℝ → ℝ := fun x ↦ deriv (deriv f) (ρStar x) * deriv ρStar x
  have hfluxS : ∀ x ∈ Icc (0 : ℝ) 1,
      Real.exp (deriv f (ρStar x)) * μS' x = Real.exp (deriv f ρ₂) - Real.exp (deriv f ρ₁) :=
    fun x hx ↦ by
      have hd1 : HasDerivAt (fun y ↦ Real.exp (deriv f (ρStar y)))
          (Real.exp (deriv f (ρStar x)) * μS' x) x :=
        ((((hf2 (ρStar x) (hmemS x hx)).comp x (hρS_x x hx)).exp).congr_deriv
          (by dsimp only [Function.comp_apply, μS'])).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hd2 : HasDerivAt
          (fun y ↦ (1 - y) * Real.exp (deriv f ρ₁) + y * Real.exp (deriv f ρ₂))
          (Real.exp (deriv f ρ₂) - Real.exp (deriv f ρ₁)) x :=
        (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul_const
          (Real.exp (deriv f ρ₁))).add ((hasDerivAt_id x).mul_const
          (Real.exp (deriv f ρ₂)))).congr_deriv (by ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      exact UniqueDiffWithinAt.eq_deriv (Icc (0 : ℝ) 1) (uniqueDiffOn_Icc_zero_one x hx)
        hd1.hasDerivWithinAt
        (hd2.hasDerivWithinAt.congr hexp (hexp x hx))
  have hd_μS' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt μS' (-(μS' x) ^ 2) x := fun x hx ↦ by
    have hd_raw : HasDerivAt μS'
        (deriv (deriv (deriv f)) (ρStar x) * (deriv ρStar x) ^ 2 +
          deriv (deriv f) (ρStar x) * deriv (deriv ρStar) x) x :=
      ((((hf3 (ρStar x) (hmemS x hx)).comp x (hρS_x x hx)).mul (hρS_xx x hx)).congr_deriv
        (by dsimp only [Function.comp_apply]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hd_expS : HasDerivAt (fun y ↦ Real.exp (deriv f (ρStar y)))
        (Real.exp (deriv f (ρStar x)) * μS' x) x :=
      ((((hf2 (ρStar x) (hmemS x hx)).comp x (hρS_x x hx)).exp).congr_deriv
        (by dsimp only [Function.comp_apply, μS'])).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hd_prod : HasDerivAt (fun y ↦ Real.exp (deriv f (ρStar y)) * μS' y)
        (Real.exp (deriv f (ρStar x)) * ((μS' x) ^ 2 +
          (deriv (deriv (deriv f)) (ρStar x) * (deriv ρStar x) ^ 2 +
            deriv (deriv f) (ρStar x) * deriv (deriv ρStar) x))) x :=
      (((hd_expS.mul hd_raw).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))
    have hd_cst := hasDerivAt_const x (Real.exp (deriv f ρ₂) - Real.exp (deriv f ρ₁))
    have hzero : Real.exp (deriv f (ρStar x)) * ((μS' x) ^ 2 +
        (deriv (deriv (deriv f)) (ρStar x) * (deriv ρStar x) ^ 2 +
          deriv (deriv f) (ρStar x) * deriv (deriv ρStar) x)) = 0 :=
      UniqueDiffWithinAt.eq_deriv (Icc (0 : ℝ) 1) (uniqueDiffOn_Icc_zero_one x hx)
        hd_prod.hasDerivWithinAt
        (hd_cst.hasDerivWithinAt.congr hfluxS (hfluxS x hx))
    have hsum0 := (mul_eq_zero.mp hzero).resolve_left (Real.exp_pos _).ne'
    exact hd_raw.congr_deriv (by linarith)
  have hHx : ∀ t ∈ Icc τ₀ τ, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ H y t)
        (deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x - μS' x) x :=
    fun t ht x hx ↦ (((hf2 (ρ x t) (hmem x hx t ht)).comp x (hρ_x t ht x hx)).sub
      ((hf2 (ρStar x) (hmemS x hx)).comp x (hρS_x x hx))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hslice : ∀ t ∈ Icc τ₀ τ,
      (∫ x in (0 : ℝ)..1,
        ((2 * Real.exp (deriv f (ρ x t))) / 2) * (deriv (fun y ↦ H y t) x) ^ 2) =
        ∫ x in (0 : ℝ)..1, H x t * deriv (ρ x) t := fun t ht ↦ by
    have hH0 : H 0 t = 0 := by dsimp [H]; rw [(hbc t ht).1, hS_bc.1, sub_self]
    have hH1 : H 1 t = 0 := by dsimp [H]; rw [(hbc t ht).2, hS_bc.2, sub_self]
    have hHx_t : ContinuousOn
        (fun x ↦ deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x - μS' x) (Icc 0 1) :=
      (hHx_c.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, ht⟩).congr fun _ _ ↦ rfl
    have hexp_t : ContinuousOn (fun x ↦ Real.exp (deriv f (ρ x t))) (Icc 0 1) :=
      (hexp_c.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, ht⟩).congr fun _ _ ↦ rfl
    have hflux_c : ContinuousOn (deriv fun y ↦ Real.exp (deriv f (ρ y t)) *
        (deriv (deriv f) (ρ y t) * deriv (fun z ↦ ρ z t) y -
          2 * deriv (deriv f) (ρStar y) * deriv ρStar y)) (Icc 0 1) := by
      have hc : ContinuousOn (fun x ↦ -deriv (ρ x) t) (Icc 0 1) :=
        ((hρt_c.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, ht⟩).neg).congr fun _ _ ↦ rfl
      exact hc.congr fun x hx ↦ by dsimp only; linarith [hpde x hx t ht]
    have hflux_d : ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun y ↦ Real.exp (deriv f (ρ y t)) *
            (deriv (deriv f) (ρ y t) * deriv (fun z ↦ ρ z t) y - 2 * μS' y))
          (deriv (fun y ↦ Real.exp (deriv f (ρ y t)) *
            (deriv (deriv f) (ρ y t) * deriv (fun z ↦ ρ z t) y -
              2 * deriv (deriv f) (ρStar y) * deriv ρStar y)) x) x :=
      fun x hx ↦ (hflux_x t ht x hx).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp [μS']; ring)
    have hibp := ibp_unit_zero_left hH0 hH1 (hHx t ht) hflux_d hHx_t hflux_c
    have hcross : ∫ x in (0 : ℝ)..1, Real.exp (deriv f (ρ x t)) *
        (deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x - μS' x) * μS' x = 0 := by
      have hd_ant : ∀ x ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun y ↦ Real.exp (deriv f (ρ y t)) * μS' y)
            (Real.exp (deriv f (ρ x t)) *
              (deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x - μS' x) * μS' x) x := by
        rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; intro x hx
        have hd_e : HasDerivAt (fun y ↦ Real.exp (deriv f (ρ y t)))
            (Real.exp (deriv f (ρ x t)) *
              (deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x)) x :=
          ((((hf2 (ρ x t) (hmem x hx t ht)).comp x (hρ_x t ht x hx)).exp).congr_deriv
            (by dsimp only [Function.comp_apply]))
            |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        exact (((hd_e.mul (hd_μS' x hx)).congr_deriv (by ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl))
      have hi_ant : IntervalIntegrable
          (fun x ↦ Real.exp (deriv f (ρ x t)) *
            (deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x - μS' x) * μS' x) volume 0 1 :=
        int_unit (((hexp_t.mul hHx_t).mul hμS'_c).congr fun _ _ ↦ rfl)
      have he1 : Real.exp (deriv f (ρ 1 t)) * μS' 1 =
          Real.exp (deriv f ρ₂) - Real.exp (deriv f ρ₁) := by
        rw [(hbc t ht).2, ← hfluxS 1 ⟨zero_le_one, le_rfl⟩, hS_bc.2]
      have he0 : Real.exp (deriv f (ρ 0 t)) * μS' 0 =
          Real.exp (deriv f ρ₂) - Real.exp (deriv f ρ₁) := by
        rw [(hbc t ht).1, ← hfluxS 0 ⟨le_rfl, zero_le_one⟩, hS_bc.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ant hi_ant, he1, he0, sub_self]
    have iA : IntervalIntegrable (fun x ↦ Real.exp (deriv f (ρ x t)) *
        (deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x - μS' x) ^ 2) volume 0 1 :=
      int_unit ((hexp_t.mul (hHx_t.pow 2)).congr fun _ _ ↦ rfl)
    have iB : IntervalIntegrable (fun x ↦ Real.exp (deriv f (ρ x t)) *
        (deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x - μS' x) * μS' x) volume 0 1 :=
      int_unit (((hexp_t.mul hHx_t).mul hμS'_c).congr fun _ _ ↦ rfl)
    have hsplit : (∫ x in (0 : ℝ)..1,
        (deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x - μS' x) *
          (Real.exp (deriv f (ρ x t)) *
            (deriv (deriv f) (ρ x t) * deriv (fun z ↦ ρ z t) x - 2 * μS' x))) =
        (∫ x in (0 : ℝ)..1,
          ((2 * Real.exp (deriv f (ρ x t))) / 2) * (deriv (fun y ↦ H y t) x) ^ 2) -
          ∫ x in (0 : ℝ)..1, Real.exp (deriv f (ρ x t)) *
            (deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x - μS' x) * μS' x := by
      have hl : (∫ x in (0 : ℝ)..1,
          ((2 * Real.exp (deriv f (ρ x t))) / 2) * (deriv (fun y ↦ H y t) x) ^ 2) =
          ∫ x in (0 : ℝ)..1, Real.exp (deriv f (ρ x t)) *
            (deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x - μS' x) ^ 2 := by
        refine intervalIntegral.integral_congr ?_
        rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        intro x hx; dsimp only; rw [(hHx t ht x hx).deriv]; ring
      rw [hl, ← intervalIntegral.integral_sub iA iB]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    have hrhs : -∫ x in (0 : ℝ)..1, H x t * deriv (fun y ↦ Real.exp (deriv f (ρ y t)) *
        (deriv (deriv f) (ρ y t) * deriv (fun z ↦ ρ z t) y -
          2 * deriv (deriv f) (ρStar y) * deriv ρStar y)) x =
        ∫ x in (0 : ℝ)..1, H x t * deriv (ρ x) t := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      intro x hx; dsimp only; rw [hpde x hx t ht]; ring
    linarith [hibp, hcross, hsplit, hrhs]
  rw [mftReducedAction_def]
  have hcongr_t : (∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1,
      ((2 * Real.exp (deriv f (ρ x t))) / 2) * (deriv (fun y ↦ H y t) x) ^ 2) =
      ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1, H x t * deriv (ρ x) t := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hτ]; intro t ht; exact hslice t ht
  rw [hcongr_t, intervalIntegral_intervalIntegral_swap
    (integrableOn_uIoc_swap_unit _ hτ ((hH_c.mul hρt_c).congr fun ⟨_, _⟩ _ ↦ rfl))]
  have hftc : ∀ x ∈ Icc (0 : ℝ) 1,
      (∫ t in τ₀..τ, H x t * deriv (ρ x) t) =
        bregmanDensity f (ρStar x) (ρ x τ) - bregmanDensity f (ρStar x) (ρ x τ₀) := fun x hx ↦ by
    have hd : ∀ t ∈ uIcc τ₀ τ,
        HasDerivAt (fun s ↦ bregmanDensity f (ρStar x) (ρ x s)) (H x t * deriv (ρ x) t) t := by
      rw [uIcc_of_le hτ]; intro t ht
      have hft : HasDerivAt (fun s ↦ f (ρ x s)) (deriv f (ρ x t) * deriv (ρ x) t) t :=
        ((hf1 (ρ x t) (hmem x hx t ht)).comp t (hρ_t x hx t ht)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hlin : HasDerivAt (fun s ↦ (ρ x s - ρStar x) * deriv f (ρStar x))
          (deriv (ρ x) t * deriv f (ρStar x)) t :=
        (((hρ_t x hx t ht).sub_const (ρStar x)).mul_const
          (deriv f (ρStar x))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      exact (((hft.sub_const (f (ρStar x))).sub hlin).congr_deriv
        (by dsimp [H]; ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hint : IntervalIntegrable (fun t ↦ H x t * deriv (ρ x) t) volume τ₀ τ :=
      ContinuousOn.intervalIntegrable_of_Icc hτ
        (((hH_c.mul hρt_c).comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht ↦ ⟨hx, ht⟩).congr fun _ _ ↦ rfl)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have hcongr_x : (∫ x in (0 : ℝ)..1, ∫ t in τ₀..τ, H x t * deriv (ρ x) t) =
      ∫ x in (0 : ℝ)..1,
        (bregmanDensity f (ρStar x) (ρ x τ) - bregmanDensity f (ρStar x) (ρ x τ₀)) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    intro x hx; exact hftc x hx
  have hρS_c : ContinuousOn ρStar (Icc 0 1) :=
    fun x hx ↦ (hρS_x x hx).continuousAt.continuousWithinAt
  have hfS_c : ContinuousOn (fun x ↦ f (ρStar x)) (Icc 0 1) :=
    fun x hx ↦ (hf1 (ρStar x) (hmemS x hx)).continuousAt.comp_continuousWithinAt (hρS_c x hx)
  have hf'S_c : ContinuousOn (fun x ↦ deriv f (ρStar x)) (Icc 0 1) :=
    fun x hx ↦ (hf2 (ρStar x) (hmemS x hx)).continuousAt.comp_continuousWithinAt (hρS_c x hx)
  have hb_c : ∀ s ∈ Icc τ₀ τ, ContinuousOn (fun x ↦ bregmanDensity f (ρStar x) (ρ x s)) (Icc 0 1) :=
    fun s hs ↦ by
      have hρ_s : ContinuousOn (fun x ↦ ρ x s) (Icc 0 1) :=
        fun x hx ↦ (hρ_x s hs x hx).continuousAt.continuousWithinAt
      have hf_s : ContinuousOn (fun x ↦ f (ρ x s)) (Icc 0 1) := fun x hx ↦
        (ContinuousAt.comp (g := f) (f := fun y ↦ ρ y s)
          (hf1 (ρ x s) (hmem x hx s hs)).continuousAt
          (hρ_x s hs x hx).continuousAt).continuousWithinAt
      exact (((hf_s.sub hfS_c).sub ((hρ_s.sub hρS_c).mul hf'S_c)).congr fun _ _ ↦ rfl)
  rw [hcongr_x, intervalIntegral.integral_sub (int_unit (hb_c τ ⟨hτ, le_rfl⟩))
    (int_unit (hb_c τ₀ ⟨le_rfl, hτ⟩)), localBregmanRate_def, localBregmanRate_def]

/-- Breakdown of time-reversal out of equilibrium (`main.tex` line 1690): for non-interacting
walkers (`f = rwFreeEnergy`, `σ = rwMobility`) with `ρ₁ ≠ ρ₂` (`ρ₁, ρ₂ > 0`), the extra drift term
`∂_x(σ(ρ) f''(ρ*) ∂_x ρ*)` in `\label{excitatory}` is strictly non-zero on `(0, 1)` for every
spatially constant positive test density `ρ ≡ c > 0`. -/
theorem zrpExcitatoryDrift_rw_ne_zero {ρ₁ ρ₂ c x : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hne : ρ₁ ≠ ρ₂) (hc : 0 < c) (hx : x ∈ Ioo (0 : ℝ) 1) :
    let ρStar : ℝ → ℝ := fun y ↦ (1 - y) * ρ₁ + y * ρ₂
    deriv (fun y ↦ rwMobility c * deriv (deriv rwFreeEnergy) (ρStar y) * deriv ρStar y) x =
      -2 * c * (ρ₂ - ρ₁) ^ 2 / (ρStar x) ^ 2 ∧
    deriv (fun y ↦ rwMobility c * deriv (deriv rwFreeEnergy) (ρStar y) * deriv ρStar y) x ≠ 0 := by
  intro ρStar
  have hpos : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < ρStar y := fun y hy ↦ by
    dsimp [ρStar]; nlinarith [hy.1, hy.2]
  have hd_S : ∀ y : ℝ, HasDerivAt ρStar (ρ₂ - ρ₁) y := fun y ↦
    (((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).mul_const ρ₁).add
      ((hasDerivAt_id y).mul_const ρ₂)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hev : (fun y ↦ rwMobility c * deriv (deriv rwFreeEnergy) (ρStar y) * deriv ρStar y) =ᶠ[𝓝 x]
      fun y ↦ (2 * c * (ρ₂ - ρ₁)) * (ρStar y)⁻¹ := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [rwMobility_apply, deriv_deriv_rwFreeEnergy (hpos y hy).ne', (hd_S y).deriv]; ring
  have hd_inv : HasDerivAt (fun y ↦ (2 * c * (ρ₂ - ρ₁)) * (ρStar y)⁻¹)
      (-2 * c * (ρ₂ - ρ₁) ^ 2 / (ρStar x) ^ 2) x :=
    ((((hd_S x).inv (hpos x hx).ne').const_mul (2 * c * (ρ₂ - ρ₁))).congr_deriv
      (by have hne0 : ρStar x ≠ 0 := (hpos x hx).ne'; field_simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hval :
      deriv (fun y ↦ rwMobility c * deriv (deriv rwFreeEnergy) (ρStar y) * deriv ρStar y) x =
        -2 * c * (ρ₂ - ρ₁) ^ 2 / (ρStar x) ^ 2 := (hd_inv.congr_of_eventuallyEq hev).deriv
  refine ⟨hval, ?_⟩
  rw [hval]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc.ne')
    (pow_ne_zero 2 (sub_ne_zero.mpr hne.symm))) (pow_ne_zero 2 (hpos x hx).ne')

end

end Papers.arxiv_2505_15618
