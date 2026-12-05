module

/-
Source paper attribution (adapted work):
Ruslan R. Boyko, "On Non-Uniqueness of Solutions to Degenerate Parabolic Equations in the Context
of Option Pricing in the Heston Model", arXiv:2511.11288 (v1), https://arxiv.org/abs/2511.11288.
Copyright (c) 2025 Ruslan R. Boyko, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties; see Section 5
of CC BY 4.0 for the disclaimer of warranties). This Lean 4 file is an AI-generated formalization
adapted from the source preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2511_11288.FicheraBoundary
public import PaperLib.Analysis.PDE.DegenerateParabolic.TacklindUniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Log-Spot Reduction and Generalized Tikhonov–Täcklind Growth Class

This module formalizes Subsections 3.1 and 3.2 of Ruslan R. Boyko, *On Non-Uniqueness of
Solutions to Degenerate Parabolic Equations in the Context of Option Pricing in the Heston Model*
(`arXiv:2511.11288v1`):

* **Subsection 3.1 — Logarithmic spot transformation `x = ln S` and coefficient bounds
  (`\eqref{HestonX}`, lines 206–224)**:
  substituting `x = Real.log S` transforms the Heston and Heston–Loewenstein–Willard (HLW) pricing
  operators into `hestonLogSpotOp` and `hlwLogSpotOp`, removing the degeneracy at `S = 0` and
  yielding diffusion coefficients bounded by `C₁ v` and drift coefficients bounded by `C₂ (v + 1)`
  (`hestonLogSpotMatrix_quadraticForm_le`, `hestonLogSpotDrift_entry_le`).
* **Subsections 3.1 & 3.2 — Generalized Tikhonov–Täcklind growth class `\eqref{V}` as
  `S → +∞`, `v → +∞`, and `S → 0⁺` (lines 225–233)**:
  `HasHestonTacklindGrowthOn V T h` encodes Boyko's log-radial growth bound
  `|V(S, v, t)| ≤ C(v₀) exp(ln √(ln² S + v²) · h(ln √(ln² S + v²)))` on each half-slab
  `v ≥ v₀ > 0`, `S > 0`, `t ∈ [0, T]`, together with boundedness on `√(ln² S + v²) ≤ R₀(v₀)`.
  Invariance of `√(ln² S + v²)` under `S ↦ S⁻¹` (`logSpotRadial_inv_spot`) simultaneously governs
  `S → +∞` (`x → +∞`) and `S → 0⁺` (`x → -∞`), and pulling back along `(x, v) = (ln S, v)`
  embeds `HasHestonTacklindGrowthOn V T h` into the away-from-boundary `HasLogRadialTacklindGrowth`
  condition of `eq_of_parabolicOp_eq_of_linear_growth_halfspace_away`.

## Main declarations

* `Papers.arxiv_2511_11288.hestonLogSpotOp`, `Papers.arxiv_2511_11288.hlwLogSpotOp`,
  `Papers.arxiv_2511_11288.hestonPricingOp_comp_log`,
  `Papers.arxiv_2511_11288.hlwPricingOp_comp_log`,
  `Papers.arxiv_2511_11288.hestonLogSpotOp_comp_exp`: log-spot coordinate operators and PDE
  change-of-variables identities (`\eqref{HestonX}`).
* `Papers.arxiv_2511_11288.hestonLogSpotMatrix`, `Papers.arxiv_2511_11288.hestonLogSpotDrift`,
  `Papers.arxiv_2511_11288.hestonLogSpotReaction`,
  `Papers.arxiv_2511_11288.hestonLogSpotMatrix_posSemidef`,
  `Papers.arxiv_2511_11288.hestonLogSpotMatrix_quadraticForm_le`,
  `Papers.arxiv_2511_11288.hestonLogSpotMatrix_entry_le`,
  `Papers.arxiv_2511_11288.hestonLogSpotDrift_entry_le`,
  `Papers.arxiv_2511_11288.parabolicOp_hestonLogSpot_eq`: 2D forward parabolic formulation in
  `τ = T - t` and `(x, v) = (ln S, v)` with Boyko's quadratic/linear coefficient estimates.
* `Papers.arxiv_2511_11288.HasHestonTacklindGrowthOn`,
  `Papers.arxiv_2511_11288.logSpotRadial_inv_spot`,
  `Papers.arxiv_2511_11288.HasHestonTacklindGrowthOn.to_hasLogRadialTacklindGrowth_away`:
  generalized Tikhonov–Täcklind growth class `\eqref{V}` as `S → +∞`, `v → +∞`, and `S → 0⁺`.

## Source correspondence

* Subsection 3.1, `\eqref{HestonX}`, coefficient estimates, and `\eqref{V}` (lines 206–228) —
  `hestonLogSpotOp`, `hlwLogSpotOp`, `hestonPricingOp_comp_log`, `hlwPricingOp_comp_log`,
  `hestonLogSpotOp_comp_exp`, `hestonLogSpotMatrix`, `hestonLogSpotDrift`,
  `hestonLogSpotMatrix_posSemidef`, `hestonLogSpotMatrix_quadraticForm_le`,
  `hestonLogSpotMatrix_entry_le`, `hestonLogSpotDrift_entry_le`, `parabolicOp_hestonLogSpot_eq`,
  `HasHestonTacklindGrowthOn`.
* Subsection 3.2, `S → 0` equivalence (lines 229–233) — `logSpotRadial_inv_spot`,
  `HasHestonTacklindGrowthOn.to_hasLogRadialTacklindGrowth_away`.
-/

public section

noncomputable section

open Filter Set Real Matrix PaperLib.DegenerateParabolic
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2511_11288

/-! ### Part 1: Log-Spot Differential Operators (`x = ln S`) -/

section LogSpotOperators

/-- General Heston option pricing differential operator in logarithmic spot coordinates
`(x, v, t)` (`x = ln S`):
`(v / 2) W_{xx} + ρ σ v W_{xv} + (v σ² / 2) W_{vv} + (r - q - v / 2) W_x`
`+ (κ (θ - v) - lam v) W_v - r W + W_t`. -/
def hestonLogSpotOp (r q κ θ σ ρ lam : ℝ) (W : ℝ → ℝ → ℝ → ℝ) (x v t : ℝ) : ℝ :=
  v / 2 * deriv (deriv (fun z ↦ W z v t)) x +
    ρ * σ * v * deriv (fun z ↦ deriv (fun w ↦ W z w t) v) x +
    v * σ ^ 2 / 2 * deriv (deriv (fun w ↦ W x w t)) v +
    (r - q - v / 2) * deriv (fun z ↦ W z v t) x +
    (κ * (θ - v) - lam * v) * deriv (fun w ↦ W x w t) v -
    r * W x v t +
    deriv (fun τ ↦ W x v τ) t

/-- Heston–Loewenstein–Willard option pricing differential operator `\eqref{HestonX}` in
logarithmic spot coordinates `(x, v, t)`:
`(v / 2) W_{xx} + σ v W_{xv} + (v σ² / 2) W_{vv} + (r - v / 2) W_x + σ² W_v - r W + W_t`. -/
def hlwLogSpotOp (σ r : ℝ) (W : ℝ → ℝ → ℝ → ℝ) (x v t : ℝ) : ℝ :=
  v / 2 * deriv (deriv (fun z ↦ W z v t)) x +
    σ * v * deriv (fun z ↦ deriv (fun w ↦ W z w t) v) x +
    v * σ ^ 2 / 2 * deriv (deriv (fun w ↦ W x w t)) v +
    (r - v / 2) * deriv (fun z ↦ W z v t) x +
    σ ^ 2 * deriv (fun w ↦ W x w t) v -
    r * W x v t +
    deriv (fun τ ↦ W x v τ) t

/-- Parameter specialization realizing `hlwLogSpotOp σ r` as `hestonLogSpotOp` with `q = 0`,
`κ = 1`, `θ = σ ^ 2`, `ρ = 1`, and `lam = -1`. -/
theorem hlwLogSpotOp_eq_hestonLogSpotOp (σ r : ℝ) (W : ℝ → ℝ → ℝ → ℝ) (x v t : ℝ) :
    hlwLogSpotOp σ r W x v t = hestonLogSpotOp r 0 1 (σ ^ 2) σ 1 (-1) W x v t := by
  simp only [hlwLogSpotOp, hestonLogSpotOp]
  ring

private lemma deriv_comp_log_at {g : ℝ → ℝ} {S : ℝ}
    (hS : 0 < S) (hg : DifferentiableAt ℝ g (Real.log S)) :
    deriv (fun s ↦ g (Real.log s)) S = deriv g (Real.log S) * S⁻¹ :=
  (hg.hasDerivAt.comp S (Real.hasDerivAt_log hS.ne')).deriv

private lemma deriv_deriv_comp_log_at {g : ℝ → ℝ} {S : ℝ}
    (hS : 0 < S) (hg : ContDiffAt ℝ 2 g (Real.log S)) :
    deriv (deriv (fun s ↦ g (Real.log s))) S =
      deriv (deriv g) (Real.log S) * (S ^ 2)⁻¹ - deriv g (Real.log S) * (S ^ 2)⁻¹ := by
  have hlog_cont : ContinuousAt Real.log S := Real.continuousAt_log hS.ne'
  have hg_ev : ∀ᶠ z in 𝓝 (Real.log S), DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp)
  have hd1_ev : deriv (fun s ↦ g (Real.log s)) =ᶠ[𝓝 S]
      fun s ↦ deriv g (Real.log s) * s⁻¹ := by
    filter_upwards [Ioi_mem_nhds hS, hlog_cont.eventually hg_ev] with s hs hgs
    exact deriv_comp_log_at hs hgs
  have hdg_diff : DifferentiableAt ℝ (deriv g) (Real.log S) :=
    (hg.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd_prod : HasDerivAt (fun s ↦ deriv g (Real.log s) * s⁻¹)
      ((deriv (deriv g) (Real.log S) * S⁻¹) * S⁻¹ +
        deriv g (Real.log S) * (-(S ^ 2)⁻¹)) S :=
    (hdg_diff.hasDerivAt.comp S (Real.hasDerivAt_log hS.ne')).mul (hasDerivAt_inv hS.ne')
  rw [hd1_ev.deriv_eq, hd_prod.deriv]
  have hS_ne : S ≠ 0 := hS.ne'
  field_simp
  ring

/-- Log-spot chain-rule identity for the general Heston pricing operator (`S > 0`):
setting `V(S, v, t) = W(Real.log S, v, t)` identifies `hestonPricingOp r q κ θ σ ρ lam V S v t`
with `hestonLogSpotOp r q κ θ σ ρ lam W (Real.log S) v t`. -/
theorem hestonPricingOp_comp_log (r q κ θ σ ρ lam : ℝ)
    {W : ℝ → ℝ → ℝ → ℝ} {S v t : ℝ} (hS : 0 < S)
    (hW_xv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ W p.1 p.2 t) (Real.log S, v)) :
    hestonPricingOp r q κ θ σ ρ lam (fun s w τ ↦ W (Real.log s) w τ) S v t =
      hestonLogSpotOp r q κ θ σ ρ lam W (Real.log S) v t := by
  have hemb_x : ContDiffAt ℝ 2 (fun z : ℝ ↦ (z, v)) (Real.log S) :=
    contDiffAt_id.prodMk contDiffAt_const
  have hWx : ContDiffAt ℝ 2 (fun z ↦ W z v t) (Real.log S) :=
    ContDiffAt.comp (g := fun p : ℝ × ℝ ↦ W p.1 p.2 t) (Real.log S) hW_xv hemb_x
  have hdS1 : deriv (fun s ↦ W (Real.log s) v t) S =
      deriv (fun z ↦ W z v t) (Real.log S) * S⁻¹ :=
    deriv_comp_log_at hS (hWx.differentiableAt (by simp))
  have hdS2 : deriv (deriv (fun s ↦ W (Real.log s) v t)) S =
      deriv (deriv (fun z ↦ W z v t)) (Real.log S) * (S ^ 2)⁻¹ -
        deriv (fun z ↦ W z v t) (Real.log S) * (S ^ 2)⁻¹ :=
    deriv_deriv_comp_log_at hS hWx
  let hv_fn : ℝ → ℝ := fun z ↦ deriv (fun w ↦ W z w t) v
  have hhv_diff : DifferentiableAt ℝ hv_fn (Real.log S) := by
    have hlog_cont : ContinuousAt (fun z : ℝ ↦ (z, v)) (Real.log S) :=
      continuousAt_id.prodMk continuousAt_const
    have hW_ev : ∀ᶠ z in 𝓝 (Real.log S), DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ W p.1 p.2 t) (z, v) :=
      hlog_cont.eventually
        ((hW_xv.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp))
    have hhv_ev : hv_fn =ᶠ[𝓝 (Real.log S)]
        fun z ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ W p.1 p.2 t) (z, v) (0, 1) := by
      filter_upwards [hW_ev] with z hz
      have hemb : HasDerivAt (fun w' : ℝ ↦ (z, w')) (0, 1) v :=
        (hasDerivAt_const v z).prodMk (hasDerivAt_id v)
      exact (hz.hasFDerivAt.comp_hasDerivAt v hemb).deriv
    let df1 : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ W q.1 q.2 t) p (0, 1)
    have hdf1 : DifferentiableAt ℝ df1 (Real.log S, v) :=
      (hW_xv.hasFDerivAt_fderiv_apply le_rfl (0, 1)).differentiableAt
    have hcomp : DifferentiableAt ℝ (fun z ↦ df1 (z, v)) (Real.log S) :=
      DifferentiableAt.comp (g := df1) (Real.log S) hdf1
        (differentiableAt_id.prodMk (differentiableAt_const v))
    exact hcomp.congr_of_eventuallyEq hhv_ev
  have hdSv : deriv (fun s ↦ deriv (fun w ↦ W (Real.log s) w t) v) S =
      deriv hv_fn (Real.log S) * S⁻¹ :=
    deriv_comp_log_at hS hhv_diff
  rw [hestonPricingOp_def, hestonLogSpotOp, hdS1, hdS2, hdSv]
  have hS_ne : S ≠ 0 := hS.ne'
  dsimp only [hv_fn]
  field_simp
  ring

/-- Log-spot chain-rule identity `\eqref{HestonX}` for the HLW pricing operator (`S > 0`). -/
theorem hlwPricingOp_comp_log (σ r : ℝ) {W : ℝ → ℝ → ℝ → ℝ} {S v t : ℝ} (hS : 0 < S)
    (hW_xv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ W p.1 p.2 t) (Real.log S, v)) :
    hlwPricingOp σ r (fun s w τ ↦ W (Real.log s) w τ) S v t =
      hlwLogSpotOp σ r W (Real.log S) v t := by
  rw [hlwPricingOp_eq_hestonPricingOp, hlwLogSpotOp_eq_hestonLogSpotOp]
  exact hestonPricingOp_comp_log r 0 1 (σ ^ 2) σ 1 (-1) hS hW_xv

/-- Forward exponential pull-back identity: for `W(x, v, t) = V(Real.exp x, v, t)`,
`hestonLogSpotOp r q κ θ σ ρ lam W x v t` equals
`hestonPricingOp r q κ θ σ ρ lam V (Real.exp x) v t`. -/
theorem hestonLogSpotOp_comp_exp (r q κ θ σ ρ lam : ℝ)
    {V : ℝ → ℝ → ℝ → ℝ} {x v t : ℝ}
    (hV_sv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V p.1 p.2 t) (Real.exp x, v)) :
    hestonLogSpotOp r q κ θ σ ρ lam (fun z w τ ↦ V (Real.exp z) w τ) x v t =
      hestonPricingOp r q κ θ σ ρ lam V (Real.exp x) v t := by
  let W : ℝ → ℝ → ℝ → ℝ := fun z w τ ↦ V (Real.exp z) w τ
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hW_xv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ W p.1 p.2 t) (Real.log (Real.exp x), v) := by
    rw [Real.log_exp]
    exact hV_sv.comp (x, v)
      ((Real.contDiff_exp.contDiffAt.comp (x, v) contDiffAt_fst).prodMk contDiffAt_snd)
  have hbridge := hestonPricingOp_comp_log r q κ θ σ ρ lam (W := W) hexp_pos hW_xv
  rw [Real.log_exp] at hbridge
  have hS1_eq : deriv (fun s ↦ W (Real.log s) v t) (Real.exp x) =
      deriv (fun s ↦ V s v t) (Real.exp x) := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hexp_pos] with s hs
    dsimp only [W]; rw [Real.exp_log hs]
  have hS2_eq : deriv (deriv (fun s ↦ W (Real.log s) v t)) (Real.exp x) =
      deriv (deriv (fun s ↦ V s v t)) (Real.exp x) := by
    have hd1 : deriv (fun s ↦ W (Real.log s) v t) =ᶠ[𝓝 (Real.exp x)]
        fun s ↦ deriv (fun s' ↦ V s' v t) s := by
      filter_upwards [Ioi_mem_nhds hexp_pos] with s hs
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioi_mem_nhds hs] with s' hs'
      dsimp only [W]; rw [Real.exp_log hs']
    exact hd1.deriv_eq
  have hSv_eq : deriv (fun s ↦ deriv (fun w ↦ W (Real.log s) w t) v) (Real.exp x) =
      deriv (fun s ↦ deriv (fun w ↦ V s w t) v) (Real.exp x) := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hexp_pos] with s hs
    have hw_eq : (fun w ↦ W (Real.log s) w t) = fun w ↦ V s w t :=
      funext fun w ↦ by dsimp only [W]; rw [Real.exp_log hs]
    rw [hw_eq]
  have hv_fn_eq : (fun w ↦ W (Real.log (Real.exp x)) w t) = fun w ↦ V (Real.exp x) w t :=
    funext fun w ↦ by dsimp only [W]; rw [Real.log_exp]
  have hW_eval : W (Real.log (Real.exp x)) v t = V (Real.exp x) v t := by
    dsimp only [W]; rw [Real.log_exp]
  have hWt_eq : deriv (fun τ ↦ W (Real.log (Real.exp x)) v τ) t =
      deriv (fun τ ↦ V (Real.exp x) v τ) t := by
    have ht_fn : (fun τ ↦ W (Real.log (Real.exp x)) v τ) = fun τ ↦ V (Real.exp x) v τ :=
      funext fun τ ↦ by dsimp only [W]; rw [Real.log_exp]
    rw [ht_fn]
  rw [← hbridge, hestonPricingOp_def, hestonPricingOp_def, hS1_eq, hS2_eq, hSv_eq, hv_fn_eq,
    hW_eval, hWt_eq]

end LogSpotOperators

/-! ### Part 2: 2D Forward Parabolic Coefficients and Estimates -/

section LogSpotParabolic

/-- `2 × 2` principal diffusion matrix of the log-spot Heston operator on
`EuclideanSpace ℝ (Fin 2)` (`p = (x, v)`):
`[[v / 2, ρ σ v / 2], [ρ σ v / 2, v σ² / 2]]`. -/
def hestonLogSpotMatrix (σ ρ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then p 1 / 2
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then ρ * σ * p 1 / 2
    else p 1 * σ ^ 2 / 2

@[simp]
theorem hestonLogSpotMatrix_zero_zero (σ ρ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hestonLogSpotMatrix σ ρ p 0 0 = p 1 / 2 := by
  simp [hestonLogSpotMatrix]

@[simp]
theorem hestonLogSpotMatrix_zero_one (σ ρ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hestonLogSpotMatrix σ ρ p 0 1 = ρ * σ * p 1 / 2 := by
  simp [hestonLogSpotMatrix]

@[simp]
theorem hestonLogSpotMatrix_one_zero (σ ρ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hestonLogSpotMatrix σ ρ p 1 0 = ρ * σ * p 1 / 2 := by
  simp [hestonLogSpotMatrix]

@[simp]
theorem hestonLogSpotMatrix_one_one (σ ρ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hestonLogSpotMatrix σ ρ p 1 1 = p 1 * σ ^ 2 / 2 := by
  simp [hestonLogSpotMatrix]

/-- First-order drift field `(r - q - v / 2, κ (θ - v) - lam v)` of the log-spot Heston operator
on `EuclideanSpace ℝ (Fin 2)`. -/
def hestonLogSpotDrift (r q κ θ lam : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r - q - p 1 / 2, κ * (θ - p 1) - lam * p 1]

@[simp]
theorem hestonLogSpotDrift_apply_zero (r q κ θ lam : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hestonLogSpotDrift r q κ θ lam p 0 = r - q - p 1 / 2 := by
  rfl

@[simp]
theorem hestonLogSpotDrift_apply_one (r q κ θ lam : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hestonLogSpotDrift r q κ θ lam p 1 = κ * (θ - p 1) - lam * p 1 := by
  rfl

/-- Constant zeroth-order reaction term `p ↦ -r` of the log-spot Heston operator. -/
def hestonLogSpotReaction (r : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ ↦ -r

@[simp]
theorem hestonLogSpotReaction_apply (r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hestonLogSpotReaction r p = -r := by
  rfl

/-- Completed-square formula for the quadratic form of `hestonLogSpotMatrix σ ρ p`:
`⟨A(p) ξ, ξ⟩ = (v / 2) ((ξ₀ + ρ σ ξ₁)² + (1 - ρ²) σ² ξ₁²)`. -/
theorem hestonLogSpotMatrix_toQuadraticForm_eq
    (σ ρ : ℝ) (p ξ : EuclideanSpace ℝ (Fin 2)) :
    (hestonLogSpotMatrix σ ρ p).toQuadraticForm' ξ =
      p 1 / 2 * ((ξ 0 + ρ * σ * ξ 1) ^ 2 + (1 - ρ ^ 2) * σ ^ 2 * ξ 1 ^ 2) := by
  simp only [toQuadraticForm'_apply, dotProduct, mulVec, Fin.sum_univ_two,
    hestonLogSpotMatrix_zero_zero, hestonLogSpotMatrix_zero_one,
    hestonLogSpotMatrix_one_zero, hestonLogSpotMatrix_one_one]
  ring

/-- Nonnegativity of `hestonLogSpotMatrix σ ρ p` when `0 ≤ p 1` (`v ≥ 0`) and `|ρ| ≤ 1`. -/
theorem hestonLogSpotMatrix_posSemidef
    {σ ρ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hv : 0 ≤ p 1) (hρ : |ρ| ≤ 1) (ξ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ (hestonLogSpotMatrix σ ρ p).toQuadraticForm' ξ := by
  have hρ2 : 0 ≤ 1 - ρ ^ 2 := by
    rcases abs_le.mp hρ with ⟨hlo, hhi⟩
    nlinarith
  rw [hestonLogSpotMatrix_toQuadraticForm_eq]
  positivity

/-- Linear-in-`v` upper bound `⟨A(p) ξ, ξ⟩ ≤ (1 + σ²) v ‖ξ‖²` (matching Boyko's `≤ C₁ v` for
`|ξ| = 1` on line 212 of `arXiv:2511.11288v1`). -/
theorem hestonLogSpotMatrix_quadraticForm_le
    {σ ρ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hv : 0 ≤ p 1) (hρ : |ρ| ≤ 1) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (hestonLogSpotMatrix σ ρ p).toQuadraticForm' ξ ≤ (1 + σ ^ 2) * p 1 * ‖ξ‖ ^ 2 := by
  have hnorm : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hρ2 : ρ ^ 2 ≤ 1 := by
    rcases abs_le.mp hρ with ⟨hlo, hhi⟩
    nlinarith
  have hcs : (ξ 0 + ρ * σ * ξ 1) ^ 2 + (1 - ρ ^ 2) * σ ^ 2 * ξ 1 ^ 2 ≤
      2 * (1 + σ ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
    have h1 : (ξ 0 + ρ * σ * ξ 1) ^ 2 ≤ 2 * ξ 0 ^ 2 + 2 * (ρ * σ * ξ 1) ^ 2 := by
      nlinarith [sq_nonneg (ξ 0 - ρ * σ * ξ 1)]
    have h2 : (ρ * σ * ξ 1) ^ 2 + (1 - ρ ^ 2) * σ ^ 2 * ξ 1 ^ 2 = σ ^ 2 * ξ 1 ^ 2 := by ring
    have hnn : 0 ≤ (1 - ρ ^ 2) * σ ^ 2 * ξ 1 ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 hρ2) (sq_nonneg σ)) (sq_nonneg (ξ 1))
    have h3 : (ξ 0 + ρ * σ * ξ 1) ^ 2 + (1 - ρ ^ 2) * σ ^ 2 * ξ 1 ^ 2 ≤
        2 * (ξ 0 ^ 2 + σ ^ 2 * ξ 1 ^ 2) := by linarith
    have h4 : 0 ≤ σ ^ 2 * ξ 0 ^ 2 := mul_nonneg (sq_nonneg σ) (sq_nonneg (ξ 0))
    have h5 : 2 * (ξ 0 ^ 2 + σ ^ 2 * ξ 1 ^ 2) ≤ 2 * (1 + σ ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
      have h6 : 0 ≤ σ ^ 2 * ξ 0 ^ 2 + ξ 1 ^ 2 := by positivity
      calc 2 * (ξ 0 ^ 2 + σ ^ 2 * ξ 1 ^ 2)
          ≤ 2 * (ξ 0 ^ 2 + σ ^ 2 * ξ 1 ^ 2) + 2 * (σ ^ 2 * ξ 0 ^ 2 + ξ 1 ^ 2) := by linarith
        _ = 2 * (1 + σ ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2) := by ring
    exact h3.trans h5
  rw [hestonLogSpotMatrix_toQuadraticForm_eq, hnorm]
  nlinarith

/-- Quadratic spatial growth bound `|a_{ij}(p)| ≤ ((1 + |σ|)² / 2) (‖p‖² + 1)` on `0 ≤ p 1` and
`|ρ| ≤ 1`. -/
theorem hestonLogSpotMatrix_entry_le
    {σ ρ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hv : 0 ≤ p 1) (hρ : |ρ| ≤ 1) (i j : Fin 2) :
    |hestonLogSpotMatrix σ ρ p i j| ≤ ((1 + |σ|) ^ 2 / 2) * (‖p‖ ^ 2 + 1) := by
  have hp1_norm : |p 1| ≤ ‖p‖ := by
    rw [← Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_sqrt ?_
    simp [Real.norm_eq_abs, sq_abs, sq_nonneg]
  have hp1_le : p 1 ≤ ‖p‖ ^ 2 + 1 := by
    have habs : p 1 ≤ |p 1| := le_abs_self (p 1)
    nlinarith [sq_nonneg (‖p‖ - 1)]
  have h1σ : 1 ≤ (1 + |σ|) ^ 2 := by nlinarith [abs_nonneg σ]
  have hσ2 : |σ| ^ 2 ≤ (1 + |σ|) ^ 2 := by nlinarith [abs_nonneg σ]
  have hρσ : |ρ| * |σ| ≤ (1 + |σ|) ^ 2 := by nlinarith [abs_nonneg σ, abs_nonneg ρ]
  match i, j with
  | 0, 0 =>
    simp only [hestonLogSpotMatrix_zero_zero, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
      abs_of_nonneg hv]
    calc p 1 / 2 ≤ (‖p‖ ^ 2 + 1) / 2 := by linarith
      _ ≤ ((1 + |σ|) ^ 2 / 2) * (‖p‖ ^ 2 + 1) := by
          nlinarith [h1σ, sq_nonneg ‖p‖]
  | 0, 1 =>
    simp only [hestonLogSpotMatrix_zero_one, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
      abs_mul, abs_of_nonneg hv]
    nlinarith [mul_nonneg (abs_nonneg ρ) (abs_nonneg σ)]
  | 1, 0 =>
    simp only [hestonLogSpotMatrix_one_zero, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
      abs_mul, abs_of_nonneg hv]
    nlinarith [mul_nonneg (abs_nonneg ρ) (abs_nonneg σ)]
  | 1, 1 =>
    simp only [hestonLogSpotMatrix_one_one, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
      abs_mul, abs_of_nonneg hv, abs_sq]
    calc p 1 * σ ^ 2 / 2 = p 1 * |σ| ^ 2 / 2 := by rw [sq_abs]
      _ ≤ ((‖p‖ ^ 2 + 1) * (1 + |σ|) ^ 2) / 2 := by gcongr
      _ = ((1 + |σ|) ^ 2 / 2) * (‖p‖ ^ 2 + 1) := by ring

/-- Linear spatial growth bound `|b_i(p)| ≤ (|r - q| + |κ * θ| + |κ + lam| + 1) (‖p‖ + 1)`
(matching Boyko's drift bound on line 213 of `arXiv:2511.11288v1`). -/
theorem hestonLogSpotDrift_entry_le
    (r q κ θ lam : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |hestonLogSpotDrift r q κ θ lam p i| ≤
      (|r - q| + |κ * θ| + |κ + lam| + 1) * (‖p‖ + 1) := by
  have hp1_norm : |p 1| ≤ ‖p‖ := by
    rw [← Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_sqrt ?_
    simp [Real.norm_eq_abs, sq_abs, sq_nonneg]
  match i with
  | 0 =>
    simp only [hestonLogSpotDrift_apply_zero]
    calc |r - q - p 1 / 2|
        ≤ |r - q| + |p 1 / 2| := abs_sub _ _
      _ = |r - q| + |p 1| / 2 := by rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      _ ≤ |r - q| + ‖p‖ := by linarith [norm_nonneg p]
      _ ≤ (|r - q| + |κ * θ| + |κ + lam| + 1) * (‖p‖ + 1) := by
          nlinarith [abs_nonneg (r - q), abs_nonneg (κ * θ), abs_nonneg (κ + lam), norm_nonneg p]
  | 1 =>
    simp only [hestonLogSpotDrift_apply_one]
    have hid : κ * (θ - p 1) - lam * p 1 = κ * θ - (κ + lam) * p 1 := by ring
    rw [hid]
    calc |κ * θ - (κ + lam) * p 1|
        ≤ |κ * θ| + |(κ + lam) * p 1| := abs_sub _ _
      _ = |κ * θ| + |κ + lam| * |p 1| := by rw [abs_mul (κ + lam) (p 1)]
      _ ≤ |κ * θ| + |κ + lam| * ‖p‖ := by gcongr
      _ ≤ (|r - q| + |κ * θ| + |κ + lam| + 1) * (‖p‖ + 1) := by
          nlinarith [abs_nonneg (r - q), abs_nonneg (κ * θ), abs_nonneg (κ + lam), norm_nonneg p]

/-- Bridge between the 2D forward parabolic operator `parabolicOp` in `(τ, p)` (`τ = T - t`,
`p = (x, v)`) and the general Heston pricing operator `hestonPricingOp` in `(S, v, t)`
(`S = Real.exp x`). -/
theorem parabolicOp_hestonLogSpot_eq
    (r q κ θ σ ρ lam T : ℝ) {V : ℝ → ℝ → ℝ → ℝ} {τ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hV_sv : ContDiffAt ℝ 2 (fun q' : ℝ × ℝ ↦ V q'.1 q'.2 (T - τ)) (Real.exp (p 0), p 1))
    (hV_t : DifferentiableAt ℝ (fun s ↦ V (Real.exp (p 0)) (p 1) s) (T - τ)) :
    parabolicOp (fun _ ↦ hestonLogSpotMatrix σ ρ)
        (fun _ ↦ hestonLogSpotDrift r q κ θ lam)
        (fun _ ↦ hestonLogSpotReaction r)
        (fun s q' ↦ V (Real.exp (q' 0)) (q' 1) (T - s)) τ p =
      -hestonPricingOp r q κ θ σ ρ lam V (Real.exp (p 0)) (p 1) (T - τ) := by
  let W : ℝ → ℝ → ℝ → ℝ := fun z w t ↦ V (Real.exp z) w t
  let U : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s q' ↦ W (q' 0) (q' 1) (T - s)
  have hW_xv : ContDiffAt ℝ 2 (fun q' : ℝ × ℝ ↦ W q'.1 q'.2 (T - τ)) (p 0, p 1) :=
    hV_sv.comp (p 0, p 1) ((Real.contDiff_exp.contDiffAt.comp (p 0, p 1) contDiffAt_fst).prodMk
      contDiffAt_snd)
  have hp_pair : ContDiffAt ℝ 2 (fun q' : EuclideanSpace ℝ (Fin 2) ↦ (q' 0, q' 1)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have hU_c2 : ContDiffAt ℝ 2 (U τ) p :=
    show ContDiffAt ℝ 2 ((fun q' : ℝ × ℝ ↦ W q'.1 q'.2 (T - τ)) ∘
        (fun q' : EuclideanSpace ℝ (Fin 2) ↦ (q' 0, q' 1))) p from
      hW_xv.comp p hp_pair
  have hU_diff : DifferentiableAt ℝ (U τ) p := hU_c2.differentiableAt (by simp)
  have hU_ev : ∀ᶠ q' in 𝓝 p, DifferentiableAt ℝ (U τ) q' :=
    (hU_c2.eventually (by simp)).mono fun _ hq' ↦ hq'.differentiableAt (by simp)
  have hp_eta : (WithLp.toLp 2 ![p 0, p 1] : EuclideanSpace ℝ (Fin 2)) = p := by
    ext i; fin_cases i <;> rfl
  have hU_diff' : DifferentiableAt ℝ (U τ) (WithLp.toLp 2 ![p 0, p 1]) := hp_eta ▸ hU_diff
  have hU_ev' : ∀ᶠ q' in 𝓝 (WithLp.toLp 2 ![p 0, p 1]), DifferentiableAt ℝ (U τ) q' :=
    hp_eta ▸ hU_ev
  have hemb0 : ∀ z w : ℝ, HasDerivAt
      (fun s : ℝ ↦ (WithLp.toLp 2 ![s, w] : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single 0 1) z := fun z w ↦ by
    have heq : (fun s : ℝ ↦ (WithLp.toLp 2 ![s, w] : EuclideanSpace ℝ (Fin 2))) =
        fun s ↦ s • EuclideanSpace.single 0 1 + w • EuclideanSpace.single 1 1 := by
      ext s i; fin_cases i <;> simp
    rw [heq]
    exact (((hasDerivAt_id z).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).congr_deriv
      (one_smul _ _)).add_const (w • EuclideanSpace.single 1 1)
  have hemb1 : ∀ z w : ℝ, HasDerivAt
      (fun s : ℝ ↦ (WithLp.toLp 2 ![z, s] : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single 1 1) w := fun z w ↦ by
    have heq : (fun s : ℝ ↦ (WithLp.toLp 2 ![z, s] : EuclideanSpace ℝ (Fin 2))) =
        fun s ↦ s • EuclideanSpace.single 1 1 + z • EuclideanSpace.single 0 1 := by
      ext s i; fin_cases i <;> simp
    rw [heq]
    exact (((hasDerivAt_id w).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).congr_deriv
      (one_smul _ _)).add_const (z • EuclideanSpace.single 0 1)
  have hd0 : deriv (fun z ↦ W z (p 1) (T - τ)) (p 0) =
      fderiv ℝ (U τ) p (EuclideanSpace.single 0 1) := by
    have h := (hU_diff'.hasFDerivAt.comp_hasDerivAt (p 0) (hemb0 (p 0) (p 1))).deriv
    dsimp only [Function.comp_def, U] at h
    rw [hp_eta] at h
    exact h
  have hd1 : deriv (fun w ↦ W (p 0) w (T - τ)) (p 1) =
      fderiv ℝ (U τ) p (EuclideanSpace.single 1 1) := by
    have h := (hU_diff'.hasFDerivAt.comp_hasDerivAt (p 1) (hemb1 (p 0) (p 1))).deriv
    dsimp only [Function.comp_def, U] at h
    rw [hp_eta] at h
    exact h
  have hd0_ev : deriv (fun z ↦ W z (p 1) (T - τ)) =ᶠ[𝓝 (p 0)]
      fun z ↦ fderiv ℝ (U τ) (WithLp.toLp 2 ![z, p 1]) (EuclideanSpace.single 0 1) := by
    filter_upwards [(hemb0 (p 0) (p 1)).continuousAt.eventually hU_ev'] with z huz
    have h := (huz.hasFDerivAt.comp_hasDerivAt z (hemb0 z (p 1))).deriv
    dsimp only [Function.comp_def, U] at h
    exact h
  have hd1_ev : deriv (fun w ↦ W (p 0) w (T - τ)) =ᶠ[𝓝 (p 1)]
      fun w ↦ fderiv ℝ (U τ) (WithLp.toLp 2 ![p 0, w]) (EuclideanSpace.single 1 1) := by
    filter_upwards [(hemb1 (p 0) (p 1)).continuousAt.eventually hU_ev'] with w huw
    have h := (huw.hasFDerivAt.comp_hasDerivAt w (hemb1 (p 0) w)).deriv
    dsimp only [Function.comp_def, U] at h
    exact h
  have hd01_ev : (fun z ↦ deriv (fun w ↦ W z w (T - τ)) (p 1)) =ᶠ[𝓝 (p 0)]
      fun z ↦ fderiv ℝ (U τ) (WithLp.toLp 2 ![z, p 1]) (EuclideanSpace.single 1 1) := by
    filter_upwards [(hemb0 (p 0) (p 1)).continuousAt.eventually hU_ev'] with z huz
    have h := (huz.hasFDerivAt.comp_hasDerivAt (p 1) (hemb1 z (p 1))).deriv
    dsimp only [Function.comp_def, U] at h
    exact h
  have hd00 : deriv (deriv (fun z ↦ W z (p 1) (T - τ))) (p 0) =
      fderiv ℝ (fderiv ℝ (U τ)) p (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) := by
    rw [hd0_ev.deriv_eq]
    have hfd := hU_c2.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single 0 1)
    rw [← hp_eta] at hfd
    have h := (hfd.comp_hasDerivAt (p 0) (hemb0 (p 0) (p 1))).deriv
    simp only [Function.comp_def, hp_eta] at h
    exact h
  have hd11 : deriv (deriv (fun w ↦ W (p 0) w (T - τ))) (p 1) =
      fderiv ℝ (fderiv ℝ (U τ)) p (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
    rw [hd1_ev.deriv_eq]
    have hfd := hU_c2.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single 1 1)
    rw [← hp_eta] at hfd
    have h := (hfd.comp_hasDerivAt (p 1) (hemb1 (p 0) (p 1))).deriv
    simp only [Function.comp_def, hp_eta] at h
    exact h
  have hd01 : deriv (fun z ↦ deriv (fun w ↦ W z w (T - τ)) (p 1)) (p 0) =
      fderiv ℝ (fderiv ℝ (U τ)) p (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
    rw [hd01_ev.deriv_eq]
    have hfd := hU_c2.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single 1 1)
    rw [← hp_eta] at hfd
    have h := (hfd.comp_hasDerivAt (p 0) (hemb0 (p 0) (p 1))).deriv
    simp only [Function.comp_def, hp_eta] at h
    exact h
  have hd10 : fderiv ℝ (fderiv ℝ (U τ)) p (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) =
      fderiv ℝ (fderiv ℝ (U τ)) p (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) :=
    (hU_c2.isSymmSndFDerivAt (by simp)) (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
  have hdτ : deriv (fun s ↦ U s p) τ = -deriv (fun s ↦ W (p 0) (p 1) s) (T - τ) := by
    have hd_sub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) τ :=
      ((hasDerivAt_const τ T).sub (hasDerivAt_id' τ)).congr_deriv (by ring)
    have hc : HasDerivAt (fun s ↦ W (p 0) (p 1) (T - s))
        (deriv (fun s ↦ W (p 0) (p 1) s) (T - τ) * (-1)) τ :=
      hV_t.hasDerivAt.comp τ hd_sub
    rw [hc.deriv]
    ring
  have hb_exp : hestonLogSpotDrift r q κ θ lam p =
      (r - q - p 1 / 2) • EuclideanSpace.single 0 1 +
        (κ * (θ - p 1) - lam * p 1) • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have hb_eval : fderiv ℝ (U τ) p (hestonLogSpotDrift r q κ θ lam p) =
      (r - q - p 1 / 2) * fderiv ℝ (U τ) p (EuclideanSpace.single 0 1) +
        (κ * (θ - p 1) - lam * p 1) * fderiv ℝ (U τ) p (EuclideanSpace.single 1 1) := by
    rw [hb_exp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [← hestonLogSpotOp_comp_exp r q κ θ σ ρ lam hV_sv]
  change parabolicOp (fun _ ↦ hestonLogSpotMatrix σ ρ)
      (fun _ ↦ hestonLogSpotDrift r q κ θ lam)
      (fun _ ↦ hestonLogSpotReaction r) U τ p =
    -hestonLogSpotOp r q κ θ σ ρ lam W (p 0) (p 1) (T - τ)
  rw [parabolicOp_def, ellipticParabolicOp_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, hestonLogSpotMatrix_zero_zero, hestonLogSpotMatrix_zero_one,
    hestonLogSpotMatrix_one_zero, hestonLogSpotMatrix_one_one, hestonLogSpotReaction_apply,
    hb_eval, hd10, hdτ]
  rw [hestonLogSpotOp, hd0, hd1, hd00, hd11, hd01]
  dsimp only [U]
  ring

end LogSpotParabolic

/-! ### Part 3: Generalized Tikhonov–Täcklind Growth Class `\eqref{V}` (`S → ∞, v → ∞, S → 0`) -/

section HestonTacklindGrowth

/-- **Subsection 3.2 symmetry (`S → 0` vs. `S → +∞`)**: the log-spot/variance radial quantity
`√(ln² S + v²)` is invariant under `S ↦ S⁻¹`, so condition `\eqref{V}` governs `S → 0⁺`
(`ln S → -∞`) and `S → +∞` (`ln S → +∞`) symmetrically. -/
theorem logSpotRadial_inv_spot (S v : ℝ) :
    Real.sqrt ((Real.log S⁻¹) ^ 2 + v ^ 2) = Real.sqrt ((Real.log S) ^ 2 + v ^ 2) := by
  rw [Real.log_inv, neg_sq]

/-- Generalized Tikhonov–Täcklind growth class `\eqref{V}` away from `v = 0` on
`(0, ∞) × (0, ∞) × [0, T]` with Täcklind weight `h`: for every `v₀ > 0`, there exist `C > 0`,
`R₀ ≥ e`, and `M ≥ 0` such that on `v ≥ v₀`, `S > 0`, `t ∈ [0, T]`:
1. `|V(S, v, t)| ≤ M` on the intermediate log-ball `√(ln² S + v²) ≤ R₀`, and
2. `|V(S, v, t)| ≤ C exp(ln √(ln² S + v²) · h(ln √(ln² S + v²)))` for `√(ln² S + v²) ≥ R₀`. -/
def HasHestonTacklindGrowthOn (V : ℝ → ℝ → ℝ → ℝ) (T : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ ⦃v₀ : ℝ⦄, 0 < v₀ → ∃ C > 0, ∃ R₀ ≥ Real.exp 1, ∃ M ≥ 0,
    (∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, v₀ ≤ v →
      Real.sqrt ((Real.log S) ^ 2 + v ^ 2) ≤ R₀ → |V S v t| ≤ M) ∧
    (∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, v₀ ≤ v →
      R₀ ≤ Real.sqrt ((Real.log S) ^ 2 + v ^ 2) →
      |V S v t| ≤ C * Real.exp (Real.log (Real.sqrt ((Real.log S) ^ 2 + v ^ 2)) *
        h (Real.log (Real.sqrt ((Real.log S) ^ 2 + v ^ 2)))))

/-- Equivalence lemma unfolding `HasHestonTacklindGrowthOn`. -/
theorem hasHestonTacklindGrowthOn_iff {V : ℝ → ℝ → ℝ → ℝ} {T : ℝ} {h : ℝ → ℝ} :
    HasHestonTacklindGrowthOn V T h ↔
      ∀ ⦃v₀ : ℝ⦄, 0 < v₀ → ∃ C > 0, ∃ R₀ ≥ Real.exp 1, ∃ M ≥ 0,
        (∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, v₀ ≤ v →
          Real.sqrt ((Real.log S) ^ 2 + v ^ 2) ≤ R₀ → |V S v t| ≤ M) ∧
        (∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, v₀ ≤ v →
          R₀ ≤ Real.sqrt ((Real.log S) ^ 2 + v ^ 2) →
          |V S v t| ≤ C * Real.exp (Real.log (Real.sqrt ((Real.log S) ^ 2 + v ^ 2)) *
            h (Real.log (Real.sqrt ((Real.log S) ^ 2 + v ^ 2))))) :=
  Iff.rfl

/-- Global Tikhonov–Täcklind growth on all of `0 < v` implies `HasHestonTacklindGrowthOn`. -/
theorem HasHestonTacklindGrowthOn.of_global {V : ℝ → ℝ → ℝ → ℝ} {T : ℝ} {h : ℝ → ℝ}
    (hglob : ∃ C > 0, ∃ R₀ ≥ Real.exp 1, ∃ M ≥ 0,
      (∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        Real.sqrt ((Real.log S) ^ 2 + v ^ 2) ≤ R₀ → |V S v t| ≤ M) ∧
      (∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        R₀ ≤ Real.sqrt ((Real.log S) ^ 2 + v ^ 2) →
        |V S v t| ≤ C * Real.exp (Real.log (Real.sqrt ((Real.log S) ^ 2 + v ^ 2)) *
          h (Real.log (Real.sqrt ((Real.log S) ^ 2 + v ^ 2)))))) :
    HasHestonTacklindGrowthOn V T h := by
  intro v₀ hv₀
  obtain ⟨C, hC, R₀, hR₀, M, hM, hin, hout⟩ := hglob
  exact ⟨C, hC, R₀, hR₀, M, hM,
    fun _ ht _ hS _ hv ↦ hin ht hS (hv₀.trans_le hv),
    fun _ ht _ hS _ hv ↦ hout ht hS (hv₀.trans_le hv)⟩

/-- Pulling `V` in `HasHestonTacklindGrowthOn V T h` back along `(x, v) = (ln S, v)` and `τ = T - t`
produces a function belonging to `HasLogRadialTacklindGrowth` on each closed half-slab
`{p | v₀ ≤ p 1}` for `0 < v₀`. -/
theorem HasHestonTacklindGrowthOn.to_hasLogRadialTacklindGrowth_away
    {V : ℝ → ℝ → ℝ → ℝ} {T : ℝ} {h : ℝ → ℝ}
    (hV : HasHestonTacklindGrowthOn V T h) (hh : IsTacklindFunction h) :
    ∀ ⦃v₀ : ℝ⦄, 0 < v₀ →
      HasLogRadialTacklindGrowth
        (fun τ (p : EuclideanSpace ℝ (Fin 2)) ↦
          if v₀ ≤ p 1 then V (Real.exp (p 0)) (p 1) (T - τ) else 0)
        T h := by
  intro v₀ hv₀
  obtain ⟨C, hC, R₀, hR₀, M, hM, hV_in, hV_out⟩ := hV hv₀
  have hnorm_eq : ∀ p : EuclideanSpace ℝ (Fin 2),
      ‖p‖ = Real.sqrt ((Real.log (Real.exp (p 0))) ^ 2 + (p 1) ^ 2) := fun p ↦ by
    rw [Real.log_exp, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  refine HasLogRadialTacklindGrowth.of_asymptotic hh hC hR₀ (M := M) (fun τ hτ p hp ↦ ?_)
    (fun τ hτ p hp ↦ ?_)
  · split_ifs with hv
    · have hτT : T - τ ∈ Icc 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      exact hV_in hτT (Real.exp_pos _) hv (hnorm_eq p ▸ hp)
    · simpa using hM
  · split_ifs with hv
    · have hτT : T - τ ∈ Icc 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hres := hV_out hτT (Real.exp_pos _) hv (hnorm_eq p ▸ hp)
      rwa [← hnorm_eq p] at hres
    · rw [abs_zero]
      positivity

end HestonTacklindGrowth

end Papers.arxiv_2511_11288
