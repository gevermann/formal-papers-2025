module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyang Liu,
"Stability of parabolic equations in non-cylindrical domains", arXiv:2511.05783,
https://arxiv.org/abs/2511.05783.
Original paper copyright (c) 2025 Lingyang Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2511_05783.Definitions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Regularized Diffusion and Cylindrical Parabolic Gauge Transform

This module develops the nondegenerate spatial regularization `a_ε(ξ) = (ξ² + ε²)^{α/2}`
(`regDiff`, `cylRegDiff`) and the cylindrical drift-eliminating gauge transformation
(`gaugeFactor`, `gaugeA`, `gaugeC`, `gauge_pullback_pde`) converting the moving-boundary
regularized parabolic PDE `y_t - (a_ε y_ξ)_ξ = 0` into a uniformly parabolic 1D cylindrical
equation on `(0, 1) × (0, T)`. (The compatible smooth regularized initial profiles live in
`Papers.arxiv_2511_05783.CompatibleInitialData`.)

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2511_05783

/-! ### Regularized Diffusion and Cylindrical Gauge Transform -/

/-- The regularized diffusion coefficient `a_ε(ξ) = (ξ² + ε²)^{α / 2}`. -/
noncomputable def regDiff (α ε ξ : ℝ) : ℝ :=
  (ξ ^ 2 + ε ^ 2) ^ (α / 2)

theorem regDiff_def (α ε : ℝ) :
    regDiff α ε = fun ξ ↦ (ξ ^ 2 + ε ^ 2) ^ (α / 2) := by
  rfl

@[simp]
theorem regDiff_apply (α ε ξ : ℝ) :
    regDiff α ε ξ = (ξ ^ 2 + ε ^ 2) ^ (α / 2) := by
  rfl

private theorem sq_add_sq_pos {x r : ℝ} (hr : 0 < r) : 0 < x ^ 2 + r ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hr)

theorem regDiff_pos {α ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    0 < regDiff α ε ξ :=
  rpow_pos_of_pos (sq_add_sq_pos hε) _

theorem rpow_le_regDiff {α ε ξ : ℝ} (hα0 : 0 ≤ α) (hξ : 0 ≤ ξ) :
    ξ ^ α ≤ regDiff α ε ξ := by
  rw [regDiff_apply]
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · simp
  · have h1 : ξ ^ 2 ≤ ξ ^ 2 + ε ^ 2 := le_add_of_nonneg_right (sq_nonneg ε)
    have h2 : (ξ ^ 2) ^ (α / 2) ≤ (ξ ^ 2 + ε ^ 2) ^ (α / 2) :=
      rpow_le_rpow (sq_nonneg ξ) h1 (by positivity)
    have h3 : (ξ ^ 2) ^ (α / 2) = ξ ^ α := by
      rw [show ξ ^ (2 : ℕ) = ξ ^ (2 : ℝ) by norm_cast, ← rpow_mul hξ]
      ring_nf
    linarith

theorem contDiff_regDiff {α ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (regDiff α ε) := by
  rw [regDiff_def]
  have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ ↦ ξ ^ 2 + ε ^ 2) :=
    (contDiff_id.pow 2).add contDiff_const
  exact hbase.rpow_const_of_ne (fun ξ ↦ (sq_add_sq_pos (x := ξ) hε).ne')

theorem hasDerivAt_regDiff {α ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    HasDerivAt (regDiff α ε) (α * ξ * (ξ ^ 2 + ε ^ 2) ^ (α / 2 - 1)) ξ := by
  rw [regDiff_def]
  have h1 : HasDerivAt (fun ζ : ℝ ↦ ζ ^ 2 + ε ^ 2) (2 * ξ) ξ := by
    simpa using ((hasDerivAt_pow 2 ξ).add_const (ε ^ 2))
  have h2 := h1.rpow_const (p := α / 2) (Or.inl (sq_add_sq_pos hε).ne')
  convert h2 using 1
  ring

theorem deriv_regDiff {α ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    deriv (regDiff α ε) ξ = α * ξ * (ξ ^ 2 + ε ^ 2) ^ (α / 2 - 1) :=
  (hasDerivAt_regDiff hε ξ).deriv

theorem deriv_regDiff_nonneg {α ε ξ : ℝ} (hα0 : 0 ≤ α) (hε : 0 < ε) (hξ : 0 ≤ ξ) :
    0 ≤ deriv (regDiff α ε) ξ := by
  rw [deriv_regDiff hε]
  exact mul_nonneg (mul_nonneg hα0 hξ) (rpow_nonneg (sq_add_sq_pos hε).le _)

/-- The cylindrical regularized diffusion coefficient
`b_ε(x, t) = (x² + (ε / l(t))²)^{α / 2}`. -/
noncomputable def cylRegDiff (α L₀ k γ ε x t : ℝ) : ℝ :=
  (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (α / 2)

theorem cylRegDiff_def (α L₀ k γ ε : ℝ) :
    cylRegDiff α L₀ k γ ε = fun x t ↦ (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (α / 2) := by
  rfl

@[simp]
theorem cylRegDiff_apply (α L₀ k γ ε x t : ℝ) :
    cylRegDiff α L₀ k γ ε x t = (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (α / 2) := by
  rfl

theorem cylRegDiff_zero (α L₀ k γ ε x : ℝ) :
    cylRegDiff α L₀ k γ ε x 0 = (x ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) := by
  simp [cylRegDiff_apply]

theorem cylRegDiff_pos {α L₀ k γ ε t : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k) (hε : 0 < ε)
    (ht : 0 ≤ t) (x : ℝ) :
    0 < cylRegDiff α L₀ k γ ε x t := by
  rw [cylRegDiff_apply]
  have hr : 0 < ε / movingBoundary L₀ k γ t := div_pos hε (movingBoundary_pos hL₀ hk ht)
  exact rpow_pos_of_pos (sq_add_sq_pos hr) _

theorem regDiff_mul_movingBoundary {α L₀ k γ ε t : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k)
    (ht : 0 ≤ t) (x : ℝ) :
    regDiff α ε (movingBoundary L₀ k γ t * x) =
      (movingBoundary L₀ k γ t) ^ α * cylRegDiff α L₀ k γ ε x t := by
  have hl : 0 < movingBoundary L₀ k γ t := movingBoundary_pos hL₀ hk ht
  rw [regDiff_apply, cylRegDiff_apply]
  have hfac :
      (movingBoundary L₀ k γ t * x) ^ 2 + ε ^ 2 =
        movingBoundary L₀ k γ t ^ 2 * (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) := by
    field_simp [hl.ne']
  rw [hfac, mul_rpow (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hlpow : (movingBoundary L₀ k γ t ^ 2) ^ (α / 2) = movingBoundary L₀ k γ t ^ α := by
    rw [show movingBoundary L₀ k γ t ^ (2 : ℕ) = movingBoundary L₀ k γ t ^ (2 : ℝ) by norm_cast,
      ← rpow_mul hl.le]
    ring_nf
  rw [hlpow]

theorem hasDerivAt_cylRegDiff_space {α L₀ k γ ε t : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k)
    (hε : 0 < ε) (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun ξ ↦ cylRegDiff α L₀ k γ ε ξ t)
      (α * x * (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (α / 2 - 1)) x := by
  have hr : 0 < ε / movingBoundary L₀ k γ t := div_pos hε (movingBoundary_pos hL₀ hk ht)
  simpa [regDiff_def, cylRegDiff_apply] using hasDerivAt_regDiff (α := α) hr x

/-- The cylindrical gauge factor eliminating the first-order drift term in the cylindrical
regularized parabolic equation `u_t - q(t) x u_x - p(t) (b_ε u_x)_x = 0`. -/
noncomputable def gaugeFactor (α L₀ k γ ε x t : ℝ) : ℝ :=
  let r := ε / movingBoundary L₀ k γ t
  let p := (movingBoundary L₀ k γ t) ^ (α - 2)
  let q := k * γ / (1 + k * t)
  (x ^ 2 + r ^ 2) ^ (-α / 4) *
    Real.exp (-(q / (2 * (2 - α) * p)) * ((x ^ 2 + r ^ 2) ^ (1 - α / 2) - r ^ (2 - α)))

theorem gaugeFactor_def (α L₀ k γ ε : ℝ) :
    gaugeFactor α L₀ k γ ε = fun x t ↦
      let r := ε / movingBoundary L₀ k γ t
      let p := (movingBoundary L₀ k γ t) ^ (α - 2)
      let q := k * γ / (1 + k * t)
      (x ^ 2 + r ^ 2) ^ (-α / 4) *
        Real.exp (-(q / (2 * (2 - α) * p)) * ((x ^ 2 + r ^ 2) ^ (1 - α / 2) - r ^ (2 - α))) := by
  rfl

@[simp]
theorem gaugeFactor_apply (α L₀ k γ ε x t : ℝ) :
    gaugeFactor α L₀ k γ ε x t =
      let r := ε / movingBoundary L₀ k γ t
      let p := (movingBoundary L₀ k γ t) ^ (α - 2)
      let q := k * γ / (1 + k * t)
      (x ^ 2 + r ^ 2) ^ (-α / 4) *
        Real.exp (-(q / (2 * (2 - α) * p)) * ((x ^ 2 + r ^ 2) ^ (1 - α / 2) - r ^ (2 - α))) := by
  rfl

theorem gaugeFactor_pos {α L₀ k γ ε t : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k) (hε : 0 < ε)
    (ht : 0 ≤ t) (x : ℝ) :
    0 < gaugeFactor α L₀ k γ ε x t := by
  rw [gaugeFactor_apply]
  have hr : 0 < ε / movingBoundary L₀ k γ t := div_pos hε (movingBoundary_pos hL₀ hk ht)
  exact mul_pos (rpow_pos_of_pos (sq_add_sq_pos hr) _) (Real.exp_pos _)

theorem gaugeFactor_even (α L₀ k γ ε x t : ℝ) :
    gaugeFactor α L₀ k γ ε (-x) t = gaugeFactor α L₀ k γ ε x t := by
  simp [gaugeFactor_apply]

/-- The log-exponent `Φ(x, t)` satisfying `gaugeFactor = exp ∘ Φ` on `{1 + k t > 0}`. -/
private noncomputable def gaugeExponent (α L₀ k γ ε x t : ℝ) : ℝ :=
  (-α / 4) * Real.log (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) -
    (k * γ / (1 + k * t) / (2 * (2 - α) * movingBoundary L₀ k γ t ^ (α - 2))) *
      ((x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (1 - α / 2) -
        (ε / movingBoundary L₀ k γ t) ^ (2 - α))

private theorem gaugeFactor_eq_exp_exponent {α L₀ k γ ε x t : ℝ} (hL₀ : 0 < L₀)
    (hε : 0 < ε) (ht1 : 0 < 1 + k * t) :
    gaugeFactor α L₀ k γ ε x t = Real.exp (gaugeExponent α L₀ k γ ε x t) := by
  have hl : 0 < movingBoundary L₀ k γ t := mul_pos hL₀ (rpow_pos_of_pos ht1 γ)
  have hr : 0 < ε / movingBoundary L₀ k γ t := div_pos hε hl
  have hS : 0 < x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2 := sq_add_sq_pos hr
  rw [gaugeFactor_apply, gaugeExponent]
  dsimp only
  have h1 : (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 4) =
      Real.exp (Real.log (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) * (-α / 4)) :=
    rpow_def_of_pos hS (-α / 4)
  rw [h1, ← Real.exp_add]
  congr 1
  ring

theorem contDiff_gaugeFactor_space {α L₀ k γ ε t : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k)
    (hε : 0 < ε) (ht : 0 ≤ t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ gaugeFactor α L₀ k γ ε x t) := by
  have hr : 0 < ε / movingBoundary L₀ k γ t := div_pos hε (movingBoundary_pos hL₀ hk ht)
  have hS : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) :=
    (contDiff_id.pow 2).add contDiff_const
  have hSne : ∀ x : ℝ, x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2 ≠ 0 :=
    fun x ↦ (sq_add_sq_pos (x := x) hr).ne'
  have h1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ ↦ (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 4)) :=
    hS.rpow_const_of_ne hSne
  have h2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ ↦ (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (1 - α / 2)) :=
    hS.rpow_const_of_ne hSne
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
      Real.exp (-(k * γ / (1 + k * t) / (2 * (2 - α) * movingBoundary L₀ k γ t ^ (α - 2))) *
        ((x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (1 - α / 2) -
          (ε / movingBoundary L₀ k γ t) ^ (2 - α)))) :=
    (contDiff_const.mul (h2.sub contDiff_const)).exp
  simpa [gaugeFactor_apply] using h1.mul h3

theorem contDiff_three_gaugeFactor_space {α L₀ k γ ε t : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k)
    (hε : 0 < ε) (ht : 0 ≤ t) :
    ContDiff ℝ 3 (fun x ↦ gaugeFactor α L₀ k γ ε x t) :=
  (contDiff_gaugeFactor_space hL₀ hk hε ht).of_le (by simp)

private theorem hasDerivAt_gaugeExponent_space {α L₀ k γ ε x t : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hε : 0 < ε) (ht1 : 0 < 1 + k * t) :
    HasDerivAt (fun ξ ↦ gaugeExponent α L₀ k γ ε ξ t)
      (-α * x / (2 * (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2)) -
        (k * γ / (1 + k * t) / (2 * movingBoundary L₀ k γ t ^ (α - 2))) * x *
          (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 2)) x := by
  have hl : 0 < movingBoundary L₀ k γ t := mul_pos hL₀ (rpow_pos_of_pos ht1 γ)
  have hr : 0 < ε / movingBoundary L₀ k γ t := div_pos hε hl
  have hS : 0 < x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2 := sq_add_sq_pos hr
  have h2α : 2 - α ≠ 0 := by linarith
  have hS' : HasDerivAt (fun ξ : ℝ ↦ ξ ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const ((ε / movingBoundary L₀ k γ t) ^ 2)
  have hlog : HasDerivAt (fun ξ : ℝ ↦ (-α / 4) * Real.log
      (ξ ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2)) ((-α / 4) * (2 * x /
        (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2))) x :=
    (hS'.log hS.ne').const_mul (-α / 4)
  have hrpow := (hS'.rpow_const (p := 1 - α / 2) (Or.inl hS.ne')).sub_const
    ((ε / movingBoundary L₀ k γ t) ^ (2 - α))
  have hsub := hlog.sub (hrpow.const_mul
    (k * γ / (1 + k * t) / (2 * (2 - α) * movingBoundary L₀ k γ t ^ (α - 2))))
  have hexp : (1 : ℝ) - α / 2 - 1 = -α / 2 := by ring
  convert hsub using 1
  · ext ξ; rfl
  · rw [hexp]
    have hp : movingBoundary L₀ k γ t ^ (α - 2) ≠ 0 := (rpow_pos_of_pos hl _).ne'
    field_simp [hS.ne', h2α, hp, ht1.ne']
    ring

private theorem hasDerivAt_gaugeFactor_space {α L₀ k γ ε x t : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hε : 0 < ε) (ht1 : 0 < 1 + k * t) :
    HasDerivAt (fun ξ ↦ gaugeFactor α L₀ k γ ε ξ t)
      ((-α * x / (2 * (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2)) -
        (k * γ / (1 + k * t) / (2 * movingBoundary L₀ k γ t ^ (α - 2))) * x *
          (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 2)) *
        gaugeFactor α L₀ k γ ε x t) x := by
  have heq : (fun ξ ↦ gaugeFactor α L₀ k γ ε ξ t) =
      fun ξ ↦ Real.exp (gaugeExponent α L₀ k γ ε ξ t) :=
    funext fun ξ ↦ gaugeFactor_eq_exp_exponent hL₀ hε ht1
  have h := (hasDerivAt_gaugeExponent_space (α := α) (L₀ := L₀) (k := k) (γ := γ)
    (ε := ε) (x := x) (t := t) hα1 hL₀ hε ht1).exp
  rw [← gaugeFactor_eq_exp_exponent hL₀ hε ht1] at h
  rw [heq]
  simpa [mul_comm] using h

theorem deriv_gaugeFactor_div {α L₀ k γ ε x t : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hε : 0 < ε) (ht : 0 ≤ t) :
    deriv (fun ξ ↦ gaugeFactor α L₀ k γ ε ξ t) x / gaugeFactor α L₀ k γ ε x t =
      -(deriv (fun ξ ↦ cylRegDiff α L₀ k γ ε ξ t) x) / (2 * cylRegDiff α L₀ k γ ε x t) -
        (k * γ / (1 + k * t) / (2 * (movingBoundary L₀ k γ t) ^ (α - 2))) * x /
          cylRegDiff α L₀ k γ ε x t := by
  have ht1 : 0 < 1 + k * t := by nlinarith
  have hl : 0 < movingBoundary L₀ k γ t := movingBoundary_pos hL₀ hk ht
  have hr : 0 < ε / movingBoundary L₀ k γ t := div_pos hε hl
  have hS : 0 < x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2 := sq_add_sq_pos hr
  have hg : gaugeFactor α L₀ k γ ε x t ≠ 0 := (gaugeFactor_pos hL₀ hk hε ht x).ne'
  rw [(hasDerivAt_gaugeFactor_space (x := x) hα1 hL₀ hε ht1).deriv, mul_div_cancel_right₀ _ hg]
  rw [(hasDerivAt_cylRegDiff_space hL₀ hk hε ht x).deriv, cylRegDiff_apply]
  have hS1 : (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (α / 2 - 1) /
      (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (α / 2) =
      (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2)⁻¹ := by
    rw [← rpow_sub hS]
    norm_num
    exact rpow_neg_one _
  have hS2 : (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 2) =
      ((x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (α / 2))⁻¹ := by
    rw [show -α / 2 = -(α / 2) by ring, rpow_neg hS.le]
  have hbne : (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (α / 2) ≠ 0 :=
    (rpow_pos_of_pos hS _).ne'
  calc
    -α * x / (2 * (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2)) -
        k * γ / (1 + k * t) / (2 * movingBoundary L₀ k γ t ^ (α - 2)) * x *
          (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 2)
      = -(α * x / 2) * (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2)⁻¹ -
          k * γ / (1 + k * t) / (2 * movingBoundary L₀ k γ t ^ (α - 2)) * x /
            (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (α / 2) := by
        rw [hS2, div_eq_mul_inv]
        field_simp [hS.ne']
    _ = -(α * x / 2) * ((x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (α / 2 - 1) /
          (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (α / 2)) -
          k * γ / (1 + k * t) / (2 * movingBoundary L₀ k γ t ^ (α - 2)) * x /
            (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (α / 2) := by
        rw [hS1]
    _ = -(α * x * (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (α / 2 - 1)) /
          (2 * (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (α / 2)) -
          k * γ / (1 + k * t) / (2 * movingBoundary L₀ k γ t ^ (α - 2)) * x /
            (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (α / 2) := by
        field_simp [hbne]

/-- The transformed diffusion coefficient `A(x, t) = l(t)^{α - 2} b_ε(x, t)`. -/
noncomputable def gaugeA (α L₀ k γ ε x t : ℝ) : ℝ :=
  (movingBoundary L₀ k γ t) ^ (α - 2) * cylRegDiff α L₀ k γ ε x t

theorem gaugeA_def (α L₀ k γ ε : ℝ) :
    gaugeA α L₀ k γ ε = fun x t ↦
      (movingBoundary L₀ k γ t) ^ (α - 2) * cylRegDiff α L₀ k γ ε x t := by
  rfl

@[simp]
theorem gaugeA_apply (α L₀ k γ ε x t : ℝ) :
    gaugeA α L₀ k γ ε x t =
      (movingBoundary L₀ k γ t) ^ (α - 2) * cylRegDiff α L₀ k γ ε x t := by
  rfl

/-- The transformed zeroth-order coefficient `C(x, t)` in the drift-free parabolic equation
`v_t - A(x, t) v_{xx} - C(x, t) v = 0`, written in explicit algebraic closed form. -/
noncomputable def gaugeC (α L₀ k γ ε x t : ℝ) : ℝ :=
  let l := movingBoundary L₀ k γ t
  let p := l ^ (α - 2)
  let q := k * γ / (1 + k * t)
  let r := ε / l
  let S := x ^ 2 + r ^ 2
  let ψ := q / (2 * (2 - α) * p)
  let ψ' := ((2 - α) * q - k / (1 + k * t)) * ψ
  let Φt := (α / 2) * q * r ^ 2 / S - ψ' * (S ^ (1 - α / 2) - r ^ (2 - α)) +
    (q ^ 2 / (2 * p)) * (r ^ 2 * S ^ (-α / 2) - r ^ (2 - α))
  let t1 := -(p * α / 2) * S ^ (α / 2 - 2) * (r ^ 2 + (α - 1) * x ^ 2) - q / 2
  let t2 := (p * α ^ 2 / 4) * x ^ 2 * S ^ (α / 2 - 2) - (q ^ 2 / (4 * p)) * x ^ 2 * S ^ (-α / 2)
  t1 + t2 - Φt

theorem gaugeC_def (α L₀ k γ ε : ℝ) :
    gaugeC α L₀ k γ ε = fun x t ↦
      let l := movingBoundary L₀ k γ t
      let p := l ^ (α - 2)
      let q := k * γ / (1 + k * t)
      let r := ε / l
      let S := x ^ 2 + r ^ 2
      let ψ := q / (2 * (2 - α) * p)
      let ψ' := ((2 - α) * q - k / (1 + k * t)) * ψ
      let Φt := (α / 2) * q * r ^ 2 / S - ψ' * (S ^ (1 - α / 2) - r ^ (2 - α)) +
        (q ^ 2 / (2 * p)) * (r ^ 2 * S ^ (-α / 2) - r ^ (2 - α))
      let t1 := -(p * α / 2) * S ^ (α / 2 - 2) * (r ^ 2 + (α - 1) * x ^ 2) - q / 2
      let t2 := (p * α ^ 2 / 4) * x ^ 2 * S ^ (α / 2 - 2) -
        (q ^ 2 / (4 * p)) * x ^ 2 * S ^ (-α / 2)
      t1 + t2 - Φt := by
  rfl

private theorem hasDerivAt_movingBoundary_of_pos {L₀ k γ t : ℝ} (ht1 : 0 < 1 + k * t) :
    HasDerivAt (movingBoundary L₀ k γ) ((k * γ / (1 + k * t)) * movingBoundary L₀ k γ t) t := by
  have hbase : HasDerivAt (fun s : ℝ ↦ 1 + k * s) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).const_add 1
  have hrpow := (hbase.rpow_const (p := γ) (Or.inl ht1.ne')).const_mul L₀
  have hrel : (1 + k * t) ^ (γ - 1) = (1 + k * t) ^ γ / (1 + k * t) := by
    rw [rpow_sub ht1, rpow_one]
  convert hrpow using 1
  · ext s; exact movingBoundary_def L₀ k γ s
  · rw [movingBoundary_def, hrel]; ring

private theorem hasDerivAt_gaugeExponent_time {α L₀ k γ ε x t : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hε : 0 < ε) (ht1 : 0 < 1 + k * t) :
    HasDerivAt (fun s ↦ gaugeExponent α L₀ k γ ε x s)
      (let l := movingBoundary L₀ k γ t
       let p := l ^ (α - 2)
       let q := k * γ / (1 + k * t)
       let r := ε / l
       let S := x ^ 2 + r ^ 2
       let ψ := q / (2 * (2 - α) * p)
       let ψ' := ((2 - α) * q - k / (1 + k * t)) * ψ
       (α / 2) * q * r ^ 2 / S - ψ' * (S ^ (1 - α / 2) - r ^ (2 - α)) +
         (q ^ 2 / (2 * p)) * (r ^ 2 * S ^ (-α / 2) - r ^ (2 - α))) t := by
  have hl : 0 < movingBoundary L₀ k γ t := mul_pos hL₀ (rpow_pos_of_pos ht1 γ)
  have hp : 0 < movingBoundary L₀ k γ t ^ (α - 2) := rpow_pos_of_pos hl _
  have hr : 0 < ε / movingBoundary L₀ k γ t := div_pos hε hl
  have hS : 0 < x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2 := sq_add_sq_pos hr
  have h2α : 2 - α ≠ 0 := by linarith
  have hl' : HasDerivAt (movingBoundary L₀ k γ)
      ((k * γ / (1 + k * t)) * movingBoundary L₀ k γ t) t :=
    hasDerivAt_movingBoundary_of_pos ht1
  have hr' : HasDerivAt (fun s ↦ ε / movingBoundary L₀ k γ s)
      (-(k * γ / (1 + k * t)) * (ε / movingBoundary L₀ k γ t)) t := by
    have h1 := (hl'.inv hl.ne').const_mul ε
    convert h1 using 1
    · ext s; simp [div_eq_mul_inv]
    · field_simp [hl.ne']
  have hS' : HasDerivAt (fun s ↦ x ^ 2 + (ε / movingBoundary L₀ k γ s) ^ 2)
      (-2 * (k * γ / (1 + k * t)) * (ε / movingBoundary L₀ k γ t) ^ 2) t := by
    have h1 := (hr'.pow 2).const_add (x ^ 2)
    convert h1 using 1
    ring
  have hp' : HasDerivAt (fun s ↦ movingBoundary L₀ k γ s ^ (α - 2))
      ((α - 2) * (k * γ / (1 + k * t)) * movingBoundary L₀ k γ t ^ (α - 2)) t := by
    have h1 := hl'.rpow_const (p := α - 2) (Or.inl hl.ne')
    have hpow : movingBoundary L₀ k γ t ^ (α - 2 - 1) * movingBoundary L₀ k γ t =
        movingBoundary L₀ k γ t ^ (α - 2) := by
      rw [show α - 2 - 1 = (α - 2) - 1 by ring, rpow_sub hl, rpow_one, div_mul_cancel₀ _ hl.ne']
    convert h1 using 1
    calc
      (α - 2) * (k * γ / (1 + k * t)) * movingBoundary L₀ k γ t ^ (α - 2)
        = (α - 2) * (k * γ / (1 + k * t)) *
            (movingBoundary L₀ k γ t ^ (α - 2 - 1) * movingBoundary L₀ k γ t) := by rw [hpow]
      _ = k * γ / (1 + k * t) * movingBoundary L₀ k γ t * (α - 2) *
            movingBoundary L₀ k γ t ^ (α - 2 - 1) := by ring
  have hq' : HasDerivAt (fun s ↦ k * γ / (1 + k * s))
      (-(k / (1 + k * t)) * (k * γ / (1 + k * t))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + k * s) k t := by
      simpa using ((hasDerivAt_id t).const_mul k).const_add 1
    have h1 := (hlin.inv ht1.ne').const_mul (k * γ)
    convert h1 using 1
    · ext s; simp [div_eq_mul_inv]
    · field_simp [ht1.ne']
  have hψ' : HasDerivAt
      (fun s ↦ k * γ / (1 + k * s) / (2 * (2 - α) * movingBoundary L₀ k γ s ^ (α - 2)))
      (((2 - α) * (k * γ / (1 + k * t)) - k / (1 + k * t)) *
        (k * γ / (1 + k * t) / (2 * (2 - α) * movingBoundary L₀ k γ t ^ (α - 2)))) t := by
    have hden := hp'.const_mul (2 * (2 - α))
    have hden0 : 2 * (2 - α) * movingBoundary L₀ k γ t ^ (α - 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero h2α) hp.ne'
    have h1 := hq'.div hden hden0
    convert h1 using 1
    field_simp [h2α, hp.ne', ht1.ne']
    ring
  have hlog' : HasDerivAt
      (fun s ↦ (-α / 4) * Real.log (x ^ 2 + (ε / movingBoundary L₀ k γ s) ^ 2))
      ((α / 2) * (k * γ / (1 + k * t)) * (ε / movingBoundary L₀ k γ t) ^ 2 /
        (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2)) t := by
    have h1 := (hS'.log hS.ne').const_mul (-α / 4)
    convert h1 using 1
    field_simp [hS.ne']
    ring
  have hSr' : HasDerivAt
      (fun s ↦ (x ^ 2 + (ε / movingBoundary L₀ k γ s) ^ 2) ^ (1 - α / 2) -
        (ε / movingBoundary L₀ k γ s) ^ (2 - α))
      (-(2 - α) * (k * γ / (1 + k * t)) *
        ((ε / movingBoundary L₀ k γ t) ^ 2 *
          (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 2) -
          (ε / movingBoundary L₀ k γ t) ^ (2 - α))) t := by
    have hA := hS'.rpow_const (p := 1 - α / 2) (Or.inl hS.ne')
    have hB := hr'.rpow_const (p := 2 - α) (Or.inl hr.ne')
    have hAexp : (1 : ℝ) - α / 2 - 1 = -α / 2 := by ring
    have hBpow : (ε / movingBoundary L₀ k γ t) ^ (2 - α - 1) * (ε / movingBoundary L₀ k γ t) =
        (ε / movingBoundary L₀ k γ t) ^ (2 - α) := by
      rw [rpow_sub hr, rpow_one, div_mul_cancel₀ _ hr.ne']
    convert hA.sub hB using 1
    rw [hAexp]
    calc
      -(2 - α) * (k * γ / (1 + k * t)) *
          ((ε / movingBoundary L₀ k γ t) ^ 2 *
            (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 2) -
            (ε / movingBoundary L₀ k γ t) ^ (2 - α))
        = -(2 - α) * (k * γ / (1 + k * t)) *
            ((ε / movingBoundary L₀ k γ t) ^ 2 *
              (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 2) -
              (ε / movingBoundary L₀ k γ t) ^ (2 - α - 1) * (ε / movingBoundary L₀ k γ t)) := by
            rw [hBpow]
      _ = -2 * (k * γ / (1 + k * t)) * (ε / movingBoundary L₀ k γ t) ^ 2 * (1 - α / 2) *
            (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 2) -
          -(k * γ / (1 + k * t)) * (ε / movingBoundary L₀ k γ t) * (2 - α) *
            (ε / movingBoundary L₀ k γ t) ^ (2 - α - 1) := by ring
  have hfinal := hlog'.sub (hψ'.mul hSr')
  convert hfinal using 1
  · ext s; rfl
  · dsimp only
    field_simp [h2α, hp.ne', hS.ne', ht1.ne']
    ring

private theorem hasDerivAt_gaugeFactor_time {α L₀ k γ ε x t : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hε : 0 < ε) (ht1 : 0 < 1 + k * t) :
    HasDerivAt (fun s ↦ gaugeFactor α L₀ k γ ε x s)
      ((let l := movingBoundary L₀ k γ t
        let p := l ^ (α - 2)
        let q := k * γ / (1 + k * t)
        let r := ε / l
        let S := x ^ 2 + r ^ 2
        let ψ := q / (2 * (2 - α) * p)
        let ψ' := ((2 - α) * q - k / (1 + k * t)) * ψ
        (α / 2) * q * r ^ 2 / S - ψ' * (S ^ (1 - α / 2) - r ^ (2 - α)) +
          (q ^ 2 / (2 * p)) * (r ^ 2 * S ^ (-α / 2) - r ^ (2 - α))) *
        gaugeFactor α L₀ k γ ε x t) t := by
  have hev : (fun s ↦ gaugeFactor α L₀ k γ ε x s) =ᶠ[𝓝 t]
      fun s ↦ Real.exp (gaugeExponent α L₀ k γ ε x s) := by
    have hcont : Continuous (fun s : ℝ ↦ 1 + k * s) := by fun_prop
    have hopen : IsOpen {s : ℝ | 0 < 1 + k * s} := isOpen_lt continuous_const hcont
    filter_upwards [hopen.mem_nhds ht1] with s hs
    exact gaugeFactor_eq_exp_exponent hL₀ hε hs
  have h := (hasDerivAt_gaugeExponent_time (α := α) (L₀ := L₀) (k := k) (γ := γ)
    (ε := ε) (x := x) (t := t) hα1 hL₀ hε ht1).exp
  rw [← gaugeFactor_eq_exp_exponent hL₀ hε ht1, mul_comm] at h
  exact h.congr_of_eventuallyEq hev

theorem gaugeC_eq_deriv {α L₀ k γ ε x t : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hε : 0 < ε) (ht : 0 ≤ t) :
    gaugeC α L₀ k γ ε x t =
      ((movingBoundary L₀ k γ t) ^ (α - 2) *
          deriv (fun ξ ↦ cylRegDiff α L₀ k γ ε ξ t *
            deriv (fun ζ ↦ gaugeFactor α L₀ k γ ε ζ t) ξ) x +
        (k * γ / (1 + k * t)) * x * deriv (fun ξ ↦ gaugeFactor α L₀ k γ ε ξ t) x -
        deriv (fun s ↦ gaugeFactor α L₀ k γ ε x s) t) /
      gaugeFactor α L₀ k γ ε x t := by
  have ht1 : 0 < 1 + k * t := by nlinarith
  set l := movingBoundary L₀ k γ t
  set p := l ^ (α - 2)
  set q := k * γ / (1 + k * t)
  set r := ε / l
  set S := x ^ 2 + r ^ 2
  set g := gaugeFactor α L₀ k γ ε x t
  have hl : 0 < l := movingBoundary_pos hL₀ hk ht
  have hp : 0 < p := rpow_pos_of_pos hl _
  have hr : 0 < r := div_pos hε hl
  have hS : 0 < S := sq_add_sq_pos hr
  have hg : 0 < g := gaugeFactor_pos hL₀ hk hε ht x
  set Φx := -α * x / (2 * S) - (q / (2 * p)) * x * S ^ (-α / 2)
  have hgx : HasDerivAt (fun ξ ↦ gaugeFactor α L₀ k γ ε ξ t) (Φx * g) x :=
    hasDerivAt_gaugeFactor_space hα1 hL₀ hε ht1
  have hgt := hasDerivAt_gaugeFactor_time (α := α) (L₀ := L₀) (k := k) (γ := γ)
    (ε := ε) (x := x) (t := t) hα1 hL₀ hε ht1
  have hbg_eq : (fun ξ ↦ cylRegDiff α L₀ k γ ε ξ t * deriv (fun ζ ↦ gaugeFactor α L₀ k γ ε ζ t) ξ) =
      fun ξ ↦ (-(α / 2) * ξ * (ξ ^ 2 + r ^ 2) ^ (α / 2 - 1) - (q / (2 * p)) * ξ) *
        gaugeFactor α L₀ k γ ε ξ t := by
    ext ξ
    have hSξ : 0 < ξ ^ 2 + r ^ 2 := sq_add_sq_pos hr
    rw [(hasDerivAt_gaugeFactor_space (x := ξ) hα1 hL₀ hε ht1).deriv, cylRegDiff_apply]
    have h1 : (ξ ^ 2 + r ^ 2) ^ (α / 2) / (ξ ^ 2 + r ^ 2) = (ξ ^ 2 + r ^ 2) ^ (α / 2 - 1) := by
      rw [rpow_sub hSξ, rpow_one]
    have h2 : (ξ ^ 2 + r ^ 2) ^ (α / 2) * (ξ ^ 2 + r ^ 2) ^ (-α / 2) = 1 := by
      rw [← rpow_add hSξ, show α / 2 + -α / 2 = 0 by ring, rpow_zero]
    have hcalc : (ξ ^ 2 + r ^ 2) ^ (α / 2) *
        (-α * ξ / (2 * (ξ ^ 2 + r ^ 2)) - q / (2 * p) * ξ * (ξ ^ 2 + r ^ 2) ^ (-α / 2)) =
        -(α / 2) * ξ * (ξ ^ 2 + r ^ 2) ^ (α / 2 - 1) - q / (2 * p) * ξ := by
      calc
        (ξ ^ 2 + r ^ 2) ^ (α / 2) *
            (-α * ξ / (2 * (ξ ^ 2 + r ^ 2)) - q / (2 * p) * ξ * (ξ ^ 2 + r ^ 2) ^ (-α / 2))
          = -(α / 2) * ξ * ((ξ ^ 2 + r ^ 2) ^ (α / 2) / (ξ ^ 2 + r ^ 2)) -
              q / (2 * p) * ξ * ((ξ ^ 2 + r ^ 2) ^ (α / 2) * (ξ ^ 2 + r ^ 2) ^ (-α / 2)) := by
            field_simp [hSξ.ne']
        _ = -(α / 2) * ξ * (ξ ^ 2 + r ^ 2) ^ (α / 2 - 1) - q / (2 * p) * ξ := by
            rw [h1, h2, mul_one]
    rw [← mul_assoc, hcalc]
  have hS' : HasDerivAt (fun ξ : ℝ ↦ ξ ^ 2 + r ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (r ^ 2)
  have hbf_deriv : HasDerivAt
      (fun ξ ↦ -(α / 2) * ξ * (ξ ^ 2 + r ^ 2) ^ (α / 2 - 1) - (q / (2 * p)) * ξ)
      (-(α / 2) * S ^ (α / 2 - 2) * (r ^ 2 + (α - 1) * x ^ 2) - q / (2 * p)) x := by
    have hA : HasDerivAt (fun ξ : ℝ ↦ -(α / 2) * ξ) (-(α / 2)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(α / 2))
    have hB := hS'.rpow_const (p := α / 2 - 1) (Or.inl hS.ne')
    have hC : HasDerivAt (fun ξ : ℝ ↦ (q / (2 * p)) * ξ) (q / (2 * p)) x := by
      simpa using (hasDerivAt_id x).const_mul (q / (2 * p))
    have hpow : S ^ (α / 2 - 1) = S ^ (α / 2 - 2) * S := by
      rw [show α / 2 - 1 = (α / 2 - 2) + 1 by ring, rpow_add hS, rpow_one]
    convert (hA.mul hB).sub hC using 1
    rw [show α / 2 - 1 - 1 = α / 2 - 2 by ring]
    simp only [S] at hpow ⊢
    rw [hpow]
    ring
  have hprod : HasDerivAt
      (fun ξ ↦ (-(α / 2) * ξ * (ξ ^ 2 + r ^ 2) ^ (α / 2 - 1) - (q / (2 * p)) * ξ) *
        gaugeFactor α L₀ k γ ε ξ t)
      ((-(α / 2) * S ^ (α / 2 - 2) * (r ^ 2 + (α - 1) * x ^ 2) - q / (2 * p)) * g +
        (-(α / 2) * x * S ^ (α / 2 - 1) - q / (2 * p) * x) * (Φx * g)) x :=
    hbf_deriv.mul hgx
  rw [hbg_eq, hprod.deriv, hgx.deriv, hgt.deriv]
  have hpow1 : S ^ (α / 2 - 1) / S = S ^ (α / 2 - 2) := by
    rw [show α / 2 - 2 = (α / 2 - 1) - 1 by ring, rpow_sub hS (α / 2 - 1) 1, rpow_one]
  have hpow2 : S ^ (α / 2 - 1) * S ^ (-α / 2) = S⁻¹ := by
    rw [← rpow_add hS, show α / 2 - 1 + -α / 2 = -1 by ring, rpow_neg_one]
  rw [gaugeC]
  dsimp only
  have hmid :
      p * ((-(α / 2) * x * S ^ (α / 2 - 1) - q / (2 * p) * x) * Φx) + q * x * Φx =
      (p * α ^ 2 / 4) * x ^ 2 * S ^ (α / 2 - 2) - (q ^ 2 / (4 * p)) * x ^ 2 * S ^ (-α / 2) := by
    simp only [Φx]
    calc
      p * ((-(α / 2) * x * S ^ (α / 2 - 1) - q / (2 * p) * x) *
          (-α * x / (2 * S) - q / (2 * p) * x * S ^ (-α / 2))) +
        q * x * (-α * x / (2 * S) - q / (2 * p) * x * S ^ (-α / 2))
        = (p * α ^ 2 / 4) * x ^ 2 * (S ^ (α / 2 - 1) / S) +
          (α * q / 4) * x ^ 2 * (S ^ (α / 2 - 1) * S ^ (-α / 2) - 1 / S) -
          (q ^ 2 / (4 * p)) * x ^ 2 * S ^ (-α / 2) := by
          field_simp [hp.ne', hS.ne']
          ring
      _ = (p * α ^ 2 / 4) * x ^ 2 * S ^ (α / 2 - 2) -
          (q ^ 2 / (4 * p)) * x ^ 2 * S ^ (-α / 2) := by
          rw [hpow1, hpow2, one_div, sub_self, mul_zero, add_zero]
  have hnum :
      p * ((-(α / 2) * S ^ (α / 2 - 2) * (r ^ 2 + (α - 1) * x ^ 2) - q / (2 * p)) * g +
        (-(α / 2) * x * S ^ (α / 2 - 1) - q / (2 * p) * x) * (Φx * g)) +
        q * x * (Φx * g) =
      ((-(p * α / 2) * S ^ (α / 2 - 2) * (r ^ 2 + (α - 1) * x ^ 2) - q / 2) +
        ((p * α ^ 2 / 4) * x ^ 2 * S ^ (α / 2 - 2) - (q ^ 2 / (4 * p)) * x ^ 2 * S ^ (-α / 2))) *
        g := by
    have hp0 : p * (q / (2 * p)) = q / 2 := by field_simp [hp.ne']
    linear_combination hmid * g - hp0 * g
  rw [hnum, ← sub_mul, mul_div_cancel_right₀ _ hg.ne']

private theorem bounded_lipschitz_of_contDiffOn {T : ℝ} {F : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hK : Icc (0 : ℝ) 1 ×ˢ Icc 0 T ⊆ U)
    (hF : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ F z.1 z.2) U) :
    ∃ M ≥ 0, ∃ L ≥ 0,
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, |F x t| ≤ M) ∧
      (∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc 0 T, ∀ x₂ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc 0 T,
        |F x₁ t₁ - F x₂ t₂| ≤ L * (|x₁ - x₂| + |t₁ - t₂|)) := by
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc 0 T
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_conv : Convex ℝ K := (convex_Icc (0 : ℝ) 1).prod (convex_Icc 0 T)
  have hcont : ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2) K :=
    hF.continuousOn.mono hK
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hcont
  have hfderiv_cont : ContinuousOn (fderiv ℝ (fun z : ℝ × ℝ ↦ F z.1 z.2)) K :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).mono hK
  obtain ⟨L₀, hL₀⟩ := hK_comp.exists_bound_of_continuousOn hfderiv_cont
  refine ⟨max M₀ 0, le_max_right _ _, max L₀ 0, le_max_right _ _, ?_, ?_⟩
  · intro x hx t ht
    exact (hM₀ (x, t) ⟨hx, ht⟩).trans (le_max_left _ _)
  · intro x₁ hx₁ t₁ ht₁ x₂ hx₂ t₂ ht₂
    have hdiff : ∀ z ∈ K, DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ F w.1 w.2) z := fun z hz ↦
      (hF.differentiableOn one_ne_zero z (hK hz)).differentiableAt (hU.mem_nhds (hK hz))
    have hbd : ∀ z ∈ K, ‖fderiv ℝ (fun w : ℝ × ℝ ↦ F w.1 w.2) z‖ ≤ max L₀ 0 := fun z hz ↦
      (hL₀ z hz).trans (le_max_left _ _)
    have hmvt := hK_conv.norm_image_sub_le_of_norm_fderiv_le
      (f := fun w : ℝ × ℝ ↦ F w.1 w.2) hdiff hbd
      (show (x₂, t₂) ∈ K from ⟨hx₂, ht₂⟩) (show (x₁, t₁) ∈ K from ⟨hx₁, ht₁⟩)
    have hnorm : ‖((x₁, t₁) : ℝ × ℝ) - (x₂, t₂)‖ ≤ |x₁ - x₂| + |t₁ - t₂| := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    exact hmvt.trans (mul_le_mul_of_nonneg_left hnorm (le_max_right _ _))

private theorem contDiffOn_movingBoundary_snd {L₀ k γ : ℝ} :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ movingBoundary L₀ k γ z.2) {z : ℝ × ℝ | 0 < 1 + k * z.2} :=
  contDiffOn_const.mul
    ((contDiffOn_const.add (contDiffOn_const.mul contDiffOn_snd)).rpow_const_of_ne
      fun _ hz ↦ ne_of_gt hz)

private theorem contDiffOn_gaugeP {α L₀ k γ : ℝ} (hL₀ : 0 < L₀) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ movingBoundary L₀ k γ z.2 ^ (α - 2))
      {z : ℝ × ℝ | 0 < 1 + k * z.2} :=
  contDiffOn_movingBoundary_snd.rpow_const_of_ne fun _ hz ↦
    (mul_pos hL₀ (rpow_pos_of_pos hz γ)).ne'

private theorem contDiffOn_gaugeQ {k γ : ℝ} :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ k * γ / (1 + k * z.2)) {z : ℝ × ℝ | 0 < 1 + k * z.2} :=
  contDiffOn_const.div (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_snd))
    fun _ hz ↦ ne_of_gt hz

private theorem contDiffOn_gaugeR {L₀ k γ ε : ℝ} (hL₀ : 0 < L₀) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ ε / movingBoundary L₀ k γ z.2)
      {z : ℝ × ℝ | 0 < 1 + k * z.2} :=
  contDiffOn_const.div contDiffOn_movingBoundary_snd fun _ hz ↦
    (mul_pos hL₀ (rpow_pos_of_pos hz γ)).ne'

private theorem contDiffOn_gaugeS {L₀ k γ ε : ℝ} (hL₀ : 0 < L₀) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ z.1 ^ 2 + (ε / movingBoundary L₀ k γ z.2) ^ 2)
      {z : ℝ × ℝ | 0 < 1 + k * z.2} :=
  (contDiffOn_fst.pow 2).add ((contDiffOn_gaugeR hL₀).pow 2)

private theorem contDiffOn_gaugeA {α L₀ k γ ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ gaugeA α L₀ k γ ε z.1 z.2) {z : ℝ × ℝ | 0 < 1 + k * z.2} :=
  (contDiffOn_gaugeP hL₀).mul ((contDiffOn_gaugeS hL₀).rpow_const_of_ne fun _ hz ↦
    (sq_add_sq_pos (div_pos hε (mul_pos hL₀ (rpow_pos_of_pos hz γ)))).ne')

theorem gaugeA_pos_lower {α L₀ k γ ε T : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) :
    ∃ lam > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, lam ≤ gaugeA α L₀ k γ ε x t := by
  have hlT : 0 < movingBoundary L₀ k γ T := movingBoundary_pos hL₀ hk hT.le
  refine ⟨movingBoundary L₀ k γ T ^ (α - 2) * ((ε / movingBoundary L₀ k γ T) ^ 2) ^ (α / 2),
    mul_pos (rpow_pos_of_pos hlT _) (rpow_pos_of_pos (sq_pos_of_pos (div_pos hε hlT)) _),
    fun x _ t ht ↦ ?_⟩
  have hlt : 0 < movingBoundary L₀ k γ t := movingBoundary_pos hL₀ hk ht.1
  have hle : movingBoundary L₀ k γ t ≤ movingBoundary L₀ k γ T := by
    rw [movingBoundary_def, movingBoundary_def]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by nlinarith [ht.1]) (by nlinarith [ht.2]) hγ.le) hL₀.le
  have hp := rpow_le_rpow_of_nonpos hlt hle (by linarith : α - 2 ≤ 0)
  have hr := div_le_div_of_nonneg_left hε.le hlt hle
  have hS : (ε / movingBoundary L₀ k γ T) ^ 2 ≤ x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2 := by
    have hsq := pow_le_pow_left₀ (div_pos hε hlT).le hr 2
    nlinarith [sq_nonneg x]
  rw [gaugeA_apply]
  exact mul_le_mul hp (rpow_le_rpow (sq_nonneg _) hS (by linarith))
    (rpow_nonneg (sq_nonneg _) _) (rpow_nonneg hlt.le _)

private theorem contDiffOn_gaugeC_t12 {α L₀ k γ ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦
      let l := movingBoundary L₀ k γ z.2; let p := l ^ (α - 2); let q := k * γ / (1 + k * z.2)
      let r := ε / l; let S := z.1 ^ 2 + r ^ 2
      (-(p * α / 2) * S ^ (α / 2 - 2) * (r ^ 2 + (α - 1) * z.1 ^ 2) - q / 2) +
      ((p * α ^ 2 / 4) * z.1 ^ 2 * S ^ (α / 2 - 2) -
        (q ^ 2 / (4 * p)) * z.1 ^ 2 * S ^ (-α / 2))) {z : ℝ × ℝ | 0 < 1 + k * z.2} := by
  have hp_ne : ∀ z ∈ {z : ℝ × ℝ | 0 < 1 + k * z.2}, movingBoundary L₀ k γ z.2 ^ (α - 2) ≠ 0 :=
    fun _ hz ↦ (rpow_pos_of_pos (mul_pos hL₀ (rpow_pos_of_pos hz γ)) _).ne'
  have hS_ne : ∀ z ∈ {z : ℝ × ℝ | 0 < 1 + k * z.2},
      z.1 ^ 2 + (ε / movingBoundary L₀ k γ z.2) ^ 2 ≠ 0 :=
    fun _ hz ↦ (sq_add_sq_pos (div_pos hε (mul_pos hL₀ (rpow_pos_of_pos hz γ)))).ne'
  have hp := contDiffOn_gaugeP (α := α) (k := k) (γ := γ) hL₀
  have hq := contDiffOn_gaugeQ (k := k) (γ := γ)
  have hr := contDiffOn_gaugeR (k := k) (γ := γ) (ε := ε) hL₀
  have hS := contDiffOn_gaugeS (k := k) (γ := γ) (ε := ε) hL₀
  have hS1 := hS.rpow_const_of_ne (p := α / 2 - 2) hS_ne
  have ht1 := (((((hp.mul (contDiffOn_const (c := α))).div_const 2).neg).mul hS1).mul
    ((hr.pow 2).add ((contDiffOn_const (c := α - 1)).mul (contDiffOn_fst.pow 2)))).sub
    (hq.div_const 2)
  have ht2 := ((((hp.mul (contDiffOn_const (c := α ^ 2))).div_const 4).mul
    (contDiffOn_fst.pow 2)).mul hS1).sub
    ((((hq.pow 2).div ((contDiffOn_const (c := (4 : ℝ))).mul hp)
      fun z hz ↦ mul_ne_zero four_ne_zero (hp_ne z hz)).mul (contDiffOn_fst.pow 2)).mul
      (hS.rpow_const_of_ne (p := -α / 2) hS_ne))
  exact ht1.add ht2

private theorem contDiffOn_gaugeC_phiT {α L₀ k γ ε : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hε : 0 < ε) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦
      let l := movingBoundary L₀ k γ z.2; let p := l ^ (α - 2); let q := k * γ / (1 + k * z.2)
      let r := ε / l; let S := z.1 ^ 2 + r ^ 2; let ψ := q / (2 * (2 - α) * p)
      let ψ' := ((2 - α) * q - k / (1 + k * z.2)) * ψ
      (α / 2) * q * r ^ 2 / S - ψ' * (S ^ (1 - α / 2) - r ^ (2 - α)) +
        (q ^ 2 / (2 * p)) * (r ^ 2 * S ^ (-α / 2) - r ^ (2 - α)))
      {z : ℝ × ℝ | 0 < 1 + k * z.2} := by
  have hp_ne : ∀ z ∈ {z : ℝ × ℝ | 0 < 1 + k * z.2}, movingBoundary L₀ k γ z.2 ^ (α - 2) ≠ 0 :=
    fun _ hz ↦ (rpow_pos_of_pos (mul_pos hL₀ (rpow_pos_of_pos hz γ)) _).ne'
  have hr_ne : ∀ z ∈ {z : ℝ × ℝ | 0 < 1 + k * z.2}, ε / movingBoundary L₀ k γ z.2 ≠ 0 :=
    fun _ hz ↦ (div_pos hε (mul_pos hL₀ (rpow_pos_of_pos hz γ))).ne'
  have hS_ne : ∀ z ∈ {z : ℝ × ℝ | 0 < 1 + k * z.2},
      z.1 ^ 2 + (ε / movingBoundary L₀ k γ z.2) ^ 2 ≠ 0 :=
    fun _ hz ↦ (sq_add_sq_pos (div_pos hε (mul_pos hL₀ (rpow_pos_of_pos hz γ)))).ne'
  have hlin : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ 1 + k * z.2) {z : ℝ × ℝ | 0 < 1 + k * z.2} :=
    contDiffOn_const.add (contDiffOn_const.mul contDiffOn_snd)
  have hp := contDiffOn_gaugeP (α := α) (k := k) (γ := γ) hL₀
  have hq := contDiffOn_gaugeQ (k := k) (γ := γ)
  have hr := contDiffOn_gaugeR (k := k) (γ := γ) (ε := ε) hL₀
  have hS := contDiffOn_gaugeS (k := k) (γ := γ) (ε := ε) hL₀
  have h2α : (2 : ℝ) - α ≠ 0 := by linarith
  have hψ := hq.div ((contDiffOn_const (c := 2 * (2 - α))).mul hp) fun z hz ↦
    mul_ne_zero (mul_ne_zero two_ne_zero h2α) (hp_ne z hz)
  have hψ' := (((contDiffOn_const (c := 2 - α)).mul hq).sub
    ((contDiffOn_const (c := k)).div hlin fun _ hz ↦ ne_of_gt hz)).mul hψ
  have h1 := (((contDiffOn_const (c := α / 2)).mul hq).mul (hr.pow 2)).div hS hS_ne
  have h2 := hψ'.mul ((hS.rpow_const_of_ne (p := 1 - α / 2) hS_ne).sub
    (hr.rpow_const_of_ne (p := 2 - α) hr_ne))
  have h3 := ((hq.pow 2).div ((contDiffOn_const (c := (2 : ℝ))).mul hp)
    fun z hz ↦ mul_ne_zero two_ne_zero (hp_ne z hz)).mul
    (((hr.pow 2).mul (hS.rpow_const_of_ne (p := -α / 2) hS_ne)).sub
      (hr.rpow_const_of_ne (p := 2 - α) hr_ne))
  exact (h1.sub h2).add h3

theorem gaugeA_bounded_lipschitz {α L₀ k γ ε T : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (hε : 0 < ε) :
    ∃ M ≥ 0, ∃ L ≥ 0,
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, |gaugeA α L₀ k γ ε x t| ≤ M) ∧
      (∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc 0 T, ∀ x₂ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc 0 T,
        |gaugeA α L₀ k γ ε x₁ t₁ - gaugeA α L₀ k γ ε x₂ t₂| ≤ L * (|x₁ - x₂| + |t₁ - t₂|)) :=
  bounded_lipschitz_of_contDiffOn (isOpen_lt continuous_const (by fun_prop))
    (fun z hz ↦ by change 0 < 1 + k * z.2; have := mul_nonneg hk.le hz.2.1; linarith)
    (contDiffOn_gaugeA hL₀ hε)

theorem gaugeC_bounded_lipschitz {α L₀ k γ ε T : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hε : 0 < ε) :
    ∃ M ≥ 0, ∃ L ≥ 0,
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, |gaugeC α L₀ k γ ε x t| ≤ M) ∧
      (∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc 0 T, ∀ x₂ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc 0 T,
        |gaugeC α L₀ k γ ε x₁ t₁ - gaugeC α L₀ k γ ε x₂ t₂| ≤ L * (|x₁ - x₂| + |t₁ - t₂|)) :=
  bounded_lipschitz_of_contDiffOn (isOpen_lt continuous_const (by fun_prop))
    (fun z hz ↦ by change 0 < 1 + k * z.2; have := mul_nonneg hk.le hz.2.1; linarith)
    ((contDiffOn_gaugeC_t12 hL₀ hε).sub (contDiffOn_gaugeC_phiT hα1 hL₀ hε))

private theorem abs_sub_le_of_hasDerivAt_bound {g g' : ℝ → ℝ} {a b M : ℝ}
    (hdiff : ∀ ξ ∈ uIcc a b, HasDerivAt g (g' ξ) ξ)
    (hbd : ∀ ξ ∈ uIcc a b, |g' ξ| ≤ M) : |g b - g a| ≤ M * |b - a| := by
  have aux : ∀ {u v : ℝ}, u < v → (∀ ξ ∈ Icc u v, HasDerivAt g (g' ξ) ξ) →
      (∀ ξ ∈ Icc u v, |g' ξ| ≤ M) → |g v - g u| ≤ M * (v - u) := by
    intro u v huv hd hb
    obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope g g' huv
      (fun ξ hξ ↦ (hd ξ hξ).continuousAt.continuousWithinAt)
      (fun ξ hξ ↦ hd ξ (Ioo_subset_Icc_self hξ))
    have hsub : g v - g u = g' ξ * (v - u) := by
      have := (eq_div_iff (sub_ne_zero.2 huv.ne')).1 hs; linarith
    rw [hsub, abs_mul, abs_of_pos (sub_pos.2 huv)]
    exact mul_le_mul_of_nonneg_right (hb ξ (Ioo_subset_Icc_self hξ)) (sub_pos.2 huv).le
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [uIcc_of_le hlt.le] at hdiff hbd
    simpa [abs_of_pos (sub_pos.2 hlt)] using aux hlt hdiff hbd
  · simp
  · rw [uIcc_of_ge hgt.le] at hdiff hbd
    rw [abs_sub_comm (g b), abs_sub_comm b a, abs_of_pos (sub_pos.2 hgt)]
    exact aux hgt hdiff hbd

/-- Helper establishing joint Fréchet differentiability of `Function.uncurry v` at `(x, t)`
from continuous spatial derivative near `(x, t)` and time differentiability at `(x, t)`. -/
theorem differentiableAt_uncurry_of_continuousAt_deriv {v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hvx : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), DifferentiableAt ℝ (fun ξ ↦ v ξ p.2) p.1)
    (hvx_cont : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ v ξ p.2) p.1) (x, t))
    (hvt : DifferentiableAt ℝ (fun s ↦ v x s) t) :
    DifferentiableAt ℝ (Function.uncurry v) (x, t) := by
  set vx₀ := deriv (fun ξ ↦ v ξ t) x; set vt₀ := deriv (fun s ↦ v x s) t
  set L : (ℝ × ℝ) →L[ℝ] ℝ :=
    vx₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + vt₀ • ContinuousLinearMap.snd ℝ ℝ ℝ
  suffices HasFDerivAt (Function.uncurry v) L (x, t) from this.differentiableAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hvt' := (Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 hvt.hasDerivAt))
    (half_pos hc)
  have hjoint : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), DifferentiableAt ℝ (fun ξ ↦ v ξ p.2) p.1 ∧
      |deriv (fun ξ ↦ v ξ p.2) p.1 - vx₀| ≤ c / 2 :=
    hvx.and (hvx_cont.eventually (Metric.closedBall_mem_nhds vx₀ (half_pos hc)) |>.mono
      fun _ hp ↦ by simpa [Real.dist_eq] using hp)
  rw [Metric.eventually_nhds_iff] at hjoint hvt' ⊢
  obtain ⟨δ₁, hδ₁, hjoint⟩ := hjoint; obtain ⟨δ₂, hδ₂, hvt'⟩ := hvt'
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh ↦ ?_⟩
  have hh_norm : ‖h‖ < min δ₁ δ₂ := by simpa [dist_zero_right] using hh
  have hnorm1 : |h.1| ≤ ‖h‖ := (le_max_left _ _).trans_eq (Prod.norm_def h).symm
  have hnorm2 : ‖h.2‖ ≤ ‖h‖ := (le_max_right _ _).trans_eq (Prod.norm_def h).symm
  have hht : ‖v x (t + h.2) - v x t - h.2 • vt₀‖ ≤ c / 2 * ‖h.2‖ :=
    hvt' (by rw [dist_zero_right]; exact hnorm2.trans_lt (hh_norm.trans_le (min_le_right _ _)))
  have hseg : ∀ ξ ∈ uIcc x (x + h.1), DifferentiableAt ℝ (fun ζ ↦ v ζ (t + h.2)) ξ ∧
      |deriv (fun ζ ↦ v ζ (t + h.2)) ξ - vx₀| ≤ c / 2 := fun ξ hξ ↦ by
    refine hjoint (y := (ξ, t + h.2)) ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hξx : |ξ - x| ≤ |h.1| := by
      rcases le_total 0 h.1 with h1 | h1
      · rw [uIcc_of_le (by linarith)] at hξ
        rw [abs_of_nonneg (by linarith [hξ.1]), abs_of_nonneg h1]; linarith [hξ.2]
      · rw [uIcc_of_ge (by linarith)] at hξ
        rw [abs_of_nonpos (by linarith [hξ.2]), abs_of_nonpos h1]; linarith [hξ.1]
    exact max_lt (hξx.trans_lt (hnorm1.trans_lt (hh_norm.trans_le (min_le_left _ _))))
      (by rw [add_sub_cancel_left]; exact hnorm2.trans_lt (hh_norm.trans_le (min_le_left _ _)))
  have h1 : ‖v (x + h.1) (t + h.2) - v x (t + h.2) - h.1 * vx₀‖ ≤ c / 2 * |h.1| := by
    have hm := abs_sub_le_of_hasDerivAt_bound (g := fun ξ ↦ v ξ (t + h.2) - vx₀ * ξ)
      (g' := fun ξ ↦ deriv (fun ζ ↦ v ζ (t + h.2)) ξ - vx₀) (a := x) (b := x + h.1) (M := c / 2)
      (fun ξ hξ ↦ (hseg ξ hξ).1.hasDerivAt.sub (by simpa using (hasDerivAt_id ξ).const_mul vx₀))
      (fun ξ hξ ↦ (hseg ξ hξ).2)
    have hval : (v (x + h.1) (t + h.2) - vx₀ * (x + h.1)) - (v x (t + h.2) - vx₀ * x) =
        v (x + h.1) (t + h.2) - v x (t + h.2) - h.1 * vx₀ := by ring
    simpa [Real.norm_eq_abs, hval, add_sub_cancel_left] using hm
  have hdecomp : Function.uncurry v ((x, t) + h) - Function.uncurry v (x, t) - L h =
      (v (x + h.1) (t + h.2) - v x (t + h.2) - h.1 * vx₀) +
      (v x (t + h.2) - v x t - h.2 • vt₀) := by
    simp only [Function.uncurry, Prod.fst_add, Prod.snd_add, L, FunLike.coe_add,
      FunLike.coe_smul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hdecomp]
  calc
    ‖(v (x + h.1) (t + h.2) - v x (t + h.2) - h.1 * vx₀) +
        (v x (t + h.2) - v x t - h.2 • vt₀)‖
      ≤ ‖v (x + h.1) (t + h.2) - v x (t + h.2) - h.1 * vx₀‖ +
          ‖v x (t + h.2) - v x t - h.2 • vt₀‖ := norm_add_le _ _
    _ ≤ c / 2 * |h.1| + c / 2 * ‖h.2‖ := add_le_add h1 hht
    _ ≤ c / 2 * ‖h‖ + c / 2 * ‖h‖ := by gcongr
    _ = c * ‖h‖ := by ring

private theorem hasDerivAt_comp_div_movingBoundary {L₀ k γ x t : ℝ} {f : ℝ → ℝ → ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ht : 0 ≤ t)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, t)) :
    let l := movingBoundary L₀ k γ
    HasDerivAt (fun s ↦ f (l t * x / l s) s)
      (deriv (fun s ↦ f x s) t - (k * γ / (1 + k * t)) * x * deriv (fun ξ ↦ f ξ t) x) t := by
  intro l
  have ht1 : 0 < 1 + k * t := by nlinarith
  have hl : 0 < movingBoundary L₀ k γ t := movingBoundary_pos hL₀ hk ht
  have hdiv : movingBoundary L₀ k γ t * x / movingBoundary L₀ k γ t = x :=
    mul_div_cancel_left₀ x hl.ne'
  have hphi' : HasDerivAt (fun s ↦ movingBoundary L₀ k γ t * x / movingBoundary L₀ k γ s)
      (-(k * γ / (1 + k * t)) * x) t := by
    have h1 := ((hasDerivAt_movingBoundary_of_pos (L₀ := L₀) (k := k) (γ := γ) ht1).inv
      hl.ne').const_mul (movingBoundary L₀ k γ t * x)
    convert h1 using 1
    · ext s; simp [div_eq_mul_inv]
    · field_simp [hl.ne']
  have hpair : HasDerivAt (fun s ↦ (movingBoundary L₀ k γ t * x / movingBoundary L₀ k γ s, s))
      (-(k * γ / (1 + k * t)) * x, (1 : ℝ)) t := hphi'.prodMk (hasDerivAt_id t)
  have hf' : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (x, t))
      ((fun s ↦ (movingBoundary L₀ k γ t * x / movingBoundary L₀ k γ s, s)) t) := by
    simpa [hdiv] using hf.hasFDerivAt
  have hcomp := HasFDerivAt.comp_hasDerivAt
    (f := fun s ↦ (movingBoundary L₀ k γ t * x / movingBoundary L₀ k γ s, s)) t hf' hpair
  have hpx : HasDerivAt (fun ξ : ℝ ↦ (ξ, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have hpt : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hfst : fderiv ℝ (Function.uncurry f) (x, t) (1, 0) = deriv (fun ξ ↦ f ξ t) x :=
    (hf.hasFDerivAt.comp_hasDerivAt x hpx).deriv.symm
  have hsnd : fderiv ℝ (Function.uncurry f) (x, t) (0, 1) = deriv (fun s ↦ f x s) t :=
    (hf.hasFDerivAt.comp_hasDerivAt t hpt).deriv.symm
  convert hcomp using 1
  · ext s; rfl
  · have hvec : (-(k * γ / (1 + k * t)) * x, (1 : ℝ)) =
        (-(k * γ / (1 + k * t)) * x) • ((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, hfst, hsnd]
    simp only [smul_eq_mul]; ring

private theorem differentiableAt_gaugeFactor_uncurry {α L₀ k γ ε x t : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hε : 0 < ε) (ht1 : 0 < 1 + k * t) :
    DifferentiableAt ℝ (Function.uncurry (gaugeFactor α L₀ k γ ε)) (x, t) := by
  set U : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < 1 + k * z.2}
  have hl_pos : ∀ z ∈ U, 0 < movingBoundary L₀ k γ z.2 := fun _ hz ↦
    mul_pos hL₀ (rpow_pos_of_pos hz γ)
  have hS_ne : ∀ z ∈ U, z.1 ^ 2 + (ε / movingBoundary L₀ k γ z.2) ^ 2 ≠ 0 :=
    fun z hz ↦ (sq_add_sq_pos (div_pos hε (hl_pos z hz))).ne'
  have h2α : (2 : ℝ) - α ≠ 0 := by linarith
  have hS_cd := contDiffOn_gaugeS (k := k) (γ := γ) (ε := ε) hL₀
  have hg_cd : ContDiffOn ℝ 1 (Function.uncurry (gaugeFactor α L₀ k γ ε)) U :=
    (hS_cd.rpow_const_of_ne (p := -α / 4) hS_ne).mul
      ((((contDiffOn_gaugeQ (k := k) (γ := γ)).div
        ((contDiffOn_const (c := 2 * (2 - α))).mul (contDiffOn_gaugeP (α := α) hL₀))
        fun z hz ↦ mul_ne_zero (mul_ne_zero two_ne_zero h2α)
          (rpow_pos_of_pos (hl_pos z hz) _).ne').neg).mul
        ((hS_cd.rpow_const_of_ne (p := 1 - α / 2) hS_ne).sub
          ((contDiffOn_gaugeR (k := k) (γ := γ) (ε := ε) hL₀).rpow_const_of_ne (p := 2 - α)
            fun z hz ↦ (div_pos hε (hl_pos z hz)).ne'))).exp
  exact (hg_cd.differentiableOn one_ne_zero (x, t) ht1).differentiableAt
    ((isOpen_lt continuous_const (by fun_prop)).mem_nhds ht1)

/-- Pullback of the drift-free cylindrical parabolic PDE `v_t - A v_{xx} - C v = 0` under the
moving-boundary gauge transformation `y(ξ, t) = g(ξ / l(t), t) v(ξ / l(t), t)` to the
nondegenerate moving-boundary equation `y_t - (a_ε y_ξ)_ξ = 0`. -/
theorem gauge_pullback_pde {α L₀ k γ ε x t : ℝ} {v : ℝ → ℝ → ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hε : 0 < ε) (ht : 0 < t)
    (hv_space : ContDiffAt ℝ 2 (fun ξ ↦ v ξ t) x)
    (hv_joint : DifferentiableAt ℝ (Function.uncurry v) (x, t))
    (hpde : deriv (fun s ↦ v x s) t -
      gaugeA α L₀ k γ ε x t * deriv (fun ξ ↦ deriv (fun ζ ↦ v ζ t) ξ) x -
      gaugeC α L₀ k γ ε x t * v x t = 0) :
    let l := movingBoundary L₀ k γ
    let y : ℝ → ℝ → ℝ := fun ξ s ↦ gaugeFactor α L₀ k γ ε (ξ / l s) s * v (ξ / l s) s
    ContDiffAt ℝ 2 (fun ξ ↦ y ξ t) (l t * x) ∧
    DifferentiableAt ℝ (fun s ↦ y (l t * x) s) t ∧
    DifferentiableAt ℝ (fun ξ ↦ regDiff α ε ξ * deriv (fun ζ ↦ y ζ t) ξ) (l t * x) ∧
    deriv (fun s ↦ y (l t * x) s) t -
      deriv (fun ξ ↦ regDiff α ε ξ * deriv (fun ζ ↦ y ζ t) ξ) (l t * x) = 0 := by
  intro l y
  have ht0 : 0 ≤ t := ht.le
  have ht1 : 0 < 1 + k * t := by nlinarith
  have hl : 0 < l t := movingBoundary_pos hL₀ hk ht0
  set q := k * γ / (1 + k * t)
  set p := l t ^ (α - 2)
  set g := fun ξ s ↦ gaugeFactor α L₀ k γ ε ξ s
  set b := fun ξ s ↦ cylRegDiff α L₀ k γ ε ξ s
  have hdiv_cancel : l t * x / l t = x := mul_div_cancel_left₀ x hl.ne'
  have hg_c2 : ContDiffAt ℝ 2 (fun ξ ↦ g ξ t) x :=
    ((contDiff_gaugeFactor_space hL₀ hk hε ht0).of_le (by simp)).contDiffAt
  have hu_c2 : ContDiffAt ℝ 2 (fun ξ ↦ g ξ t * v ξ t) x := hg_c2.mul hv_space
  have hu_c2' : ContDiffAt ℝ 2 (fun ξ ↦ g ξ t * v ξ t) (l t * x / l t) := by
    simpa [hdiv_cancel] using hu_c2
  have haff : ContDiffAt ℝ 2 (fun ξ : ℝ ↦ ξ / l t) (l t * x) :=
    contDiffAt_id.div_const (l t)
  have hy_c2 : ContDiffAt ℝ 2 (fun ξ ↦ y ξ t) (l t * x) := by
    change ContDiffAt ℝ 2 ((fun ξ ↦ g ξ t * v ξ t) ∘ fun ξ : ℝ ↦ ξ / l t) (l t * x)
    exact hu_c2'.comp (l t * x) haff
  have hv_comp := hasDerivAt_comp_div_movingBoundary (γ := γ) hL₀ hk ht0 hv_joint
  have hg_comp := hasDerivAt_comp_div_movingBoundary (γ := γ) hL₀ hk ht0
    (differentiableAt_gaugeFactor_uncurry (γ := γ) (x := x) hα1 hL₀ hε ht1)
  have hy_time : HasDerivAt (fun s ↦ y (l t * x) s)
      ((deriv (fun s ↦ g x s) t - q * x * deriv (fun ξ ↦ g ξ t) x) * v x t +
        g x t * (deriv (fun s ↦ v x s) t - q * x * deriv (fun ξ ↦ v ξ t) x)) t := by
    have hm := hg_comp.mul hv_comp
    convert hm using 1
    · rw [hdiv_cancel]
  have hu_diff_ev : ∀ᶠ ξ in 𝓝 x, DifferentiableAt ℝ (fun ζ ↦ g ζ t * v ζ t) ξ := by
    filter_upwards [hu_c2.eventually (by simp)] with ξ hξ
    exact hξ.differentiableAt (by norm_num)
  have hflux_eq : (fun ξ ↦ regDiff α ε ξ * deriv (fun ζ ↦ y ζ t) ξ) =ᶠ[𝓝 (l t * x)]
      fun ξ ↦ l t ^ (α - 1) * (b (ξ / l t) t * deriv (fun ζ ↦ g ζ t * v ζ t) (ξ / l t)) := by
    have hcont : ContinuousAt (fun ξ : ℝ ↦ ξ / l t) (l t * x) := continuousAt_id.div_const (l t)
    have hev : ∀ᶠ ξ in 𝓝 (l t * x), DifferentiableAt ℝ (fun ζ ↦ g ζ t * v ζ t) (ξ / l t) :=
      hcont.eventually (by simpa [hdiv_cancel] using hu_diff_ev)
    filter_upwards [hev] with ξ hξ
    have hd_aff : HasDerivAt (fun ζ : ℝ ↦ ζ / l t) (l t)⁻¹ ξ := by
      simpa using (hasDerivAt_id ξ).div_const (l t)
    have hy_x' : HasDerivAt (fun ζ ↦ y ζ t) (deriv (fun ζ ↦ g ζ t * v ζ t) (ξ / l t) * (l t)⁻¹)
        ξ := by
      change HasDerivAt ((fun ζ ↦ g ζ t * v ζ t) ∘ fun ζ ↦ ζ / l t) _ ξ
      exact hξ.hasDerivAt.comp ξ hd_aff
    have ha : regDiff α ε ξ = l t ^ α * b (ξ / l t) t := by
      have := regDiff_mul_movingBoundary (α := α) (γ := γ) (ε := ε) hL₀ hk ht0 (ξ / l t)
      rwa [mul_div_cancel₀ ξ hl.ne'] at this
    rw [hy_x'.deriv, ha]
    have hpow : l t ^ α * (l t)⁻¹ = l t ^ (α - 1) := by
      rw [rpow_sub hl, rpow_one, div_eq_mul_inv]
    calc
      l t ^ α * b (ξ / l t) t * (deriv (fun ζ ↦ g ζ t * v ζ t) (ξ / l t) * (l t)⁻¹)
        = (l t ^ α * (l t)⁻¹) * (b (ξ / l t) t * deriv (fun ζ ↦ g ζ t * v ζ t) (ξ / l t)) := by
          ring
      _ = l t ^ (α - 1) * (b (ξ / l t) t * deriv (fun ζ ↦ g ζ t * v ζ t) (ξ / l t)) := by
          rw [hpow]
  have hv_c1_ev : ∀ᶠ ξ in 𝓝 x, DifferentiableAt ℝ (fun ζ ↦ v ζ t) ξ := by
    filter_upwards [hv_space.eventually (by simp)] with ξ hξ
    exact hξ.differentiableAt (by norm_num)
  have hprod_eq : (fun ξ ↦ b ξ t * deriv (fun ζ ↦ g ζ t * v ζ t) ξ) =ᶠ[𝓝 x]
      fun ξ ↦ (b ξ t * deriv (fun ζ ↦ g ζ t) ξ) * v ξ t +
        (b ξ t * g ξ t) * deriv (fun ζ ↦ v ζ t) ξ := by
    filter_upwards [hv_c1_ev] with ξ hξ
    have hgξ : DifferentiableAt ℝ (fun ζ ↦ g ζ t) ξ :=
      ((contDiff_gaugeFactor_space hL₀ hk hε ht0).differentiable (by norm_num)).differentiableAt
    rw [deriv_fun_mul hgξ hξ]
    ring
  have hbg'_diff : DifferentiableAt ℝ (fun ξ ↦ b ξ t * deriv (fun ζ ↦ g ζ t) ξ) x := by
    have hb_cd : ContDiff ℝ 1 (fun ξ ↦ b ξ t) := by
      have hr : 0 < ε / l t := div_pos hε hl
      exact ((by simpa [b, cylRegDiff_apply, regDiff_def] using
        contDiff_regDiff (α := α) hr : ContDiff ℝ (⊤ : ℕ∞) (fun ξ ↦ b ξ t)).of_le (by simp))
    have hg'_cd : ContDiff ℝ 1 (fun ξ ↦ deriv (fun ζ ↦ g ζ t) ξ) :=
      ((contDiff_gaugeFactor_space (α := α) (L₀ := L₀) (k := k) (γ := γ)
        (ε := ε) hL₀ hk hε ht0).of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv'
    exact ((hb_cd.mul hg'_cd).differentiable one_ne_zero).differentiableAt
  have hbg_diff : HasDerivAt (fun ξ ↦ b ξ t * g ξ t)
      (deriv (fun ξ ↦ b ξ t) x * g x t + b x t * deriv (fun ξ ↦ g ξ t) x) x :=
    ((hasDerivAt_cylRegDiff_space hL₀ hk hε ht0 x).differentiableAt.hasDerivAt).mul
      ((hasDerivAt_gaugeFactor_space hα1 hL₀ hε ht1).differentiableAt.hasDerivAt)
  have hv1_diff : DifferentiableAt ℝ (fun ξ ↦ v ξ t) x :=
    hv_space.differentiableAt (by norm_num)
  have hv2_diff : DifferentiableAt ℝ (fun ξ ↦ deriv (fun ζ ↦ v ζ t) ξ) x :=
    (hv_space.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hbu_deriv : HasDerivAt (fun ξ ↦ b ξ t * deriv (fun ζ ↦ g ζ t * v ζ t) ξ)
      (deriv (fun ξ ↦ b ξ t * deriv (fun ζ ↦ g ζ t) ξ) x * v x t +
        (2 * b x t * deriv (fun ξ ↦ g ξ t) x + deriv (fun ξ ↦ b ξ t) x * g x t) *
          deriv (fun ξ ↦ v ξ t) x +
        b x t * g x t * deriv (fun ξ ↦ deriv (fun ζ ↦ v ζ t) ξ) x) x := by
    have hsum := (hbg'_diff.hasDerivAt.mul hv1_diff.hasDerivAt).add
      (hbg_diff.mul hv2_diff.hasDerivAt)
    have hsum' := hsum.congr_of_eventuallyEq hprod_eq
    convert hsum' using 1
    ring
  have hflux_deriv : HasDerivAt (fun ξ ↦ regDiff α ε ξ * deriv (fun ζ ↦ y ζ t) ξ)
      (p * (deriv (fun ξ ↦ b ξ t * deriv (fun ζ ↦ g ζ t) ξ) x * v x t +
        (2 * b x t * deriv (fun ξ ↦ g ξ t) x + deriv (fun ξ ↦ b ξ t) x * g x t) *
          deriv (fun ξ ↦ v ξ t) x +
        b x t * g x t * deriv (fun ξ ↦ deriv (fun ζ ↦ v ζ t) ξ) x)) (l t * x) := by
    have haff' : HasDerivAt (fun ξ : ℝ ↦ ξ / l t) (l t)⁻¹ (l t * x) := by
      simpa using (hasDerivAt_id (l t * x)).div_const (l t)
    have hcomp := ((hdiv_cancel.symm ▸ hbu_deriv).comp (l t * x) haff').const_mul (l t ^ (α - 1))
    have hcomp' := hcomp.congr_of_eventuallyEq hflux_eq
    have hpow : l t ^ (α - 1) * (l t)⁻¹ = p := by
      simp only [p]
      rw [show α - 2 = (α - 1) - 1 by ring, rpow_sub hl (α - 1) 1, rpow_one, div_eq_mul_inv]
    convert hcomp' using 1
    simp only [hdiv_cancel]
    rw [← hpow]
    ring
  refine ⟨hy_c2, hy_time.differentiableAt, hflux_deriv.differentiableAt, ?_⟩
  rw [hy_time.deriv, hflux_deriv.deriv]
  have hgpos : 0 < g x t := gaugeFactor_pos hL₀ hk hε ht0 x
  have hbpos : 0 < b x t := cylRegDiff_pos hL₀ hk hε ht0 x
  have hppos : 0 < p := rpow_pos_of_pos hl _
  have hvx_cancel :
      q * x * g x t + p * (2 * b x t * deriv (fun ξ ↦ g ξ t) x +
        deriv (fun ξ ↦ b ξ t) x * g x t) = 0 := by
    have hdiv := deriv_gaugeFactor_div (γ := γ) (x := x) hα1 hL₀ hk hε ht0
    have hmul : deriv (fun ξ ↦ g ξ t) x =
        (-(deriv (fun ξ ↦ b ξ t) x) / (2 * b x t) - q / (2 * p) * x / b x t) * g x t := by
      rw [← hdiv, div_mul_cancel₀ _ hgpos.ne']
    rw [hmul]
    field_simp [hbpos.ne', hppos.ne']
    ring
  have hC := gaugeC_eq_deriv (γ := γ) (x := x) hα1 hL₀ hk hε ht0
  have hC_mul : gaugeC α L₀ k γ ε x t * g x t =
      p * deriv (fun ξ ↦ b ξ t * deriv (fun ζ ↦ g ζ t) ξ) x +
      q * x * deriv (fun ξ ↦ g ξ t) x - deriv (fun s ↦ g x s) t := by
    rw [hC, div_mul_cancel₀ _ hgpos.ne']
  have hA_eq : gaugeA α L₀ k γ ε x t = p * b x t := rfl
  calc
    (deriv (fun s ↦ g x s) t - q * x * deriv (fun ξ ↦ g ξ t) x) * v x t +
        g x t * (deriv (fun s ↦ v x s) t - q * x * deriv (fun ξ ↦ v ξ t) x) -
      p * (deriv (fun ξ ↦ b ξ t * deriv (fun ζ ↦ g ζ t) ξ) x * v x t +
        (2 * b x t * deriv (fun ξ ↦ g ξ t) x + deriv (fun ξ ↦ b ξ t) x * g x t) *
          deriv (fun ξ ↦ v ξ t) x +
        b x t * g x t * deriv (fun ξ ↦ deriv (fun ζ ↦ v ζ t) ξ) x)
      = g x t * (deriv (fun s ↦ v x s) t -
          gaugeA α L₀ k γ ε x t * deriv (fun ξ ↦ deriv (fun ζ ↦ v ζ t) ξ) x -
          gaugeC α L₀ k γ ε x t * v x t) -
        (q * x * g x t + p * (2 * b x t * deriv (fun ξ ↦ g ξ t) x +
          deriv (fun ξ ↦ b ξ t) x * g x t)) * deriv (fun ξ ↦ v ξ t) x := by
        rw [hA_eq]
        linear_combination hC_mul * v x t
    _ = 0 := by rw [hpde, hvx_cancel]; ring

end Papers.arxiv_2511_05783
