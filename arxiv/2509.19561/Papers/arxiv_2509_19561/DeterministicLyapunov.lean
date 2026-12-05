module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Jalal Fadili, Vyacheslav
   Kungurtsev, "Inexact and Stochastic Gradient Optimization Algorithms with Inertia and Hessian
   Driven Damping", arXiv:2509.19561, https://arxiv.org/abs/2509.19561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19561.AlgorithmDefs

import Papers.arxiv_2509_19561.AuxLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Lyapunov Analysis for I-IGAHD

Single-step Lyapunov velocity identities, quadratic-form lower bounds, and the deterministic
Lyapunov energy recursion for the Inexact Inertial Gradient Algorithm with Hessian Driven Damping
(I-IGAHD), formalized over canonical `Mathlib` and `TauCeti` inner product space and smoothness
infrastructure under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.19561».detQuadForm`, `Papers.«arxiv-2509.19561».detQuadForm_ge_margin`,
  `Papers.«arxiv-2509.19561».detQuadForm_ge_margin_of_lt_two_sqrt`,
  `Papers.«arxiv-2509.19561».detQuadForm_add_shift_ge`,
  `Papers.«arxiv-2509.19561».detQuadForm_add_two_sq_nonneg`,
  `Papers.«arxiv-2509.19561».detQuadForm_ge_quarter_sub_two_mul_sq`: quadratic gradient form and
  its coercivity lower bounds (for `β ≤ √s / 2`, `β < 2 * √s`, and shifted unconditional damping
  over `0 ≤ β ≤ 2 * √s`).
* `Papers.«arxiv-2509.19561».lyapStartIndex`, `Papers.«arxiv-2509.19561».quadFormStartIndex`,
  `Papers.«arxiv-2509.19561».four_thirds_le_timeScale_succ_of_ge`: explicit burn-in indices.
* `Papers.«arxiv-2509.19561».stepLyapVec`, `Papers.«arxiv-2509.19561».stepLyapEnergy`,
  `Papers.«arxiv-2509.19561».oneStep_lyapVec_sub`,
  `Papers.«arxiv-2509.19561».oneStep_lyap_ineq_raw`,
  `Papers.«arxiv-2509.19561».oneStep_lyap_ineq_raw_coercive`,
  `Papers.«arxiv-2509.19561».oneStep_lyap_ineq_margin`,
  `Papers.«arxiv-2509.19561».oneStep_lyap_ineq_margin_of_lt_two_sqrt`,
  `Papers.«arxiv-2509.19561».uncondQuadMargin_nonneg`,
  `Papers.«arxiv-2509.19561».oneStep_lyap_ineq_uncond`: single-step Lyapunov estimates.
* `Papers.«arxiv-2509.19561».detLyapVec_succ_sub`, `Papers.«arxiv-2509.19561».lyaperr_partial`,
  `Papers.«arxiv-2509.19561».lyaperr_partial_with_ratio`,
  `Papers.«arxiv-2509.19561».lyaperr_partial_of_lt_two_sqrt`,
  `Papers.«arxiv-2509.19561».lyaperr_partial_zero_beta`, `Papers.«arxiv-2509.19561».lyaperr`,
  `Papers.«arxiv-2509.19561».lyaperr_exists`: deterministic I-IGAHD Lyapunov inequalities.
-/

public noncomputable section

namespace Papers.arxiv_2509_19561

open scoped InnerProductSpace

/-! ### Quadratic Form and Burn-in Index -/

section QuadForm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic form in `(X, Y) = (∇f(x_k), ∇f(y_k))` in the single-step Lyapunov estimate. -/
def detQuadForm (s β t : ℝ) (X Y : H) : ℝ :=
  t * β * √s * ⟪Y, X⟫_ℝ + (s / 2) * ‖Y‖ ^ 2 + (s / 2) * (t - 1) * ‖X - Y‖ ^ 2
/-- Defining formula for `detQuadForm`. -/
theorem detQuadForm_def (s β t : ℝ) : (detQuadForm (H := H) s β t) = fun X Y ↦
    t * β * √s * ⟪Y, X⟫_ℝ + (s / 2) * ‖Y‖ ^ 2 + (s / 2) * (t - 1) * ‖X - Y‖ ^ 2 := by rfl
/-- Fully applied formula for `detQuadForm`. -/
@[simp, grind =] theorem detQuadForm_apply (s β t : ℝ) (X Y : H) : detQuadForm s β t X Y =
    t * β * √s * ⟪Y, X⟫_ℝ + (s / 2) * ‖Y‖ ^ 2 + (s / 2) * (t - 1) * ‖X - Y‖ ^ 2 := by rfl

private lemma detQuadForm_ge_of_disc {s β t ε : ℝ} (hs : 0 < s) (ht : (4 : ℝ) / 3 ≤ t)
    (hdisc : (t * (β * √s - s) + s) ^ 2 ≤ 4 * ((s / 2) * (t - 1)) * (((s - ε) / 2) * t))
    (X Y : H) : (ε / 2) * t * ‖Y‖ ^ 2 ≤ detQuadForm s β t X Y := by
  let a : ℝ := (s / 2) * (t - 1)
  let b : ℝ := t * (β * √s - s) + s
  let c : ℝ := ((s - ε) / 2) * t
  have ha_pos : 0 < a := mul_pos (half_pos hs) (by linarith)
  have hquad_eq : detQuadForm s β t X Y - (ε / 2) * t * ‖Y‖ ^ 2 =
      a * ‖X‖ ^ 2 + b * ⟪X, Y⟫_ℝ + c * ‖Y‖ ^ 2 := by
    rw [detQuadForm_apply, real_inner_comm X Y, norm_sub_sq_real]; dsimp only [a, b, c]; ring
  have hinner_ge : -(|b| * ‖X‖ * ‖Y‖) ≤ b * ⟪X, Y⟫_ℝ := neg_le_of_abs_le <| by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm X Y) (abs_nonneg b)
  have hmul_pos : 0 ≤ 4 * a * (a * ‖X‖ ^ 2 + b * ⟪X, Y⟫_ℝ + c * ‖Y‖ ^ 2) := by
    have h1 : (2 * a * ‖X‖ - |b| * ‖Y‖) ^ 2 =
        4 * a ^ 2 * ‖X‖ ^ 2 - 4 * a * (|b| * ‖X‖ * ‖Y‖) + b ^ 2 * ‖Y‖ ^ 2 := by
      rw [sub_sq, mul_pow (2 * a), mul_pow |b|, sq_abs]; ring
    have hdisc' : b ^ 2 ≤ 4 * a * c := hdisc
    have hdisc_y : b ^ 2 * ‖Y‖ ^ 2 ≤ 4 * a * c * ‖Y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hdisc' (sq_nonneg ‖Y‖)
    have h2 : 4 * a * (a * ‖X‖ ^ 2 + b * ⟪X, Y⟫_ℝ + c * ‖Y‖ ^ 2) =
        4 * a ^ 2 * ‖X‖ ^ 2 + 4 * a * (b * ⟪X, Y⟫_ℝ) + 4 * a * c * ‖Y‖ ^ 2 := by ring
    linarith [sq_nonneg (2 * a * ‖X‖ - |b| * ‖Y‖),
      mul_le_mul_of_nonneg_left hinner_ge (by positivity : 0 ≤ 4 * a)]
  nlinarith

/-- Coercivity lower bound on `detQuadForm`: for `0 < s`, `0 ≤ β ≤ √s / 2`, `4 / 3 ≤ t`, and
`ε ≤ β * (2 * √s - β)`, we have `(ε / 2) * t * ‖Y‖ ^ 2 ≤ detQuadForm s β t X Y`. -/
theorem detQuadForm_ge_margin {s β t ε : ℝ} (hs : 0 < s) (hβ0 : 0 ≤ β) (hβ : β ≤ √s / 2)
    (ht : (4 : ℝ) / 3 ≤ t) (hε : ε ≤ β * (2 * √s - β)) (X Y : H) :
    (ε / 2) * t * ‖Y‖ ^ 2 ≤ detQuadForm s β t X Y := by
  refine detQuadForm_ge_of_disc hs ht ?_ X Y
  have hsq : √s ^ 2 = s := Real.sq_sqrt hs.le
  have hc_ge : ((√s - β) ^ 2 / 2) * t ≤ ((s - ε) / 2) * t := by
    have hid : (√s - β) ^ 2 = s - β * (2 * √s - β) := by nlinarith [hsq]
    nlinarith
  have h4ac_ge : s * (t - 1) * t * (√s - β) ^ 2 ≤
      4 * ((s / 2) * (t - 1)) * (((s - ε) / 2) * t) := by
    have hmul := mul_le_mul_of_nonneg_left hc_ge
      (mul_nonneg (mul_nonneg zero_le_two hs.le) (by linarith : 0 ≤ t - 1))
    linarith [show 4 * ((s / 2) * (t - 1)) * (((s - ε) / 2) * t) =
      2 * s * (t - 1) * (((s - ε) / 2) * t) by ring]
  have hβ_sq : β ^ 2 ≤ s / 4 := by nlinarith [Real.sqrt_nonneg s, hsq]
  have hid_diff : s * (t - 1) * t * (√s - β) ^ 2 - (t * (β * √s - s) + s) ^ 2 =
      s * (t * (s - β ^ 2) - s) := by
    have hpoly : ∀ u : ℝ, u ^ 2 * (t - 1) * t * (u - β) ^ 2 -
        (t * (β * u - u ^ 2) + u ^ 2) ^ 2 = u ^ 2 * (t * (u ^ 2 - β ^ 2) - u ^ 2) :=
      fun _ ↦ by ring
    simpa only [hsq] using hpoly √s
  linarith [mul_nonneg hs.le (by nlinarith : 0 ≤ t * (s - β ^ 2) - s)]

/-- Coercivity lower bound on `detQuadForm` over the full damping range once `t` is large enough
that `2 * β * √s ≤ ε * t`, `0 ≤ ε`, and `ε ≤ β * (2 * √s - β) / 2`. -/
theorem detQuadForm_ge_margin_of_lt_two_sqrt {s β t ε : ℝ} (hs : 0 < s)
    (ht : (4 : ℝ) / 3 ≤ t) (hε0 : 0 ≤ ε) (hε : ε ≤ β * (2 * √s - β) / 2)
    (hεt : 2 * β * √s ≤ ε * t) (X Y : H) :
    (ε / 2) * t * ‖Y‖ ^ 2 ≤ detQuadForm s β t X Y := by
  refine detQuadForm_ge_of_disc hs ht ?_ X Y
  have hsq : √s ^ 2 = s := Real.sq_sqrt hs.le
  have hid : 4 * ((s / 2) * (t - 1)) * (((s - ε) / 2) * t) - (t * (β * √s - s) + s) ^ 2 =
      s * ((2 * β * √s - β ^ 2 - ε) * t ^ 2 - (2 * β * √s - s - ε) * t - s) := by
    have hpoly : ∀ u : ℝ, 4 * ((u ^ 2 / 2) * (t - 1)) * (((u ^ 2 - ε) / 2) * t) -
        (t * (β * u - u ^ 2) + u ^ 2) ^ 2 =
        u ^ 2 * ((2 * β * u - β ^ 2 - ε) * t ^ 2 - (2 * β * u - u ^ 2 - ε) * t - u ^ 2) :=
      fun _ ↦ by ring
    simpa only [hsq] using hpoly √s
  have hε_le : ε ≤ 2 * β * √s - β ^ 2 - ε := by linarith
  have ht2 : ε * t ^ 2 ≤ (2 * β * √s - β ^ 2 - ε) * t ^ 2 :=
    mul_le_mul_of_nonneg_right hε_le (sq_nonneg t)
  have hquad_nn : 0 ≤ (2 * β * √s - β ^ 2 - ε) * t ^ 2 - (2 * β * √s - s - ε) * t - s := by
    have hsplit : ε * t ^ 2 - (2 * β * √s - s - ε) * t - s =
        t * (ε * t - 2 * β * √s) + s * (t - 1) + ε * t := by ring
    have h1 : 0 ≤ t * (ε * t - 2 * β * √s) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ s * (t - 1) := mul_nonneg hs.le (by linarith)
    have h3 : 0 ≤ ε * t := mul_nonneg hε0 (by linarith)
    linarith
  linarith [mul_nonneg hs.le hquad_nn]

/-- Shifted coercivity lower bound on `detQuadForm`: adding `(3 / 64) * s * t * ‖X‖ ^ 2` gives a
uniform `(1 / 32) * s * t * ‖Y‖ ^ 2` lower bound for every `0 ≤ β ≤ √s / 2` and `4 / 3 ≤ t`,
independent of any lower damping ratio `β / √s`. -/
theorem detQuadForm_add_shift_ge {s β t : ℝ} (hs : 0 < s) (hβ0 : 0 ≤ β) (hβ : β ≤ √s / 2)
    (ht : (4 : ℝ) / 3 ≤ t) (X Y : H) :
    (1 / 32 : ℝ) * s * t * ‖Y‖ ^ 2 ≤
      detQuadForm s β t X Y + (3 / 64 : ℝ) * s * t * ‖X‖ ^ 2 := by
  let a : ℝ := (s / 2) * (t - 1) + (3 / 64 : ℝ) * s * t
  let b : ℝ := t * (β * √s - s) + s
  let c : ℝ := (15 / 32 : ℝ) * s * t
  have ht1 : 0 ≤ t - 1 := by linarith
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hquad_eq : detQuadForm s β t X Y + (3 / 64 : ℝ) * s * t * ‖X‖ ^ 2 -
      (1 / 32 : ℝ) * s * t * ‖Y‖ ^ 2 = a * ‖X‖ ^ 2 + b * ⟪X, Y⟫_ℝ + c * ‖Y‖ ^ 2 := by
    rw [detQuadForm_apply, real_inner_comm X Y, norm_sub_sq_real]; dsimp only [a, b, c]; ring
  have hinner_ge : -(|b| * ‖X‖ * ‖Y‖) ≤ b * ⟪X, Y⟫_ℝ := neg_le_of_abs_le <| by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm X Y) (abs_nonneg b)
  have hdisc : b ^ 2 ≤ 4 * a * c := by
    have hsq : √s ^ 2 = s := Real.sq_sqrt hs.le
    have hb_low : -(s * (t - 1)) ≤ b := by
      have : 0 ≤ t * β * √s := mul_nonneg (mul_nonneg (by linarith) hβ0) (Real.sqrt_nonneg s)
      dsimp only [b]; linarith
    have hb_up : b ≤ s * (t - 1) := by
      have h1 : t * β * √s ≤ (1 / 2 : ℝ) * s * t := by
        nlinarith [Real.sqrt_nonneg s, hsq, show 0 ≤ t * √s by positivity]
      have hst : 2 * s ≤ (3 / 2 : ℝ) * s * t := by nlinarith
      have hb_eq : b = t * β * √s - s * t + s := by dsimp only [b]; ring
      linarith
    have hb_sq : b ^ 2 ≤ (s * (t - 1)) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hb_low) (sub_nonneg.2 hb_up)]
    have hpoly : 4 * a * c - (s * (t - 1)) ^ 2 =
        s ^ 2 * (13 * t ^ 2 + 32 * (17 * t - 16)) / 512 := by
      dsimp only [a, c]; ring
    have hdiff : 0 ≤ 4 * a * c - (s * (t - 1)) ^ 2 := by
      rw [hpoly]
      have h17 : 0 ≤ 17 * t - 16 := by linarith
      positivity
    linarith
  have hmul_pos : 0 ≤ 4 * a * (a * ‖X‖ ^ 2 + b * ⟪X, Y⟫_ℝ + c * ‖Y‖ ^ 2) := by
    have h1 : (2 * a * ‖X‖ - |b| * ‖Y‖) ^ 2 =
        4 * a ^ 2 * ‖X‖ ^ 2 - 4 * a * (|b| * ‖X‖ * ‖Y‖) + b ^ 2 * ‖Y‖ ^ 2 := by
      rw [sub_sq, mul_pow (2 * a), mul_pow |b|, sq_abs]; ring
    have hdisc_y : b ^ 2 * ‖Y‖ ^ 2 ≤ 4 * a * c * ‖Y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hdisc (sq_nonneg ‖Y‖)
    have h2 : 4 * a * (a * ‖X‖ ^ 2 + b * ⟪X, Y⟫_ℝ + c * ‖Y‖ ^ 2) =
        4 * a ^ 2 * ‖X‖ ^ 2 + 4 * a * (b * ⟪X, Y⟫_ℝ) + 4 * a * c * ‖Y‖ ^ 2 := by ring
    linarith [sq_nonneg (2 * a * ‖X‖ - |b| * ‖Y‖),
      mul_le_mul_of_nonneg_left hinner_ge (by positivity : 0 ≤ 4 * a)]
  nlinarith

/-- Unconditional sum-of-squares lower bound on `detQuadForm`: adding `2 * s * ‖X‖ ^ 2` makes
`detQuadForm s β t X Y` nonnegative for every `0 ≤ s`, `0 ≤ β ≤ 2 * √s`, and `1 ≤ t`. -/
theorem detQuadForm_add_two_sq_nonneg {s β t : ℝ} (hs : 0 ≤ s) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 2 * √s) (ht : 1 ≤ t) (X Y : H) :
    0 ≤ detQuadForm s β t X Y + 2 * s * ‖X‖ ^ 2 := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  let b : ℝ := t * (β * √s - s) + s
  have hsq : √s ^ 2 = s := Real.sq_sqrt hs_pos.le
  have ht0 : 0 ≤ t := by linarith
  have hb_low : -(s * (t + 1)) ≤ b := by
    have h1 : 0 ≤ t * β * √s := mul_nonneg (mul_nonneg ht0 hβ0) (Real.sqrt_nonneg s)
    dsimp only [b]
    linarith [hs_pos.le]
  have hb_up : b ≤ s * (t + 1) := by
    have h1 : t * β * √s ≤ 2 * s * t := by
      nlinarith [Real.sqrt_nonneg s, hsq, show 0 ≤ t * √s by positivity]
    dsimp only [b]
    linarith
  have hb_abs : |b| ≤ s * (t + 1) := abs_le.2 ⟨hb_low, hb_up⟩
  have hinner_ge : -(s * (t + 1) * ‖X‖ * ‖Y‖) ≤ b * ⟪X, Y⟫_ℝ := by
    have h1 : -(|b| * ‖X‖ * ‖Y‖) ≤ b * ⟪X, Y⟫_ℝ := neg_le_of_abs_le <| by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm X Y) (abs_nonneg b)
    have h2 : |b| * ‖X‖ * ‖Y‖ ≤ s * (t + 1) * ‖X‖ * ‖Y‖ := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb_abs (norm_nonneg X)) (norm_nonneg Y)
    linarith
  have hexpand : detQuadForm s β t X Y + 2 * s * ‖X‖ ^ 2 =
      (s / 2) * (t + 3) * ‖X‖ ^ 2 + b * ⟪X, Y⟫_ℝ + (s / 2) * t * ‖Y‖ ^ 2 := by
    rw [detQuadForm_apply, real_inner_comm X Y, norm_sub_sq_real]
    dsimp only [b]
    ring
  have hsos : 2 * t * (detQuadForm s β t X Y + 2 * s * ‖X‖ ^ 2) ≥
      s * (t * ‖Y‖ - (t + 1) * ‖X‖) ^ 2 + s * (t - 1) * ‖X‖ ^ 2 := by
    rw [hexpand]
    have hid : 2 * t * ((s / 2) * (t + 3) * ‖X‖ ^ 2 + (-(s * (t + 1) * ‖X‖ * ‖Y‖)) +
        (s / 2) * t * ‖Y‖ ^ 2) =
        s * (t * ‖Y‖ - (t + 1) * ‖X‖) ^ 2 + s * (t - 1) * ‖X‖ ^ 2 := by ring
    nlinarith
  have hnonneg : 0 ≤ 2 * t * (detQuadForm s β t X Y + 2 * s * ‖X‖ ^ 2) := by
    have hterm1 : 0 ≤ s * (t * ‖Y‖ - (t + 1) * ‖X‖) ^ 2 := by positivity
    have hterm2 : 0 ≤ s * (t - 1) * ‖X‖ ^ 2 := by
      have : 0 ≤ t - 1 := by linarith
      positivity
    linarith
  nlinarith

/-- Shifted coercivity lower bound on `detQuadForm` over the full damping range
`0 ≤ β ≤ 2 * √s` once `2 ≤ t`: adding `2 * s * t * ‖X‖ ^ 2` yields
`(1 / 4 : ℝ) * s * t * ‖Y‖ ^ 2`. -/
theorem detQuadForm_ge_quarter_sub_two_mul_sq {s β t : ℝ} (hs : 0 ≤ s) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 2 * √s) (ht : 2 ≤ t) (X Y : H) :
    (1 / 4 : ℝ) * s * t * ‖Y‖ ^ 2 ≤ detQuadForm s β t X Y + 2 * s * t * ‖X‖ ^ 2 := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  let b : ℝ := t * (β * √s - s) + s
  have hsq : √s ^ 2 = s := Real.sq_sqrt hs_pos.le
  have ht0 : 0 ≤ t := by linarith
  have hb_low : -(s * (t + 1)) ≤ b := by
    have h1 : 0 ≤ t * β * √s := mul_nonneg (mul_nonneg ht0 hβ0) (Real.sqrt_nonneg s)
    dsimp only [b]
    linarith [hs_pos.le]
  have hb_up : b ≤ s * (t + 1) := by
    have h1 : t * β * √s ≤ 2 * s * t := by
      nlinarith [Real.sqrt_nonneg s, hsq, show 0 ≤ t * √s by positivity]
    dsimp only [b]
    linarith
  have hb_abs : |b| ≤ s * (t + 1) := abs_le.2 ⟨hb_low, hb_up⟩
  have hinner_ge : -(s * (t + 1) * ‖X‖ * ‖Y‖) ≤ b * ⟪X, Y⟫_ℝ := by
    have h1 : -(|b| * ‖X‖ * ‖Y‖) ≤ b * ⟪X, Y⟫_ℝ := neg_le_of_abs_le <| by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm X Y) (abs_nonneg b)
    have h2 : |b| * ‖X‖ * ‖Y‖ ≤ s * (t + 1) * ‖X‖ * ‖Y‖ := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb_abs (norm_nonneg X)) (norm_nonneg Y)
    linarith
  have hexpand : detQuadForm s β t X Y + 2 * s * t * ‖X‖ ^ 2 - (1 / 4 : ℝ) * s * t * ‖Y‖ ^ 2 =
      (s / 2) * (5 * t - 1) * ‖X‖ ^ 2 + b * ⟪X, Y⟫_ℝ + (s / 4) * t * ‖Y‖ ^ 2 := by
    rw [detQuadForm_apply, real_inner_comm X Y, norm_sub_sq_real]
    dsimp only [b]
    ring
  have hsos : 4 * t * (detQuadForm s β t X Y + 2 * s * t * ‖X‖ ^ 2 -
        (1 / 4 : ℝ) * s * t * ‖Y‖ ^ 2) ≥
      s * (t * ‖Y‖ - 2 * (t + 1) * ‖X‖) ^ 2 + 2 * s * (3 * t + 1) * (t - 2) * ‖X‖ ^ 2 := by
    rw [hexpand]
    have hid : 4 * t * ((s / 2) * (5 * t - 1) * ‖X‖ ^ 2 + (-(s * (t + 1) * ‖X‖ * ‖Y‖)) +
        (s / 4) * t * ‖Y‖ ^ 2) =
        s * (t * ‖Y‖ - 2 * (t + 1) * ‖X‖) ^ 2 + 2 * s * (3 * t + 1) * (t - 2) * ‖X‖ ^ 2 := by
      ring
    nlinarith
  have hnonneg : 0 ≤ 4 * t * (detQuadForm s β t X Y + 2 * s * t * ‖X‖ ^ 2 -
      (1 / 4 : ℝ) * s * t * ‖Y‖ ^ 2) := by
    have hterm1 : 0 ≤ s * (t * ‖Y‖ - 2 * (t + 1) * ‖X‖) ^ 2 := by positivity
    have hterm2 : 0 ≤ 2 * s * (3 * t + 1) * (t - 2) * ‖X‖ ^ 2 := by
      have ht2 : 0 ≤ t - 2 := by linarith
      have ht3 : 0 ≤ 3 * t + 1 := by linarith
      positivity
    linarith
  have hdiff : 0 ≤ detQuadForm s β t X Y + 2 * s * t * ‖X‖ ^ 2 -
      (1 / 4 : ℝ) * s * t * ‖Y‖ ^ 2 := by
    nlinarith
  linarith

end QuadForm

section BurnInIndex

/-- Explicit burn-in starting index `k₀ = ⌈(4 / 3) * (α - 1)⌉₊ + 2` ensuring `2 ≤ k₀` and
`4 / 3 ≤ timeScale α (k + 1)` for all `k ≥ k₀` when `1 < α`. -/
def lyapStartIndex (α : ℝ) : ℕ := Nat.ceil ((4 : ℝ) / 3 * (α - 1)) + 2
/-- Defining formula for `lyapStartIndex`. -/
theorem lyapStartIndex_def (α : ℝ) :
    lyapStartIndex α = Nat.ceil ((4 : ℝ) / 3 * (α - 1)) + 2 := by rfl
/-- `lyapStartIndex α` is at least `2`. -/
theorem two_le_lyapStartIndex (α : ℝ) : 2 ≤ lyapStartIndex α := by rw [lyapStartIndex_def]; omega
/-- `lyapStartIndex α` is at least `1`. -/
theorem one_le_lyapStartIndex (α : ℝ) : 1 ≤ lyapStartIndex α := by rw [lyapStartIndex_def]; omega

/-- Linear burn-in inequality `4 * (α - 1) ≤ 3 * k` for all `k ≥ lyapStartIndex α`. -/
theorem mul_sub_le_three_mul_of_ge_lyapStartIndex {α : ℝ} {k : ℕ} (hk : lyapStartIndex α ≤ k) :
    4 * (α - 1) ≤ 3 * (k : ℝ) := by
  rw [lyapStartIndex_def] at hk
  have hk_real : (Nat.ceil ((4 : ℝ) / 3 * (α - 1)) : ℝ) ≤ (k : ℝ) := by exact_mod_cast by omega
  linarith [Nat.le_ceil ((4 : ℝ) / 3 * (α - 1))]

/-- Lower bound `4 / 3 ≤ timeScale α (k + 1)` for all `k ≥ lyapStartIndex α` when `1 < α`. -/
theorem four_thirds_le_timeScale_succ_of_ge {α : ℝ} (hα : 1 < α) {k : ℕ}
    (hk : lyapStartIndex α ≤ k) : (4 : ℝ) / 3 ≤ timeScale α (k + 1) :=
  four_thirds_le_timeScale_succ hα (mul_sub_le_three_mul_of_ge_lyapStartIndex hk)

/-- Burn-in index for the full damping regime `0 ≤ β < 2 * √s`, ensuring `lyapStartIndex α ≤ k`
and `2 * β * √s ≤ (β * (2 * √s - β) / 2) * timeScale α (k + 1)` when `0 < β`. -/
def quadFormStartIndex (α s β : ℝ) : ℕ :=
  if β ≤ 0 then lyapStartIndex α
  else max (lyapStartIndex α)
    (Nat.ceil (2 * β * √s * (α - 1) / (β * (2 * √s - β) / 2)) + 1)
/-- Defining formula for `quadFormStartIndex`. -/
theorem quadFormStartIndex_def (α s β : ℝ) :
    quadFormStartIndex α s β = if β ≤ 0 then lyapStartIndex α
      else max (lyapStartIndex α)
        (Nat.ceil (2 * β * √s * (α - 1) / (β * (2 * √s - β) / 2)) + 1) := by rfl
/-- `lyapStartIndex α ≤ quadFormStartIndex α s β`. -/
theorem lyapStartIndex_le_quadFormStartIndex (α s β : ℝ) :
    lyapStartIndex α ≤ quadFormStartIndex α s β := by
  rw [quadFormStartIndex_def]; split_ifs
  · exact le_rfl
  · exact le_max_left _ _
/-- Margin condition `2 * β * √s ≤ (β * (2 * √s - β) / 2) * timeScale α (k + 1)` once
`quadFormStartIndex α s β ≤ k`, `1 < α`, `0 < s`, and `0 < β < 2 * √s`. -/
theorem margin_timeScale_le_of_ge_quadFormStartIndex {α s β : ℝ} (hα : 1 < α) (hs : 0 < s)
    (hβ0 : 0 < β) (hβ : β < 2 * √s) {k : ℕ} (hk : quadFormStartIndex α s β ≤ k) :
    2 * β * √s ≤ (β * (2 * √s - β) / 2) * timeScale α (k + 1) := by
  have hnot : ¬ β ≤ 0 := not_le.2 hβ0
  rw [quadFormStartIndex_def, ite_eq_right_iff.2 fun h ↦ (hnot h).elim] at hk
  have hk_ceil : Nat.ceil (2 * β * √s * (α - 1) / (β * (2 * √s - β) / 2)) ≤ k :=
    le_trans (Nat.le_succ _) ((le_max_right _ _).trans hk)
  have hreal : 2 * β * √s * (α - 1) / (β * (2 * √s - β) / 2) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk_ceil)
  have hε_pos : 0 < β * (2 * √s - β) / 2 := by
    have : 0 < 2 * √s - β := sub_pos.2 hβ
    positivity
  have hα_pos : 0 < α - 1 := sub_pos.2 hα
  rw [div_le_iff₀ hε_pos] at hreal
  rw [timeScale_succ]
  calc 2 * β * √s = (2 * β * √s * (α - 1)) / (α - 1) := by field_simp [hα_pos.ne']
    _ ≤ ((k : ℝ) * (β * (2 * √s - β) / 2)) / (α - 1) :=
        div_le_div_of_nonneg_right hreal hα_pos.le
    _ = (β * (2 * √s - β) / 2) * ((k : ℝ) / (α - 1)) := by ring

end BurnInIndex

/-! ### Single-Step Lyapunov Velocity and Energy Estimates -/

section SingleStep
variable {H : Type*}

/-- Single-step Lyapunov momentum vector
`v = xPrev - xStar + tCurr • (xCurr - xPrev + (βPrev * √sPrev) • gradf xPrev)`. -/
def stepLyapVec [AddCommGroup H] [Module ℝ H] (gradf : H → H)
    (xStar xPrev xCurr : H) (sPrev βPrev tCurr : ℝ) : H :=
  xPrev - xStar + tCurr • (xCurr - xPrev + (βPrev * √sPrev) • gradf xPrev)
/-- Defining formula for `stepLyapVec`. -/
theorem stepLyapVec_def [AddCommGroup H] [Module ℝ H] (gradf : H → H) :
    stepLyapVec gradf = fun xStar xPrev xCurr sPrev βPrev tCurr ↦
      xPrev - xStar + tCurr • (xCurr - xPrev + (βPrev * √sPrev) • gradf xPrev) := by rfl
/-- Fully applied formula for `stepLyapVec`. -/
@[simp, grind =]
theorem stepLyapVec_apply [AddCommGroup H] [Module ℝ H] (gradf : H → H)
    (xStar xPrev xCurr : H) (sPrev βPrev tCurr : ℝ) :
    stepLyapVec gradf xStar xPrev xCurr sPrev βPrev tCurr =
      xPrev - xStar + tCurr • (xCurr - xPrev + (βPrev * √sPrev) • gradf xPrev) := by rfl

/-- Single-step Lyapunov energy
`sCurr * tCurr ^ 2 * (f xCurr - f xStar) + (1 / 2) * ‖vCurr‖ ^ 2`. -/
def stepLyapEnergy [NormedAddCommGroup H] (f : H → ℝ) (xStar xCurr : H)
    (sCurr tCurr : ℝ) (vCurr : H) : ℝ :=
  sCurr * tCurr ^ 2 * (f xCurr - f xStar) + (1 / 2 : ℝ) * ‖vCurr‖ ^ 2
/-- Defining formula for `stepLyapEnergy`. -/
theorem stepLyapEnergy_def [NormedAddCommGroup H] (f : H → ℝ) :
    stepLyapEnergy f = fun xStar xCurr sCurr tCurr vCurr ↦
      sCurr * tCurr ^ 2 * (f xCurr - f xStar) + (1 / 2 : ℝ) * ‖vCurr‖ ^ 2 := by rfl
/-- Fully applied formula for `stepLyapEnergy`. -/
@[simp, grind =]
theorem stepLyapEnergy_apply [NormedAddCommGroup H] (f : H → ℝ) (xStar xCurr : H)
    (sCurr tCurr : ℝ) (vCurr : H) :
    stepLyapEnergy f xStar xCurr sCurr tCurr vCurr =
      sCurr * tCurr ^ 2 * (f xCurr - f xStar) + (1 / 2 : ℝ) * ‖vCurr‖ ^ 2 := by rfl

/-- Algebraic single-step Lyapunov velocity difference identity. -/
theorem oneStep_lyapVec_sub [AddCommGroup H] [Module ℝ H] (gradf : H → H)
    {α sCurr sPrev βCurr βPrev : ℝ} (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k)
    {xStar xPrev xCurr xNext yCurr MxCurr MxPrev MyCurr : H}
    (hy : yCurr = xCurr + alphaCoeff α k • (xCurr - xPrev) -
      (βCurr * √sCurr) • (gradf xCurr + MxCurr) +
      (βPrev * √sPrev * (1 - 1 / (k : ℝ))) • (gradf xPrev + MxPrev))
    (hx : xNext = yCurr - sCurr • (gradf yCurr + MyCurr)) :
    let vCurr := xPrev - xStar + timeScale α k • (xCurr - xPrev + (βPrev * √sPrev) • gradf xPrev)
    let vNext := xCurr - xStar +
      timeScale α (k + 1) • (xNext - xCurr + (βCurr * √sCurr) • gradf xCurr)
    let MCurr := (βCurr * √sCurr * timeScale α (k + 1)) • MxCurr -
      (βPrev * √sPrev * timeScale α k) • MxPrev + (sCurr * timeScale α (k + 1)) • MyCurr
    vNext - vCurr = -(sCurr * timeScale α (k + 1)) • gradf yCurr - MCurr := by
  dsimp only
  have hr2 : timeScale α (k + 1) * (βPrev * √sPrev * (1 - 1 / (k : ℝ))) =
      timeScale α k * (βPrev * √sPrev) := by
    rw [show timeScale α (k + 1) * (βPrev * √sPrev * (1 - 1 / (k : ℝ))) =
      βPrev * √sPrev * (timeScale α (k + 1) * (1 - 1 / (k : ℝ))) by ring,
      timeScale_mul_one_sub_inv hk]; ring
  rw [hx, hy, neg_smul]
  simp only [smul_add, smul_sub, smul_smul, timeScale_mul_alphaCoeff hα hk, hr2, sub_smul,
    one_smul,
    show βCurr * √sCurr * timeScale α (k + 1) = timeScale α (k + 1) * (βCurr * √sCurr) by ring,
    show βPrev * √sPrev * timeScale α k = timeScale α k * (βPrev * √sPrev) by ring,
    show sCurr * timeScale α (k + 1) = timeScale α (k + 1) * sCurr by ring]
  abel

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma oneStep_lyap_ineq_raw_aux {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {α sNext sCurr sPrev βCurr βPrev : ℝ} (hα : 1 < α)
    {k : ℕ} (hk : 1 ≤ k) (hsCurr : 0 ≤ sCurr) (hsL : sCurr * L ≤ 1) (hsNext_le : sNext ≤ sCurr)
    (ht : 1 ≤ timeScale α (k + 1)) {xPrev xCurr xNext yCurr MxCurr MxPrev MyCurr : H}
    (hy : yCurr = xCurr + alphaCoeff α k • (xCurr - xPrev) -
      (βCurr * √sCurr) • (gradf xCurr + MxCurr) +
      (βPrev * √sPrev * (1 - 1 / (k : ℝ))) • (gradf xPrev + MxPrev))
    (hx : xNext = yCurr - sCurr • (gradf yCurr + MyCurr)) :
    stepLyapEnergy f xStar xNext sNext (timeScale α (k + 1))
        (stepLyapVec gradf xStar xCurr xNext sCurr βCurr (timeScale α (k + 1))) -
      stepLyapEnergy f xStar xCurr sCurr (timeScale α k)
        (stepLyapVec gradf xStar xPrev xCurr sPrev βPrev (timeScale α k)) +
      ⟪(βCurr * √sCurr * timeScale α (k + 1)) • MxCurr -
          (βPrev * √sPrev * timeScale α k) • MxPrev + (sCurr * timeScale α (k + 1)) • MyCurr,
        stepLyapVec gradf xStar xCurr xNext sCurr βCurr (timeScale α (k + 1))⟫_ℝ ≤
      sCurr * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
          (f xCurr - f xStar) -
        sCurr * timeScale α (k + 1) *
          detQuadForm sCurr βCurr (timeScale α (k + 1)) (gradf xCurr) (gradf yCurr) -
        (sCurr ^ 2 / 2) * timeScale α (k + 1) ^ 2 * ‖gradf xNext + MyCurr‖ ^ 2 -
        sCurr * timeScale α (k + 1) * ⟪(βCurr * √sCurr * timeScale α (k + 1)) • MxCurr -
            (βPrev * √sPrev * timeScale α k) • MxPrev + (sCurr * timeScale α (k + 1)) • MyCurr,
          gradf yCurr⟫_ℝ -
        (1 / 2 : ℝ) * ‖(βCurr * √sCurr * timeScale α (k + 1)) • MxCurr -
            (βPrev * √sPrev * timeScale α k) • MxPrev +
            (sCurr * timeScale α (k + 1)) • MyCurr‖ ^ 2 +
        sCurr ^ 2 * timeScale α (k + 1) ^ 2 * ⟪MyCurr, gradf yCurr⟫_ℝ +
        (sCurr ^ 2 / 2) * timeScale α (k + 1) ^ 2 * ‖MyCurr‖ ^ 2 := by
  simp only [stepLyapEnergy_apply, stepLyapVec_apply]
  let t1 : ℝ := timeScale α (k + 1)
  let t0 : ℝ := timeScale α k
  let fTilt : H → ℝ := perturbedObj f (fun _ ↦ MyCurr) 0
  let gradTilt : H → H := fun z ↦ gradf z + MyCurr
  have hfTilt_conv : ConvexOn ℝ Set.univ fTilt := convexOn_perturbedObj hconv (fun _ ↦ MyCurr) 0
  have hfTilt_lip : TauCeti.HasLipschitzGrad L fTilt gradTilt :=
    hasLipschitzGrad_perturbedObj hsmooth (fun _ ↦ MyCurr) 0
  have hx' : yCurr - sCurr • gradTilt yCurr = xNext := hx.symm
  have hdesc1 : fTilt xNext ≤ fTilt xCurr + ⟪gradTilt yCurr, yCurr - xCurr⟫_ℝ -
      (sCurr / 2) * ‖gradTilt yCurr‖ ^ 2 - (sCurr / 2) * ‖gradTilt xNext‖ ^ 2 -
      (sCurr / 2) * ‖gradf xCurr - gradf yCurr‖ ^ 2 := by
    have h0 := extended_descent_lemma_coercive hfTilt_conv hfTilt_lip hsL xCurr yCurr
    rwa [hx', add_sub_add_right_eq_sub] at h0
  have hdesc2 : fTilt xNext ≤ fTilt xStar + ⟪gradTilt yCurr, yCurr - xStar⟫_ℝ -
      (sCurr / 2) * ‖gradTilt yCurr‖ ^ 2 - (sCurr / 2) * ‖gradTilt xNext‖ ^ 2 -
      (sCurr / 2) * ‖gradf yCurr‖ ^ 2 := by
    have h0 := extended_descent_lemma_coercive hfTilt_conv hfTilt_lip hsL xStar yCurr
    have hgrad_sub : gradTilt xStar - gradTilt yCurr = -gradf yCurr := by
      dsimp only [gradTilt]; rw [hsmooth.grad_eq_zero_of_isMin hxStar, zero_add]; abel
    rwa [hx', hgrad_sub, norm_neg] at h0
  have hcomb2 : sCurr * t1 ^ 2 * (fTilt xNext - fTilt xStar) ≤
      sCurr * (t1 ^ 2 - t1) * (fTilt xCurr - fTilt xStar) +
      sCurr * t1 * ⟪gradTilt yCurr, (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar)⟫_ℝ -
      (sCurr ^ 2 / 2) * t1 ^ 2 * ‖gradTilt yCurr‖ ^ 2 -
      (sCurr ^ 2 / 2) * t1 ^ 2 * ‖gradTilt xNext‖ ^ 2 -
      (sCurr ^ 2 / 2) * t1 * (t1 - 1) * ‖gradf xCurr - gradf yCurr‖ ^ 2 -
      (sCurr ^ 2 / 2) * t1 * ‖gradf yCurr‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hdesc1 (fTilt xStar))
      (by linarith [ht] : 0 ≤ t1 - 1)
    have h2 := sub_le_sub_right hdesc2 (fTilt xStar)
    have hinner :
        (t1 - 1) * ⟪gradTilt yCurr, yCurr - xCurr⟫_ℝ + ⟪gradTilt yCurr, yCurr - xStar⟫_ℝ =
          ⟪gradTilt yCurr, (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar)⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right]
    have hcomb1 : t1 * (fTilt xNext - fTilt xStar) ≤ (t1 - 1) * (fTilt xCurr - fTilt xStar) +
        ⟪gradTilt yCurr, (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar)⟫_ℝ -
        (sCurr / 2) * t1 * ‖gradTilt yCurr‖ ^ 2 -
        (sCurr / 2) * t1 * ‖gradTilt xNext‖ ^ 2 -
        (sCurr / 2) * (t1 - 1) * ‖gradf xCurr - gradf yCurr‖ ^ 2 -
        (sCurr / 2) * ‖gradf yCurr‖ ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left hcomb1 (mul_nonneg hsCurr (by linarith [ht] : 0 ≤ t1))]
  have hMy_inner : ⟪MyCurr, (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar)⟫_ℝ +
      (t1 - 1) * ⟪MyCurr, xCurr - xStar⟫_ℝ - t1 * ⟪MyCurr, xNext - xStar⟫_ℝ =
      sCurr * t1 * ⟪MyCurr, gradf yCurr⟫_ℝ + sCurr * t1 * ‖MyCurr‖ ^ 2 := by
    have hyx : yCurr - xNext = sCurr • (gradf yCurr + MyCurr) := by rw [hx]; abel
    have hMy_vec : (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar) + (t1 - 1) • (xCurr - xStar) -
        t1 • (xNext - xStar) = (sCurr * t1) • (gradf yCurr + MyCurr) := by
      rw [show (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar) + (t1 - 1) • (xCurr - xStar) -
        t1 • (xNext - xStar) = t1 • (yCurr - xNext) by
          simp only [sub_smul, smul_sub, one_smul]; abel, hyx, smul_smul, mul_comm]
    have hlhs : ⟪MyCurr, (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar)⟫_ℝ +
        (t1 - 1) * ⟪MyCurr, xCurr - xStar⟫_ℝ - t1 * ⟪MyCurr, xNext - xStar⟫_ℝ =
        ⟪MyCurr, (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar) +
          (t1 - 1) • (xCurr - xStar) - t1 • (xNext - xStar)⟫_ℝ := by
      simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
    rw [hlhs, hMy_vec, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]; ring
  have hobj : sNext * t1 ^ 2 * (f xNext - f xStar) - sCurr * t0 ^ 2 * (f xCurr - f xStar) ≤
      sCurr * (t1 ^ 2 - t1 - t0 ^ 2) * (f xCurr - f xStar) +
      sCurr * t1 * ⟪gradf yCurr, (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar)⟫_ℝ -
      (sCurr ^ 2 / 2) * t1 * (t1 + 1) * ‖gradf yCurr‖ ^ 2 -
      (sCurr ^ 2 / 2) * t1 ^ 2 * ‖gradTilt xNext‖ ^ 2 -
      (sCurr ^ 2 / 2) * t1 * (t1 - 1) * ‖gradf xCurr - gradf yCurr‖ ^ 2 +
      (sCurr ^ 2 / 2) * t1 ^ 2 * ‖MyCurr‖ ^ 2 := by
    have hsNext : sNext * t1 ^ 2 * (f xNext - f xStar) ≤ sCurr * t1 ^ 2 * (f xNext - f xStar) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsNext_le (sq_nonneg _))
        (sub_nonneg_of_mem_argminSet hxStar xNext)
    have hMy_scaled : sCurr * (t1 ^ 2 - t1) * ⟪MyCurr, xCurr - xStar⟫_ℝ -
        sCurr * t1 ^ 2 * ⟪MyCurr, xNext - xStar⟫_ℝ +
        sCurr * t1 * ⟪MyCurr, (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar)⟫_ℝ =
        sCurr ^ 2 * t1 ^ 2 * ⟪MyCurr, gradf yCurr⟫_ℝ + sCurr ^ 2 * t1 ^ 2 * ‖MyCurr‖ ^ 2 := by
      rw [show sCurr * (t1 ^ 2 - t1) * ⟪MyCurr, xCurr - xStar⟫_ℝ -
          sCurr * t1 ^ 2 * ⟪MyCurr, xNext - xStar⟫_ℝ +
          sCurr * t1 * ⟪MyCurr, (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar)⟫_ℝ =
        sCurr * t1 * (⟪MyCurr, (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar)⟫_ℝ +
          (t1 - 1) * ⟪MyCurr, xCurr - xStar⟫_ℝ - t1 * ⟪MyCurr, xNext - xStar⟫_ℝ) by ring,
        hMy_inner]; ring
    have hfNext : fTilt xNext - fTilt xStar = f xNext - f xStar + ⟪MyCurr, xNext - xStar⟫_ℝ := by
      dsimp only [fTilt]; rw [perturbedObj_apply, perturbedObj_apply, inner_sub_right]; ring
    have hfCurr : fTilt xCurr - fTilt xStar = f xCurr - f xStar + ⟪MyCurr, xCurr - xStar⟫_ℝ := by
      dsimp only [fTilt]; rw [perturbedObj_apply, perturbedObj_apply, inner_sub_right]; ring
    have hgrad_norm : ‖gradTilt yCurr‖ ^ 2 =
        ‖gradf yCurr‖ ^ 2 + 2 * ⟪MyCurr, gradf yCurr⟫_ℝ + ‖MyCurr‖ ^ 2 := by
      dsimp only [gradTilt]; rw [norm_add_sq_real, real_inner_comm]
    rw [hfNext, hfCurr, show ⟪gradTilt yCurr, (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar)⟫_ℝ =
      ⟪gradf yCurr, (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar)⟫_ℝ +
      ⟪MyCurr, (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar)⟫_ℝ from inner_add_left _ _ _,
      hgrad_norm] at hcomb2
    linarith [hMy_scaled,
      show sCurr * (t1 ^ 2 - t1) * (f xCurr - f xStar) = sCurr * t0 ^ 2 * (f xCurr - f xStar) +
        sCurr * (t1 ^ 2 - t1 - t0 ^ 2) * (f xCurr - f xStar) by ring,
      show (sCurr ^ 2 / 2) * t1 ^ 2 * ‖gradf yCurr‖ ^ 2 +
        (sCurr ^ 2 / 2) * t1 * ‖gradf yCurr‖ ^ 2 =
        (sCurr ^ 2 / 2) * t1 * (t1 + 1) * ‖gradf yCurr‖ ^ 2 by ring,
      show (sCurr ^ 2 / 2) * t1 ^ 2 *
        (‖gradf yCurr‖ ^ 2 + 2 * ⟪MyCurr, gradf yCurr⟫_ℝ + ‖MyCurr‖ ^ 2) =
        (sCurr ^ 2 / 2) * t1 ^ 2 * ‖gradf yCurr‖ ^ 2 +
          sCurr ^ 2 * t1 ^ 2 * ⟪MyCurr, gradf yCurr⟫_ℝ +
          (sCurr ^ 2 / 2) * t1 ^ 2 * ‖MyCurr‖ ^ 2 by ring]
  let vCurr := xPrev - xStar + t0 • (xCurr - xPrev + (βPrev * √sPrev) • gradf xPrev)
  let vNext := xCurr - xStar + t1 • (xNext - xCurr + (βCurr * √sCurr) • gradf xCurr)
  let MCurr := (βCurr * √sCurr * t1) • MxCurr - (βPrev * √sPrev * t0) • MxPrev +
    (sCurr * t1) • MyCurr
  have hv_sub : vNext - vCurr = -((sCurr * t1) • gradf yCurr + MCurr) := by
    have h := oneStep_lyapVec_sub (xStar := xStar) gradf hα hk hy hx
    dsimp only [vNext, vCurr, MCurr, t1, t0]; rw [h, neg_smul]; abel
  have hthree : (1 / 2 : ℝ) * ‖vNext‖ ^ 2 - (1 / 2 : ℝ) * ‖vCurr‖ ^ 2 + ⟪MCurr, vNext⟫_ℝ =
      -(sCurr * t1) * ⟪gradf yCurr, vNext⟫_ℝ - (sCurr ^ 2 / 2) * t1 ^ 2 * ‖gradf yCurr‖ ^ 2 -
      sCurr * t1 * ⟪MCurr, gradf yCurr⟫_ℝ - (1 / 2 : ℝ) * ‖MCurr‖ ^ 2 := by
    have hv_sq : ‖vCurr‖ ^ 2 =
        ‖vNext‖ ^ 2 - 2 * ⟪vNext, vNext - vCurr⟫_ℝ + ‖vNext - vCurr‖ ^ 2 := by
      conv_lhs => rw [show vCurr = vNext - (vNext - vCurr) by abel]
      exact norm_sub_sq_real vNext (vNext - vCurr)
    have hsub_sq : ‖vNext - vCurr‖ ^ 2 =
        sCurr ^ 2 * t1 ^ 2 * ‖gradf yCurr‖ ^ 2 + 2 * sCurr * t1 * ⟪MCurr, gradf yCurr⟫_ℝ +
        ‖MCurr‖ ^ 2 := by
      rw [hv_sub, norm_neg, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_left, real_inner_comm (gradf yCurr) MCurr]; ring
    have hinner_v : ⟪vNext, vNext - vCurr⟫_ℝ =
        -(sCurr * t1) * ⟪gradf yCurr, vNext⟫_ℝ - ⟪MCurr, vNext⟫_ℝ := by
      rw [hv_sub, inner_neg_right, inner_add_right, real_inner_smul_right,
        real_inner_comm vNext (gradf yCurr), real_inner_comm vNext MCurr]; ring
    rw [hv_sq, hsub_sq, hinner_v]; ring
  have hquad_id : sCurr * t1 * ⟪gradf yCurr, (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar)⟫_ℝ -
      sCurr * t1 * ⟪gradf yCurr, vNext⟫_ℝ =
      sCurr ^ 2 * t1 ^ 2 * ‖gradf yCurr‖ ^ 2 + sCurr ^ 2 * t1 ^ 2 * ⟪MyCurr, gradf yCurr⟫_ℝ -
      sCurr * t1 * (t1 * βCurr * √sCurr * ⟪gradf yCurr, gradf xCurr⟫_ℝ) := by
    have hyx : yCurr - xNext = sCurr • (gradf yCurr + MyCurr) := by rw [hx]; abel
    have hv_gap : (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar) - vNext =
        (sCurr * t1) • (gradf yCurr + MyCurr) - (t1 * βCurr * √sCurr) • gradf xCurr := by
      dsimp only [vNext]
      rw [show (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar) -
          (xCurr - xStar + t1 • (xNext - xCurr + (βCurr * √sCurr) • gradf xCurr)) =
        t1 • (yCurr - xNext) - (t1 * βCurr * √sCurr) • gradf xCurr by
          simp only [sub_smul, smul_add, smul_sub, one_smul, smul_smul, mul_assoc]; abel,
        hyx, smul_smul, mul_comm t1 sCurr]
    have hlhs : ⟪gradf yCurr, (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar)⟫_ℝ -
        ⟪gradf yCurr, vNext⟫_ℝ =
        sCurr * t1 * ‖gradf yCurr‖ ^ 2 + sCurr * t1 * ⟪MyCurr, gradf yCurr⟫_ℝ -
        t1 * βCurr * √sCurr * ⟪gradf yCurr, gradf xCurr⟫_ℝ := by
      rw [← inner_sub_right, hv_gap, inner_sub_right, real_inner_smul_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_smul_right, real_inner_comm (gradf yCurr) MyCurr]
      ring
    rw [show sCurr * t1 * ⟪gradf yCurr, (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar)⟫_ℝ -
        sCurr * t1 * ⟪gradf yCurr, vNext⟫_ℝ =
      sCurr * t1 * (⟪gradf yCurr, (t1 - 1) • (yCurr - xCurr) + (yCurr - xStar)⟫_ℝ -
        ⟪gradf yCurr, vNext⟫_ℝ) by ring, hlhs]; ring
  linarith [show sCurr * t1 * detQuadForm sCurr βCurr t1 (gradf xCurr) (gradf yCurr) =
      sCurr * t1 * (t1 * βCurr * √sCurr * ⟪gradf yCurr, gradf xCurr⟫_ℝ) +
      (sCurr ^ 2 / 2) * t1 * ‖gradf yCurr‖ ^ 2 +
      (sCurr ^ 2 / 2) * t1 * (t1 - 1) * ‖gradf xCurr - gradf yCurr‖ ^ 2 by
      rw [detQuadForm_apply]; ring,
    show (sCurr ^ 2 / 2) * t1 * (t1 + 1) * ‖gradf yCurr‖ ^ 2 -
      sCurr ^ 2 * t1 ^ 2 * ‖gradf yCurr‖ ^ 2 + (sCurr ^ 2 / 2) * t1 ^ 2 * ‖gradf yCurr‖ ^ 2 =
      (sCurr ^ 2 / 2) * t1 * ‖gradf yCurr‖ ^ 2 by ring]

/-- Raw single-step Lyapunov inequality prior to lower-bounding `detQuadForm`, valid whenever
`1 ≤ timeScale α (k + 1)`. -/
theorem oneStep_lyap_ineq_raw {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {α sNext sCurr sPrev βCurr βPrev : ℝ} (hα : 1 < α)
    {k : ℕ} (hk : 1 ≤ k) (hsCurr : 0 ≤ sCurr) (hsL : sCurr * L ≤ 1) (hsNext_le : sNext ≤ sCurr)
    (ht : 1 ≤ timeScale α (k + 1)) {xPrev xCurr xNext yCurr MxCurr MxPrev MyCurr : H}
    (hy : yCurr = xCurr + alphaCoeff α k • (xCurr - xPrev) -
      (βCurr * √sCurr) • (gradf xCurr + MxCurr) +
      (βPrev * √sPrev * (1 - 1 / (k : ℝ))) • (gradf xPrev + MxPrev))
    (hx : xNext = yCurr - sCurr • (gradf yCurr + MyCurr)) :
    let vCurr := stepLyapVec gradf xStar xPrev xCurr sPrev βPrev (timeScale α k)
    let vNext := stepLyapVec gradf xStar xCurr xNext sCurr βCurr (timeScale α (k + 1))
    let MCurr := (βCurr * √sCurr * timeScale α (k + 1)) • MxCurr -
      (βPrev * √sPrev * timeScale α k) • MxPrev + (sCurr * timeScale α (k + 1)) • MyCurr
    stepLyapEnergy f xStar xNext sNext (timeScale α (k + 1)) vNext -
        stepLyapEnergy f xStar xCurr sCurr (timeScale α k) vCurr + ⟪MCurr, vNext⟫_ℝ ≤
      sCurr * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
          (f xCurr - f xStar) -
        sCurr * timeScale α (k + 1) *
          detQuadForm sCurr βCurr (timeScale α (k + 1)) (gradf xCurr) (gradf yCurr) -
        sCurr * timeScale α (k + 1) * ⟪MCurr, gradf yCurr⟫_ℝ - (1 / 2 : ℝ) * ‖MCurr‖ ^ 2 +
        sCurr ^ 2 * timeScale α (k + 1) ^ 2 * ⟪MyCurr, gradf yCurr⟫_ℝ +
        (sCurr ^ 2 / 2) * timeScale α (k + 1) ^ 2 * ‖MyCurr‖ ^ 2 := by
  have haux := oneStep_lyap_ineq_raw_aux hconv hsmooth hxStar hα hk hsCurr hsL hsNext_le ht hy hx
  dsimp only at ⊢
  linarith [show 0 ≤ (sCurr ^ 2 / 2) * timeScale α (k + 1) ^ 2 * ‖gradf xNext + MyCurr‖ ^ 2 by
    positivity]

/-- Coercive raw single-step Lyapunov inequality retaining the post-step gradient-norm term
`-(sCurr ^ 2 / 4) * timeScale α (k + 1) ^ 2 * ‖gradf xNext‖ ^ 2` for shifted unconditional
gradient-summability bounds. -/
theorem oneStep_lyap_ineq_raw_coercive {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {α sNext sCurr sPrev βCurr βPrev : ℝ} (hα : 1 < α)
    {k : ℕ} (hk : 1 ≤ k) (hsCurr : 0 ≤ sCurr) (hsL : sCurr * L ≤ 1) (hsNext_le : sNext ≤ sCurr)
    (ht : 1 ≤ timeScale α (k + 1)) {xPrev xCurr xNext yCurr MxCurr MxPrev MyCurr : H}
    (hy : yCurr = xCurr + alphaCoeff α k • (xCurr - xPrev) -
      (βCurr * √sCurr) • (gradf xCurr + MxCurr) +
      (βPrev * √sPrev * (1 - 1 / (k : ℝ))) • (gradf xPrev + MxPrev))
    (hx : xNext = yCurr - sCurr • (gradf yCurr + MyCurr)) :
    let vCurr := stepLyapVec gradf xStar xPrev xCurr sPrev βPrev (timeScale α k)
    let vNext := stepLyapVec gradf xStar xCurr xNext sCurr βCurr (timeScale α (k + 1))
    let MCurr := (βCurr * √sCurr * timeScale α (k + 1)) • MxCurr -
      (βPrev * √sPrev * timeScale α k) • MxPrev + (sCurr * timeScale α (k + 1)) • MyCurr
    stepLyapEnergy f xStar xNext sNext (timeScale α (k + 1)) vNext -
        stepLyapEnergy f xStar xCurr sCurr (timeScale α k) vCurr + ⟪MCurr, vNext⟫_ℝ ≤
      sCurr * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
          (f xCurr - f xStar) -
        sCurr * timeScale α (k + 1) *
          detQuadForm sCurr βCurr (timeScale α (k + 1)) (gradf xCurr) (gradf yCurr) -
        (sCurr ^ 2 / 4) * timeScale α (k + 1) ^ 2 * ‖gradf xNext‖ ^ 2 -
        sCurr * timeScale α (k + 1) * ⟪MCurr, gradf yCurr⟫_ℝ - (1 / 2 : ℝ) * ‖MCurr‖ ^ 2 +
        sCurr ^ 2 * timeScale α (k + 1) ^ 2 * ⟪MyCurr, gradf yCurr⟫_ℝ +
        sCurr ^ 2 * timeScale α (k + 1) ^ 2 * ‖MyCurr‖ ^ 2 := by
  have haux := oneStep_lyap_ineq_raw_aux hconv hsmooth hxStar hα hk hsCurr hsL hsNext_le ht hy hx
  have hpar : ‖gradf xNext‖ ^ 2 ≤ 2 * ‖gradf xNext + MyCurr‖ ^ 2 + 2 * ‖MyCurr‖ ^ 2 := by
    have htri : ‖gradf xNext‖ ≤ ‖gradf xNext + MyCurr‖ + ‖MyCurr‖ := by
      simpa using norm_sub_le (gradf xNext + MyCurr) MyCurr
    have hsq := mul_self_le_mul_self (norm_nonneg _) htri
    nlinarith [sq_nonneg (‖gradf xNext + MyCurr‖ - ‖MyCurr‖)]
  have hmul := mul_le_mul_of_nonneg_left hpar
    (by positivity : 0 ≤ (sCurr ^ 2 / 4) * timeScale α (k + 1) ^ 2)
  dsimp only at ⊢
  linarith

private lemma oneStep_rhs_bound_of_quadForm {s β t ε : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {gx gy u m : H} (hqf : (ε / 2) * t * ‖gy‖ ^ 2 ≤ detQuadForm s β t gx gy) :
    -(s * t * detQuadForm s β t gx gy) - s * t * ⟪u + (s * t) • m, gy⟫_ℝ -
        (1 / 2 : ℝ) * ‖u + (s * t) • m‖ ^ 2 +
        s ^ 2 * t ^ 2 * ⟪m, gy⟫_ℝ + (s ^ 2 / 2) * t ^ 2 * ‖m‖ ^ 2 ≤
      -(ε / 2) * s * t ^ 2 * ‖gy‖ ^ 2 - s * t * ⟪u, gy⟫_ℝ - s * t * ⟪u, m⟫_ℝ := by
  have hqf_scaled : (ε / 2) * s * t ^ 2 * ‖gy‖ ^ 2 ≤ s * t * detQuadForm s β t gx gy := by
    linarith [mul_le_mul_of_nonneg_left hqf (mul_nonneg hs ht)]
  have hsplit_inner : s * t * ⟪u + (s * t) • m, gy⟫_ℝ =
      s * t * ⟪u, gy⟫_ℝ + s ^ 2 * t ^ 2 * ⟪m, gy⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left]; ring
  have hsplit_norm : -(1 / 2 : ℝ) * ‖u + (s * t) • m‖ ^ 2 +
      (s ^ 2 / 2) * t ^ 2 * ‖m‖ ^ 2 =
      -(1 / 2 : ℝ) * ‖u‖ ^ 2 - s * t * ⟪u, m⟫_ℝ := by
    have hw_sq : ‖(s * t) • m‖ ^ 2 = s ^ 2 * t ^ 2 * ‖m‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [norm_add_sq_real, hw_sq, real_inner_smul_right]; ring
  linarith [show 0 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 by positivity]

/-- Single-step Lyapunov inequality after applying the quadratic-form coercivity margin,
valid once `4 / 3 ≤ timeScale α (k + 1)` and `0 ≤ βCurr ≤ √sCurr / 2`. -/
theorem oneStep_lyap_ineq_margin {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {α sNext sCurr sPrev βCurr βPrev ε : ℝ}
    (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k) (hsCurr : 0 < sCurr) (hsL : sCurr * L ≤ 1)
    (hsNext_le : sNext ≤ sCurr) (hβ0 : 0 ≤ βCurr) (hβ : βCurr ≤ √sCurr / 2)
    (ht : (4 : ℝ) / 3 ≤ timeScale α (k + 1)) (hε : ε ≤ βCurr * (2 * √sCurr - βCurr))
    {xPrev xCurr xNext yCurr MxCurr MxPrev MyCurr : H}
    (hy : yCurr = xCurr + alphaCoeff α k • (xCurr - xPrev) -
      (βCurr * √sCurr) • (gradf xCurr + MxCurr) +
      (βPrev * √sPrev * (1 - 1 / (k : ℝ))) • (gradf xPrev + MxPrev))
    (hx : xNext = yCurr - sCurr • (gradf yCurr + MyCurr)) :
    let vCurr := stepLyapVec gradf xStar xPrev xCurr sPrev βPrev (timeScale α k)
    let vNext := stepLyapVec gradf xStar xCurr xNext sCurr βCurr (timeScale α (k + 1))
    let uCurr := (βCurr * √sCurr * timeScale α (k + 1)) • MxCurr -
      (βPrev * √sPrev * timeScale α k) • MxPrev
    let MCurr := uCurr + (sCurr * timeScale α (k + 1)) • MyCurr
    stepLyapEnergy f xStar xNext sNext (timeScale α (k + 1)) vNext -
        stepLyapEnergy f xStar xCurr sCurr (timeScale α k) vCurr + ⟪MCurr, vNext⟫_ℝ ≤
      sCurr * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
          (f xCurr - f xStar) -
        (ε / 2) * sCurr * timeScale α (k + 1) ^ 2 * ‖gradf yCurr‖ ^ 2 -
        sCurr * timeScale α (k + 1) * ⟪uCurr, gradf yCurr⟫_ℝ -
        sCurr * timeScale α (k + 1) * ⟪uCurr, MyCurr⟫_ℝ := by
  have hraw := oneStep_lyap_ineq_raw hconv hsmooth hxStar hα hk hsCurr.le hsL hsNext_le
    (by linarith) hy hx
  have hqf := detQuadForm_ge_margin hsCurr hβ0 hβ ht hε (gradf xCurr) (gradf yCurr)
  have hrhs := oneStep_rhs_bound_of_quadForm hsCurr.le (by linarith : 0 ≤ timeScale α (k + 1))
    (u := (βCurr * √sCurr * timeScale α (k + 1)) • MxCurr -
      (βPrev * √sPrev * timeScale α k) • MxPrev) (m := MyCurr) hqf
  simp only [stepLyapEnergy_apply, stepLyapVec_apply] at hraw hrhs ⊢
  linarith

/-- Single-step Lyapunov inequality over the full damping range `0 ≤ βCurr < 2 * √sCurr` once
`4 / 3 ≤ timeScale α (k + 1)`, `0 ≤ ε ≤ βCurr * (2 * √sCurr - βCurr) / 2`, and
`2 * βCurr * √sCurr ≤ ε * timeScale α (k + 1)`. -/
theorem oneStep_lyap_ineq_margin_of_lt_two_sqrt {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {α sNext sCurr sPrev βCurr βPrev ε : ℝ}
    (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k) (hsCurr : 0 < sCurr) (hsL : sCurr * L ≤ 1)
    (hsNext_le : sNext ≤ sCurr)
    (ht : (4 : ℝ) / 3 ≤ timeScale α (k + 1)) (hε0 : 0 ≤ ε)
    (hε : ε ≤ βCurr * (2 * √sCurr - βCurr) / 2)
    (hεt : 2 * βCurr * √sCurr ≤ ε * timeScale α (k + 1))
    {xPrev xCurr xNext yCurr MxCurr MxPrev MyCurr : H}
    (hy : yCurr = xCurr + alphaCoeff α k • (xCurr - xPrev) -
      (βCurr * √sCurr) • (gradf xCurr + MxCurr) +
      (βPrev * √sPrev * (1 - 1 / (k : ℝ))) • (gradf xPrev + MxPrev))
    (hx : xNext = yCurr - sCurr • (gradf yCurr + MyCurr)) :
    let vCurr := stepLyapVec gradf xStar xPrev xCurr sPrev βPrev (timeScale α k)
    let vNext := stepLyapVec gradf xStar xCurr xNext sCurr βCurr (timeScale α (k + 1))
    let uCurr := (βCurr * √sCurr * timeScale α (k + 1)) • MxCurr -
      (βPrev * √sPrev * timeScale α k) • MxPrev
    let MCurr := uCurr + (sCurr * timeScale α (k + 1)) • MyCurr
    stepLyapEnergy f xStar xNext sNext (timeScale α (k + 1)) vNext -
        stepLyapEnergy f xStar xCurr sCurr (timeScale α k) vCurr + ⟪MCurr, vNext⟫_ℝ ≤
      sCurr * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
          (f xCurr - f xStar) -
        (ε / 2) * sCurr * timeScale α (k + 1) ^ 2 * ‖gradf yCurr‖ ^ 2 -
        sCurr * timeScale α (k + 1) * ⟪uCurr, gradf yCurr⟫_ℝ -
        sCurr * timeScale α (k + 1) * ⟪uCurr, MyCurr⟫_ℝ := by
  have hraw := oneStep_lyap_ineq_raw hconv hsmooth hxStar hα hk hsCurr.le hsL hsNext_le
    (by linarith) hy hx
  have hqf := detQuadForm_ge_margin_of_lt_two_sqrt hsCurr ht hε0 hε hεt
    (gradf xCurr) (gradf yCurr)
  have hrhs := oneStep_rhs_bound_of_quadForm hsCurr.le (by linarith : 0 ≤ timeScale α (k + 1))
    (u := (βCurr * √sCurr * timeScale α (k + 1)) • MxCurr -
      (βPrev * √sPrev * timeScale α k) • MxPrev) (m := MyCurr) hqf
  simp only [stepLyapEnergy_apply, stepLyapVec_apply] at hraw hrhs ⊢
  linarith

/-- Nonnegativity of the shifted quadratic gradient margin `quadMargin` in the unconditional
single-step Lyapunov estimate over `0 ≤ βCurr ≤ 2 * √sCurr` and `1 ≤ timeScale α (k + 1)`. -/
theorem uncondQuadMargin_nonneg {α sCurr βCurr : ℝ} {k : ℕ}
    (hsCurr : 0 ≤ sCurr) (hβ0 : 0 ≤ βCurr) (hβ : βCurr ≤ 2 * √sCurr)
    (ht : 1 ≤ timeScale α (k + 1)) (gx gy : H) :
    0 ≤ sCurr * timeScale α (k + 1) *
      (detQuadForm sCurr βCurr (timeScale α (k + 1)) gx gy + 2 * sCurr * ‖gx‖ ^ 2) :=
  mul_nonneg (mul_nonneg hsCurr (by linarith))
    (detQuadForm_add_two_sq_nonneg hsCurr hβ0 hβ ht gx gy)

/-- Unconditional, `1 / ε`-free single-step Lyapunov inequality over the full damping range
`0 ≤ βCurr ≤ 2 * √sCurr` once `20 ≤ timeScale α (k + 1)`. Decouples `uCurr` onto `vCurr` and
absorbs cross terms without `1 / ε`, using `0 ≤ sNext` for `sNext ^ 2 ≤ sCurr ^ 2`. -/
theorem oneStep_lyap_ineq_uncond {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {xStar : H} (hxStar : xStar ∈ argminSet f)
    {α sNext sCurr sPrev βCurr βPrev : ℝ} (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k)
    (hsCurr : 0 ≤ sCurr) (hsL : sCurr * L ≤ 1) (hsNext : 0 ≤ sNext)
    (hsNext_le : sNext ≤ sCurr) (hβ0 : 0 ≤ βCurr) (hβ : βCurr ≤ 2 * √sCurr)
    (ht20 : 20 ≤ timeScale α (k + 1))
    {xPrev xCurr xNext yCurr MxCurr MxPrev MyCurr : H}
    (hy : yCurr = xCurr + alphaCoeff α k • (xCurr - xPrev) -
      (βCurr * √sCurr) • (gradf xCurr + MxCurr) +
      (βPrev * √sPrev * (1 - 1 / (k : ℝ))) • (gradf xPrev + MxPrev))
    (hx : xNext = yCurr - sCurr • (gradf yCurr + MyCurr)) :
    let vCurr := stepLyapVec gradf xStar xPrev xCurr sPrev βPrev (timeScale α k)
    let vNext := stepLyapVec gradf xStar xCurr xNext sCurr βCurr (timeScale α (k + 1))
    let uCurr := (βCurr * √sCurr * timeScale α (k + 1)) • MxCurr -
      (βPrev * √sPrev * timeScale α k) • MxPrev
    let myCurr := (sCurr * timeScale α (k + 1)) • MyCurr
    let EtildeCurr := stepLyapEnergy f xStar xCurr sCurr (timeScale α k) vCurr +
      2 * sCurr ^ 2 * timeScale α (k + 1) * ‖gradf xCurr‖ ^ 2
    let EtildeNext := stepLyapEnergy f xStar xNext sNext (timeScale α (k + 1)) vNext +
      2 * sNext ^ 2 * timeScale α (k + 2) * ‖gradf xNext‖ ^ 2
    let quadMargin := sCurr * timeScale α (k + 1) *
      (detQuadForm sCurr βCurr (timeScale α (k + 1)) (gradf xCurr) (gradf yCurr) +
        2 * sCurr * ‖gradf xCurr‖ ^ 2)
    EtildeNext - EtildeCurr + ⟪myCurr, vNext⟫_ℝ + ⟪uCurr, vCurr⟫_ℝ ≤
      sCurr * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
          (f xCurr - f xStar) -
        quadMargin -
        (sCurr ^ 2 / 20) * timeScale α (k + 1) ^ 2 * ‖gradf xNext‖ ^ 2 +
        (1 / 2 : ℝ) * ‖uCurr‖ ^ 2 + (1 / 2 : ℝ) * ‖myCurr‖ ^ 2 := by
  dsimp only
  have ht1_ge1 : 1 ≤ timeScale α (k + 1) := by linarith
  have : 0 ≤ sCurr * timeScale α (k + 1) *
      (detQuadForm sCurr βCurr (timeScale α (k + 1)) (gradf xCurr) (gradf yCurr) +
        2 * sCurr * ‖gradf xCurr‖ ^ 2) :=
    uncondQuadMargin_nonneg hsCurr hβ0 hβ ht1_ge1 (gradf xCurr) (gradf yCurr)
  have hraw := oneStep_lyap_ineq_raw_coercive hconv hsmooth hxStar hα hk hsCurr hsL
    hsNext_le ht1_ge1 hy hx
  have hv_sub := oneStep_lyapVec_sub (xStar := xStar) gradf hα hk hy hx
  dsimp only at hraw hv_sub
  set vCurr := stepLyapVec gradf xStar xPrev xCurr sPrev βPrev (timeScale α k)
  set vNext := stepLyapVec gradf xStar xCurr xNext sCurr βCurr (timeScale α (k + 1))
  set uCurr := (βCurr * √sCurr * timeScale α (k + 1)) • MxCurr -
    (βPrev * √sPrev * timeScale α k) • MxPrev
  set myCurr := (sCurr * timeScale α (k + 1)) • MyCurr
  have hv_sub' : vNext - vCurr = -((sCurr * timeScale α (k + 1)) • gradf yCurr) -
      (uCurr + myCurr) := by
    simpa [vNext, vCurr, uCurr, myCurr, neg_smul] using hv_sub
  have herr_id : ⟪uCurr + myCurr, vNext⟫_ℝ - (⟪myCurr, vNext⟫_ℝ + ⟪uCurr, vCurr⟫_ℝ) =
      -sCurr * timeScale α (k + 1) * ⟪uCurr, gradf yCurr⟫_ℝ - ‖uCurr‖ ^ 2 -
        ⟪uCurr, myCurr⟫_ℝ := by
    have h1 : ⟪uCurr + myCurr, vNext⟫_ℝ - (⟪myCurr, vNext⟫_ℝ + ⟪uCurr, vCurr⟫_ℝ) =
        ⟪uCurr, vNext - vCurr⟫_ℝ := by
      rw [inner_add_left, inner_sub_right]
      ring
    rw [h1, hv_sub', inner_sub_right, inner_neg_right, real_inner_smul_right,
      inner_add_right, real_inner_self_eq_norm_sq]
    ring
  have hmy_norm : ‖myCurr‖ ^ 2 = sCurr ^ 2 * timeScale α (k + 1) ^ 2 * ‖MyCurr‖ ^ 2 := by
    dsimp only [myCurr]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hMCurr_inner : sCurr * timeScale α (k + 1) * ⟪uCurr + myCurr, gradf yCurr⟫_ℝ =
      sCurr * timeScale α (k + 1) * ⟪uCurr, gradf yCurr⟫_ℝ +
        sCurr ^ 2 * timeScale α (k + 1) ^ 2 * ⟪MyCurr, gradf yCurr⟫_ℝ := by
    dsimp only [myCurr]
    rw [inner_add_left, real_inner_smul_left]
    ring
  have hMCurr_norm : (1 / 2 : ℝ) * ‖uCurr + myCurr‖ ^ 2 =
      (1 / 2 : ℝ) * ‖uCurr‖ ^ 2 + ⟪uCurr, myCurr⟫_ℝ + (1 / 2 : ℝ) * ‖myCurr‖ ^ 2 := by
    rw [norm_add_sq_real]
    ring
  have ht2_nonneg : 0 ≤ timeScale α (k + 2) := timeScale_nonneg hα (k + 2)
  have ht2_le : timeScale α (k + 2) ≤ 2 * timeScale α (k + 1) := by
    rw [timeScale_succ, timeScale_succ, mul_div_assoc']
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact div_le_div_of_nonneg_right (by push_cast; linarith) (sub_pos.2 hα).le
  have hs_sq : sNext ^ 2 ≤ sCurr ^ 2 := pow_le_pow_left₀ hsNext hsNext_le 2
  have hst2_le : 2 * sNext ^ 2 * timeScale α (k + 2) ≤ 4 * sCurr ^ 2 * timeScale α (k + 1) := by
    have h1 : sNext ^ 2 * timeScale α (k + 2) ≤ sCurr ^ 2 * (2 * timeScale α (k + 1)) :=
      mul_le_mul hs_sq ht2_le ht2_nonneg (sq_nonneg sCurr)
    linarith
  have ht1_quad : 4 * timeScale α (k + 1) ≤ (1 / 5 : ℝ) * timeScale α (k + 1) ^ 2 := by
    nlinarith [ht20]
  have hcoeff_le : 2 * sNext ^ 2 * timeScale α (k + 2) ≤
      (sCurr ^ 2 / 5) * timeScale α (k + 1) ^ 2 := by
    have h2 : 4 * sCurr ^ 2 * timeScale α (k + 1) ≤
        (sCurr ^ 2 / 5) * timeScale α (k + 1) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left ht1_quad (sq_nonneg sCurr)
      linarith
    linarith
  have hgradNext_le : 2 * sNext ^ 2 * timeScale α (k + 2) * ‖gradf xNext‖ ^ 2 ≤
      (sCurr ^ 2 / 5) * timeScale α (k + 1) ^ 2 * ‖gradf xNext‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg ‖gradf xNext‖)
  linarith

end SingleStep

/-! ### Deterministic I-IGAHD Lyapunov Estimates -/

section DeterministicLyap

/-- Single-step velocity difference identity `v_{k+1} - v_k = -(s_k t_{k+1}) • ∇f(y_k) - M_k`
for `IsInexactIGAHD`. -/
theorem detLyapVec_succ_sub {H : Type*} [AddCommGroup H] [Module ℝ H]
    {gradf : H → H} {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α L : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (xStar : H) {k : ℕ} (hk : 1 ≤ k) :
    detLyapVec gradf x s β α xStar (k + 1) - detLyapVec gradf x s β α xStar k =
      -(s k * timeScale α (k + 1)) • gradf (y k) - detCombinedErr Mx My s β α k := by
  rw [detLyapVec_apply, detLyapVec_apply, detCombinedErr_apply]
  simpa using oneStep_lyapVec_sub gradf halg.alpha_gt_one hk (halg.y_step hk) (halg.x_step hk)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma young_jensen_err_bound {u A B g m : H} {s t ε : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hε : 0 < ε) (hu : u = A - B) :
    -(ε / 2) * s * t ^ 2 * ‖g‖ ^ 2 - s * t * ⟪u, g⟫_ℝ - s * t * ⟪u, m⟫_ℝ ≤
      -(ε / 4) * s * t ^ 2 * ‖g‖ ^ 2 + (s ^ 2 / 2) * t ^ 2 * ‖m‖ ^ 2 +
        (2 * s / ε + 1) * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  have hsqrt_id : √(2 * s / ε) * √((ε / 2) * s) = s := by
    rw [← Real.sqrt_mul (by positivity), show 2 * s / ε * ((ε / 2) * s) = s ^ 2 by
      field_simp [hε.ne'], Real.sqrt_sq hs.le]
  have h1 : -(s * t * ⟪u, g⟫_ℝ) ≤ (s / ε) * ‖u‖ ^ 2 + (ε / 4) * s * t ^ 2 * ‖g‖ ^ 2 := by
    have hcs : -(s * t * ⟪u, g⟫_ℝ) ≤ s * t * ‖u‖ * ‖g‖ := by
      nlinarith [neg_le_of_abs_le (abs_real_inner_le_norm u g), mul_nonneg hs.le ht]
    have hexp : (√(2 * s / ε) * ‖u‖ - √((ε / 2) * s) * t * ‖g‖) ^ 2 =
        2 * (s / ε * ‖u‖ ^ 2 + (ε / 4) * s * t ^ 2 * ‖g‖ ^ 2 - s * t * ‖u‖ * ‖g‖) := by
      rw [show (√(2 * s / ε) * ‖u‖ - √((ε / 2) * s) * t * ‖g‖) ^ 2 =
          √(2 * s / ε) ^ 2 * ‖u‖ ^ 2 - 2 * ((√(2 * s / ε) * √((ε / 2) * s)) * t * ‖u‖ * ‖g‖) +
            √((ε / 2) * s) ^ 2 * t ^ 2 * ‖g‖ ^ 2 by ring,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hsqrt_id]; ring
    linarith [sq_nonneg (√(2 * s / ε) * ‖u‖ - √((ε / 2) * s) * t * ‖g‖)]
  have h2 : -(s * t * ⟪u, m⟫_ℝ) ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (s ^ 2 / 2) * t ^ 2 * ‖m‖ ^ 2 := by
    have hcs : -(s * t * ⟪u, m⟫_ℝ) ≤ s * t * ‖u‖ * ‖m‖ := by
      nlinarith [neg_le_of_abs_le (abs_real_inner_le_norm u m), mul_nonneg hs.le ht]
    linarith [sq_nonneg (‖u‖ - s * t * ‖m‖), show (‖u‖ - s * t * ‖m‖) ^ 2 =
      2 * ((1 / 2 : ℝ) * ‖u‖ ^ 2 + (s ^ 2 / 2) * t ^ 2 * ‖m‖ ^ 2 - s * t * ‖u‖ * ‖m‖) by ring]
  have hjensen : ‖u‖ ^ 2 ≤ 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
    rw [hu]; linarith [parallelogram_law_with_norm ℝ A B, sq_nonneg ‖A + B‖]
  have hjensen_scaled : (s / ε + 1 / 2) * ‖u‖ ^ 2 ≤ (2 * s / ε + 1) * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hjensen (by positivity : 0 ≤ s / ε + 1 / 2),
      show (s / ε + 1 / 2) * (2 * (‖A‖ ^ 2 + ‖B‖ ^ 2)) =
        (2 * s / ε + 1) * (‖A‖ ^ 2 + ‖B‖ ^ 2) by ring]
  linarith [show (s / ε) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2 = (s / ε + 1 / 2) * ‖u‖ ^ 2 by ring,
    show -(ε / 2) * s * t ^ 2 * ‖g‖ ^ 2 + (ε / 4) * s * t ^ 2 * ‖g‖ ^ 2 =
      -(ε / 4) * s * t ^ 2 * ‖g‖ ^ 2 by ring]

private lemma lyaperr_partial_step {f : H → ℝ} {gradf : H → H} {L : ℝ}
    {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) {xStar : H}
    (ε : ℕ → ℝ) {k : ℕ}
    (hbranch : 0 < ε k ∨ (β k = 0 ∧ β (k - 1) = 0))
    (hε0 : 0 ≤ ε k) (hε_zero_le : β k = 0 → ε k ≤ 0)
    (hmargin :
      let uCurr := (β k * √(s k) * timeScale α (k + 1)) • Mx k -
        (β (k - 1) * √(s (k - 1)) * timeScale α k) • Mx (k - 1)
      detPartialEnergy f gradf x s β α xStar (k + 1) -
          detPartialEnergy f gradf x s β α xStar k +
          ⟪detCombinedErr Mx My s β α k, detLyapVec gradf x s β α xStar (k + 1)⟫_ℝ ≤
        s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
            (f (x k) - f xStar) -
          (ε k / 2) * s k * timeScale α (k + 1) ^ 2 * ‖gradf (y k)‖ ^ 2 -
          s k * timeScale α (k + 1) * ⟪uCurr, gradf (y k)⟫_ℝ -
          s k * timeScale α (k + 1) * ⟪uCurr, My k⟫_ℝ) :
    detPartialEnergy f gradf x s β α xStar (k + 1) -
        detPartialEnergy f gradf x s β α xStar k +
        ⟪detCombinedErr Mx My s β α k, detLyapVec gradf x s β α xStar (k + 1)⟫_ℝ ≤
      s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
          (f (x k) - f xStar) -
        (ε k / 4) * s k * timeScale α (k + 1) ^ 2 * ‖gradf (y k)‖ ^ 2 +
        (s k ^ 2 / 2) * timeScale α (k + 1) ^ 2 * ‖My k‖ ^ 2 +
        β k ^ 2 * s k * timeScale α (k + 1) ^ 2 * (2 * s k / ε k + 1) * ‖Mx k‖ ^ 2 +
        β (k - 1) ^ 2 * s (k - 1) * timeScale α k ^ 2 * (2 * s k / ε k + 1) *
          ‖Mx (k - 1)‖ ^ 2 := by
  dsimp only at hmargin
  have hα : 1 < α := halg.alpha_gt_one
  rw [detPartialEnergy_apply, detPartialEnergy_apply, detCombinedErr_apply,
    detLyapVec_apply, detLyapVec_apply] at hmargin ⊢
  simp only [Nat.add_sub_cancel] at hmargin ⊢
  rcases hbranch with hε_pos | ⟨hβk0, hβk10⟩
  · let A : H := (β k * √(s k) * timeScale α (k + 1)) • Mx k
    let B : H := (β (k - 1) * √(s (k - 1)) * timeScale α k) • Mx (k - 1)
    have hyj := young_jensen_err_bound (u := A - B) (A := A) (B := B) (g := gradf (y k))
      (m := My k) (halg.step_pos k) (timeScale_nonneg hα (k + 1)) hε_pos rfl
    have hA_sq : ‖A‖ ^ 2 = β k ^ 2 * s k * timeScale α (k + 1) ^ 2 * ‖Mx k‖ ^ 2 := by
      dsimp only [A]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, mul_pow,
        Real.sq_sqrt (halg.step_pos k).le]
    have hB_sq : ‖B‖ ^ 2 = β (k - 1) ^ 2 * s (k - 1) * timeScale α k ^ 2 * ‖Mx (k - 1)‖ ^ 2 := by
      dsimp only [B]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, mul_pow,
        Real.sq_sqrt (halg.step_pos (k - 1)).le]
    rw [hA_sq, hB_sq] at hyj
    linarith [show (2 * s k / ε k + 1) *
        (β k ^ 2 * s k * timeScale α (k + 1) ^ 2 * ‖Mx k‖ ^ 2 +
          β (k - 1) ^ 2 * s (k - 1) * timeScale α k ^ 2 * ‖Mx (k - 1)‖ ^ 2) =
        β k ^ 2 * s k * timeScale α (k + 1) ^ 2 * (2 * s k / ε k + 1) * ‖Mx k‖ ^ 2 +
          β (k - 1) ^ 2 * s (k - 1) * timeScale α k ^ 2 * (2 * s k / ε k + 1) *
            ‖Mx (k - 1)‖ ^ 2 by ring]
  · have hε_zero : ε k = 0 := le_antisymm (hε_zero_le hβk0) hε0
    rw [hβk0, hβk10, hε_zero] at hmargin ⊢
    simp only [zero_mul, zero_smul, sub_self, inner_zero_left, mul_zero, sub_zero, zero_div,
      zero_pow (by decide : 2 ≠ 0), add_zero] at hmargin ⊢
    linarith [show 0 ≤ (s k ^ 2 / 2) * timeScale α (k + 1) ^ 2 * ‖My k‖ ^ 2 by positivity]

/-- Partial-energy deterministic I-IGAHD Lyapunov inequality requiring no infinite-sum hypothesis
and accommodating both `0 < ε k` and the zero-damping branch `β k = 0 ∧ β (k - 1) = 0`. -/
theorem lyaperr_partial_with_ratio {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (hβ : ∀ k, β k ≤ √(s k) / 2) (ε : ℕ → ℝ) (hε : ∀ k ≥ lyapStartIndex α,
      (0 < ε k ∨ (β k = 0 ∧ β (k - 1) = 0)) ∧ 0 ≤ ε k ∧ ε k ≤ β k * (2 * √(s k) - β k)) :
    ∀ k ≥ lyapStartIndex α,
      detPartialEnergy f gradf x s β α xStar (k + 1) -
          detPartialEnergy f gradf x s β α xStar k +
          ⟪detCombinedErr Mx My s β α k, detLyapVec gradf x s β α xStar (k + 1)⟫_ℝ ≤
        s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
            (f (x k) - f xStar) -
          (ε k / 4) * s k * timeScale α (k + 1) ^ 2 * ‖gradf (y k)‖ ^ 2 +
          (s k ^ 2 / 2) * timeScale α (k + 1) ^ 2 * ‖My k‖ ^ 2 +
          β k ^ 2 * s k * timeScale α (k + 1) ^ 2 * (2 * s k / ε k + 1) * ‖Mx k‖ ^ 2 +
          β (k - 1) ^ 2 * s (k - 1) * timeScale α k ^ 2 * (2 * s k / ε k + 1) *
            ‖Mx (k - 1)‖ ^ 2 := by
  intro k hk
  have hk1 : 1 ≤ k := (one_le_lyapStartIndex α).trans hk
  have hα : 1 < α := halg.alpha_gt_one
  obtain ⟨hbranch, hε0, hε_le⟩ := hε k hk
  have hm := oneStep_lyap_ineq_margin hprob.convexOn hprob.hasLipschitzGrad hxStar hα hk1
    (halg.step_pos k) (halg.step_mul_L_le_one k) (halg.step_succ_le k)
    (halg.beta_nonneg k) (hβ k) (four_thirds_le_timeScale_succ_of_ge hα hk) hε_le
    (halg.y_step hk1) (halg.x_step hk1)
  simp only [stepLyapEnergy_apply, stepLyapVec_apply] at hm
  refine lyaperr_partial_step halg ε hbranch hε0 (fun h ↦ by simpa [h] using hε_le) ?_
  simpa only [detPartialEnergy_apply, detLyapVec_apply, detCombinedErr_apply,
    Nat.add_sub_cancel] using hm

/-- Partial-energy deterministic I-IGAHD Lyapunov inequality over the full damping range
`0 ≤ β k < 2 * √(s k)` from any start index `k₀ ≥ lyapStartIndex α` once
`2 * β k * √(s k) ≤ ε k * timeScale α (k + 1)` and
`ε k ≤ β k * (2 * √(s k) - β k) / 2`. -/
theorem lyaperr_partial_of_lt_two_sqrt {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (k₀ : ℕ) (hk₀ : lyapStartIndex α ≤ k₀) (ε : ℕ → ℝ)
    (hε : ∀ k ≥ k₀, (0 < ε k ∨ (β k = 0 ∧ β (k - 1) = 0)) ∧ 0 ≤ ε k ∧
      ε k ≤ β k * (2 * √(s k) - β k) / 2 ∧
      2 * β k * √(s k) ≤ ε k * timeScale α (k + 1)) :
    ∀ k ≥ k₀,
      detPartialEnergy f gradf x s β α xStar (k + 1) -
          detPartialEnergy f gradf x s β α xStar k +
          ⟪detCombinedErr Mx My s β α k, detLyapVec gradf x s β α xStar (k + 1)⟫_ℝ ≤
        s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
            (f (x k) - f xStar) -
          (ε k / 4) * s k * timeScale α (k + 1) ^ 2 * ‖gradf (y k)‖ ^ 2 +
          (s k ^ 2 / 2) * timeScale α (k + 1) ^ 2 * ‖My k‖ ^ 2 +
          β k ^ 2 * s k * timeScale α (k + 1) ^ 2 * (2 * s k / ε k + 1) * ‖Mx k‖ ^ 2 +
          β (k - 1) ^ 2 * s (k - 1) * timeScale α k ^ 2 * (2 * s k / ε k + 1) *
            ‖Mx (k - 1)‖ ^ 2 := by
  intro k hk
  have hk_lyap : lyapStartIndex α ≤ k := hk₀.trans hk
  have hk1 : 1 ≤ k := (one_le_lyapStartIndex α).trans hk_lyap
  have hα : 1 < α := halg.alpha_gt_one
  obtain ⟨hbranch, hε0, hε_le, hεt⟩ := hε k hk
  have hm := oneStep_lyap_ineq_margin_of_lt_two_sqrt hprob.convexOn hprob.hasLipschitzGrad
    hxStar hα hk1 (halg.step_pos k) (halg.step_mul_L_le_one k) (halg.step_succ_le k)
    (four_thirds_le_timeScale_succ_of_ge hα hk_lyap) hε0 hε_le hεt
    (halg.y_step hk1) (halg.x_step hk1)
  simp only [stepLyapEnergy_apply, stepLyapVec_apply] at hm
  refine lyaperr_partial_step halg ε hbranch hε0 (fun h ↦ by simpa [h] using hε_le) ?_
  simpa only [detPartialEnergy_apply, detLyapVec_apply, detCombinedErr_apply,
    Nat.add_sub_cancel] using hm

/-- Partial-energy deterministic I-IGAHD Lyapunov inequality under strict positivity `0 < ε k`. -/
theorem lyaperr_partial {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (hβ : ∀ k, β k ≤ √(s k) / 2) (ε : ℕ → ℝ)
    (hε : ∀ k, 0 < ε k ∧ ε k ≤ β k * (2 * √(s k) - β k)) :
    ∀ k ≥ lyapStartIndex α,
      detPartialEnergy f gradf x s β α xStar (k + 1) - detPartialEnergy f gradf x s β α xStar k +
          ⟪detCombinedErr Mx My s β α k, detLyapVec gradf x s β α xStar (k + 1)⟫_ℝ ≤
        s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
            (f (x k) - f xStar) - (ε k / 4) * s k * timeScale α (k + 1) ^ 2 * ‖gradf (y k)‖ ^ 2 +
          (s k ^ 2 / 2) * timeScale α (k + 1) ^ 2 * ‖My k‖ ^ 2 +
          β k ^ 2 * s k * timeScale α (k + 1) ^ 2 * (2 * s k / ε k + 1) * ‖Mx k‖ ^ 2 +
          β (k - 1) ^ 2 * s (k - 1) * timeScale α k ^ 2 * (2 * s k / ε k + 1) *
            ‖Mx (k - 1)‖ ^ 2 :=
  lyaperr_partial_with_ratio hprob halg hxStar hβ ε
    (fun k _ ↦ ⟨Or.inl (hε k).1, (hε k).1.le, (hε k).2⟩)

/-- Specialization of the partial-energy Lyapunov inequality when Hessian-driven damping vanishes
identically (`β k = 0` for all `k`), requiring no `ε` parameter or division. -/
theorem lyaperr_partial_zero_beta {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (hβ0 : ∀ k, β k = 0) :
    ∀ k ≥ lyapStartIndex α,
      detPartialEnergy f gradf x s β α xStar (k + 1) - detPartialEnergy f gradf x s β α xStar k +
          ⟪detCombinedErr Mx My s β α k, detLyapVec gradf x s β α xStar (k + 1)⟫_ℝ ≤
        s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
          (f (x k) - f xStar) := by
  intro k hk
  have hk1 : 1 ≤ k := (one_le_lyapStartIndex α).trans hk
  have hmargin := oneStep_lyap_ineq_margin (ε := 0) hprob.convexOn hprob.hasLipschitzGrad
    hxStar halg.alpha_gt_one hk1 (halg.step_pos k) (halg.step_mul_L_le_one k)
    (halg.step_succ_le k) (halg.beta_nonneg k) (by rw [hβ0 k]; positivity)
    (four_thirds_le_timeScale_succ_of_ge halg.alpha_gt_one hk)
    (by rw [hβ0 k]; simp) (halg.y_step hk1) (halg.x_step hk1)
  simp only [stepLyapEnergy_apply, stepLyapVec_apply] at hmargin
  rw [detPartialEnergy_apply, detPartialEnergy_apply, detCombinedErr_apply,
    detLyapVec_apply, detLyapVec_apply]
  simp only [Nat.add_sub_cancel, hβ0 k, hβ0 (k - 1), zero_mul, zero_smul, sub_self,
    inner_zero_left, mul_zero, sub_zero, zero_div] at hmargin ⊢
  exact hmargin

/-- Telescoping identity relating the difference of full Lyapunov energies `detEnergy` to the
difference of partial energies `detPartialEnergy` and the cross term `⟪M_k, v_{k+1}⟫_ℝ`. -/
theorem detEnergy_succ_sub (f : H → ℝ) (gradf : H → H) (x Mx My : ℕ → H) (s β : ℕ → ℝ) (α : ℝ)
    (xStar : H) {k : ℕ} (hsum : Summable (fun κ : ℕ ↦
      ⟪detLyapVec gradf x s β α xStar (κ + k + 1), detCombinedErr Mx My s β α (κ + k)⟫_ℝ)) :
    detEnergy f gradf x Mx My s β α xStar (k + 1) - detEnergy f gradf x Mx My s β α xStar k =
      detPartialEnergy f gradf x s β α xStar (k + 1) - detPartialEnergy f gradf x s β α xStar k +
        ⟪detCombinedErr Mx My s β α k, detLyapVec gradf x s β α xStar (k + 1)⟫_ℝ := by
  rw [detEnergy_apply, detEnergy_apply]
  have htail : ∑' κ : ℕ,
      ⟪detLyapVec gradf x s β α xStar (κ + k + 1), detCombinedErr Mx My s β α (κ + k)⟫_ℝ =
      ⟪detCombinedErr Mx My s β α k, detLyapVec gradf x s β α xStar (k + 1)⟫_ℝ +
      ∑' κ : ℕ, ⟪detLyapVec gradf x s β α xStar (κ + (k + 1) + 1),
        detCombinedErr Mx My s β α (κ + (k + 1))⟫_ℝ := by
    rw [hsum.tsum_eq_zero_add]
    simp only [zero_add, real_inner_comm (detLyapVec gradf x s β α xStar (k + 1)),
      Nat.add_assoc, Nat.add_comm 1 k]
  linarith

/-- Full-energy deterministic I-IGAHD Lyapunov inequality under tail summability of
`⟪v_{κ+1}, M_κ⟫_ℝ`, holding for all `k ≥ lyapStartIndex α`. -/
theorem lyaperr {f : H → ℝ} {gradf : H → H} {L : ℝ} (hprob : ConvexSmoothProblem f gradf L)
    {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ} (halg : IsInexactIGAHD gradf x y Mx My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hβ : ∀ k, β k ≤ √(s k) / 2) (ε : ℕ → ℝ)
    (hε : ∀ k, 0 < ε k ∧ ε k ≤ β k * (2 * √(s k) - β k)) (hsum : Summable (fun κ : ℕ ↦
      ⟪detLyapVec gradf x s β α xStar (κ + 1), detCombinedErr Mx My s β α κ⟫_ℝ)) :
    ∀ k ≥ lyapStartIndex α,
      detEnergy f gradf x Mx My s β α xStar (k + 1) - detEnergy f gradf x Mx My s β α xStar k ≤
        s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
            (f (x k) - f xStar) - (ε k / 4) * s k * timeScale α (k + 1) ^ 2 * ‖gradf (y k)‖ ^ 2 +
          (s k ^ 2 / 2) * timeScale α (k + 1) ^ 2 * ‖My k‖ ^ 2 +
          β k ^ 2 * s k * timeScale α (k + 1) ^ 2 * (2 * s k / ε k + 1) * ‖Mx k‖ ^ 2 +
          β (k - 1) ^ 2 * s (k - 1) * timeScale α k ^ 2 * (2 * s k / ε k + 1) *
            ‖Mx (k - 1)‖ ^ 2 := by
  intro k hk
  have hsum_k : Summable (fun κ : ℕ ↦
      ⟪detLyapVec gradf x s β α xStar (κ + k + 1), detCombinedErr Mx My s β α (κ + k)⟫_ℝ) := by
    simpa [Nat.add_assoc, Nat.add_comm k 1] using (summable_nat_add_iff k).2 hsum
  rw [detEnergy_succ_sub f gradf x Mx My s β α xStar hsum_k]
  exact lyaperr_partial hprob halg hxStar hβ ε hε k hk

/-- Existential full-energy formulation when `∀ k, 0 < β k`: there exist `k₀ ≥ 1` and `(ε k)` with
`0 < ε k ≤ β k * (2 * √(s k) - β k)` satisfying the energy descent recursion for all `k ≥ k₀`. -/
theorem lyaperr_exists {f : H → ℝ} {gradf : H → H} {L : ℝ} (hprob : ConvexSmoothProblem f gradf L)
    {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ} (halg : IsInexactIGAHD gradf x y Mx My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hβ_pos : ∀ k, 0 < β k)
    (hβ : ∀ k, β k ≤ √(s k) / 2) (hsum : Summable (fun κ : ℕ ↦
      ⟪detLyapVec gradf x s β α xStar (κ + 1), detCombinedErr Mx My s β α κ⟫_ℝ)) :
    ∃ k₀ ≥ 1, ∃ ε : ℕ → ℝ, (∀ k, 0 < ε k ∧ ε k ≤ β k * (2 * √(s k) - β k)) ∧ ∀ k ≥ k₀,
      detEnergy f gradf x Mx My s β α xStar (k + 1) - detEnergy f gradf x Mx My s β α xStar k ≤
        s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
            (f (x k) - f xStar) - (ε k / 4) * s k * timeScale α (k + 1) ^ 2 * ‖gradf (y k)‖ ^ 2 +
          (s k ^ 2 / 2) * timeScale α (k + 1) ^ 2 * ‖My k‖ ^ 2 +
          β k ^ 2 * s k * timeScale α (k + 1) ^ 2 * (2 * s k / ε k + 1) * ‖Mx k‖ ^ 2 +
          β (k - 1) ^ 2 * s (k - 1) * timeScale α k ^ 2 * (2 * s k / ε k + 1) *
            ‖Mx (k - 1)‖ ^ 2 := by
  let ε : ℕ → ℝ := fun k ↦ β k * (2 * √(s k) - β k)
  have hε : ∀ k, 0 < ε k ∧ ε k ≤ β k * (2 * √(s k) - β k) := fun k ↦
    ⟨mul_pos (hβ_pos k) (by linarith [hβ k, Real.sqrt_pos.2 (halg.step_pos k)]), le_rfl⟩
  exact ⟨lyapStartIndex α, one_le_lyapStartIndex α, ε, hε,
    lyaperr hprob halg hxStar hβ ε hε hsum⟩

end DeterministicLyap

section RemarkObservations

/-- For `α ≥ 3`, `k ≥ 1`, `0 ≤ s k`, and `xStar ∈ argminSet f`, the objective-value term in the
Lyapunov recursion is nonpositive. -/
theorem lyap_obj_coeff_nonpos {H : Type*} {f : H → ℝ} {s : ℕ → ℝ} {α : ℝ}
    (hα : 3 ≤ α) {xStar : H} (hxStar : xStar ∈ argminSet f) {k : ℕ} (hk : 1 ≤ k)
    (hs : 0 ≤ s k) (xk : H) :
    s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
      (f xk - f xStar) ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs (timeScale_sq_sub_le hα hk))
    (sub_nonneg_of_mem_argminSet hxStar xk)

/-- When `s k ≥ sMin > 0` and `c * √(s k) ≤ β k ≤ √(s k) / 2` with `c > 0`, the choice
`ε k = β k * (2 * √(s k) - β k)` is uniformly bounded below away from zero. -/
theorem eps_uniform_pos_of_step_and_damping {s β : ℕ → ℝ} {sMin c : ℝ}
    (hsMin : 0 < sMin) (hs : ∀ k, sMin ≤ s k) (hc : 0 < c)
    (hβ_low : ∀ k, c * √(s k) ≤ β k) (hβ_up : ∀ k, β k ≤ √(s k) / 2) :
    ∃ εMin > 0, ∀ k, εMin ≤ β k * (2 * √(s k) - β k) := by
  refine ⟨(3 / 2 : ℝ) * c * sMin, by positivity, fun k ↦ ?_⟩
  have hsk_pos : 0 < s k := hsMin.trans_le (hs k)
  have hsqrt : 0 < √(s k) := Real.sqrt_pos.2 hsk_pos
  have h1 : (3 / 2 : ℝ) * √(s k) ≤ 2 * √(s k) - β k := by linarith [hβ_up k]
  have h2 : (3 / 2 : ℝ) * c * s k ≤ β k * (2 * √(s k) - β k) := by
    have hid : (3 / 2 : ℝ) * c * s k = (c * √(s k)) * ((3 / 2 : ℝ) * √(s k)) := by
      nlinarith [Real.sq_sqrt hsk_pos.le]
    rw [hid]
    exact mul_le_mul (hβ_low k) h1 (by positivity) ((mul_nonneg hc.le hsqrt.le).trans (hβ_low k))
  exact (show (3 / 2 : ℝ) * c * sMin ≤ (3 / 2 : ℝ) * c * s k by nlinarith [hs k]).trans h2

end RemarkObservations

end Papers.arxiv_2509_19561

end
