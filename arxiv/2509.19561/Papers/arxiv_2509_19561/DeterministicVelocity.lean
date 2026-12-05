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

public import Papers.arxiv_2509_19561.DeterministicRates

import Papers.arxiv_2509_19561.AuxLemmas
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Discrete Velocity Bounds and Fast Convergence Rates for I-IGAHD

Single-step discrete velocity recursion, constant-step iterate and velocity boundedness,
weighted velocity square-summability, and refined $o(1 / k^2)$ objective and $o(1 / k)$
velocity convergence rates for the Inexact Inertial Gradient Algorithm with Hessian Driven
Damping (I-IGAHD), formalized over canonical `Mathlib` and `TauCeti` inner product space
infrastructure under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.19561».oneStep_velocity_recursion`: general single-step discrete velocity
  recursion reusable across deterministic and stochastic analyses.
* `Papers.«arxiv-2509.19561».det_iterates_norm_bdd_of_const_step`,
  `Papers.«arxiv-2509.19561».det_vel_norm_bdd`,
  `Papers.«arxiv-2509.19561».det_vel_norm_bdd_of_eta`,
  `Papers.«arxiv-2509.19561».det_vel_sq_summable`,
  `Papers.«arxiv-2509.19561».det_vel_sq_summable_of_eta`,
  `Papers.«arxiv-2509.19561».det_fast_rates`,
  `Papers.«arxiv-2509.19561».det_fast_rates_of_eta`: unconditional constant-step iterate
  boundedness, velocity boundedness, weighted velocity square summability, and fast
  `o(1 / k ^ 2)` / `o(1 / k)` decay rates for arbitrary `0 ≤ β k < 2 * √s₀` (and proportional
  specializations `β k = η * √(s k) / 2`).
-/

public noncomputable section

namespace Papers.arxiv_2509_19561

open Asymptotics Filter Set Topology
open scoped InnerProductSpace

/-! ### Reusable Single-Step Discrete Velocity Recursion -/

section SingleStepVelocity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- General single-step discrete velocity recursion for constant-step Hessian-damped inertial
updates, parameterized by arbitrary vectors `xStar xPrev xCurr xNext yCurr MxCurr MxPrev MyCurr`
for direct reuse across both deterministic and stochastic trajectories. -/
theorem oneStep_velocity_recursion {f : H → ℝ} {gradf : H → H} {L s β α : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (hs : 0 < s) (hsL : s * L ≤ 1) (hβ : 0 ≤ β) (hα0 : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k)
    (hαk : α ≤ (k : ℝ)) {xStar xPrev xCurr xNext yCurr MxCurr MxPrev MyCurr : H}
    (hy : yCurr = xCurr + alphaCoeff α k • (xCurr - xPrev) - (β * √s) • (gradf xCurr + MxCurr) +
      (β * √s * (1 - 1 / (k : ℝ))) • (gradf xPrev + MxPrev))
    (hx : xNext = yCurr - s • (gradf yCurr + MyCurr)) :
    let θNext := s * (f xNext - f xStar)
    let θCurr := s * (f xCurr - f xStar)
    let dNext := (1 / 2 : ℝ) * ‖xNext - xCurr‖ ^ 2
    let dCurr := (1 / 2 : ℝ) * ‖xCurr - xPrev‖ ^ 2
    let g := √s * (‖gradf xCurr + MxCurr‖ + ‖gradf xPrev + MxPrev‖)
    let e := √s * ‖MxCurr - MxPrev‖
    (k : ℝ) ^ 2 * θNext + (k : ℝ) ^ 2 * dNext + (2 * (α - 1) * (k : ℝ) - α ^ 2) * dCurr ≤
      ((k : ℝ) - 1) ^ 2 * θCurr + ((k : ℝ) - 1) ^ 2 * dCurr + (2 * (k : ℝ) - 1) * θCurr +
        β ^ 2 * ((k : ℝ) + 1) ^ 2 * g ^ 2 +
        (β * alphaCoeff α k * (k : ℝ) * e) * ((k : ℝ) * ‖xCurr - xPrev‖) +
        (s * (k : ℝ) * ‖MyCurr‖) * ((k : ℝ) * ‖xNext - xCurr‖) := by
  dsimp only
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.2 hk).ne'
  have hαc_nn : 0 ≤ alphaCoeff α k := alphaCoeff_nonneg_of_le hαk
  have hαc_le1 : alphaCoeff α k ≤ 1 := alphaCoeff_le_one hα0 k
  let θNext := s * (f xNext - f xStar)
  let θCurr := s * (f xCurr - f xStar)
  let dNext := (1 / 2 : ℝ) * ‖xNext - xCurr‖ ^ 2
  let dCurr := (1 / 2 : ℝ) * ‖xCurr - xPrev‖ ^ 2
  let g := √s * (‖gradf xCurr + MxCurr‖ + ‖gradf xPrev + MxPrev‖)
  let e := √s * ‖MxCurr - MxPrev‖
  have hdesc_vel : θNext + dNext ≤ θCurr + s * ‖MyCurr‖ * ‖xNext - xCurr‖ +
      (1 / 2 : ℝ) * ‖yCurr - xCurr‖ ^ 2 := by
    let fTilt : H → ℝ := perturbedObj f (fun _ ↦ MyCurr) 0
    let gradTilt : H → H := fun z ↦ gradf z + MyCurr
    have hdesc := extended_descent_lemma (convexOn_perturbedObj hconv (fun _ ↦ MyCurr) 0)
      (hasLipschitzGrad_perturbedObj hsmooth (fun _ ↦ MyCurr) 0) hs.le hsL xCurr yCurr
    rw [show yCurr - s • gradTilt yCurr = xNext from hx.symm] at hdesc
    have hmul_s := mul_le_mul_of_nonneg_left (show fTilt xNext ≤
        fTilt xCurr + ⟪gradTilt yCurr, yCurr - xCurr⟫_ℝ - (s / 2) * ‖gradTilt yCurr‖ ^ 2 by
      linarith [show 0 ≤ (s / 2) * ‖gradTilt xCurr - gradTilt yCurr‖ ^ 2 by positivity]) hs.le
    have hnorm : ‖xNext - xCurr‖ ^ 2 = ‖yCurr - xCurr‖ ^ 2 -
        2 * s * ⟪gradTilt yCurr, yCurr - xCurr⟫_ℝ + s ^ 2 * ‖gradTilt yCurr‖ ^ 2 := by
      rw [show xNext - xCurr = (yCurr - xCurr) - s • gradTilt yCurr by
          dsimp only [gradTilt]; rw [hx]; abel,
        norm_sub_sq_real (yCurr - xCurr) (s • gradTilt yCurr), norm_smul,
        Real.norm_of_nonneg hs.le, real_inner_smul_right, real_inner_comm (yCurr - xCurr)]; ring
    have hf_diff : s * fTilt xNext - s * fTilt xCurr =
        θNext - θCurr + s * ⟪MyCurr, xNext - xCurr⟫_ℝ := by
      dsimp only [fTilt, θNext, θCurr]
      rw [perturbedObj_apply, perturbedObj_apply, inner_sub_right]; ring
    have hcs := mul_le_mul_of_nonneg_left
      (neg_le.2 (neg_le_of_abs_le (abs_real_inner_le_norm MyCurr (xNext - xCurr)))) hs.le
    dsimp only [dNext]; linarith
  let G1 : H := gradf xCurr + MxCurr
  let G0 : H := gradf xPrev + MxPrev
  let A : H := alphaCoeff α k • (xCurr - xPrev)
  let B : H := (β * √s) • (G1 - G0)
  let C : H := (β * √s / (k : ℝ)) • G0
  have hy_sub : yCurr - xCurr = A - (B + C) := by
    dsimp only [A, B, C, G1, G0]
    rw [hy, show β * √s / (k : ℝ) = β * √s - β * √s * (1 - 1 / (k : ℝ)) by
      field_simp [hk_ne]; ring]
    simp only [smul_sub, sub_smul]; abel
  have hmono : 0 ≤ ⟪xCurr - xPrev, gradf xCurr - gradf xPrev⟫_ℝ := by
    have h1 := ConvexOn.add_inner_le_of_hasFDerivAt hconv (hsmooth.hasFDerivAt xCurr) xPrev
    have h2 := ConvexOn.add_inner_le_of_hasFDerivAt hconv (hsmooth.hasFDerivAt xPrev) xCurr
    have hid : ⟪xCurr - xPrev, gradf xCurr - gradf xPrev⟫_ℝ =
        -⟪gradf xCurr, xPrev - xCurr⟫_ℝ - ⟪gradf xPrev, xCurr - xPrev⟫_ℝ := by
      rw [inner_sub_right, real_inner_comm (gradf xCurr) (xCurr - xPrev),
        real_inner_comm (gradf xPrev) (xCurr - xPrev),
        show xCurr - xPrev = -(xPrev - xCurr) by abel, inner_neg_right]
    linarith
  have hAB : -(2 * ⟪A, B⟫_ℝ) ≤ 2 * alphaCoeff α k * β * ‖xCurr - xPrev‖ * e := by
    have hin : ⟪A, B⟫_ℝ = alphaCoeff α k * (β * √s) *
        (⟪xCurr - xPrev, gradf xCurr - gradf xPrev⟫_ℝ + ⟪xCurr - xPrev, MxCurr - MxPrev⟫_ℝ) := by
      dsimp only [A, B]
      rw [show G1 - G0 = (gradf xCurr - gradf xPrev) + (MxCurr - MxPrev) by
          dsimp only [G1, G0]; abel,
        real_inner_smul_left, real_inner_smul_right, inner_add_right]; ring
    have hcs : -⟪xCurr - xPrev, MxCurr - MxPrev⟫_ℝ ≤ ‖xCurr - xPrev‖ * ‖MxCurr - MxPrev‖ :=
      neg_le.2 (neg_le_of_abs_le (abs_real_inner_le_norm _ _))
    have hle := mul_le_mul_of_nonneg_left (by linarith :
      -(⟪xCurr - xPrev, gradf xCurr - gradf xPrev⟫_ℝ + ⟪xCurr - xPrev, MxCurr - MxPrev⟫_ℝ) ≤
        ‖xCurr - xPrev‖ * ‖MxCurr - MxPrev‖) (by positivity : 0 ≤ 2 * alphaCoeff α k * (β * √s))
    dsimp only [e]
    linarith [show 2 * alphaCoeff α k * (β * √s) * (‖xCurr - xPrev‖ * ‖MxCurr - MxPrev‖) =
      2 * alphaCoeff α k * β * ‖xCurr - xPrev‖ * (√s * ‖MxCurr - MxPrev‖) by ring]
  have hAC : -(2 * ⟪A, C⟫_ℝ) ≤
      2 * ((1 / (k : ℝ) ^ 2) * dCurr) + alphaCoeff α k ^ 2 * β ^ 2 * g ^ 2 := by
    have hG0_le : √s * ‖G0‖ ≤ g := by
      dsimp only [g, G1, G0]
      linarith [mul_nonneg (Real.sqrt_nonneg s) (norm_nonneg (gradf xCurr + MxCurr))]
    have hin_le : -(2 * ⟪A, C⟫_ℝ) ≤
        2 * (‖xCurr - xPrev‖ / (k : ℝ)) * (alphaCoeff α k * β * g) := by
      dsimp only [A, C]; rw [real_inner_smul_left, real_inner_smul_right]
      linarith [mul_le_mul_of_nonneg_left
          (neg_le.2 (neg_le_of_abs_le (abs_real_inner_le_norm (xCurr - xPrev) G0)))
          (by positivity : 0 ≤ 2 * alphaCoeff α k * (β * √s / (k : ℝ))),
        mul_le_mul_of_nonneg_left hG0_le
          (by positivity : 0 ≤ 2 * (‖xCurr - xPrev‖ / (k : ℝ)) * (alphaCoeff α k * β)),
        show 2 * alphaCoeff α k * (β * √s / (k : ℝ)) * (‖xCurr - xPrev‖ * ‖G0‖) =
          2 * (‖xCurr - xPrev‖ / (k : ℝ)) * (alphaCoeff α k * β) * (√s * ‖G0‖) by ring]
    dsimp only [dCurr]
    linarith [sq_nonneg (‖xCurr - xPrev‖ / (k : ℝ) - alphaCoeff α k * β * g),
      show (‖xCurr - xPrev‖ / (k : ℝ) - alphaCoeff α k * β * g) ^ 2 =
        2 * ((1 / (k : ℝ) ^ 2) * ((1 / 2 : ℝ) * ‖xCurr - xPrev‖ ^ 2)) +
          alphaCoeff α k ^ 2 * β ^ 2 * g ^ 2 -
          2 * (‖xCurr - xPrev‖ / (k : ℝ)) * (alphaCoeff α k * β * g) by ring]
  have hBC : ‖B + C‖ ^ 2 ≤ β ^ 2 * (1 + 1 / (k : ℝ)) ^ 2 * g ^ 2 := by
    have hB_le : ‖B‖ ≤ β * g := by
      dsimp only [B, g]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (norm_sub_le G1 G0) (by positivity : 0 ≤ β * √s)
      dsimp only [G1, G0] at this; linarith
    have hC_le : ‖C‖ ≤ (β / (k : ℝ)) * g := by
      dsimp only [C, g]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg G1) :
        ‖G0‖ ≤ ‖G1‖ + ‖G0‖) (by positivity : 0 ≤ β * √s / (k : ℝ))
      dsimp only [G1, G0] at this
      linarith [show β * √s / (k : ℝ) * (‖gradf xCurr + MxCurr‖ + ‖gradf xPrev + MxPrev‖) =
        (β / (k : ℝ)) * (√s * (‖gradf xCurr + MxCurr‖ + ‖gradf xPrev + MxPrev‖)) by ring]
    have hsq := mul_self_le_mul_self (norm_nonneg _)
      (show ‖B + C‖ ≤ β * (1 + 1 / (k : ℝ)) * g by
        linarith [norm_add_le B C,
          show β * g + (β / (k : ℝ)) * g = β * (1 + 1 / (k : ℝ)) * g by ring])
    linarith [show (β * (1 + 1 / (k : ℝ)) * g) * (β * (1 + 1 / (k : ℝ)) * g) =
        β ^ 2 * (1 + 1 / (k : ℝ)) ^ 2 * g ^ 2 by ring, (sq ‖B + C‖).symm]
  have hy_norm_sq : (1 / 2 : ℝ) * ‖yCurr - xCurr‖ ^ 2 ≤
      (alphaCoeff α k ^ 2 + 1 / (k : ℝ) ^ 2) * dCurr +
        (β ^ 2 / 2) * ((1 + 1 / (k : ℝ)) ^ 2 + alphaCoeff α k ^ 2) * g ^ 2 +
        alphaCoeff α k * β * ‖xCurr - xPrev‖ * e := by
    have hexp : ‖yCurr - xCurr‖ ^ 2 = ‖A‖ ^ 2 - 2 * ⟪A, B⟫_ℝ - 2 * ⟪A, C⟫_ℝ + ‖B + C‖ ^ 2 := by
      rw [hy_sub, norm_sub_sq_real, inner_add_right]; ring
    have hA_sq : ‖A‖ ^ 2 = 2 * alphaCoeff α k ^ 2 * dCurr := by
      dsimp only [A, dCurr]; rw [norm_smul, Real.norm_of_nonneg hαc_nn]; ring
    linarith [show (alphaCoeff α k ^ 2 + 1 / (k : ℝ) ^ 2) * dCurr =
        alphaCoeff α k ^ 2 * dCurr + (1 / (k : ℝ) ^ 2) * dCurr by ring,
      show (β ^ 2 / 2) * ((1 + 1 / (k : ℝ)) ^ 2 + alphaCoeff α k ^ 2) * g ^ 2 =
        (1 / 2 : ℝ) * (β ^ 2 * (1 + 1 / (k : ℝ)) ^ 2 * g ^ 2) +
          (1 / 2 : ℝ) * (alphaCoeff α k ^ 2 * β ^ 2 * g ^ 2) by ring]
  have hk_step := mul_le_mul_of_nonneg_left
    (by linarith : θNext + dNext ≤ θCurr + (alphaCoeff α k ^ 2 + 1 / (k : ℝ) ^ 2) * dCurr +
      (β ^ 2 / 2) * ((1 + 1 / (k : ℝ)) ^ 2 + alphaCoeff α k ^ 2) * g ^ 2 +
      alphaCoeff α k * β * ‖xCurr - xPrev‖ * e + s * ‖MyCurr‖ * ‖xNext - xCurr‖)
    (sq_nonneg (k : ℝ))
  have hd_id : (k : ℝ) ^ 2 * (alphaCoeff α k ^ 2 + 1 / (k : ℝ) ^ 2) =
      ((k : ℝ) - 1) ^ 2 - (2 * (α - 1) * (k : ℝ) - α ^ 2) := by
    rw [alphaCoeff_of_pos α hk]; field_simp [hk_ne]; ring
  have hg_coeff : (k : ℝ) ^ 2 * ((1 + 1 / (k : ℝ)) ^ 2 + alphaCoeff α k ^ 2) / 2 ≤
      ((k : ℝ) + 1) ^ 2 := by
    have hαc_sq : alphaCoeff α k ^ 2 ≤ 1 := by
      simpa [sq] using mul_self_le_mul_self hαc_nn hαc_le1
    have h1 : (k : ℝ) ^ 2 * (1 + 1 / (k : ℝ)) ^ 2 = ((k : ℝ) + 1) ^ 2 := by field_simp [hk_ne]
    linarith [mul_le_mul_of_nonneg_left hαc_sq (sq_nonneg (k : ℝ)),
      show (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 by nlinarith [Nat.cast_nonneg (α := ℝ) k]]
  have hg_term := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg_coeff (sq_nonneg β)) (sq_nonneg g)
  have hd_term : (k : ℝ) ^ 2 * ((alphaCoeff α k ^ 2 + 1 / (k : ℝ) ^ 2) * dCurr) =
      ((k : ℝ) - 1) ^ 2 * dCurr - (2 * (α - 1) * (k : ℝ) - α ^ 2) * dCurr := by
    rw [← mul_assoc, hd_id]; ring
  change (k : ℝ) ^ 2 * θNext + (k : ℝ) ^ 2 * dNext + (2 * (α - 1) * (k : ℝ) - α ^ 2) * dCurr ≤
    ((k : ℝ) - 1) ^ 2 * θCurr + ((k : ℝ) - 1) ^ 2 * dCurr + (2 * (k : ℝ) - 1) * θCurr +
      β ^ 2 * ((k : ℝ) + 1) ^ 2 * g ^ 2 +
      (β * alphaCoeff α k * (k : ℝ) * e) * ((k : ℝ) * ‖xCurr - xPrev‖) +
      (s * (k : ℝ) * ‖MyCurr‖) * ((k : ℝ) * ‖xNext - xCurr‖)
  linarith [show (k : ℝ) ^ 2 * ((β ^ 2 / 2) *
        ((1 + 1 / (k : ℝ)) ^ 2 + alphaCoeff α k ^ 2) * g ^ 2) =
      β ^ 2 * ((k : ℝ) ^ 2 * ((1 + 1 / (k : ℝ)) ^ 2 + alphaCoeff α k ^ 2) / 2) * g ^ 2 by ring,
    show (k : ℝ) ^ 2 * θCurr = ((k : ℝ) - 1) ^ 2 * θCurr + (2 * (k : ℝ) - 1) * θCurr by ring,
    show (k : ℝ) ^ 2 * (alphaCoeff α k * β * ‖xCurr - xPrev‖ * e) =
      (β * alphaCoeff α k * (k : ℝ) * e) * ((k : ℝ) * ‖xCurr - xPrev‖) by ring,
    show (k : ℝ) ^ 2 * (s * ‖MyCurr‖ * ‖xNext - xCurr‖) =
      (s * (k : ℝ) * ‖MyCurr‖) * ((k : ℝ) * ‖xNext - xCurr‖) by ring]

end SingleStepVelocity

/-! ### Constant-Step Iterate, Velocity Bounds, and Fast Asymptotic Rates -/

private abbrev constStepDelta {H : Type*} [AddCommGroup H] [Module ℝ H]
    (gradf : H → H) (x Mx My : ℕ → H) (β : ℕ → ℝ) (α s₀ : ℝ) (j : ℕ) : H :=
  (((α - 1) * β (j - 1) * √s₀) / (j : ℝ)) • gradf (x (j - 1)) -
    (β j * √s₀) • Mx j +
    (β (j - 1) * √s₀ * (1 - 1 / (j : ℝ))) • Mx (j - 1) -
    s₀ • My j

section VelocityAndFastRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma det_const_step_grad_x_sq_summable {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α s₀ : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hs_const : ∀ k, s k = s₀) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  exact ((det_grad_x_sq_summable hprob halg herr hxStar).mul_left (1 / s₀ ^ 2)).congr fun k ↦ by
    rw [hs_const k]; field_simp [hs₀.ne']

private lemma det_const_step_grad_y_sq_summable {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α s₀ : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hs_const : ∀ k, s k = s₀) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  exact ((det_grad_y_sq_summable_repaired hprob halg herr hxStar).mul_left
    (1 / s₀ ^ 2)).congr fun k ↦ by rw [hs_const k]; field_simp [hs₀.ne']

private lemma det_const_step_grad_norm_summable {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α s₀ : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hs_const : ∀ k, s k = s₀) :
    Summable (fun k : ℕ ↦ ‖gradf (x k)‖) := by
  have hx_sq := det_const_step_grad_x_sq_summable hprob halg herr hxStar hs_const
  rw [← summable_nat_add_iff 1]
  have hp : Summable (fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((hp.add ((summable_nat_add_iff 1).2 hx_sq)).mul_left (1 / 2 : ℝ))
  let k : ℕ := j + 1
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
  have hexp : (1 / (k : ℝ) - (k : ℝ) * ‖gradf (x k)‖) ^ 2 =
      1 / (k : ℝ) ^ 2 + (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2 - 2 * ‖gradf (x k)‖ := by
    field_simp [hk_ne]; ring
  change ‖gradf (x k)‖ ≤ (1 / 2 : ℝ) * (1 / (k : ℝ) ^ 2 + (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2)
  linarith [sq_nonneg (1 / (k : ℝ) - (k : ℝ) * ‖gradf (x k)‖)]

/-- Under constant step-size `s k = s₀` and arbitrary Hessian-driven damping
`0 ≤ β k < 2 * √s₀` (`3 ≤ α`), the anchored iterate distance `‖x k - xStar‖` is uniformly
bounded for every `xStar ∈ argminSet f`. -/
theorem det_iterates_norm_bdd_of_const_step {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α s₀ : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    (hs_const : ∀ k, s k = s₀) {xStar : H} (hxStar : xStar ∈ argminSet f) :
    ∃ C ≥ 0, ∀ k : ℕ, ‖x k - xStar‖ ≤ C := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hd : 0 < α - 1 := sub_pos.2 halg.alpha_gt_one
  obtain ⟨⟨B, hB_nn, hv_bdd⟩, _, _, _⟩ := detLyapVec_norm_bdd hprob halg hxStar herr
  have hg_sum := det_const_step_grad_norm_summable hprob halg herr hxStar hs_const
  let k₀ : ℕ := Nat.ceil (α - 1) + 1
  have hk₀_pos : 1 ≤ k₀ := Nat.le_add_left 1 _
  have ht_ge1 : ∀ k ≥ k₀, 1 ≤ timeScale α k := fun k hk ↦ by
    have hceil : Nat.ceil (α - 1) ≤ k - 1 := by dsimp only [k₀] at hk; omega
    have hreal : α - 1 ≤ ((k - 1 : ℕ) : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have hk1 : 1 ≤ k := hk₀_pos.trans hk
      rw [Nat.cast_sub hk1, Nat.cast_one]
    rw [timeScale_of_pos α (hk₀_pos.trans hk), le_div_iff₀ hd, one_mul, ← hcast]
    exact hreal
  have hstep : ∀ k ≥ k₀, ‖x k - xStar‖ ≤ (1 - 1 / timeScale α k) * ‖x (k - 1) - xStar‖ +
      (1 / timeScale α k) * B + 2 * s₀ * ‖gradf (x (k - 1))‖ := fun k hk ↦ by
    have ht1 : 1 ≤ timeScale α k := ht_ge1 k hk
    have ht_pos : 0 < timeScale α k := by linarith
    have hβs : β (k - 1) * √(s (k - 1)) ≤ 2 * s₀ := by
      have hsq : 2 * √s₀ * √s₀ = 2 * s₀ := by rw [mul_assoc, ← sq, Real.sq_sqrt hs₀.le]
      have hlt : β (k - 1) ≤ 2 * √s₀ := by simpa [hs_const (k - 1)] using (halg.beta_lt (k - 1)).le
      have hmul := mul_le_mul_of_nonneg_right hlt (Real.sqrt_nonneg s₀)
      rw [hs_const (k - 1)]; linarith
    have hvec : x k - xStar = (1 - 1 / timeScale α k) • (x (k - 1) - xStar) +
        (1 / timeScale α k) • detLyapVec gradf x s β α xStar k -
        (β (k - 1) * √(s (k - 1))) • gradf (x (k - 1)) := by
      simp only [detLyapVec_apply, smul_add, smul_smul, sub_smul, one_smul, one_div, ← mul_assoc,
        inv_mul_cancel₀ ht_pos.ne', one_mul]
      abel
    have htri : ‖x k - xStar‖ ≤ ‖(1 - 1 / timeScale α k) • (x (k - 1) - xStar)‖ +
        ‖(1 / timeScale α k) • detLyapVec gradf x s β α xStar k‖ +
        ‖(β (k - 1) * √(s (k - 1))) • gradf (x (k - 1))‖ := by
      rw [hvec]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h1 : ‖(1 - 1 / timeScale α k) • (x (k - 1) - xStar)‖ =
        (1 - 1 / timeScale α k) * ‖x (k - 1) - xStar‖ := by
      rw [norm_smul, one_div, Real.norm_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ ht1))]
    have h2 : ‖(1 / timeScale α k) • detLyapVec gradf x s β α xStar k‖ ≤
        (1 / timeScale α k) * B := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hv_bdd k) (by positivity)
    have h3 : ‖(β (k - 1) * √(s (k - 1))) • gradf (x (k - 1))‖ ≤
        2 * s₀ * ‖gradf (x (k - 1))‖ := by
      rw [norm_smul, Real.norm_of_nonneg
        (mul_nonneg (halg.beta_nonneg (k - 1)) (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_right hβs (norm_nonneg _)
    linarith
  let M₀ : ℝ := max B ‖x k₀ - xStar‖
  have hM₀_nn : 0 ≤ M₀ := hB_nn.trans (le_max_left _ _)
  have hind : ∀ n : ℕ, ‖x (n + k₀) - xStar‖ ≤
      M₀ + 2 * s₀ * ∑ j ∈ Finset.Ico k₀ (n + k₀), ‖gradf (x j)‖ := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
      exact le_max_right _ _
    | succ m ih =>
      have hk_ge : k₀ ≤ m + 1 + k₀ := by omega
      have ht1 : 1 ≤ timeScale α (m + 1 + k₀) := ht_ge1 (m + 1 + k₀) hk_ge
      have ht_pos : 0 < timeScale α (m + 1 + k₀) := by linarith
      have h1t_nn : 0 ≤ 1 - 1 / timeScale α (m + 1 + k₀) := by
        rw [one_div]; exact sub_nonneg.2 (inv_le_one_of_one_le₀ ht1)
      have hst := hstep (m + 1 + k₀) hk_ge
      rw [show m + 1 + k₀ - 1 = m + k₀ by omega] at hst
      have hsum_nn : 0 ≤ 2 * s₀ * ∑ j ∈ Finset.Ico k₀ (m + k₀), ‖gradf (x j)‖ :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      have hmul1 : (1 - 1 / timeScale α (m + 1 + k₀)) * ‖x (m + k₀) - xStar‖ ≤
          (1 - 1 / timeScale α (m + 1 + k₀)) *
            (M₀ + 2 * s₀ * ∑ j ∈ Finset.Ico k₀ (m + k₀), ‖gradf (x j)‖) :=
        mul_le_mul_of_nonneg_left ih h1t_nn
      have ht_inv : 0 ≤ 1 / timeScale α (m + 1 + k₀) := by positivity
      have hmul2 : (1 - 1 / timeScale α (m + 1 + k₀)) *
            (2 * s₀ * ∑ j ∈ Finset.Ico k₀ (m + k₀), ‖gradf (x j)‖) ≤
          2 * s₀ * ∑ j ∈ Finset.Ico k₀ (m + k₀), ‖gradf (x j)‖ :=
        mul_le_of_le_one_left hsum_nn (by linarith)
      have hB_le : (1 - 1 / timeScale α (m + 1 + k₀)) * M₀ + (1 / timeScale α (m + 1 + k₀)) * B ≤
          M₀ := by
        have hBm := mul_le_mul_of_nonneg_left (le_max_left B ‖x k₀ - xStar‖)
          (by positivity : 0 ≤ 1 / timeScale α (m + 1 + k₀))
        dsimp only [M₀] at hBm ⊢; linarith
      have hIco : Finset.Ico k₀ (m + 1 + k₀) = insert (m + k₀) (Finset.Ico k₀ (m + k₀)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      linarith
  let C_tail : ℝ := M₀ + 2 * s₀ * ∑' j, ‖gradf (x j)‖
  have hC_tail_nn : 0 ≤ C_tail :=
    add_nonneg hM₀_nn (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ norm_nonneg _))
  let C : ℝ := max C_tail (∑ j ∈ Finset.range k₀, ‖x j - xStar‖)
  refine ⟨C, hC_tail_nn.trans (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : k₀ ≤ k
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hsum_le : ∑ j ∈ Finset.Ico k₀ (n + k₀), ‖gradf (x j)‖ ≤ ∑' j, ‖gradf (x j)‖ :=
      hg_sum.sum_le_tsum _ fun j _ ↦ norm_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * s₀)
    exact ((hind n).trans (by dsimp only [C_tail]; linarith)).trans (le_max_left _ _)
  · exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j - xStar))
      (Finset.mem_range.2 (not_le.1 hk))).trans (le_max_right _ _)

private lemma det_const_step_w_norm_bdd {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α s₀ : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hs_const : ∀ k, s k = s₀) :
    ∃ Mw ≥ 0, ∀ k : ℕ, (k : ℝ) *
      ‖x k - x (k - 1) + (β (k - 1) * √s₀) • gradf (x (k - 1))‖ ≤ Mw := by
  have hd : 0 < α - 1 := sub_pos.2 halg.alpha_gt_one
  obtain ⟨⟨B, hB_nn, hv_bdd⟩, _, _, _⟩ := detLyapVec_norm_bdd hprob halg hxStar herr
  obtain ⟨Cx, hCx_nn, hx_bdd⟩ := det_iterates_norm_bdd_of_const_step hprob halg herr hs_const hxStar
  let w : ℕ → H := fun k ↦ x k - x (k - 1) + (β (k - 1) * √s₀) • gradf (x (k - 1))
  let Mw : ℝ := 2 * (α - 1) * (B + Cx) + ‖w 1‖
  refine ⟨Mw, by dsimp only [Mw]; positivity, fun k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [CharP.cast_eq_zero, zero_mul]; dsimp only [Mw]; positivity
  · obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
    · simp only [Nat.cast_one, one_mul]; dsimp only [Mw]
      linarith [mul_nonneg (by linarith : 0 ≤ 2 * (α - 1)) (add_nonneg hB_nn hCx_nn)]
    · have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      have htw : timeScale α k • w k =
          detLyapVec gradf x s β α xStar k - (x (k - 1) - xStar) := by
        rw [detLyapVec_apply, hs_const (k - 1)]; dsimp only [w]; abel
      have hnorm : timeScale α k * ‖w k‖ ≤ B + Cx := by
        rw [← Real.norm_of_nonneg (timeScale_nonneg halg.alpha_gt_one k), ← norm_smul, htw]
        exact (norm_sub_le _ _).trans (add_le_add (hv_bdd k) (hx_bdd (k - 1)))
      have hk_le : (k : ℝ) ≤ 2 * ((k : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      have hdiv : ((k : ℝ) - 1) * ‖w k‖ ≤ (α - 1) * (B + Cx) := by
        rw [timeScale_of_pos α hk1, div_mul_eq_mul_div, div_le_iff₀ hd] at hnorm
        linarith
      have hmul : (k : ℝ) * ‖w k‖ ≤ 2 * (((k : ℝ) - 1) * ‖w k‖) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hk_le (norm_nonneg (w k))
      change (k : ℝ) * ‖w k‖ ≤ Mw
      dsimp only [Mw]
      linarith [norm_nonneg (w 1)]

/-- Under constant step-size `s k = s₀` and arbitrary Hessian-driven damping
`0 ≤ β k < 2 * √s₀` (`3 ≤ α`), the scaled velocity sequence `k * ‖x k - x (k - 1)‖` is uniformly
bounded. -/
theorem det_vel_norm_bdd {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α s₀ : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hs_const : ∀ k, s k = s₀) :
    (∃ M ≥ 0, ∀ k : ℕ, (k : ℝ) * ‖x k - x (k - 1)‖ ≤ M) ∧
      BddAbove (Set.range fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖) := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  obtain ⟨Mw, hMw_nn, hw_bdd⟩ :=
    det_const_step_w_norm_bdd hprob halg herr hxStar hs_const
  obtain ⟨Gx, hgx_bdd⟩ :=
    (det_const_step_grad_x_sq_summable hprob halg herr hxStar
      hs_const).tendsto_atTop_zero.bddAbove_range
  have hGx_nn : 0 ≤ Gx := le_trans (by positivity) (hgx_bdd ⟨0, rfl⟩)
  let M : ℝ := Mw + 4 * s₀ * √Gx
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hvel_bdd : ∀ k : ℕ, (k : ℝ) * ‖x k - x (k - 1)‖ ≤ M := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp only [CharP.cast_eq_zero, zero_mul]; exact hM_nn
    · have htri : ‖x k - x (k - 1)‖ ≤
          ‖x k - x (k - 1) + (β (k - 1) * √s₀) • gradf (x (k - 1))‖ +
            ‖(β (k - 1) * √s₀) • gradf (x (k - 1))‖ := by
        simpa using norm_sub_le
          (x k - x (k - 1) + (β (k - 1) * √s₀) • gradf (x (k - 1)))
          ((β (k - 1) * √s₀) • gradf (x (k - 1)))
      have hβs : β (k - 1) * √s₀ ≤ 2 * s₀ := by
        have hsq : 2 * √s₀ * √s₀ = 2 * s₀ := by rw [mul_assoc, ← sq, Real.sq_sqrt hs₀.le]
        have hlt : β (k - 1) ≤ 2 * √s₀ := by
          simpa [hs_const (k - 1)] using (halg.beta_lt (k - 1)).le
        linarith [mul_le_mul_of_nonneg_right hlt (Real.sqrt_nonneg s₀)]
      have hg_prev : (k : ℝ) * ‖gradf (x (k - 1))‖ ≤ 2 * √Gx := by
        have hk_le : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : k ≤ 2 * (k - 1) + 1)
        obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
        · simp only [Nat.sub_self, Nat.cast_one, one_mul]
          have h0 : ‖gradf (x 0)‖ = ‖gradf (x 1)‖ := by rw [halg.x_one_eq_x_zero]
          have h1 : ‖gradf (x 1)‖ ≤ √Gx := Real.le_sqrt_of_sq_le (by
            simpa using hgx_bdd ⟨1, rfl⟩)
          linarith [Real.sqrt_nonneg Gx]
        · have hk2' : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : k ≤ 2 * (k - 1))
          have hprev : ((k - 1 : ℕ) : ℝ) * ‖gradf (x (k - 1))‖ ≤ √Gx :=
            Real.le_sqrt_of_sq_le (by rw [mul_pow]; exact hgx_bdd ⟨k - 1, rfl⟩)
          have hmul := mul_le_mul_of_nonneg_right hk2' (norm_nonneg (gradf (x (k - 1))))
          linarith
      have h2 : ‖(β (k - 1) * √s₀) • gradf (x (k - 1))‖ ≤ 2 * s₀ * ‖gradf (x (k - 1))‖ := by
        rw [norm_smul, Real.norm_of_nonneg
          (mul_nonneg (halg.beta_nonneg (k - 1)) (Real.sqrt_nonneg s₀))]
        exact mul_le_mul_of_nonneg_right hβs (norm_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left (htri.trans (add_le_add le_rfl h2))
        (Nat.cast_nonneg k)
      have hmul_g := mul_le_mul_of_nonneg_left hg_prev (by positivity : 0 ≤ 2 * s₀)
      dsimp only [M]
      linarith [hw_bdd k]
  exact ⟨⟨M, hM_nn, hvel_bdd⟩, ⟨M, fun _ ⟨k, hk⟩ ↦ hk ▸ hvel_bdd k⟩⟩

/-- Specialization of `det_vel_norm_bdd` to proportional Hessian-driven damping
`β k = η * √(s k) / 2` under constant step-size `s k = s₀`. -/
theorem det_vel_norm_bdd_of_eta {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ η : ℝ} (halg : IsInexactIGAHD gradf x y Mx My s β α L)
    (herr : DetErrorSummable s Mx My) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (_hα3 : 3 < α) (hs_const : ∀ k, s k = s₀) (_hβ : ∀ k, β k = η * √(s k) / 2) :
    (∃ M ≥ 0, ∀ k : ℕ, (k : ℝ) * ‖x k - x (k - 1)‖ ≤ M) ∧
      BddAbove (Set.range fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖) :=
  det_vel_norm_bdd hprob halg herr hxStar hs_const

private lemma const_step_w_recursion {gradf : H → H} {x y Mx My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ L : ℝ} (halg : IsInexactIGAHD gradf x y Mx My s β α L) (hs_const : ∀ k, s k = s₀)
    {k : ℕ} (hk1 : 1 ≤ k) :
    let w : ℕ → H := fun j ↦ x j - x (j - 1) + (β (j - 1) * √s₀) • gradf (x (j - 1))
    let δ : ℕ → H := constStepDelta gradf x Mx My β α s₀
    let δ' : ℕ → H := fun j ↦ δ j + s₀ • My j
    w (k + 1) = alphaCoeff α k • w k - s₀ • gradf (y k) + δ k ∧
      y k - x k = alphaCoeff α k • w k - (β k * √s₀) • gradf (x k) + δ' k := by
  dsimp only
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.2 hk1).ne'
  have hy := halg.y_step hk1
  have hx := halg.x_step hk1
  rw [hs_const k, hs_const (k - 1)] at hy
  rw [hs_const k] at hx
  have hcoeff : β (k - 1) * √s₀ * (1 - 1 / (k : ℝ)) - alphaCoeff α k * (β (k - 1) * √s₀) =
      ((α - 1) * β (k - 1) * √s₀) / (k : ℝ) := by
    rw [alphaCoeff_of_pos α hk1]; field_simp [hk_ne]; ring
  have hy_sub : y k - x k =
      alphaCoeff α k • (x k - x (k - 1) + (β (k - 1) * √s₀) • gradf (x (k - 1))) -
        (β k * √s₀) • gradf (x k) +
        ((((α - 1) * β (k - 1) * √s₀) / (k : ℝ)) • gradf (x (k - 1)) -
          (β k * √s₀) • Mx k +
          (β (k - 1) * √s₀ * (1 - 1 / (k : ℝ))) • Mx (k - 1)) := by
    rw [hy]
    simp only [smul_add, smul_sub, smul_smul, ← hcoeff, sub_smul]
    abel
  refine ⟨?_, ?_⟩
  · rw [Nat.add_sub_cancel, show x (k + 1) - x k = (y k - x k) - s₀ • (gradf (y k) + My k) by
      rw [hx]; abel, hy_sub]
    dsimp only [constStepDelta]
    simp only [smul_add]
    abel
  · rw [hy_sub]
    dsimp only [constStepDelta]
    abel

private lemma const_step_w_delta_summable {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α s₀ : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hs_const : ∀ k, s k = s₀) :
    let δ : ℕ → H := constStepDelta gradf x Mx My β α s₀
    let δ' : ℕ → H := fun j ↦ δ j + s₀ • My j
    Summable (fun k : ℕ ↦ (k : ℝ) * ‖δ k‖) ∧ Summable (fun k : ℕ ↦ (k : ℝ) * ‖δ' k‖) := by
  dsimp only
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hd_nn : 0 ≤ α - 1 := by linarith [halg.alpha_gt_one]
  have hβs : ∀ j, β j * √s₀ ≤ 2 * s₀ := fun j ↦ by
    have hsq : 2 * √s₀ * √s₀ = 2 * s₀ := by rw [mul_assoc, ← sq, Real.sq_sqrt hs₀.le]
    have hlt : β j ≤ 2 * √s₀ := by simpa [hs_const j] using (halg.beta_lt j).le
    linarith [mul_le_mul_of_nonneg_right hlt (Real.sqrt_nonneg s₀)]
  have hg_sum := det_const_step_grad_norm_summable hprob halg herr hxStar hs_const
  have hMy_sum : Summable (fun k : ℕ ↦ (k : ℝ) * ‖s₀ • My k‖) :=
    herr.summable_My.congr fun k ↦ by
      rw [hs_const k, norm_smul, Real.norm_of_nonneg hs₀.le]; ring
  have hMx_k : Summable (fun k : ℕ ↦ (k : ℝ) * ‖Mx k‖) :=
    ((herr.summable_Mx.congr fun k ↦ by rw [hs_const k]).mul_left (1 / s₀)).congr
      fun k ↦ by field_simp [hs₀.ne']
  have h1 : Summable (fun k : ℕ ↦ (k : ℝ) *
      ‖(((α - 1) * β (k - 1) * √s₀) / (k : ℝ)) • gradf (x (k - 1))‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      (hg_sum.mul_left (2 * (α - 1) * s₀))
    rw [Nat.add_sub_cancel, norm_smul, Real.norm_of_nonneg (by
      have := halg.beta_nonneg j; positivity)]
    have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hβs j) hd_nn) (norm_nonneg (gradf (x j)))
    have heq : ((j + 1 : ℕ) : ℝ) * ((α - 1) * β j * √s₀ / ((j + 1 : ℕ) : ℝ) * ‖gradf (x j)‖) =
        (α - 1) * (β j * √s₀) * ‖gradf (x j)‖ := by field_simp [hj_ne]
    linarith [show (α - 1) * (2 * s₀) * ‖gradf (x j)‖ = 2 * (α - 1) * s₀ * ‖gradf (x j)‖ by ring]
  have h2 : Summable (fun k : ℕ ↦ (k : ℝ) * ‖(β k * √s₀) • Mx k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (halg.beta_nonneg k) (Real.sqrt_nonneg s₀))]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hβs k) (norm_nonneg (Mx k))) (Nat.cast_nonneg k)
      linarith [show (k : ℝ) * (2 * s₀ * ‖Mx k‖) = 2 * s₀ * ((k : ℝ) * ‖Mx k‖) by ring])
      (hMx_k.mul_left (2 * s₀))
  have h3 : Summable (fun k : ℕ ↦ (k : ℝ) *
      ‖(β (k - 1) * √s₀ * (1 - 1 / (k : ℝ))) • Mx (k - 1)‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      (hMx_k.mul_left (4 * s₀))
    rw [Nat.add_sub_cancel]
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 j
    have h1j_nn : 0 ≤ 1 - 1 / ((j + 1 : ℕ) : ℝ) :=
      sub_nonneg.2 (div_le_one_of_le₀ hj1 (by positivity))
    have h1j_le : 1 - 1 / ((j + 1 : ℕ) : ℝ) ≤ 1 := by
      linarith [show 0 ≤ 1 / ((j + 1 : ℕ) : ℝ) by positivity]
    rw [norm_smul, Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (halg.beta_nonneg j) (Real.sqrt_nonneg s₀)) h1j_nn)]
    have hcoeff : β j * √s₀ * (1 - 1 / ((j + 1 : ℕ) : ℝ)) ≤ 2 * s₀ :=
      (mul_le_of_le_one_right (mul_nonneg (halg.beta_nonneg j) (Real.sqrt_nonneg s₀)) h1j_le).trans
        (hβs j)
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simp only [zero_add, Nat.cast_one, one_div, inv_one, sub_self, mul_zero, zero_mul]
      exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg 0) (norm_nonneg _))
    · have hj_le2 : ((j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
        exact_mod_cast (by omega : j + 1 ≤ 2 * j)
      have hcoeff_nn : 0 ≤ β j * √s₀ * (1 - 1 / ((j + 1 : ℕ) : ℝ)) :=
        mul_nonneg (mul_nonneg (halg.beta_nonneg j) (Real.sqrt_nonneg s₀)) h1j_nn
      have hmul := mul_le_mul hj_le2 (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg (Mx j)))
        (mul_nonneg hcoeff_nn (norm_nonneg (Mx j))) (by positivity)
      linarith [show 2 * (j : ℝ) * (2 * s₀ * ‖Mx j‖) = 4 * s₀ * ((j : ℝ) * ‖Mx j‖) by ring]
  have hδ' : Summable (fun k : ℕ ↦ (k : ℝ) *
      ‖(((α - 1) * β (k - 1) * √s₀) / (k : ℝ)) • gradf (x (k - 1)) -
        (β k * √s₀) • Mx k +
        (β (k - 1) * √s₀ * (1 - 1 / (k : ℝ))) • Mx (k - 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) ((h1.add h2).add h3)
    let tA : H := (((α - 1) * β (k - 1) * √s₀) / (k : ℝ)) • gradf (x (k - 1))
    let tB : H := (β k * √s₀) • Mx k
    let tC : H := (β (k - 1) * √s₀ * (1 - 1 / (k : ℝ))) • Mx (k - 1)
    have htri : ‖tA - tB + tC‖ ≤ ‖tA‖ + ‖tB‖ + ‖tC‖ :=
      (norm_add_le (tA - tB) tC).trans (add_le_add (norm_sub_le tA tB) le_rfl)
    have hmul := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg k)
    dsimp only [tA, tB, tC] at hmul
    linarith
  have hδ : Summable (fun k : ℕ ↦ (k : ℝ) * ‖(((α - 1) * β (k - 1) * √s₀) / (k : ℝ)) •
      gradf (x (k - 1)) - (β k * √s₀) • Mx k +
      (β (k - 1) * √s₀ * (1 - 1 / (k : ℝ))) • Mx (k - 1) - s₀ • My k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hδ'.add hMy_sum)
    let d' : H := (((α - 1) * β (k - 1) * √s₀) / (k : ℝ)) • gradf (x (k - 1)) -
      (β k * √s₀) • Mx k + (β (k - 1) * √s₀ * (1 - 1 / (k : ℝ))) • Mx (k - 1)
    have hmul := mul_le_mul_of_nonneg_left (norm_sub_le d' (s₀ • My k)) (Nat.cast_nonneg k)
    dsimp only [d'] at hmul
    linarith
  refine ⟨hδ, hδ'.congr fun k ↦ ?_⟩
  congr 2
  dsimp only [constStepDelta]
  abel

private lemma const_step_Wtilde_step {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α s₀ : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) {xStar : H} (hs_const : ∀ k, s k = s₀)
    {k : ℕ} (hk1 : 1 ≤ k) (_hαk : α ≤ (k : ℝ)) :
    let w : ℕ → H := fun j ↦ x j - x (j - 1) + (β (j - 1) * √s₀) • gradf (x (j - 1))
    let δ : ℕ → H := constStepDelta gradf x Mx My β α s₀
    let δ' : ℕ → H := fun j ↦ δ j + s₀ • My j
    (((k + 1 : ℕ) : ℝ) - 1) ^ 2 *
        (s₀ * (f (x (k + 1)) - f xStar) + (1 / 2 : ℝ) * ‖w (k + 1)‖ ^ 2) +
        (2 * (α - 1) * (k : ℝ) - (α ^ 2 - 1)) * ((1 / 2 : ℝ) * ‖w k‖ ^ 2) ≤
      ((k : ℝ) - 1) ^ 2 * (s₀ * (f (x k) - f xStar) + (1 / 2 : ℝ) * ‖w k‖ ^ 2) +
        (2 * (k : ℝ) - 1) * s₀ * (f (x k) - f xStar) +
        (3 / 2 : ℝ) * s₀ ^ 2 * ((k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) +
        (2 * s₀ ^ 2 + s₀ / 2) * ((k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) +
        (s₀ / 2) * ((k : ℝ) ^ 2 * ‖δ' k‖ ^ 2) +
        ((k : ℝ) * ‖w (k + 1)‖) * ((k : ℝ) * ‖δ k‖) +
        ((k : ℝ) * ‖w (k + 1)‖) * (s₀ * (k : ℝ) * ‖My k‖) +
        2 * s₀ ^ 2 * ((k : ℝ) ^ 2 * ‖My k‖ ^ 2) := by
  dsimp only
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hs₀L : s₀ * L ≤ 1 := hs_const k ▸ halg.step_mul_L_le_one k
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.2 hk1).ne'
  let w : ℕ → H := fun j ↦ x j - x (j - 1) + (β (j - 1) * √s₀) • gradf (x (j - 1))
  let δ : ℕ → H := constStepDelta gradf x Mx My β α s₀
  let δ' : ℕ → H := fun j ↦ δ j + s₀ • My j
  obtain ⟨hw_rec, hy_rec⟩ := const_step_w_recursion halg hs_const hk1
  have hf_yx : f (y k) - f (x k) ≤ ⟪gradf (y k), y k - x k⟫_ℝ := by
    have hconv := ConvexOn.add_inner_le_of_hasFDerivAt hprob.convexOn
      (hprob.hasLipschitzGrad.hasFDerivAt (y k)) (x k)
    rw [show x k - y k = -(y k - x k) by abel, inner_neg_right] at hconv
    linarith
  have hf_xy : s₀ * (f (x (k + 1)) - f (y k)) ≤
      -(1 / 2 : ℝ) * s₀ ^ 2 * ‖gradf (y k)‖ ^ 2 + (1 / 2 : ℝ) * s₀ ^ 2 * ‖My k‖ ^ 2 := by
    have hdesc := hprob.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq (y k) (x (k + 1))
    have hstep_eq : x (k + 1) - y k = -(s₀ • (gradf (y k) + My k)) := by
      rw [halg.x_step hk1, hs_const k]; abel
    have hmul_s := mul_le_mul_of_nonneg_left hdesc hs₀.le
    have hL_le : s₀ * (L / 2 * ‖x (k + 1) - y k‖ ^ 2) ≤ (1 / 2 : ℝ) * ‖x (k + 1) - y k‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hs₀L
        (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖x (k + 1) - y k‖ ^ 2)
      linarith [show s₀ * (L / 2 * ‖x (k + 1) - y k‖ ^ 2) =
        (s₀ * L) * ((1 / 2 : ℝ) * ‖x (k + 1) - y k‖ ^ 2) by ring]
    have hin : ⟪gradf (y k), x (k + 1) - y k⟫_ℝ =
        -s₀ * ‖gradf (y k)‖ ^ 2 - s₀ * ⟪gradf (y k), My k⟫_ℝ := by
      rw [hstep_eq, inner_neg_right, real_inner_smul_right, inner_add_right,
        real_inner_self_eq_norm_sq]
      ring
    have hnorm : ‖x (k + 1) - y k‖ ^ 2 =
        s₀ ^ 2 * ‖gradf (y k)‖ ^ 2 + 2 * s₀ ^ 2 * ⟪gradf (y k), My k⟫_ℝ + s₀ ^ 2 * ‖My k‖ ^ 2 := by
      rw [hstep_eq, norm_neg, norm_smul, Real.norm_of_nonneg hs₀.le, mul_pow, norm_add_sq_real]
      ring
    rw [hin, hnorm] at hmul_s
    rw [hnorm] at hL_le
    linarith
  have hw_sq : (1 / 2 : ℝ) * ‖w (k + 1)‖ ^ 2 ≤
      (1 / 2 : ℝ) * alphaCoeff α k ^ 2 * ‖w k‖ ^ 2 -
        s₀ * alphaCoeff α k * ⟪gradf (y k), w k⟫_ℝ +
        (1 / 2 : ℝ) * s₀ ^ 2 * ‖gradf (y k)‖ ^ 2 + ‖w (k + 1)‖ * ‖δ k‖ := by
    let u : H := alphaCoeff α k • w k - s₀ • gradf (y k)
    have hu_eq : u = w (k + 1) - δ k := by
      dsimp only [u, w, δ] at hw_rec ⊢; rw [hw_rec]; abel
    have hu_norm1 : ‖u‖ ^ 2 = ‖w (k + 1)‖ ^ 2 - 2 * ⟪w (k + 1), δ k⟫_ℝ + ‖δ k‖ ^ 2 := by
      rw [hu_eq, norm_sub_sq_real]
    have hu_norm2 : ‖u‖ ^ 2 = alphaCoeff α k ^ 2 * ‖w k‖ ^ 2 -
        2 * s₀ * alphaCoeff α k * ⟪gradf (y k), w k⟫_ℝ + s₀ ^ 2 * ‖gradf (y k)‖ ^ 2 := by
      dsimp only [u]
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hs₀.le,
        mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (w k) (gradf (y k))]
      ring
    have hcs := real_inner_le_norm (w (k + 1)) (δ k)
    have hδ_nn : 0 ≤ ‖δ k‖ ^ 2 := sq_nonneg _
    linarith
  have hin_sub : s₀ * ⟪gradf (y k), y k - x k⟫_ℝ - s₀ * alphaCoeff α k * ⟪gradf (y k), w k⟫_ℝ =
      -(s₀ * (β k * √s₀)) * ⟪gradf (y k), gradf (x k)⟫_ℝ + s₀ * ⟪gradf (y k), δ' k⟫_ℝ := by
    have hy' : y k - x k = alphaCoeff α k • w k - (β k * √s₀) • gradf (x k) + δ' k := hy_rec
    rw [hy', inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    ring
  have hβs : β k * √s₀ ≤ 2 * s₀ := by
    have hsq : 2 * √s₀ * √s₀ = 2 * s₀ := by rw [mul_assoc, ← sq, Real.sq_sqrt hs₀.le]
    have hlt : β k ≤ 2 * √s₀ := by simpa [hs_const k] using (halg.beta_lt k).le
    linarith [mul_le_mul_of_nonneg_right hlt (Real.sqrt_nonneg s₀)]
  have hgy_gx : -(s₀ * (β k * √s₀)) * ⟪gradf (y k), gradf (x k)⟫_ℝ ≤
      2 * s₀ ^ 2 * ‖gradf (y k)‖ ^ 2 + (1 / 2 : ℝ) * s₀ ^ 2 * ‖gradf (x k)‖ ^ 2 := by
    have hneg_in : -⟪gradf (y k), gradf (x k)⟫_ℝ ≤ ‖gradf (y k)‖ * ‖gradf (x k)‖ :=
      neg_le.2 (neg_le_of_abs_le (abs_real_inner_le_norm (gradf (y k)) (gradf (x k))))
    have hcoeff_nn : 0 ≤ s₀ * (β k * √s₀) :=
      mul_nonneg hs₀.le (mul_nonneg (halg.beta_nonneg k) (Real.sqrt_nonneg s₀))
    have h1 := mul_le_mul_of_nonneg_left hneg_in hcoeff_nn
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβs hs₀.le)
      (mul_nonneg (norm_nonneg (gradf (y k))) (norm_nonneg (gradf (x k))))
    have hyoung : 2 * s₀ ^ 2 * ‖gradf (y k)‖ * ‖gradf (x k)‖ ≤
        2 * s₀ ^ 2 * ‖gradf (y k)‖ ^ 2 + (1 / 2 : ℝ) * s₀ ^ 2 * ‖gradf (x k)‖ ^ 2 := by
      nlinarith [sq_nonneg (2 * s₀ * ‖gradf (y k)‖ - s₀ * ‖gradf (x k)‖)]
    linarith
  have hgy_δ' : s₀ * ⟪gradf (y k), δ' k⟫_ℝ ≤
      (s₀ / 2) * ‖gradf (y k)‖ ^ 2 + (s₀ / 2) * ‖δ' k‖ ^ 2 := by
    have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (gradf (y k)) (δ' k)) hs₀.le
    have hyoung : s₀ * (‖gradf (y k)‖ * ‖δ' k‖) ≤
        (s₀ / 2) * ‖gradf (y k)‖ ^ 2 + (s₀ / 2) * ‖δ' k‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (sq_nonneg (‖gradf (y k)‖ - ‖δ' k‖)) hs₀.le]
    linarith
  have hcomb2 : s₀ * (f (x (k + 1)) - f xStar) + (1 / 2 : ℝ) * ‖w (k + 1)‖ ^ 2 ≤
      s₀ * (f (x k) - f xStar) + (1 / 2 : ℝ) * alphaCoeff α k ^ 2 * ‖w k‖ ^ 2 +
        (3 / 2 : ℝ) * s₀ ^ 2 * ‖gradf (x k)‖ ^ 2 + (2 * s₀ ^ 2 + s₀ / 2) * ‖gradf (y k)‖ ^ 2 +
        (s₀ / 2) * ‖δ' k‖ ^ 2 + ‖w (k + 1)‖ * ‖δ k‖ +
        s₀ * ‖My k‖ * ‖w (k + 1)‖ + 2 * s₀ ^ 2 * ‖My k‖ ^ 2 := by
    have hfx_mul := mul_le_mul_of_nonneg_left hf_yx hs₀.le
    have hextra1 : 0 ≤ s₀ ^ 2 * ‖gradf (x k)‖ ^ 2 := by positivity
    have hextra2 : 0 ≤ s₀ * ‖My k‖ * ‖w (k + 1)‖ := by positivity
    have hextra3 : 0 ≤ (3 / 2 : ℝ) * s₀ ^ 2 * ‖My k‖ ^ 2 := by positivity
    linarith
  have hmul_k := mul_le_mul_of_nonneg_left hcomb2 (sq_nonneg (k : ℝ))
  have hk_alpha : (k : ℝ) ^ 2 * ((1 / 2 : ℝ) * alphaCoeff α k ^ 2 * ‖w k‖ ^ 2) =
      ((k : ℝ) - 1) ^ 2 * ((1 / 2 : ℝ) * ‖w k‖ ^ 2) -
        (2 * (α - 1) * (k : ℝ) - (α ^ 2 - 1)) * ((1 / 2 : ℝ) * ‖w k‖ ^ 2) := by
    rw [alphaCoeff_of_pos α hk1]; field_simp [hk_ne]; ring
  have hk_obj : (k : ℝ) ^ 2 * (s₀ * (f (x k) - f xStar)) =
      ((k : ℝ) - 1) ^ 2 * (s₀ * (f (x k) - f xStar)) +
        (2 * (k : ℝ) - 1) * s₀ * (f (x k) - f xStar) := by ring
  have hcast : (((k + 1 : ℕ) : ℝ) - 1) ^ 2 = (k : ℝ) ^ 2 := by push_cast; ring
  rw [hcast]
  have heq1 : (k : ℝ) ^ 2 * ((3 / 2 : ℝ) * s₀ ^ 2 * ‖gradf (x k)‖ ^ 2) =
      (3 / 2 : ℝ) * s₀ ^ 2 * ((k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) := by ring
  have heq2 : (k : ℝ) ^ 2 * ((2 * s₀ ^ 2 + s₀ / 2) * ‖gradf (y k)‖ ^ 2) =
      (2 * s₀ ^ 2 + s₀ / 2) * ((k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) := by ring
  have heq3 : (k : ℝ) ^ 2 * ((s₀ / 2) * ‖δ' k‖ ^ 2) =
      (s₀ / 2) * ((k : ℝ) ^ 2 * ‖δ' k‖ ^ 2) := by ring
  have heq4 : (k : ℝ) ^ 2 * (‖w (k + 1)‖ * ‖δ k‖) =
      ((k : ℝ) * ‖w (k + 1)‖) * ((k : ℝ) * ‖δ k‖) := by ring
  have heq5 : (k : ℝ) ^ 2 * (s₀ * ‖My k‖ * ‖w (k + 1)‖) =
      ((k : ℝ) * ‖w (k + 1)‖) * (s₀ * (k : ℝ) * ‖My k‖) := by ring
  have heq6 : (k : ℝ) ^ 2 * (2 * s₀ ^ 2 * ‖My k‖ ^ 2) =
      2 * s₀ ^ 2 * ((k : ℝ) ^ 2 * ‖My k‖ ^ 2) := by ring
  linarith

private lemma const_step_Wtilde_summable_and_tendsto {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α s₀ : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀) :
    let w : ℕ → H := fun j ↦ x j - x (j - 1) + (β (j - 1) * √s₀) • gradf (x (j - 1))
    Summable (fun k : ℕ ↦ (k : ℝ) * ‖w k‖ ^ 2) ∧
      ∃ l : ℝ, Tendsto (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2 *
        (s₀ * (f (x k) - f xStar) + (1 / 2 : ℝ) * ‖w k‖ ^ 2)) atTop (𝓝 l) := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  let w : ℕ → H := fun j ↦ x j - x (j - 1) + (β (j - 1) * √s₀) • gradf (x (j - 1))
  let δ : ℕ → H := constStepDelta gradf x Mx My β α s₀
  let δ' : ℕ → H := fun j ↦ δ j + s₀ • My j
  obtain ⟨Mw, hMw_nn, hw_bdd⟩ := det_const_step_w_norm_bdd hprob halg herr hxStar hs_const
  obtain ⟨hδ_sum, hδ'_sum⟩ := const_step_w_delta_summable hprob halg herr hxStar hs_const
  have hδ'_sq : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖δ' k‖ ^ 2) :=
    (summable_sq_of_nonneg_of_summable
      (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _)) hδ'_sum).congr fun _ ↦ by ring
  have hMy_k : Summable (fun k : ℕ ↦ s₀ * (k : ℝ) * ‖My k‖) :=
    herr.summable_My.congr fun k ↦ by rw [hs_const k]
  have hMy_unw : Summable (fun k : ℕ ↦ (k : ℝ) * ‖My k‖) :=
    (hMy_k.mul_left (1 / s₀)).congr fun k ↦ by field_simp [hs₀.ne']
  have hMy_sq : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖My k‖ ^ 2) :=
    (summable_sq_of_nonneg_of_summable
      (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _)) hMy_unw).congr fun _ ↦ by ring
  have hx_sq := det_const_step_grad_x_sq_summable hprob halg herr hxStar hs_const
  have hy_sq := det_const_step_grad_y_sq_summable hprob halg herr hxStar hs_const
  have hobj_sum := det_obj_weighted_summable hprob halg herr hxStar hα3
  have hq1_sum : Summable (fun k : ℕ ↦ (2 * (k : ℝ) - 1) * s₀ * (f (x k) - f xStar)) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
      (((summable_nat_add_iff 1).2 hobj_sum).mul_left 2)
    · have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 j
      exact mul_nonneg (mul_nonneg (by linarith) hs₀.le)
        (sub_nonneg_of_mem_argminSet hxStar (x (j + 1)))
    · rw [hs_const (j + 1)]
      linarith [mul_nonneg hs₀.le (sub_nonneg_of_mem_argminSet hxStar (x (j + 1)))]
  let q : ℕ → ℝ := fun k ↦
    (2 * (k : ℝ) - 1) * s₀ * (f (x k) - f xStar) +
      (3 / 2 : ℝ) * s₀ ^ 2 * ((k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) +
      (2 * s₀ ^ 2 + s₀ / 2) * ((k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) +
      (s₀ / 2) * ((k : ℝ) ^ 2 * ‖δ' k‖ ^ 2) +
      Mw * ((k : ℝ) * ‖δ k‖) +
      Mw * (s₀ * (k : ℝ) * ‖My k‖) +
      2 * s₀ ^ 2 * ((k : ℝ) ^ 2 * ‖My k‖ ^ 2)
  have hq_sum : Summable q :=
    (((((hq1_sum.add (hx_sq.mul_left ((3 / 2 : ℝ) * s₀ ^ 2))).add
      (hy_sq.mul_left (2 * s₀ ^ 2 + s₀ / 2))).add
      (hδ'_sq.mul_left (s₀ / 2))).add (hδ_sum.mul_left Mw)).add
      (hMy_k.mul_left Mw)).add (hMy_sq.mul_left (2 * s₀ ^ 2))
  let k₂ : ℕ := max (Nat.ceil α + 1) (Nat.ceil ((α ^ 2 - 1) / (α - 1)) + 1)
  have hk₂_ge1 : 1 ≤ k₂ := (Nat.le_add_left 1 _).trans (le_max_left _ _)
  let Wtilde : ℕ → ℝ := fun k ↦ ((k : ℝ) - 1) ^ 2 *
    (s₀ * (f (x k) - f xStar) + (1 / 2 : ℝ) * ‖w k‖ ^ 2)
  let b : ℕ → ℝ := fun k ↦ ((α - 1) / 2) * ((k : ℝ) * ‖w k‖ ^ 2)
  obtain ⟨hb_shift, hW_lim⟩ := summable_and_tendsto_of_sub_add_le_from (a := Wtilde) (b := b) (β :=
    q)
    ⟨0, fun _ ⟨j, hj⟩ ↦ hj ▸ mul_nonneg (sq_nonneg _)
      (add_nonneg (mul_nonneg hs₀.le (sub_nonneg_of_mem_argminSet hxStar _)) (by positivity))⟩
    (fun _ _ ↦ by
      have hα1 : 0 < α - 1 := by linarith
      dsimp only [b]; positivity)
    (fun k hk ↦ by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₂_ge1.trans hk
      have hθ_nn : 0 ≤ (2 * (k : ℝ) - 1) * s₀ * (f (x k) - f xStar) :=
        mul_nonneg (mul_nonneg (by linarith) hs₀.le) (sub_nonneg_of_mem_argminSet hxStar _)
      dsimp only [q]; positivity)
    ((summable_nat_add_iff k₂).2 hq_sum)
    fun k hk ↦ by
      have hk1 : 1 ≤ k := hk₂_ge1.trans hk
      have h2a : Nat.ceil α + 1 ≤ k := (le_max_left _ _).trans hk
      have h2b : Nat.ceil ((α ^ 2 - 1) / (α - 1)) + 1 ≤ k := (le_max_right _ _).trans hk
      have hαk : α ≤ (k : ℝ) :=
        (Nat.le_ceil α).trans (by exact_mod_cast (by omega : Nat.ceil α ≤ k))
      have hd_coeff : (α - 1) * (k : ℝ) ≤ 2 * (α - 1) * (k : ℝ) - (α ^ 2 - 1) := by
        have hdiv : (α ^ 2 - 1) / (α - 1) ≤ (k : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
        linarith [(div_le_iff₀ (by linarith : 0 < α - 1)).1 hdiv]
      have hstep := const_step_Wtilde_step hprob halg (xStar := xStar) hs_const hk1 hαk
      have hbdd_next := hw_bdd (k + 1)
      rw [Nat.add_sub_cancel] at hbdd_next
      have hnext : (k : ℝ) * ‖w (k + 1)‖ ≤ Mw :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k)
          (norm_nonneg (w (k + 1)))).trans hbdd_next
      dsimp only [Wtilde, b, q, w, δ, δ'] at hstep ⊢
      linarith [mul_le_mul_of_nonneg_right hd_coeff (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖w k‖ ^ 2),
        mul_le_mul_of_nonneg_right hnext (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg (δ k))),
        mul_le_mul_of_nonneg_right hnext (by positivity : 0 ≤ s₀ * (k : ℝ) * ‖My k‖)]
  exact ⟨(((summable_nat_add_iff k₂).1 hb_shift).mul_left (2 / (α - 1))).congr
    fun k ↦ by dsimp only [b, w]; field_simp [(by linarith : α - 1 ≠ 0)], hW_lim⟩

/-- Under constant step-size `s k = s₀`, arbitrary Hessian-driven damping `0 ≤ β k < 2 * √s₀`,
and `α > 3`, the weighted squared velocity sequence `k * ‖x k - x (k - 1)‖ ^ 2` is summable. -/
theorem det_vel_sq_summable {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α s₀ : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀) :
    Summable (fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  obtain ⟨hw_sum, _⟩ :=
    const_step_Wtilde_summable_and_tendsto hprob halg herr hxStar hα3 hs_const
  have hx_sq := det_const_step_grad_x_sq_summable hprob halg herr hxStar hs_const
  have hβs : ∀ j, β j * √s₀ ≤ 2 * s₀ := fun j ↦ by
    have hsq : 2 * √s₀ * √s₀ = 2 * s₀ := by rw [mul_assoc, ← sq, Real.sq_sqrt hs₀.le]
    have hlt : β j ≤ 2 * √s₀ := by simpa [hs_const j] using (halg.beta_lt j).le
    linarith [mul_le_mul_of_nonneg_right hlt (Real.sqrt_nonneg s₀)]
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
    ((((summable_nat_add_iff 1).2 hw_sum).mul_left 2).add ((hx_sq.mul_left (16 * s₀ ^ 2))))
  let k : ℕ := j + 1
  have hk1 : 1 ≤ k := Nat.le_add_left 1 j
  have htri : ‖x k - x (k - 1)‖ ≤
      ‖x k - x (k - 1) + (β (k - 1) * √s₀) • gradf (x (k - 1))‖ +
        ‖(β (k - 1) * √s₀) • gradf (x (k - 1))‖ := by
    simpa using norm_sub_le
      (x k - x (k - 1) + (β (k - 1) * √s₀) • gradf (x (k - 1)))
      ((β (k - 1) * √s₀) • gradf (x (k - 1)))
  have h2 : ‖(β (k - 1) * √s₀) • gradf (x (k - 1))‖ ≤ 2 * s₀ * ‖gradf (x (k - 1))‖ := by
    rw [norm_smul, Real.norm_of_nonneg
      (mul_nonneg (halg.beta_nonneg (k - 1)) (Real.sqrt_nonneg s₀))]
    exact mul_le_mul_of_nonneg_right (hβs (k - 1)) (norm_nonneg _)
  have hsq : ‖x k - x (k - 1)‖ ^ 2 ≤
      2 * ‖x k - x (k - 1) + (β (k - 1) * √s₀) • gradf (x (k - 1))‖ ^ 2 +
        8 * s₀ ^ 2 * ‖gradf (x (k - 1))‖ ^ 2 := by
    have hm := mul_self_le_mul_self (norm_nonneg _) (htri.trans (add_le_add le_rfl h2))
    nlinarith [sq_nonneg (‖x k - x (k - 1) + (β (k - 1) * √s₀) • gradf (x (k - 1))‖ -
      2 * s₀ * ‖gradf (x (k - 1))‖)]
  have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg k)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h1 : ‖x (0 + 1) - x 0‖ = 0 := by rw [zero_add, halg.x_one_eq_x_zero, sub_self, norm_zero]
    simp only [zero_add, Nat.cast_one, one_mul, Nat.sub_self, Nat.cast_zero,
      zero_pow (by decide : 2 ≠ 0), zero_mul, h1]
    positivity
  · have hk2 : 2 ≤ k := by dsimp only [k]; omega
    have hk_le : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) ^ 2 := by
      have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hkm1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
      have h1 : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (k - 1))
      nlinarith
    have hmul_g := mul_le_mul_of_nonneg_right hk_le (by positivity : 0 ≤
      8 * s₀ ^ 2 * ‖gradf (x (k - 1))‖ ^ 2)
    rw [show k - 1 = j from rfl] at hmul hmul_g ⊢
    dsimp only [k] at hmul hmul_g ⊢
    simp only [Nat.add_sub_cancel]
    linarith [show ((j + 1 : ℕ) : ℝ) *
        (2 * ‖x (j + 1) - x j + (β j * √s₀) • gradf (x j)‖ ^ 2 +
          8 * s₀ ^ 2 * ‖gradf (x j)‖ ^ 2) =
      2 * (((j + 1 : ℕ) : ℝ) * ‖x (j + 1) - x j + (β j * √s₀) • gradf (x j)‖ ^ 2) +
        ((j + 1 : ℕ) : ℝ) * (8 * s₀ ^ 2 * ‖gradf (x j)‖ ^ 2) by ring,
      show 2 * (((j + 1 : ℕ) : ℝ) * ‖x (j + 1) - x j + (β j * √s₀) • gradf (x j)‖ ^ 2) +
        16 * s₀ ^ 2 * ((j : ℝ) ^ 2 * ‖gradf (x j)‖ ^ 2) =
      2 * (((j + 1 : ℕ) : ℝ) * ‖x (j + 1) - x j + (β j * √s₀) • gradf (x j)‖ ^ 2) +
        2 * ((j : ℝ) ^ 2) * (8 * s₀ ^ 2 * ‖gradf (x j)‖ ^ 2) by ring]

/-- Specialization of `det_vel_sq_summable` to proportional Hessian-driven damping
`β k = η * √(s k) / 2` under constant step-size `s k = s₀`. -/
theorem det_vel_sq_summable_of_eta {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ η : ℝ} (halg : IsInexactIGAHD gradf x y Mx My s β α L)
    (herr : DetErrorSummable s Mx My) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀) (_hβ : ∀ k, β k = η * √(s k) / 2) :
    Summable (fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) :=
  det_vel_sq_summable hprob halg herr hxStar hα3 hs_const

/-- Fast asymptotic rates under constant step-size `s k = s₀`, arbitrary Hessian-driven damping
`0 ≤ β k < 2 * √s₀`, and `α > 3`: `k ^ 2 * (f (x k) - f xStar) → 0` and
`k * ‖x k - x (k - 1)‖ → 0` (equivalently `f (x k) - f xStar = o(1 / k ^ 2)` and
`‖x k - x (k - 1)‖ = o(1 / k)`). -/
theorem det_fast_rates {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α s₀ : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * (f (x k) - f xStar)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖) atTop (𝓝 0) ∧
      (fun k : ℕ ↦ f (x k) - f xStar) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
      (fun k : ℕ ↦ ‖x k - x (k - 1)‖) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  let w : ℕ → H := fun j ↦ x j - x (j - 1) + (β (j - 1) * √s₀) • gradf (x (j - 1))
  obtain ⟨hw_sum, l, hl⟩ :=
    const_step_Wtilde_summable_and_tendsto hprob halg herr hxStar hα3 hs_const
  have hθ_sum : Summable (fun k : ℕ ↦ (k : ℝ) * (s₀ * (f (x k) - f xStar))) :=
    (det_obj_weighted_summable hprob halg herr hxStar hα3).congr fun k ↦ by
      rw [hs_const k]; ring
  let Wtilde : ℕ → ℝ := fun k ↦ ((k : ℝ) - 1) ^ 2 *
    (s₀ * (f (x k) - f xStar) + (1 / 2 : ℝ) * ‖w k‖ ^ 2)
  have hW_zero : Tendsto Wtilde atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 (tendsto_zero_of_summable_mul
      (c := fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ)) (d := fun j ↦ Wtilde (j + 1))
      (fun _ ↦ by positivity)
      (fun j ↦ mul_nonneg (sq_nonneg _)
        (add_nonneg (mul_nonneg hs₀.le (sub_nonneg_of_mem_argminSet hxStar _)) (by positivity)))
      (Summable.of_nonneg_of_le
        (fun j ↦ mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
          (add_nonneg (mul_nonneg hs₀.le (sub_nonneg_of_mem_argminSet hxStar _))
            (by positivity))))
        (fun j ↦ by
          dsimp only [Wtilde]
          have hj_pos : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
          have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 j
          have hnum_le : (((j + 1 : ℕ) : ℝ) - 1) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
            simpa [sq] using mul_self_le_mul_self (by linarith) (by linarith)
          have hdiv_le : (1 / ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) - 1) ^ 2 ≤
              ((j + 1 : ℕ) : ℝ) := by
            have hm := mul_le_mul_of_nonneg_left hnum_le
              (by positivity : 0 ≤ 1 / ((j + 1 : ℕ) : ℝ))
            rwa [show (1 / ((j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) ^ 2 = ((j + 1 : ℕ) : ℝ) by
              field_simp [hj_pos.ne']] at hm
          have hmul := mul_le_mul_of_nonneg_right hdiv_le
            (add_nonneg (mul_nonneg hs₀.le (sub_nonneg_of_mem_argminSet hxStar (x (j + 1))))
              (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖w (j + 1)‖ ^ 2))
          linarith)
        (((summable_nat_add_iff 1).2 hθ_sum).add
          (((summable_nat_add_iff 1).2 hw_sum).mul_left (1 / 2 : ℝ))))
      (by simpa using (summable_nat_add_iff 1).not.2 Real.not_summable_one_div_natCast)
      ⟨l, (tendsto_add_atTop_iff_nat 1).2 hl⟩)
  have hsum_scaled : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 *
      (s₀ * (f (x k) - f xStar) + (1 / 2 : ℝ) * ‖w k‖ ^ 2)) atTop (𝓝 0) :=
    squeeze_zero' (g := fun k ↦ 4 * Wtilde k) (Eventually.of_forall fun k ↦ mul_nonneg (sq_nonneg _)
      (add_nonneg (mul_nonneg hs₀.le (sub_nonneg_of_mem_argminSet hxStar (x k))) (by positivity)))
      (eventually_atTop.2 ⟨2, fun k hk ↦ by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hk_sq : (k : ℝ) ^ 2 ≤ 4 * ((k : ℝ) - 1) ^ 2 := by
          have := mul_self_le_mul_self (by positivity) (by linarith : (k : ℝ) ≤ 2 * ((k : ℝ) - 1))
          nlinarith
        dsimp only [Wtilde]
        linarith [mul_le_mul_of_nonneg_right hk_sq
          (add_nonneg (mul_nonneg hs₀.le (sub_nonneg_of_mem_argminSet hxStar (x k)))
            (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖w k‖ ^ 2))]⟩)
      (by rw [← mul_zero (4 : ℝ)]; exact hW_zero.const_mul 4)
  have hobj_tendsto : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * (f (x k) - f xStar)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ s₀⁻¹ * ((k : ℝ) ^ 2 *
        (s₀ * (f (x k) - f xStar) + (1 / 2 : ℝ) * ‖w k‖ ^ 2))) atTop (𝓝 0) := by
      rw [← mul_zero s₀⁻¹]; exact hsum_scaled.const_mul s₀⁻¹
    refine squeeze_zero (fun k ↦ mul_nonneg (sq_nonneg _)
      (sub_nonneg_of_mem_argminSet hxStar (x k))) (fun k ↦ ?_) hlim
    have hmul := mul_le_mul_of_nonneg_left (show (k : ℝ) ^ 2 * (s₀ * (f (x k) - f xStar)) ≤
      (k : ℝ) ^ 2 * (s₀ * (f (x k) - f xStar) + (1 / 2 : ℝ) * ‖w k‖ ^ 2) by
        linarith [show 0 ≤ (k : ℝ) ^ 2 * ((1 / 2 : ℝ) * ‖w k‖ ^ 2) by positivity])
      (inv_nonneg.2 hs₀.le)
    rwa [show s₀⁻¹ * ((k : ℝ) ^ 2 * (s₀ * (f (x k) - f xStar))) =
      (k : ℝ) ^ 2 * (f (x k) - f xStar) by field_simp [hs₀.ne']] at hmul
  have hw_sq_tendsto : Tendsto (fun k : ℕ ↦ ((k : ℝ) * ‖w k‖) ^ 2) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) ^ 2 *
        (s₀ * (f (x k) - f xStar) + (1 / 2 : ℝ) * ‖w k‖ ^ 2))) atTop (𝓝 0) := by
      rw [← mul_zero (2 : ℝ)]; exact hsum_scaled.const_mul 2
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hlim
    linarith [mul_nonneg (sq_nonneg (k : ℝ))
        (mul_nonneg hs₀.le (sub_nonneg_of_mem_argminSet hxStar (x k))),
      show ((k : ℝ) * ‖w k‖) ^ 2 =
        2 * ((k : ℝ) ^ 2 * ((1 / 2 : ℝ) * ‖w k‖ ^ 2)) by ring]
  have hw_tendsto : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖w k‖) atTop (𝓝 0) := by
    have hsqrt_lim := (Real.continuous_sqrt.tendsto 0).comp hw_sq_tendsto
    rw [Real.sqrt_zero] at hsqrt_lim
    exact hsqrt_lim.congr fun k ↦ Real.sqrt_sq (by positivity)
  have hx_grad_tendsto : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖gradf (x k)‖) atTop (𝓝 0) := by
    have hx_sq := det_const_step_grad_x_sq_summable hprob halg herr hxStar hs_const
    have hsq_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ) * ‖gradf (x k)‖) ^ 2) atTop (𝓝 0) :=
      hx_sq.tendsto_atTop_zero.congr fun k ↦ by ring
    have hsqrt_lim := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt_lim
    exact hsqrt_lim.congr fun k ↦ Real.sqrt_sq (by positivity)
  have hvel_tendsto : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖) atTop (𝓝 0) := by
    have hprev_zero : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖gradf (x k)‖) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) * ‖gradf (x k)‖)) atTop (𝓝 0) := by
        rw [← mul_zero (2 : ℝ)]; exact hx_grad_tendsto.const_mul 2
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
        (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩) h2
      have hle : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ 2 * k)
      linarith [mul_le_mul_of_nonneg_right hle (norm_nonneg (gradf (x k)))]
    have hcomb_lim : Tendsto (fun k : ℕ ↦
        (k : ℝ) * ‖w k‖ + 2 * s₀ * (((k - 1 + 1 : ℕ) : ℝ) * ‖gradf (x (k - 1))‖)) atTop (𝓝 0) := by
      have hshift : Tendsto (fun k : ℕ ↦ ((k - 1 + 1 : ℕ) : ℝ) * ‖gradf (x (k - 1))‖)
          atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat 1).1 (by simpa using hprev_zero)
      simpa using hw_tendsto.add (hshift.const_mul (2 * s₀))
    have hβs : ∀ j, β j * √s₀ ≤ 2 * s₀ := fun j ↦ by
      have hsq : 2 * √s₀ * √s₀ = 2 * s₀ := by rw [mul_assoc, ← sq, Real.sq_sqrt hs₀.le]
      have hlt : β j ≤ 2 * √s₀ := by simpa [hs_const j] using (halg.beta_lt j).le
      linarith [mul_le_mul_of_nonneg_right hlt (Real.sqrt_nonneg s₀)]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩) hcomb_lim
    rw [Nat.sub_add_cancel hk]
    have htri : ‖x k - x (k - 1)‖ ≤ ‖w k‖ + ‖(β (k - 1) * √s₀) • gradf (x (k - 1))‖ := by
      simpa [w] using norm_sub_le (w k) ((β (k - 1) * √s₀) • gradf (x (k - 1)))
    have h2 : ‖(β (k - 1) * √s₀) • gradf (x (k - 1))‖ ≤ 2 * s₀ * ‖gradf (x (k - 1))‖ := by
      rw [norm_smul, Real.norm_of_nonneg
        (mul_nonneg (halg.beta_nonneg (k - 1)) (Real.sqrt_nonneg s₀))]
      exact mul_le_mul_of_nonneg_right (hβs (k - 1)) (norm_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (htri.trans (add_le_add le_rfl h2)) (Nat.cast_nonneg k)
    linarith [show (k : ℝ) * (‖w k‖ + 2 * s₀ * ‖gradf (x (k - 1))‖) =
      (k : ℝ) * ‖w k‖ + 2 * s₀ * ((k : ℝ) * ‖gradf (x (k - 1))‖) by ring]
  have hobj_o : (fun k : ℕ ↦ f (x k) - f xStar) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
    rw [isLittleO_iff]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hobj_tendsto.eventually (gt_mem_nhds hε))
    refine eventually_atTop.2 ⟨max N 1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 ((le_max_right _ _).trans hk)
    rw [Real.norm_of_nonneg (sub_nonneg_of_mem_argminSet hxStar (x k)),
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ) ^ 2), ← div_eq_mul_one_div,
      le_div_iff₀ (by positivity)]
    linarith [(hN k ((le_max_left _ _).trans hk)).le]
  have hvel_o : (fun k : ℕ ↦ ‖x k - x (k - 1)‖) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ)) := by
    rw [isLittleO_iff]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hvel_tendsto.eventually (gt_mem_nhds hε))
    refine eventually_atTop.2 ⟨max N 1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 ((le_max_right _ _).trans hk)
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ)), ← div_eq_mul_one_div,
      le_div_iff₀ hk_pos]
    linarith [(hN k ((le_max_left _ _).trans hk)).le]
  exact ⟨hobj_tendsto, hvel_tendsto, hobj_o, hvel_o⟩

/-- Specialization of `det_fast_rates` to proportional Hessian-driven damping
`β k = η * √(s k) / 2` under constant step-size `s k = s₀`. -/
theorem det_fast_rates_of_eta {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ η : ℝ} (halg : IsInexactIGAHD gradf x y Mx My s β α L)
    (herr : DetErrorSummable s Mx My) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀) (_hβ : ∀ k, β k = η * √(s k) / 2) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * (f (x k) - f xStar)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖) atTop (𝓝 0) ∧
      (fun k : ℕ ↦ f (x k) - f xStar) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
      (fun k : ℕ ↦ ‖x k - x (k - 1)‖) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ)) :=
  det_fast_rates hprob halg herr hxStar hα3 hs_const

end VelocityAndFastRates

end Papers.arxiv_2509_19561

end
