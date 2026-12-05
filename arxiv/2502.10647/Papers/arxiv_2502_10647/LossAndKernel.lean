module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan T. Barron, "A Power Transform",
   arXiv:2502.10647 (v1), https://arxiv.org/abs/2502.10647. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Multiquadric
public import PaperLib.Optimization.FirstOrder.AverageSmoothness
public import Papers.arxiv_2502_10647.Defs
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2502_10647.PowerTransform
import Papers.arxiv_2502_10647.PowerTransformLimits

/-!
# Robust Loss Functions, Stationary Kernels, and IRLS (`arXiv:2502.10647v1`)

Formalizes Section 2 (Loss Functions) and Section 3 (Kernel Functions and Iteratively Reweighted
Least Squares) of Jonathan T. Barron's *A Power Transform* (`arXiv:2502.10647v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `powerLoss_even`, `powerLoss_zero_left`, `powerLoss_rescale`, `powerLoss_nonneg`,
  `powerLoss_pos_of_ne_zero`: symmetry, scale invariance, and positivity of `ρ(x, λ, c)`.
* `powerLoss_top`, `powerLoss_one`, `powerLoss_coe_pos_ne_one`, `powerLoss_zero_param`,
  `powerLoss_coe_neg_ne_neg_one`, `powerLoss_neg_one`, `powerLoss_bot`: all seven piecewise
  branches of Equation (5).
* `powerLoss_neg_half`, `powerLoss_neg_two`, `powerLoss_neg_two_eq_gemanMcClure1D`: Charbonnier
  and Geman–McClure special cases (Equations 6–7) linked to `Optimization.gemanMcClure1D`.
* `powerLoss_mono_param`, `powerLoss_lt_of_lt_neg_one`, `powerLoss_bot_lt_one`,
  `tendsto_deriv_powerLoss_atTop_of_lt_neg_half`, `deriv_powerLoss_mono_param_of_nonneg`:
  parameter monotonicity, boundedness for `λ < -1`, and outlier gradient vanishing for `λ < -1/2`.
* `hasDerivAt_powerLoss`, `deriv_powerLoss_eq`, `powerKernel_eq_c_sq_div_x_mul_deriv_powerLoss`:
  derivative linkage between `ρ(x, λ, c)` and `k(x, λ, c)` (Equations 8–9).
* `powerKernel_top`, `powerKernel_one`, `powerKernel_coe_pos_ne_one`, `powerKernel_zero_param`,
  `powerKernel_coe_neg_ne_neg_one`, `powerKernel_neg_one`, `powerKernel_bot`: all seven piecewise
  branches of Equation (10).
* `powerKernel_half`, `powerKernel_third`, `powerKernel_third_eq_unnormalizedMultiquadric`,
  `powerKernel_neg_half`, `powerKernel_neg_half_eq_inverseMultiquadric`: quadratic, multiquadric,
  and inverse multiquadric kernels (Equations 11–13) linked to `RadialBasis`.
* `powerKernel_eq_studentTPDFReal_mul`: equivalence with rescaled `TauCeti` Student's t-densities
  for `λ < -1/2`.
* `hasDerivAt_irls_surrogate`, `deriv_irls_surrogate_eq_deriv_powerLoss`,
  `irls_surrogate_stationary_iff`, `powerLoss_le_irls_surrogate`,
  `charbonnier_irls_weight_eq_inv_multiquadric`: IRLS weighted quadratic surrogate equivalence.

## Source correspondence

* `main.tex` (`arXiv:2502.10647v1`):
  - Section 2 (`sec:loss_function`, L118–149).
  - Section 3 (`sec:kernel_function`, L150–190).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_10647

open Real Set Filter
open scoped Topology

private lemma coe_neg_one : ((-1 : ℝ) : EReal) = (-1 : EReal) := by
  rw [EReal.coe_neg, EReal.coe_one]

private lemma memDomain_quad_of_le_zero {lam : EReal} (hlam : lam ≤ (0 : EReal)) (x c : ℝ) :
    MemDomain ((1 / 2 : ℝ) * (x / c) ^ 2) lam := by
  have hu : 0 ≤ (1 / 2 : ℝ) * (x / c) ^ 2 := by positivity
  induction lam using EReal.rec with
  | bot => simp
  | top => exact absurd hlam (by simp)
  | coe l =>
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hlam
    rcases eq_or_lt_of_le hlam with rfl | hl0
    · rw [EReal.coe_zero]; simp
    · by_cases hln1 : l = -1
      · subst hln1; rw [coe_neg_one, memDomain_neg_one]; linarith
      · rw [memDomain_coe_neg_ne_neg_one hl0 hln1]
        linarith [div_nonpos_of_nonneg_of_nonpos hu hl0.le]

/-! ### 1. Basic Properties and Piecewise Branches of `powerLoss` (Section 2, Eq. 5) -/

/-- Symmetry in `x`: `ρ(-x, λ, c) = ρ(x, λ, c)`. -/
theorem powerLoss_even (x : ℝ) (lam : EReal) (c : ℝ) :
    powerLoss (-x) lam c = powerLoss x lam c := by
  simp [neg_div]

/-- At `x = 0`, `ρ(0, λ, c) = 0` for all `λ : EReal` and `c : ℝ`. -/
theorem powerLoss_zero_left (lam : EReal) (c : ℝ) :
    powerLoss 0 lam c = 0 := by
  simp

/-- Scale invariance: `ρ(x, λ, c) = ρ(x / c, λ, 1)` for all `x, c : ℝ`. -/
theorem powerLoss_eq_one_scale (x : ℝ) (lam : EReal) (c : ℝ) :
    powerLoss x lam c = powerLoss (x / c) lam 1 := by
  simp

/-- Rescaling identity: `ρ(c * x, λ, c) = ρ(x, λ, 1)` when `c ≠ 0`. -/
theorem powerLoss_rescale {x c : ℝ} (hc : c ≠ 0) (lam : EReal) :
    powerLoss (c * x) lam c = powerLoss x lam 1 := by
  rw [powerLoss_eq_one_scale, mul_div_cancel_left₀ x hc]

/-- Nonnegativity of `ρ(x, λ, c)` on `MemDomain ((1/2) * (x / c)^2) λ`. -/
theorem powerLoss_nonneg {x c : ℝ} {lam : EReal}
    (hx : MemDomain ((1 / 2 : ℝ) * (x / c) ^ 2) lam) :
    0 ≤ powerLoss x lam c := by
  rw [powerLoss_apply]
  exact powerTransform_nonneg_of_memNonnegDom
    (memNonnegDom_iff_nonneg_and_memDomain.mpr ⟨by positivity, hx⟩)

/-- Strict positivity of `ρ(x, λ, c)` for `x ≠ 0`, `c ≠ 0` on `MemDomain`. -/
theorem powerLoss_pos_of_ne_zero {x c : ℝ} (hc : c ≠ 0) (hx0 : x ≠ 0) {lam : EReal}
    (hx : MemDomain ((1 / 2 : ℝ) * (x / c) ^ 2) lam) :
    0 < powerLoss x lam c := by
  rw [powerLoss_apply]
  exact powerTransform_pos_of_pos (by positivity) hx

/-- Branch `λ = +∞` of Equation (5): `ρ(x, +∞, c) = -log(1 - ½(x/c)²)`. -/
theorem powerLoss_top (x c : ℝ) :
    powerLoss x ⊤ c = -Real.log (1 - (1 / 2 : ℝ) * (x / c) ^ 2) := by
  simp

/-- Branch `λ = 1` of Equation (5): `ρ(x, 1, c) = exp(½(x/c)²) - 1`. -/
theorem powerLoss_one (x c : ℝ) :
    powerLoss x (1 : EReal) c = Real.exp ((1 / 2 : ℝ) * (x / c) ^ 2) - 1 := by
  simp

/-- Branch `0 < l < +∞, l ≠ 1` of Equation (5). -/
theorem powerLoss_coe_pos_ne_one {l : ℝ} (hl0 : 0 < l) (hl1 : l ≠ 1) (x c : ℝ) :
    powerLoss x (l : EReal) c =
      l * ((1 - (l - 1) / (2 * l) * (x / c) ^ 2) ^ (1 / (1 - l)) - 1) := by
  rw [powerLoss_apply, powerTransform_coe_pos_ne_one hl0 hl1]
  congr 3; ring

/-- Branch `λ = 0` of Equation (5) (L2 / Quadratic loss): `ρ(x, 0, c) = ½(x/c)²`. -/
theorem powerLoss_zero_param (x c : ℝ) :
    powerLoss x (0 : EReal) c = (1 / 2 : ℝ) * (x / c) ^ 2 := by
  simp

/-- Branch `-∞ < l < 0, l ≠ -1` of Equation (5). -/
theorem powerLoss_coe_neg_ne_neg_one {l : ℝ} (hl0 : l < 0) (hl1 : l ≠ -1) (x c : ℝ) :
    powerLoss x (l : EReal) c =
      (l / (l + 1)) * (1 - (1 - 1 / (2 * l) * (x / c) ^ 2) ^ (l + 1)) := by
  rw [powerLoss_apply, powerTransform_coe_neg_ne_neg_one hl0 hl1]
  ring

/-- Branch `λ = -1` of Equation (5) (Cauchy / Lorentzian loss): `ρ(x, -1, c) = log(1 + ½(x/c)²)`. -/
theorem powerLoss_neg_one (x c : ℝ) :
    powerLoss x (-1 : EReal) c = Real.log (1 + (1 / 2 : ℝ) * (x / c) ^ 2) := by
  simp

/-- Branch `λ = -∞` of Equation (5) (Welsch / Leclerc loss): `ρ(x, -∞, c) = 1 - exp(-½(x/c)²)`. -/
theorem powerLoss_bot (x c : ℝ) :
    powerLoss x ⊥ c = 1 - Real.exp (-(1 / 2 : ℝ) * (x / c) ^ 2) := by
  rw [powerLoss_apply, powerTransform_bot]
  ring_nf

/-! ### 2. Special Cases and Outlier Robustness Properties (Section 2, Eq. 6–7, L148) -/

/-- Equation (6): Charbonnier loss `ρ(x, -1/2, c) = √((x/c)² + 1) - 1`. -/
theorem powerLoss_neg_half (x c : ℝ) :
    powerLoss x ((-1 / 2 : ℝ) : EReal) c = Real.sqrt ((x / c) ^ 2 + 1) - 1 := by
  rw [powerLoss_apply, powerTransform_neg_one_half]
  ring_nf

/-- Equation (7): Geman–McClure loss `ρ(x, -2, c) = 2x² / (4c² + x²)` for `c ≠ 0`. -/
theorem powerLoss_neg_two {x c : ℝ} (hc : c ≠ 0) :
    powerLoss x (-2 : EReal) c = 2 * x ^ 2 / (4 * c ^ 2 + x ^ 2) := by
  rw [powerLoss_apply, powerTransform_neg_two_eq]
  have hden : 4 * c ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp [hc, hden]
  ring

/-- Equivalence of `ρ(x, -2, c)` with `2 * Optimization.gemanMcClure1D (x / (2 * c))`. -/
theorem powerLoss_neg_two_eq_gemanMcClure1D {x c : ℝ} (hc : c ≠ 0) :
    powerLoss x (-2 : EReal) c = 2 * Optimization.gemanMcClure1D (x / (2 * c)) := by
  rw [powerLoss_neg_two hc, Optimization.gemanMcClure1D_def]
  have hden : 4 * c ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp [hc, hden]
  ring

/-- Monotonicity of `ρ(x, λ, c)` in `λ` on `MemDomain ((1/2) * (x/c)^2) λ₂` (L148). -/
theorem powerLoss_mono_param {x c : ℝ} {lam₁ lam₂ : EReal} (hle : lam₁ ≤ lam₂)
    (hx : MemDomain ((1 / 2 : ℝ) * (x / c) ^ 2) lam₂) :
    powerLoss x lam₁ c ≤ powerLoss x lam₂ c := by
  rw [powerLoss_apply, powerLoss_apply]
  exact powerTransform_mono_param_of_nonneg hle
    (memNonnegDom_iff_nonneg_and_memDomain.mpr ⟨by positivity, hx⟩)

/-- Boundedness of `ρ(x, l, c)` for `l < -1`: `ρ(x, l, c) < l / (l + 1)` (L148). -/
theorem powerLoss_lt_of_lt_neg_one {l : ℝ} (hl : l < -1) (x c : ℝ) :
    powerLoss x (l : EReal) c < l / (l + 1) := by
  have hl0 : l < 0 := by linarith
  have hl1 : l ≠ -1 := hl.ne
  rw [powerLoss_coe_neg_ne_neg_one hl0 hl1]
  have hcoef : 0 < l / (l + 1) := div_pos_of_neg_of_neg hl0 (by linarith)
  have hbase : 0 < 1 - 1 / (2 * l) * (x / c) ^ 2 := by
    have hnonpos : 1 / (2 * l) * (x / c) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith))
        (sq_nonneg _)
    linarith
  have hrpow : 0 < (1 - 1 / (2 * l) * (x / c) ^ 2) ^ (l + 1) := Real.rpow_pos_of_pos hbase _
  nlinarith

/-- Boundedness of Welsch loss: `ρ(x, -∞, c) < 1` for all `x, c : ℝ`. -/
theorem powerLoss_bot_lt_one (x c : ℝ) :
    powerLoss x ⊥ c < 1 := by
  rw [powerLoss_bot]
  linarith [Real.exp_pos (-(1 / 2 : ℝ) * (x / c) ^ 2)]

/-! ### 3. Derivative Linkage and Basic Properties of `powerKernel` (Section 3, Eq. 8–9) -/

/-- Derivative of `x ↦ ρ(x, λ, c)` in terms of `k(x, λ, c)` (Equations 8–9). -/
theorem hasDerivAt_powerLoss {x c : ℝ} {lam : EReal}
    (hx : MemDomain ((1 / 2 : ℝ) * (x / c) ^ 2) lam) :
    HasDerivAt (fun z ↦ powerLoss z lam c) (x / c ^ 2 * powerKernel x lam c) x := by
  have hquad : HasDerivAt (fun z ↦ (1 / 2 : ℝ) * (z / c) ^ 2) (x / c ^ 2) x := by
    refine ((((hasDerivAt_id' x).div_const c).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  simp_rw [powerLoss_apply, powerKernel_apply]
  refine ((hasDerivAt_powerTransform hx).comp x hquad).congr_deriv ?_
  ring

/-- `deriv (fun z ↦ ρ(z, λ, c)) x = (x / c²) * k(x, λ, c)` on `MemDomain`. -/
theorem deriv_powerLoss_eq {x c : ℝ} {lam : EReal}
    (hx : MemDomain ((1 / 2 : ℝ) * (x / c) ^ 2) lam) :
    deriv (fun z ↦ powerLoss z lam c) x = x / c ^ 2 * powerKernel x lam c :=
  (hasDerivAt_powerLoss hx).deriv

/-- Equation (8): `k(x, λ, c) = (c² / x) * ∂_x ρ(x, λ, c)` for `c ≠ 0` and `x ≠ 0`. -/
theorem powerKernel_eq_c_sq_div_x_mul_deriv_powerLoss {x c : ℝ} (hc : c ≠ 0) (hx0 : x ≠ 0)
    {lam : EReal} (hx : MemDomain ((1 / 2 : ℝ) * (x / c) ^ 2) lam) :
    powerKernel x lam c = c ^ 2 / x * deriv (fun z ↦ powerLoss z lam c) x := by
  rw [deriv_powerLoss_eq hx]
  field_simp [hc, hx0]

/-- Symmetry in `x`: `k(-x, λ, c) = k(x, λ, c)`. -/
theorem powerKernel_even (x : ℝ) (lam : EReal) (c : ℝ) :
    powerKernel (-x) lam c = powerKernel x lam c := by
  simp [neg_div]

/-- At `x = 0`, `k(0, λ, c) = 1` for all `λ : EReal` and `c : ℝ`. -/
theorem powerKernel_zero_left (lam : EReal) (c : ℝ) :
    powerKernel 0 lam c = 1 := by
  simp

/-- Strict positivity of `k(x, λ, c)` on `MemDomain ((1/2) * (x / c)^2) λ`. -/
theorem powerKernel_pos {x c : ℝ} {lam : EReal}
    (hx : MemDomain ((1 / 2 : ℝ) * (x / c) ^ 2) lam) :
    0 < powerKernel x lam c := by
  rw [powerKernel_apply]
  exact powerTransformDeriv_pos hx

/-- Scale invariance: `k(x, λ, c) = k(x / c, λ, 1)` for all `x, c : ℝ`. -/
theorem powerKernel_eq_one_scale (x : ℝ) (lam : EReal) (c : ℝ) :
    powerKernel x lam c = powerKernel (x / c) lam 1 := by
  simp

/-- Rescaling identity: `k(c * x, λ, c) = k(x, λ, 1)` when `c ≠ 0`. -/
theorem powerKernel_rescale {x c : ℝ} (hc : c ≠ 0) (lam : EReal) :
    powerKernel (c * x) lam c = powerKernel x lam 1 := by
  rw [powerKernel_eq_one_scale, mul_div_cancel_left₀ x hc]

/-! ### 4. Outlier Gradient Asymptotics and Gradient Monotonicity (Section 2, L148) -/

/-- For `x ≥ 0`, `∂_x ρ(x, λ, c)` is monotone increasing in `λ` on `MemDomain` (L148). -/
theorem deriv_powerLoss_mono_param_of_nonneg {x c : ℝ} (hx0 : 0 ≤ x) {lam₁ lam₂ : EReal}
    (hle : lam₁ ≤ lam₂) (hx : MemDomain ((1 / 2 : ℝ) * (x / c) ^ 2) lam₂) :
    deriv (fun z ↦ powerLoss z lam₁ c) x ≤ deriv (fun z ↦ powerLoss z lam₂ c) x := by
  have hnd2 : MemNonnegDom ((1 / 2 : ℝ) * (x / c) ^ 2) lam₂ :=
    memNonnegDom_iff_nonneg_and_memDomain.mpr ⟨by positivity, hx⟩
  have hnd1 : MemNonnegDom ((1 / 2 : ℝ) * (x / c) ^ 2) lam₁ := memNonnegDom_of_le hle hnd2
  rw [deriv_powerLoss_eq (memDomain_of_memNonnegDom hnd1), deriv_powerLoss_eq hx,
    powerKernel_apply, powerKernel_apply]
  exact mul_le_mul_of_nonneg_left (powerTransformDeriv_mono_param_of_nonneg hle hnd2)
    (div_nonneg hx0 (sq_nonneg c))

private lemma tendsto_deriv_powerLoss_bot_atTop {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ ↦ x / c ^ 2 * Real.exp (-(1 / 2 : ℝ) * (x / c) ^ 2)) atTop (𝓝 0) := by
  set a : ℝ := 1 / (2 * c ^ 2)
  have ha : 0 < a := div_pos zero_lt_one (mul_pos zero_lt_two (sq_pos_of_ne_zero hc))
  have hlim : Tendsto (fun x : ℝ ↦ (a * c ^ 2)⁻¹ * ((a * x) * Real.exp (-(a * x))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun x : ℝ ↦ a * x) atTop atTop :=
      Filter.Tendsto.const_mul_atTop ha tendsto_id
    have h3 : Tendsto (fun x : ℝ ↦ (a * c ^ 2)⁻¹ * ((a * x) * Real.exp (-(a * x))))
        atTop (𝓝 ((a * c ^ 2)⁻¹ * 0)) := (h1.comp h2).const_mul (a * c ^ 2)⁻¹
    rwa [mul_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonneg (div_nonneg hx (sq_nonneg c)) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx0 : 0 ≤ x := zero_le_one.trans hx1
    have hsq : x ≤ x ^ 2 := by nlinarith
    have hexp : Real.exp (-(1 / 2 : ℝ) * (x / c) ^ 2) ≤ Real.exp (-(a * x)) := by
      refine Real.exp_le_exp.mpr ?_
      have heq : -(1 / 2 : ℝ) * (x / c) ^ 2 = -(a * x ^ 2) := by
        dsimp [a]; field_simp [hc]
      nlinarith
    have hcoef : (a * c ^ 2)⁻¹ * (a * x) = x / c ^ 2 := by
      field_simp [ha.ne', hc]
    calc
      x / c ^ 2 * Real.exp (-(1 / 2 : ℝ) * (x / c) ^ 2)
        ≤ x / c ^ 2 * Real.exp (-(a * x)) :=
          mul_le_mul_of_nonneg_left hexp (div_nonneg hx0 (sq_nonneg c))
      _ = (a * c ^ 2)⁻¹ * ((a * x) * Real.exp (-(a * x))) := by
          rw [← mul_assoc, hcoef]

private lemma tendsto_deriv_powerLoss_neg_one_atTop {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ ↦ x / c ^ 2 * ((2 * c ^ 2) / (2 * c ^ 2 + x ^ 2))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ 2 * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with _ _
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hden1 : 0 < 2 * c ^ 2 + x ^ 2 := by positivity
    have hden2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hden2 hden1)]
    have h2 : 2 * x⁻¹ * (c ^ 2 * (2 * c ^ 2 + x ^ 2)) =
        4 * c ^ 4 * x⁻¹ + x * (2 * c ^ 2) := by
      field_simp [hx.ne']; ring
    rw [h2]
    have hp : 0 ≤ 4 * c ^ 4 * x⁻¹ := by positivity
    linarith

private lemma tendsto_deriv_powerLoss_coe_lt_neg_half_atTop {l : ℝ} (hl : l < -1 / 2)
    {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ ↦ x / c ^ 2 * (1 - 1 / (2 * l) * (x / c) ^ 2) ^ l) atTop (𝓝 0) := by
  have hl0 : l < 0 := by linarith
  set a : ℝ := 1 / (-2 * l * c ^ 2)
  have ha : 0 < a :=
    div_pos zero_lt_one (mul_pos (by linarith : 0 < -2 * l) (sq_pos_of_ne_zero hc))
  have hexp_neg : 0 < -(2 * l + 1) := by linarith
  have hlim : Tendsto (fun x : ℝ ↦ (a ^ l / c ^ 2) * x ^ (2 * l + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hexp_neg).const_mul (a ^ l / c ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hbase : 0 < 1 - 1 / (2 * l) * (x / c) ^ 2 := by
      have : 1 / (2 * l) * (x / c) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith))
          (sq_nonneg _)
      linarith
    exact mul_nonneg (div_nonneg hx (sq_nonneg c)) (Real.rpow_pos_of_pos hbase _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have heq : 1 - 1 / (2 * l) * (x / c) ^ 2 = 1 + a * x ^ 2 := by
      dsimp [a]; field_simp [hl0.ne, hc]; ring
    rw [heq]
    have hrpow : (1 + a * x ^ 2) ^ l ≤ (a * x ^ 2) ^ l :=
      Real.rpow_le_rpow_of_nonpos (mul_pos ha (sq_pos_of_ne_zero hx0.ne')) (by linarith) hl0.le
    have hpow_eq : (a * x ^ 2) ^ l = a ^ l * x ^ (2 * l) := by
      rw [Real.mul_rpow ha.le (sq_nonneg x), ← Real.rpow_natCast x 2,
        ← Real.rpow_mul hx0.le, Nat.cast_ofNat]
    calc
      x / c ^ 2 * (1 + a * x ^ 2) ^ l
        ≤ x / c ^ 2 * (a ^ l * x ^ (2 * l)) :=
          mul_le_mul_of_nonneg_left (hrpow.trans_eq hpow_eq) (div_nonneg hx0.le (sq_nonneg c))
      _ = (a ^ l / c ^ 2) * (x ^ (2 * l) * x) := by ring
      _ = (a ^ l / c ^ 2) * x ^ (2 * l + 1) := by rw [← Real.rpow_add_one hx0.ne']

/-- For `λ < -1/2` and `c ≠ 0`, the outlier gradient `∂_x ρ(x, λ, c) → 0` as `x → +∞` (L148). -/
theorem tendsto_deriv_powerLoss_atTop_of_lt_neg_half {lam : EReal}
    (hlam : lam < ((-1 / 2 : ℝ) : EReal)) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun x ↦ deriv (fun z ↦ powerLoss z lam c) x) atTop (𝓝 0) := by
  have hle0 : lam ≤ (0 : EReal) :=
    hlam.le.trans (by rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; norm_num)
  have heq : (fun x ↦ deriv (fun z ↦ powerLoss z lam c) x) =
      fun x ↦ x / c ^ 2 * powerKernel x lam c :=
    funext fun x ↦ deriv_powerLoss_eq (memDomain_quad_of_le_zero hle0 x c)
  rw [heq]
  induction lam using EReal.rec with
  | bot =>
    have hk : ∀ x, powerKernel x ⊥ c = Real.exp (-(1 / 2 : ℝ) * (x / c) ^ 2) := by
      intro x; rw [powerKernel_apply, powerTransformDeriv_bot]; ring_nf
    simp_rw [hk]
    exact tendsto_deriv_powerLoss_bot_atTop hc
  | top => exact absurd hlam (by simp)
  | coe l =>
    rw [EReal.coe_lt_coe_iff] at hlam
    by_cases hln1 : l = -1
    · subst hln1
      rw [coe_neg_one]
      have hk : ∀ x, powerKernel x (-1 : EReal) c = (2 * c ^ 2) / (2 * c ^ 2 + x ^ 2) := by
        intro x
        rw [powerKernel_apply, powerTransformDeriv_neg_one]
        have hden : 2 * c ^ 2 + x ^ 2 ≠ 0 := by positivity
        field_simp [hc, hden]
      simp_rw [hk]
      exact tendsto_deriv_powerLoss_neg_one_atTop hc
    · have hl0 : l < 0 := by linarith
      have hk : ∀ x, powerKernel x (l : EReal) c = (1 - 1 / (2 * l) * (x / c) ^ 2) ^ l := by
        intro x
        rw [powerKernel_apply, powerTransformDeriv_coe_neg_ne_neg_one hl0 hln1]
        ring_nf
      simp_rw [hk]
      exact tendsto_deriv_powerLoss_coe_lt_neg_half_atTop hlam hc

/-! ### 5. Piecewise Branches and Special Cases of `powerKernel` (Section 3, Eq. 10–13) -/

/-- Branch `λ = +∞` of Equation (10): `k(x, +∞, c) = 2c² / (2c² - x²)` for `c ≠ 0`. -/
theorem powerKernel_top {x c : ℝ} (hc : c ≠ 0) :
    powerKernel x ⊤ c = (2 * c ^ 2) / (2 * c ^ 2 - x ^ 2) := by
  rw [powerKernel_apply, powerTransformDeriv_top]
  by_cases hden : 2 * c ^ 2 - x ^ 2 = 0
  · have h0 : 1 - (1 / 2 : ℝ) * (x / c) ^ 2 = 0 := by
      have hx2 : x ^ 2 = 2 * c ^ 2 := by linarith
      field_simp [hc]; linarith
    rw [h0, inv_zero, hden, div_zero]
  · field_simp [hc, hden]

/-- Branch `λ = 1` of Equation (10): `k(x, 1, c) = exp(½(x/c)²)`. -/
theorem powerKernel_one (x c : ℝ) :
    powerKernel x (1 : EReal) c = Real.exp ((1 / 2 : ℝ) * (x / c) ^ 2) := by
  simp

/-- Branch `0 < l < +∞, l ≠ 1` of Equation (10). -/
theorem powerKernel_coe_pos_ne_one {l : ℝ} (hl0 : 0 < l) (hl1 : l ≠ 1) (x c : ℝ) :
    powerKernel x (l : EReal) c =
      (((1 / l - 1) / 2) * (x / c) ^ 2 + 1) ^ (l / (1 - l)) := by
  rw [powerKernel_apply, powerTransformDeriv_coe_pos_ne_one hl0 hl1]
  congr 1; field_simp [hl0.ne']; ring

/-- Branch `λ = 0` of Equation (10): `k(x, 0, c) = 1`. -/
theorem powerKernel_zero_param (x c : ℝ) :
    powerKernel x (0 : EReal) c = 1 := by
  simp

/-- Branch `-∞ < l < 0, l ≠ -1` of Equation (10) (Rational Quadratic kernel). -/
theorem powerKernel_coe_neg_ne_neg_one {l : ℝ} (hl0 : l < 0) (hl1 : l ≠ -1) (x c : ℝ) :
    powerKernel x (l : EReal) c = (1 - 1 / (2 * l) * (x / c) ^ 2) ^ l := by
  rw [powerKernel_apply, powerTransformDeriv_coe_neg_ne_neg_one hl0 hl1]
  ring_nf

/-- Branch `λ = -1` of Equation (10) (Inverse kernel): `k(x, -1, c) = 2c² / (2c² + x²)`. -/
theorem powerKernel_neg_one {x c : ℝ} (hc : c ≠ 0) :
    powerKernel x (-1 : EReal) c = (2 * c ^ 2) / (2 * c ^ 2 + x ^ 2) := by
  rw [powerKernel_apply, powerTransformDeriv_neg_one]
  have hden : 2 * c ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp [hc, hden]

/-- Branch `λ = -∞` of Equation (10) (Gaussian / RBF kernel): `k(x, -∞, c) = exp(-½(x/c)²)`. -/
theorem powerKernel_bot (x c : ℝ) :
    powerKernel x ⊥ c = Real.exp (-(1 / 2 : ℝ) * (x / c) ^ 2) := by
  rw [powerKernel_apply, powerTransformDeriv_bot]
  ring_nf

/-- Equation (11): Quadratic kernel `k(x, +1/2, c) = 1 + ½(x/c)²`. -/
theorem powerKernel_half (x c : ℝ) :
    powerKernel x ((1 / 2 : ℝ) : EReal) c = 1 + (1 / 2 : ℝ) * (x / c) ^ 2 := by
  rw [powerKernel_coe_pos_ne_one (by norm_num) (by norm_num)]
  norm_num; ring

/-- Equation (12): Multiquadric kernel `k(x, +1/3, c) = √(1 + (x/c)²)`. -/
theorem powerKernel_third (x c : ℝ) :
    powerKernel x ((1 / 3 : ℝ) : EReal) c = Real.sqrt (1 + (x / c) ^ 2) := by
  rw [powerKernel_coe_pos_ne_one (by norm_num) (by norm_num)]
  norm_num; rw [Real.sqrt_eq_rpow]; ring_nf

/-- Link between `k(x, +1/3, c)` and `RadialBasis.unnormalizedMultiquadric 1 c x` for `c > 0`. -/
theorem powerKernel_third_eq_unnormalizedMultiquadric {x c : ℝ} (hc : 0 < c) :
    powerKernel x ((1 / 3 : ℝ) : EReal) c =
      c⁻¹ * RadialBasis.unnormalizedMultiquadric 1 c x := by
  rw [powerKernel_third, RadialBasis.unnormalizedMultiquadric_one]
  have heq : c ^ 2 + x ^ 2 = c ^ 2 * (1 + (x / c) ^ 2) := by
    field_simp [hc.ne']
  rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, inv_mul_cancel_left₀ hc.ne']

/-- Equation (13): Inverse multiquadric kernel `k(x, -1/2, c) = (√(1 + (x/c)²))⁻¹`. -/
theorem powerKernel_neg_half (x c : ℝ) :
    powerKernel x ((-1 / 2 : ℝ) : EReal) c = (Real.sqrt (1 + (x / c) ^ 2))⁻¹ := by
  rw [powerKernel_coe_neg_ne_neg_one (by norm_num) (by norm_num),
    show 1 - 1 / (2 * (-1 / 2 : ℝ)) * (x / c) ^ 2 = 1 + (x / c) ^ 2 by ring,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]

/-- Link between `k(x, -1/2, c)` and `RadialBasis.inverseMultiquadric c x` for `c > 0`. -/
theorem powerKernel_neg_half_eq_inverseMultiquadric {x c : ℝ} (hc : 0 < c) :
    powerKernel x ((-1 / 2 : ℝ) : EReal) c =
      c * RadialBasis.inverseMultiquadric c x := by
  rw [powerKernel_neg_half, RadialBasis.inverseMultiquadric_eq_inv_sqrt]
  have heq : c ^ 2 + x ^ 2 = c ^ 2 * (1 + (x / c) ^ 2) := by
    field_simp [hc.ne']
  rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_inv, mul_inv_cancel_left₀ hc.ne']

/-! ### 6. Student's t-Distribution and IRLS Equivalence (Section 3, L180–189) -/

/-- For `l < -1/2` and `c ≠ 0`, `k(x, l, c)` equals a rescaled `TauCeti` Student's t-density
with `ν = -2l - 1` degrees of freedom and scale `s = |c| * √(-2l / ν)` (L180). -/
theorem powerKernel_eq_studentTPDFReal_mul {l : ℝ} (hl : l < -1 / 2) {c : ℝ} (hc : c ≠ 0)
    (x : ℝ) :
    let ν := -2 * l - 1
    let s := |c| * Real.sqrt (-2 * l / ν)
    powerKernel x (l : EReal) c =
      (TauCeti.Probability.studentTPDFReal ν 0)⁻¹ *
        TauCeti.Probability.studentTPDFReal ν (x / s) := by
  intro ν s
  have hν : 0 < ν := by dsimp [ν]; linarith
  have hl0 : l < 0 := by linarith
  have hratio_pos : 0 < -2 * l / ν := div_pos (by linarith) hν
  rw [TauCeti.Probability.studentTPDFReal_of_pos hν 0,
    TauCeti.Probability.studentTPDFReal_of_pos hν (x / s)]
  set C := Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2))
  have hC : C ≠ 0 := (TauCeti.Probability.studentT_const_pos hν).ne'
  have h0 : (1 + (0 : ℝ) ^ 2 / ν) ^ (-((ν + 1) / 2)) = 1 := by simp
  rw [h0, mul_one, inv_mul_cancel_left₀ hC]
  have hexp : -((ν + 1) / 2) = l := by dsimp [ν]; ring
  have hs_sq : s ^ 2 = c ^ 2 * (-2 * l / ν) := by
    dsimp [s]
    rw [mul_pow, sq_abs, Real.sq_sqrt hratio_pos.le]
  have harg : 1 + (x / s) ^ 2 / ν = 1 - 1 / (2 * l) * (x / c) ^ 2 := by
    rw [div_pow, div_div, hs_sq]
    field_simp [hc, hl0.ne, hν.ne']
    ring
  rw [hexp, harg]
  by_cases hln1 : l = -1
  · subst hln1
    rw [coe_neg_one, powerKernel_neg_one hc, Real.rpow_neg_one]
    have hden : 2 * c ^ 2 + x ^ 2 ≠ 0 := by positivity
    field_simp [hc, hden]; ring
  · rw [powerKernel_coe_neg_ne_neg_one hl0 hln1]

/-- Value coincidence of the IRLS quadratic surrogate at `x₀` (L188). -/
theorem irls_surrogate_self (x₀ : ℝ) (lam : EReal) (c : ℝ) :
    powerLoss x₀ lam c + (1 / (2 * c ^ 2)) * powerKernel x₀ lam c * (x₀ ^ 2 - x₀ ^ 2) =
      powerLoss x₀ lam c := by
  ring

/-- Derivative of the IRLS quadratic surrogate at `x₀` equals `(x₀ / c²) * k(x₀, λ, c)` (L188). -/
theorem hasDerivAt_irls_surrogate (x₀ : ℝ) (lam : EReal) (c : ℝ) :
    HasDerivAt
      (fun x ↦ powerLoss x₀ lam c + (1 / (2 * c ^ 2)) * powerKernel x₀ lam c * (x ^ 2 - x₀ ^ 2))
      (x₀ / c ^ 2 * powerKernel x₀ lam c) x₀ := by
  have hquad : HasDerivAt (fun x : ℝ ↦ x ^ 2 - x₀ ^ 2) (2 * x₀) x₀ := by
    simpa using ((hasDerivAt_id' x₀).pow 2).sub_const (x₀ ^ 2)
  refine (hquad.const_mul ((1 / (2 * c ^ 2)) * powerKernel x₀ lam c)).const_add
    (powerLoss x₀ lam c) |>.congr_deriv ?_
  ring

/-- First-order gradient matching between the IRLS surrogate and `ρ(·, λ, c)` at `x₀` (L188). -/
theorem deriv_irls_surrogate_eq_deriv_powerLoss {x₀ c : ℝ} {lam : EReal}
    (hx : MemDomain ((1 / 2 : ℝ) * (x₀ / c) ^ 2) lam) :
    deriv
        (fun x ↦ powerLoss x₀ lam c + (1 / (2 * c ^ 2)) * powerKernel x₀ lam c * (x ^ 2 - x₀ ^ 2))
        x₀ =
      deriv (fun z ↦ powerLoss z lam c) x₀ :=
  (hasDerivAt_irls_surrogate x₀ lam c).deriv.trans (deriv_powerLoss_eq hx).symm

/-- Stationarity equivalence for the IRLS quadratic surrogate at `x₀` when `c ≠ 0` (L188). -/
theorem irls_surrogate_stationary_iff {x₀ c : ℝ} (hc : c ≠ 0) {lam : EReal}
    (hx : MemDomain ((1 / 2 : ℝ) * (x₀ / c) ^ 2) lam) :
    deriv
        (fun x ↦ powerLoss x₀ lam c + (1 / (2 * c ^ 2)) * powerKernel x₀ lam c * (x ^ 2 - x₀ ^ 2))
        x₀ = 0 ↔
      x₀ = 0 := by
  rw [(hasDerivAt_irls_surrogate x₀ lam c).deriv, div_mul_eq_mul_div, div_eq_zero_iff,
    mul_eq_zero, sq_eq_zero_iff]
  have hk : powerKernel x₀ lam c ≠ 0 := (powerKernel_pos hx).ne'
  tauto

/-- Global majorization (IRLS upper bound) for concave losses `λ ≤ 0` (L188). -/
theorem powerLoss_le_irls_surrogate {lam : EReal} (hlam : lam ≤ (0 : EReal)) (x x₀ c : ℝ) :
    powerLoss x lam c ≤
      powerLoss x₀ lam c + (1 / (2 * c ^ 2)) * powerKernel x₀ lam c * (x ^ 2 - x₀ ^ 2) := by
  set u₀ : ℝ := (1 / 2 : ℝ) * (x₀ / c) ^ 2
  set u : ℝ := (1 / 2 : ℝ) * (x / c) ^ 2
  have hu₀ : MemDomain u₀ lam := memDomain_quad_of_le_zero hlam x₀ c
  have hu : MemDomain u lam := memDomain_quad_of_le_zero hlam x c
  have hconc : ConcaveOn ℝ {t | MemDomain t lam} (fun t ↦ powerTransform t lam) :=
    concaveOn_powerTransform hlam
  have hdiff_at : DifferentiableAt ℝ (fun t ↦ powerTransform t lam) u₀ :=
    (hasDerivAt_powerTransform hu₀).differentiableAt
  have hstep : powerTransform u lam ≤
      powerTransform u₀ lam + powerTransformDeriv u₀ lam * (u - u₀) := by
    rcases lt_trichotomy u u₀ with hlt | heq | hgt
    · have h1 := hconc.deriv_le_slope hu hu₀ hlt hdiff_at
      rw [(hasDerivAt_powerTransform hu₀).deriv, slope_def_field,
        le_div_iff₀ (sub_pos.mpr hlt)] at h1
      linarith
    · rw [heq]; simp
    · have h2 := hconc.slope_le_deriv hu₀ hu hgt hdiff_at
      rw [(hasDerivAt_powerTransform hu₀).deriv, slope_def_field,
        div_le_iff₀ (sub_pos.mpr hgt)] at h2
      linarith
  have hdiff : powerTransformDeriv u₀ lam * (u - u₀) =
      (1 / (2 * c ^ 2)) * powerKernel x₀ lam c * (x ^ 2 - x₀ ^ 2) := by
    dsimp [u, u₀]
    rw [powerKernel_def]
    ring
  rw [powerLoss_def, powerLoss_def, ← hdiff]
  exact hstep

/-- Specialization at `λ = -1/2` (L189): IRLS with inverse multiquadric weights minimizes
Charbonnier loss `ρ(x, -1/2, c)`. -/
theorem charbonnier_irls_weight_eq_inv_multiquadric {x₀ c : ℝ} (hc : 0 < c) :
    (1 / c ^ 2) * powerKernel x₀ ((-1 / 2 : ℝ) : EReal) c =
      c⁻¹ * RadialBasis.inverseMultiquadric c x₀ := by
  rw [powerKernel_neg_half_eq_inverseMultiquadric hc]
  field_simp [hc.ne']

end Papers.arxiv_2502_10647
