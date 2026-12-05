module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Yuntian Jiang, Chuwen Zhang, Bo Jiang, and Yinyu Ye,
"Accelerating Trust-Region Methods: An Attempt to Balance Global and Local
Efficiency", arXiv:2511.00680, https://arxiv.org/abs/2511.00680. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2511_00680/README.md. -/

public import Papers.arxiv_2511_00680.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Extragradient Curves and Ratio-Bracketing Bisection (Variant II)

Formalization of the extragradient curves, Ratio Bracketing and Bisection (R&B) subroutine,
and its validity and oracle-complexity analysis from Section 4.2.2 and Appendix C of Yuntian Jiang,
Chuwen Zhang, Bo Jiang, and Yinyu Ye, *Accelerating Trust-Region Methods: An Attempt to Balance
Global and Local Efficiency* (`main_arxiv.tex`, `arXiv:2511.00680`),
on `EuclideanSpace ℝ (Fin n)` for arbitrary `n : ℕ`. For the discrete bisection count in
`\label{coro.bisection bound}`, `lem_bisection_bound` proves
`calls - 1 ≤ Nat.floor (Real.logb 2 (...)) + 1` and `((calls - 1 : ℕ) : ℝ) < Real.logb 2 (...) + 1`,
where `calls` includes the initial evaluation at `σ_-`; in auxiliary curve bounds where an
arbitrary center `xStar` satisfying `‖x - xStar‖ ≤ M₀` and `‖v - xStar‖ ≤ M₀` is fixed,
`IsSolvable` is omitted as unneeded.

## Main declarations

- **Extragradient curves**: `Papers.arxiv_2511_00680.msAlpha`,
  `Papers.arxiv_2511_00680.msTau`, `Papers.arxiv_2511_00680.msY`,
  `Papers.arxiv_2511_00680.msPsi`, `Papers.arxiv_2511_00680.hasDerivAt_msTau`,
  `Papers.arxiv_2511_00680.abs_deriv_msTau_le`.
- **Properties of `msPsi` and `msY`**: `Papers.arxiv_2511_00680.lem_psi_wrt_sigma`,
  `Papers.arxiv_2511_00680.lem_psi_wrt_y`, `Papers.arxiv_2511_00680.lem_curve_condition`.
- **Ratio Bracketing and Bisection (R&B)**: `Papers.arxiv_2511_00680.msSigmaMin`,
  `Papers.arxiv_2511_00680.msSigmaMax`, `Papers.arxiv_2511_00680.msBisectConst`,
  `Papers.arxiv_2511_00680.MSRBState`, `Papers.arxiv_2511_00680.msRBInit`,
  `Papers.arxiv_2511_00680.msRBStep`, `Papers.arxiv_2511_00680.msRBRun`,
  `Papers.arxiv_2511_00680.msRBNumSteps`, `Papers.arxiv_2511_00680.msRBExec`.
- **Validity and complexity**: `Papers.arxiv_2511_00680.lem_early_termination_ms`,
  `Papers.arxiv_2511_00680.lem_reduce_line_search`,
  `Papers.arxiv_2511_00680.lem_bracketing_points`,
  `Papers.arxiv_2511_00680.lem_bound_gap_bisection`,
  `Papers.arxiv_2511_00680.lem_bisection_coeff_bound`,
  `Papers.arxiv_2511_00680.lem_bisection_gap_lower_bound`,
  `Papers.arxiv_2511_00680.msRBRun_invariant`,
  `Papers.arxiv_2511_00680.lem_bisection_bound`,
  `Papers.arxiv_2511_00680.lem_complexity_bisection`.

## Source correspondence

- `main_arxiv.tex` (Section 4.2, Section 4.2.2, Appendix C):
  - `\label{eq.update yk}`, `\label{eq.update ak}`: `msAlpha`, `msTau`, `msY`, `mul_msAlpha_sq`,
    `le_msAlpha`, `msY_eq_convex_comb`.
  - `\label{eq.linesearch quantity}`: `msPsi`.
  - `\label{alg.bisection ms}`, `\label{line.def G0}`–`\label{line.call-utr-bisec}`,
    `\label{eq.bracket points}`:
    `msSigmaMin`, `msSigmaMax`, `MSRBState`, `msRBInit`, `msRBStep`, `msRBRun`, `msRBExec`.
  - `\label{lem.early termination ms}`: `lem_early_termination_ms`.
  - `\label{lem.psi property wrt sigma}`, `\label{eq.psi property wrt sigma}`: `lem_psi_wrt_sigma`.
  - `\label{lem.psi property wrt y}`,
    `\label{eq.psi property wrt y advanced}`: `lem_psi_wrt_y`.
  - `\label{lem.reduce line search}`, `\label{eq.reduce line search interval}`:
    `lem_reduce_line_search`.
  - `\label{lem.bracketing points}`, `\label{eq.bisection condition}`: `lem_bracketing_points`.
  - `\label{lem.curve condition}`, `\label{eq.curve condition}`: `lem_curve_condition`.
  - `\label{lem.bound gap bisection}`,
    `\label{eq.bounded gap bisection sigma}`: `lem_bound_gap_bisection`.
  - `\label{coro.bisection bound}`,
    `\label{eq.bisection-oracle-bound}`: `msBisectConst`, `msRBNumSteps`,
    `lem_bisection_coeff_bound`, `lem_bisection_gap_lower_bound`, `msRBRun_invariant`,
    `lem_bisection_bound`.
  - `\label{lem.complexity bisection}`: `lem_complexity_bisection`.

## Formalization Notes

- Statement discrepancy in `\label{lem.bracketing points}` and `\label{eq.bisection condition}`:
  the source writes `\psi(\sigma_+, y(\sigma_+)) < \eta / M`, whereas the proof yields
  `\psi(\sigma_+, y(\sigma_+)) \le \|\nabla f(y(\sigma_+))\| / \sigma_+^2 \le G_0 / \sigma_+^2`
  `= \eta / M` (as used in Appendix C); equality occurs when `\nabla^2 f(y(\sigma_+)) = 0` and
  `\|\nabla f(y(\sigma_+))\| = G_0`. Formalized with `\le \eta / M` in `lem_bracketing_points`.
-/

@[expose] public section

open Optimization
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2511_00680

/-! ### Section 1: Extragradient Curves (`msAlpha`, `msTau`, `msY`, `msPsi`) -/

section ExtragradientScalars

/-- Step-weight growth parameter `a(σ) = (1 + √(1 + 4 A σ)) / (2 σ)` for `σ > 0`
(totalized to `0` for `σ ≤ 0`), solving `σ a^2 = A + a` when `0 ≤ A` and `0 < σ`. -/
noncomputable def msAlpha (A σ : ℝ) : ℝ :=
  if 0 < σ then (1 + Real.sqrt (1 + 4 * A * σ)) / (2 * σ) else 0

lemma msAlpha_def (A σ : ℝ) :
    msAlpha A σ = if 0 < σ then (1 + Real.sqrt (1 + 4 * A * σ)) / (2 * σ) else 0 := rfl
@[simp, grind =] lemma msAlpha_of_nonpos (A : ℝ) {σ : ℝ} (hσ : σ ≤ 0) : msAlpha A σ = 0 := by
  rw [msAlpha_def]; split_ifs with h <;> [linarith; rfl]
lemma msAlpha_of_pos (A : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    msAlpha A σ = (1 + Real.sqrt (1 + 4 * A * σ)) / (2 * σ) := by rw [msAlpha_def]; split_ifs; rfl
lemma msAlpha_pos (A : ℝ) {σ : ℝ} (hσ : 0 < σ) : 0 < msAlpha A σ := by
  rw [msAlpha_of_pos A hσ]; positivity
lemma msAlpha_nonneg (A σ : ℝ) : 0 ≤ msAlpha A σ := by
  by_cases hσ : 0 < σ; · exact (msAlpha_pos A hσ).le
  · rw [msAlpha_of_nonpos A (not_lt.mp hσ)]
lemma msAlpha_zero_left {σ : ℝ} (hσ : 0 < σ) : msAlpha 0 σ = 1 / σ := by
  rw [msAlpha_of_pos 0 hσ]; simp only [mul_zero, zero_mul, add_zero, Real.sqrt_one]; ring

/-- Quadratic defining identity `σ * msAlpha A σ ^ 2 = A + msAlpha A σ` for `0 ≤ A` and `0 < σ`.
-/
theorem mul_msAlpha_sq {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    σ * msAlpha A σ ^ 2 = A + msAlpha A σ := by
  rw [msAlpha_of_pos A hσ]
  have hsq : Real.sqrt (1 + 4 * A * σ) ^ 2 = 1 + 4 * A * σ := Real.sq_sqrt (by nlinarith)
  rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 (by positivity : 2 * σ ≠ 0))]
  calc σ * (1 + Real.sqrt (1 + 4 * A * σ)) ^ 2
      = σ * (1 + 2 * Real.sqrt (1 + 4 * A * σ) + Real.sqrt (1 + 4 * A * σ) ^ 2) := by ring
    _ = (A + (1 + Real.sqrt (1 + 4 * A * σ)) / (2 * σ)) * (2 * σ) ^ 2 := by
        rw [hsq]; field_simp [hσ.ne']; ring

lemma add_msAlpha_pos {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) : 0 < A + msAlpha A σ :=
  add_pos_of_nonneg_of_pos hA (msAlpha_pos A hσ)

/-- Growth lower bound `1 / (2 * σ) + √(A / σ) ≤ msAlpha A σ` for `0 ≤ A` and `0 < σ`. -/
theorem le_msAlpha {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    1 / (2 * σ) + Real.sqrt (A / σ) ≤ msAlpha A σ := by
  rw [msAlpha_of_pos A hσ]
  have hsqrt_ge : 2 * Real.sqrt (A * σ) ≤ Real.sqrt (1 + 4 * A * σ) := by
    have h4 : Real.sqrt (4 * (A * σ)) = 2 * Real.sqrt (A * σ) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h4]; exact Real.sqrt_le_sqrt (by linarith)
  have hdiv_sqrt : Real.sqrt (A * σ) / σ = Real.sqrt (A / σ) := by
    rw [show A / σ = (A * σ) / σ ^ 2 by field_simp [hσ.ne'],
      Real.sqrt_div (mul_nonneg hA hσ.le), Real.sqrt_sq hσ.le]
  have h2 : (1 + 2 * Real.sqrt (A * σ)) / (2 * σ) ≤ (1 + Real.sqrt (1 + 4 * A * σ)) / (2 * σ) := by
    gcongr
  linarith [show (1 + 2 * Real.sqrt (A * σ)) / (2 * σ) = 1 / (2 * σ) + Real.sqrt (A / σ) by
    rw [← hdiv_sqrt]; field_simp [hσ.ne']]

/-- Extragradient interpolation coefficient `τ(σ) = a(σ) / (A + a(σ))` for `σ > 0`
(totalized to `0` for `σ ≤ 0`). -/
noncomputable def msTau (A σ : ℝ) : ℝ :=
  if 0 < σ then msAlpha A σ / (A + msAlpha A σ) else 0

lemma msTau_def (A σ : ℝ) :
    msTau A σ = if 0 < σ then msAlpha A σ / (A + msAlpha A σ) else 0 := rfl
@[simp, grind =] lemma msTau_of_nonpos (A : ℝ) {σ : ℝ} (hσ : σ ≤ 0) : msTau A σ = 0 := by
  rw [msTau_def]; split_ifs with h <;> [linarith; rfl]
lemma msTau_of_pos (A : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    msTau A σ = msAlpha A σ / (A + msAlpha A σ) := by rw [msTau_def]; split_ifs; rfl
lemma msTau_pos {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) : 0 < msTau A σ := by
  rw [msTau_of_pos A hσ]; exact div_pos (msAlpha_pos A hσ) (add_msAlpha_pos hA hσ)
lemma msTau_nonneg {A σ : ℝ} (hA : 0 ≤ A) : 0 ≤ msTau A σ := by
  by_cases hσ : 0 < σ
  · exact (msTau_pos hA hσ).le
  · rw [msTau_of_nonpos A (not_lt.mp hσ)]
lemma msTau_le_one {A σ : ℝ} (hA : 0 ≤ A) : msTau A σ ≤ 1 := by
  by_cases hσ : 0 < σ
  · rw [msTau_of_pos A hσ, div_le_one (add_msAlpha_pos hA hσ)]; linarith
  · rw [msTau_of_nonpos A (not_lt.mp hσ)]; norm_num
lemma msTau_zero_left {σ : ℝ} (hσ : 0 < σ) : msTau 0 σ = 1 := by
  rw [msTau_of_pos 0 hσ, zero_add, div_self (msAlpha_pos 0 hσ).ne']
lemma one_sub_msTau {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    1 - msTau A σ = A / (A + msAlpha A σ) := by
  rw [msTau_of_pos A hσ]; field_simp [(add_msAlpha_pos hA hσ).ne']; ring

/-- Reciprocal identity `msTau A σ = 1 / (σ * msAlpha A σ)` for `0 ≤ A` and `0 < σ`. -/
theorem msTau_eq_inv_mul_msAlpha {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    msTau A σ = 1 / (σ * msAlpha A σ) := by
  rw [msTau_of_pos A hσ, ← mul_msAlpha_sq hA hσ]; field_simp [hσ.ne', (msAlpha_pos A hσ).ne']

/-- Closed form `msTau A σ = 2 / (1 + √(1 + 4 A σ))` for `0 ≤ A` and `0 < σ`. -/
theorem msTau_eq_two_div {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    msTau A σ = 2 / (1 + Real.sqrt (1 + 4 * A * σ)) := by
  rw [msTau_eq_inv_mul_msAlpha hA hσ, msAlpha_of_pos A hσ]
  have hnum : 0 < 1 + Real.sqrt (1 + 4 * A * σ) := by positivity
  field_simp [hσ.ne', hnum.ne']

/-- Exact derivative of `msTau A` at `σ > 0` when `0 ≤ A`:
`-(4 * A) / (√(1 + 4 * A * σ) * (1 + √(1 + 4 * A * σ)) ^ 2)`. -/
theorem hasDerivAt_msTau {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    HasDerivAt (msTau A)
      (-(4 * A) / (Real.sqrt (1 + 4 * A * σ) * (1 + Real.sqrt (1 + 4 * A * σ)) ^ 2)) σ := by
  have hdisc : 0 < 1 + 4 * A * σ := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 + 4 * A * σ) := Real.sqrt_pos.mpr hdisc
  have hden_pos : 0 < 1 + Real.sqrt (1 + 4 * A * σ) := by positivity
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + 4 * A * t) (4 * A) σ := by
    simpa [mul_assoc] using ((hasDerivAt_id σ).const_mul (4 * A)).const_add 1
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + 4 * A * t))
      (4 * A / (2 * Real.sqrt (1 + 4 * A * σ))) σ := by
    simpa [div_eq_mul_inv, mul_comm, mul_assoc] using hlin.sqrt hdisc.ne'
  have hinv := ((hsqrt.const_add 1).inv hden_pos.ne').const_mul (2 : ℝ)
  have hev : (fun t : ℝ ↦ 2 * (1 + Real.sqrt (1 + 4 * A * t))⁻¹) =ᶠ[𝓝 σ] msTau A := by
    filter_upwards [Ioi_mem_nhds hσ] with t ht; rw [msTau_eq_two_div hA ht, div_eq_mul_inv]
  refine (hinv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  field_simp [hsqrt_pos.ne', hden_pos.ne']

/-- Derivative magnitude bound `|deriv (msTau A) σ| ≤ 1 / σ` for `0 ≤ A` and `0 < σ`. -/
theorem abs_deriv_msTau_le {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    |deriv (msTau A) σ| ≤ 1 / σ := by
  rw [(hasDerivAt_msTau hA hσ).deriv]
  set s := Real.sqrt (1 + 4 * A * σ)
  have hs_ge_one : 1 ≤ s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hs_pos : 0 < s := by linarith
  have hden_pos : 0 < s * (1 + s) ^ 2 := by positivity
  rw [abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 4 * A), abs_of_pos hden_pos]
  rcases eq_or_lt_of_le hA with rfl | _
  · simp [hσ.le]
  · have hsq : s ^ 2 = 1 + 4 * A * σ := Real.sq_sqrt (by nlinarith)
    have h1 : (1 + s) ^ 2 ≤ s * (1 + s) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hs_ge_one
    have h4A_le : 4 * A * σ ≤ s * (1 + s) ^ 2 := by nlinarith [hsq, hs_pos]
    rw [div_le_div_iff₀ hden_pos hσ]; linarith

end ExtragradientScalars

section ExtragradientCurves

variable {n : ℕ}

/-- Extragradient interpolation point `y(σ) = (1 - τ(σ)) x + τ(σ) v` along the curve
parameterized by primal regularizer `σ`. -/
noncomputable def msY (x v : EuclideanSpace ℝ (Fin n)) (A σ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (1 - msTau A σ) • x + msTau A σ • v

lemma msY_def (x v : EuclideanSpace ℝ (Fin n)) (A σ : ℝ) :
    msY x v A σ = (1 - msTau A σ) • x + msTau A σ • v := rfl
lemma msY_eq_add_smul_sub (x v : EuclideanSpace ℝ (Fin n)) (A σ : ℝ) :
    msY x v A σ = x + msTau A σ • (v - x) := by rw [msY_def, sub_smul, one_smul, smul_sub]; abel
/-- Convex-combination identity
`msY x v A σ = (A / (A + msAlpha A σ)) • x + (msAlpha A σ / (A + msAlpha A σ)) • v`
for `0 ≤ A` and `0 < σ`. -/
theorem msY_eq_convex_comb (x v : EuclideanSpace ℝ (Fin n)) {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    msY x v A σ = (A / (A + msAlpha A σ)) • x + (msAlpha A σ / (A + msAlpha A σ)) • v := by
  rw [msY_def, one_sub_msTau hA hσ, msTau_of_pos A hσ]
@[simp, grind =] lemma msY_zero_left (x v : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    msY x v 0 σ = v := by simp [msY_def, msTau_zero_left hσ]
lemma msY_sub_eq (x v xStar : EuclideanSpace ℝ (Fin n)) (A σ : ℝ) :
    msY x v A σ - xStar = (1 - msTau A σ) • (x - xStar) + msTau A σ • (v - xStar) := by
  rw [msY_def, smul_sub, smul_sub]; module
lemma msY_sub_msY (x v : EuclideanSpace ℝ (Fin n)) (A s t : ℝ) :
    msY x v A s - msY x v A t = (msTau A s - msTau A t) • (v - x) := by
  rw [msY_eq_add_smul_sub, msY_eq_add_smul_sub, sub_smul]; abel

/-- Line-search auxiliary function `ψ(σ, y) = (1 / σ) * ‖(∇² f(y) + σ I)⁻¹ ∇ f(y)‖`. -/
noncomputable def msPsi (f : EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  resolventScaledNorm (gradHessian f y) (∇ f y) σ

lemma msPsi_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    msPsi f σ y = resolventScaledNorm (gradHessian f y) (∇ f y) σ := rfl
lemma msPsi_eq (f : EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    msPsi f σ y = (1 / σ) * ‖resolventCLM (gradHessian f y) σ (∇ f y)‖ := by
  rw [msPsi_def, resolventScaledNorm_def]
@[simp, grind =] lemma msPsi_zero_param (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : msPsi f 0 y = 0 := by
  rw [msPsi_def, resolventScaledNorm_zero_param]
lemma msPsi_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ msPsi f σ y := by
  rw [msPsi_eq]; exact mul_nonneg (one_div_nonneg.mpr hσ) (norm_nonneg _)
lemma msPsi_le_div_sq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    {σ : ℝ} (hσ : 0 < σ) (y : EuclideanSpace ℝ (Fin n)) : msPsi f σ y ≤ ‖∇ f y‖ / σ ^ 2 := by
  have hH := isPositive_gradHessian_of_convexOn hf_conv hf_cd y
  rw [msPsi_eq]
  calc (1 / σ) * ‖resolventCLM (gradHessian f y) σ (∇ f y)‖
      ≤ (1 / σ) * (‖∇ f y‖ / σ) :=
        mul_le_mul_of_nonneg_left (norm_resolventCLM_le_div hH hσ _) (one_div_nonneg.mpr hσ.le)
    _ = ‖∇ f y‖ / σ ^ 2 := by ring

end ExtragradientCurves

/-! ### Section 2: Properties of `msPsi` and `msY` -/

section PsiAndCurveProperties

variable {n : ℕ}

/-- Monotonicity/scaling bounds for `msPsi` with respect to `σ`: for `0 < σ ≤ σBar`,
`(σ / σBar)^2 * msPsi f σ y ≤ msPsi f σBar y ≤ (σ / σBar) * msPsi f σ y`. -/
theorem lem_psi_wrt_sigma {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    (y : EuclideanSpace ℝ (Fin n)) {σ σBar : ℝ} (hσ : 0 < σ) (hσ_le : σ ≤ σBar) :
    (σ / σBar) ^ 2 * msPsi f σ y ≤ msPsi f σBar y ∧
      msPsi f σBar y ≤ (σ / σBar) * msPsi f σ y := by
  have hH := isPositive_gradHessian_of_convexOn hf_conv hf_cd y
  exact ⟨resolventScaledNorm_lower_le hH (∇ f y) hσ hσ_le,
    resolventScaledNorm_le_upper hH (∇ f y) hσ hσ_le⟩

private lemma resolvent_sub_gradHessian_eq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    {σ : ℝ} (hσ : 0 < σ) (y : EuclideanSpace ℝ (Fin n)) :
    let x := y - resolventCLM (gradHessian f y) σ (∇ f y)
    (∇ f y + gradHessian f y (x - y) = -(σ • (x - y))) ∧ (‖x - y‖ = σ * msPsi f σ y) := by
  have hHy := isPositive_gradHessian_of_convexOn hf_conv hf_cd y
  set x := y - resolventCLM (gradHessian f y) σ (∇ f y)
  have hstat : gradHessian f y (-(x - y)) + σ • (-(x - y)) = ∇ f y := by
    simpa [x, add_apply, smul_apply, ContinuousLinearMap.id_apply] using
      apply_resolventCLM hHy hσ (∇ f y)
  refine ⟨eq_neg_of_add_eq_zero_left ?_, ?_⟩
  · rw [map_neg, smul_neg] at hstat
    calc ∇ f y + gradHessian f y (x - y) + σ • (x - y)
        = ∇ f y - (-(gradHessian f y (x - y)) + -(σ • (x - y))) := by module
      _ = 0 := by rw [hstat, sub_self]
  · rw [show x - y = -resolventCLM (gradHessian f y) σ (∇ f y) by simp [x], norm_neg, msPsi_eq]
    field_simp [hσ.ne']

private theorem msPsi_sub_le_of_second {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {σ : ℝ} (hσ : 0 < σ) (y yBar : EuclideanSpace ℝ (Fin n)) :
    |msPsi f σ y - msPsi f σ yBar| ≤ (1 / σ) * ‖y - yBar‖ +
      (M / σ ^ 2) * ‖y - yBar‖ ^ 2 + (2 * M / σ) * ‖y - yBar‖ * msPsi f σ y := by
  have hHyBar := isPositive_gradHessian_of_convexOn hf_conv hf.contDiff yBar
  set x := y - resolventCLM (gradHessian f y) σ (∇ f y)
  set xBar := yBar - resolventCLM (gradHessian f yBar) σ (∇ f yBar)
  set v := ∇ f y + gradHessian f y (x - y)
  set vBar := ∇ f yBar + gradHessian f yBar (xBar - yBar)
  set u := ∇ f yBar + gradHessian f yBar (x - yBar)
  obtain ⟨hv_eq, hxy_norm⟩ := resolvent_sub_gradHessian_eq hf_conv hf.contDiff hσ y
  obtain ⟨hvBar_eq, hxBar_norm⟩ := resolvent_sub_gradHessian_eq hf_conv hf.contDiff hσ yBar
  have hv_norm : ‖v‖ = σ ^ 2 * msPsi f σ y := by
    change ‖∇ f y + gradHessian f y (x - y)‖ = _
    rw [hv_eq, norm_neg, norm_smul, Real.norm_of_nonneg hσ.le, hxy_norm]; ring
  have hvBar_norm : ‖vBar‖ = σ ^ 2 * msPsi f σ yBar := by
    change ‖∇ f yBar + gradHessian f yBar (xBar - yBar)‖ = _
    rw [hvBar_eq, norm_neg, norm_smul, Real.norm_of_nonneg hσ.le, hxBar_norm]; ring
  have hpsi_diff : |msPsi f σ y - msPsi f σ yBar| ≤ ‖v - vBar‖ / σ ^ 2 := by
    rw [show msPsi f σ y - msPsi f σ yBar = (‖v‖ - ‖vBar‖) / σ ^ 2 by
      rw [hv_norm, hvBar_norm]; field_simp [hσ.ne'], abs_div, abs_of_pos (sq_pos_of_pos hσ)]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le v vBar) (sq_nonneg σ)
  have hu_sub_vBar : u - vBar = gradHessian f yBar (x - xBar) := by
    calc u - vBar = gradHessian f yBar (x - yBar) - gradHessian f yBar (xBar - yBar) := by
            dsimp only [u, vBar]; abel
      _ = gradHessian f yBar (x - xBar) := by rw [← map_sub, sub_sub_sub_cancel_right]
  have hbal : σ • (x - xBar) + (u - vBar) = σ • (y - yBar) + (u - v) := by
    have h1 : σ • (x - y) + v = 0 := by dsimp only [v]; rw [hv_eq]; abel
    have h2 : σ • (xBar - yBar) + vBar = 0 := by dsimp only [vBar]; rw [hvBar_eq]; abel
    calc σ • (x - xBar) + (u - vBar)
        = (σ • (x - y) + v) - (σ • (xBar - yBar) + vBar) + σ • (y - yBar) + (u - v) := by module
      _ = σ • (y - yBar) + (u - v) := by rw [h1, h2]; module
  have huvBar_norm : ‖u - vBar‖ ≤ σ * ‖y - yBar‖ + ‖u - v‖ := by
    have hsq : ‖u - vBar‖ ^ 2 ≤ ‖σ • (x - xBar) + (u - vBar)‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_left, conj_trivial]
      linarith [sq_nonneg ‖σ • (x - xBar)‖,
        mul_nonneg hσ.le (hu_sub_vBar ▸ hHyBar.inner_nonneg_right (x - xBar))]
    have hle1 : ‖u - vBar‖ ≤ ‖σ • (x - xBar) + (u - vBar)‖ := by
      nlinarith [norm_nonneg (u - vBar), norm_nonneg (σ • (x - xBar) + (u - vBar))]
    linarith [hbal ▸ hle1, (norm_add_le (σ • (y - yBar)) (u - v)).trans
      (by rw [norm_smul, Real.norm_of_nonneg hσ.le])]
  have hvvBar_norm : ‖v - vBar‖ ≤ σ * ‖y - yBar‖ + 2 * ‖u - v‖ := by
    linarith [show ‖v - vBar‖ ≤ ‖u - vBar‖ + ‖u - v‖ by
      simpa [show (u - vBar) - (u - v) = v - vBar by abel] using norm_sub_le (u - vBar) (u - v)]
  have huv_norm :
      ‖u - v‖ ≤ (M / 2 : ℝ) * ‖y - yBar‖ ^ 2 + σ * M * ‖y - yBar‖ * msPsi f σ y := by
    have hsplit : u - v = (∇ f yBar + gradHessian f yBar (y - yBar) - ∇ f y) +
        (gradHessian f yBar - gradHessian f y) (x - y) := by
      have hmap : gradHessian f yBar (x - yBar) =
          gradHessian f yBar (y - yBar) + gradHessian f yBar (x - y) := by
        rw [show x - yBar = (y - yBar) + (x - y) by abel, map_add]
      dsimp only [u, v]; rw [hmap, sub_apply]; abel
    have hrem : ‖∇ f yBar + gradHessian f yBar (y - yBar) - ∇ f y‖ ≤
        (M / 2 : ℝ) * ‖y - yBar‖ ^ 2 := by
      rw [show ∇ f yBar + gradHessian f yBar (y - yBar) - ∇ f y =
        -(∇ f y - ∇ f yBar - gradHessian f yBar (y - yBar)) by abel, norm_neg]
      exact lipschitz_first_order_exp hf yBar y
    have hhes : ‖(gradHessian f yBar - gradHessian f y) (x - y)‖ ≤
        σ * M * ‖y - yBar‖ * msPsi f σ y := by
      calc _ ≤ ‖gradHessian f yBar - gradHessian f y‖ * ‖x - y‖ :=
            (gradHessian f yBar - gradHessian f y).le_opNorm (x - y)
        _ ≤ (M * ‖yBar - y‖) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right (hf.lipschitz yBar y) (norm_nonneg _)
        _ = σ * M * ‖y - yBar‖ * msPsi f σ y := by rw [norm_sub_rev yBar y, hxy_norm]; ring
    exact (hsplit ▸ norm_add_le _ _).trans (add_le_add hrem hhes)
  calc |msPsi f σ y - msPsi f σ yBar| ≤ ‖v - vBar‖ / σ ^ 2 := hpsi_diff
    _ ≤ (σ * ‖y - yBar‖ + M * ‖y - yBar‖ ^ 2 + 2 * σ * M * ‖y - yBar‖ * msPsi f σ y) / σ ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg σ)
    _ = (1 / σ) * ‖y - yBar‖ + (M / σ ^ 2) * ‖y - yBar‖ ^ 2 +
          (2 * M / σ) * ‖y - yBar‖ * msPsi f σ y := by field_simp [hσ.ne']

/-- Perturbation bounds for `msPsi` with respect to `y`. -/
theorem lem_psi_wrt_y {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {σ : ℝ} (hσ : 0 < σ) (y yBar : EuclideanSpace ℝ (Fin n)) :
    |msPsi f σ y - msPsi f σ yBar| ≤
      (1 / σ) * ‖y - yBar‖ + (M / σ ^ 2) * ‖y - yBar‖ ^ 2 +
        (2 * M / σ) * ‖y - yBar‖ * min (msPsi f σ yBar) (msPsi f σ y) ∧
    msPsi f σ y ≤
      (1 / σ) * ‖y - yBar‖ + (M / σ ^ 2) * ‖y - yBar‖ ^ 2 +
        ((2 * M / σ) * ‖y - yBar‖ + 1) * msPsi f σ yBar := by
  have hy := msPsi_sub_le_of_second hf hf_conv hσ y yBar
  have hyBar : |msPsi f σ y - msPsi f σ yBar| ≤ (1 / σ) * ‖y - yBar‖ +
      (M / σ ^ 2) * ‖y - yBar‖ ^ 2 + (2 * M / σ) * ‖y - yBar‖ * msPsi f σ yBar := by
    rw [abs_sub_comm, norm_sub_rev y yBar]; exact msPsi_sub_le_of_second hf hf_conv hσ yBar y
  refine ⟨?_, by linarith [le_abs_self (msPsi f σ y - msPsi f σ yBar), hyBar]⟩
  rcases min_cases (msPsi f σ yBar) (msPsi f σ y) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rwa [hmin]

/-- Extragradient curve Lipschitz bound: if `0 ≤ A`, `0 < t ≤ s`, `0 < M₀`, `‖x - xStar‖ ≤ M₀`, and
`‖v - xStar‖ ≤ M₀`, then `‖msY x v A s - msY x v A t‖ ≤ (2 * M₀ / t) * (s - t)`. -/
theorem lem_curve_condition {x v xStar : EuclideanSpace ℝ (Fin n)} {A s t M₀ : ℝ}
    (hA : 0 ≤ A) (ht : 0 < t) (hts : t ≤ s) (hM₀ : 0 < M₀)
    (hx : ‖x - xStar‖ ≤ M₀) (hv : ‖v - xStar‖ ≤ M₀) :
    ‖msY x v A s - msY x v A t‖ ≤ (2 * M₀ / t) * (s - t) := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · simp
  · rw [msY_sub_msY, norm_smul, Real.norm_eq_abs]
    have hvx : ‖v - x‖ ≤ 2 * M₀ := by
      calc ‖v - x‖ = ‖(v - xStar) - (x - xStar)‖ := by abel_nf
        _ ≤ ‖v - xStar‖ + ‖x - xStar‖ := norm_sub_le _ _
        _ ≤ 2 * M₀ := by linarith
    have hcont : ContinuousOn (msTau A) (Set.Icc t s) := fun ξ hξ ↦
      (hasDerivAt_msTau hA (lt_of_lt_of_le ht hξ.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ ξ ∈ Set.Ioo t s, HasDerivAt (msTau A) (deriv (msTau A) ξ) ξ := fun ξ hξ ↦
      (hasDerivAt_msTau hA (lt_trans ht hξ.1)).deriv ▸ hasDerivAt_msTau hA (lt_trans ht hξ.1)
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ :=
      exists_hasDerivAt_eq_slope (msTau A) (deriv (msTau A)) hlt hcont hderiv
    have htau_abs : |msTau A s - msTau A t| ≤ (1 / t) * (s - t) := by
      rw [show msTau A s - msTau A t = deriv (msTau A) ξ * (s - t) by
        rw [hξ_slope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')],
        abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right ((abs_deriv_msTau_le hA (lt_trans ht hξ_mem.1)).trans
        (one_div_le_one_div_of_le ht hξ_mem.1.le)) (sub_nonneg.mpr hts)
    calc _ ≤ |msTau A s - msTau A t| * (2 * M₀) := mul_le_mul_of_nonneg_left hvx (abs_nonneg _)
      _ ≤ ((1 / t) * (s - t)) * (2 * M₀) :=
          mul_le_mul_of_nonneg_right htau_abs (by linarith [hM₀])
      _ = (2 * M₀ / t) * (s - t) := by ring

end PsiAndCurveProperties

/-! ### Section 3: Bracketing Constants and Subroutine 2 (`alg.bisection ms`) -/

section BisectionDefinitions

/-- Lower initial bracketing regularizer `σ_- = √(2 M ε_g / (1 + 2 θ))`. -/
noncomputable def msSigmaMin (M epsG θ : ℝ) : ℝ := Real.sqrt (2 * M * epsG / (1 + 2 * θ))

lemma msSigmaMin_def (M epsG θ : ℝ) :
    msSigmaMin M epsG θ = Real.sqrt (2 * M * epsG / (1 + 2 * θ)) := rfl
lemma msSigmaMin_pos {M epsG θ : ℝ} (hM : 0 < M) (heps : 0 < epsG) (hθ : 1 < θ) :
    0 < msSigmaMin M epsG θ := by rw [msSigmaMin_def]; exact Real.sqrt_pos.mpr (by positivity)
lemma msSigmaMin_sq {M epsG θ : ℝ} (hM : 0 ≤ M) (heps : 0 ≤ epsG) (hθ : 0 < 1 + 2 * θ) :
    msSigmaMin M epsG θ ^ 2 = 2 * M * epsG / (1 + 2 * θ) := by
  rw [msSigmaMin_def]; exact Real.sq_sqrt (by positivity)

/-- Upper initial bracketing regularizer `σ_+ = √(M G₀ / η)`. -/
noncomputable def msSigmaMax (M G₀ η : ℝ) : ℝ := Real.sqrt (M * G₀ / η)

lemma msSigmaMax_def (M G₀ η : ℝ) : msSigmaMax M G₀ η = Real.sqrt (M * G₀ / η) := rfl
lemma msSigmaMax_pos {M G₀ η : ℝ} (hM : 0 < M) (hG₀ : 0 < G₀) (hη : 0 < η) :
    0 < msSigmaMax M G₀ η := by rw [msSigmaMax_def]; exact Real.sqrt_pos.mpr (by positivity)
lemma msSigmaMax_sq {M G₀ η : ℝ} (hM : 0 ≤ M) (hG₀ : 0 ≤ G₀) (hη : 0 ≤ η) :
    msSigmaMax M G₀ η ^ 2 = M * G₀ / η := by rw [msSigmaMax_def]; exact Real.sq_sqrt (by positivity)

/-- Explicit Lipschitz-type bracket constant `C(G₀, M₀, M, ε_g)` from
`\label{eq.definition C bisection}`. -/
noncomputable def msBisectConst (θ η G₀ M₀ M epsG : ℝ) : ℝ :=
  Real.sqrt G₀ *
    (((1 + 2 * θ) ^ 3 * M₀) / (Real.sqrt 2 * M * η ^ 2 * epsG ^ ((3 : ℝ) / 2)) +
      ((1 + 2 * θ) ^ 2 * M₀ ^ 2) / (Real.sqrt M * η * epsG ^ 2) +
      (Real.sqrt 2 * (1 + 2 * θ) ^ ((3 : ℝ) / 2) * M₀) / (M * epsG ^ ((3 : ℝ) / 2)) +
      ((1 + 2 * θ) ^ 2) / (M ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2) * epsG))

lemma msBisectConst_def (θ η G₀ M₀ M epsG : ℝ) :
    msBisectConst θ η G₀ M₀ M epsG = Real.sqrt G₀ *
      (((1 + 2 * θ) ^ 3 * M₀) / (Real.sqrt 2 * M * η ^ 2 * epsG ^ ((3 : ℝ) / 2)) +
        ((1 + 2 * θ) ^ 2 * M₀ ^ 2) / (Real.sqrt M * η * epsG ^ 2) +
        (Real.sqrt 2 * (1 + 2 * θ) ^ ((3 : ℝ) / 2) * M₀) / (M * epsG ^ ((3 : ℝ) / 2)) +
        ((1 + 2 * θ) ^ 2) / (M ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2) * epsG)) := rfl

lemma msBisectConst_pos {θ η G₀ M₀ M epsG : ℝ} (hθ : 1 < θ) (hη : 0 < η) (hG₀ : 0 < G₀)
    (hM₀ : 0 ≤ M₀) (hM : 0 < M) (heps : 0 < epsG) : 0 < msBisectConst θ η G₀ M₀ M epsG := by
  rw [msBisectConst_def]
  have h1p2θ : 0 < 1 + 2 * θ := by linarith
  have hsum : 0 < ((1 + 2 * θ) ^ 3 * M₀) / (Real.sqrt 2 * M * η ^ 2 * epsG ^ ((3 : ℝ) / 2)) +
      ((1 + 2 * θ) ^ 2 * M₀ ^ 2) / (Real.sqrt M * η * epsG ^ 2) +
      (Real.sqrt 2 * (1 + 2 * θ) ^ ((3 : ℝ) / 2) * M₀) / (M * epsG ^ ((3 : ℝ) / 2)) +
      ((1 + 2 * θ) ^ 2) / (M ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2) * epsG) := by
    have h4 : 0 < ((1 + 2 * θ) ^ 2) / (M ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2) * epsG) := by
      positivity
    linarith [show 0 ≤ ((1 + 2 * θ) ^ 3 * M₀) /
        (Real.sqrt 2 * M * η ^ 2 * epsG ^ ((3 : ℝ) / 2)) by positivity,
      show 0 ≤ ((1 + 2 * θ) ^ 2 * M₀ ^ 2) / (Real.sqrt M * η * epsG ^ 2) by positivity,
      show 0 ≤ (Real.sqrt 2 * (1 + 2 * θ) ^ ((3 : ℝ) / 2) * M₀) /
        (M * epsG ^ ((3 : ℝ) / 2)) by positivity]
  exact mul_pos (Real.sqrt_pos.mpr hG₀) hsum

/-- Explicit fuel upper bound `⌊log₂(M √(M G₀ / η) C(G₀, M₀, M, ε_g) / (1 - η))⌋ + 1`
from `\label{coro.bisection bound}` for the bisection loop of Subroutine 2. -/
noncomputable def msRBNumSteps (θ η G₀ M₀ M epsG : ℝ) : ℕ :=
  Nat.floor (Real.logb 2
    (M * msSigmaMax M G₀ η * msBisectConst θ η G₀ M₀ M epsG / (1 - η))) + 1

lemma msRBNumSteps_def (θ η G₀ M₀ M epsG : ℝ) :
    msRBNumSteps θ η G₀ M₀ M epsG = Nat.floor (Real.logb 2
      (M * msSigmaMax M G₀ η * msBisectConst θ η G₀ M₀ M epsG / (1 - η))) + 1 := rfl

end BisectionDefinitions

section BisectionMachine

variable {n : ℕ}

/-- State of Subroutine 2 (Ratio Bracketing and Bisection, R&B). -/
@[ext]
structure MSRBState (n : ℕ) where
  /-- Current lower bracket point `σ_-`. -/ σLo : ℝ
  /-- Current upper bracket point `σ_+`. -/ σHi : ℝ
  /-- Current evaluated regularizer `σ`. -/ σCur : ℝ
  /-- Current `(TR_+)` primal step `d`. -/ dCur : EuclideanSpace ℝ (Fin n)
  /-- Current `(TR_+)` Lagrange multiplier `λ`. -/ lamCur : ℝ
  /-- Early termination flag (`ET`). -/ earlyTerm : Bool
  /-- Termination flag (`true` once early termination or valid bracket condition holds). -/
  done : Bool
  /-- Total `(TR_+)` oracle calls executed so far. -/ calls : ℕ

/-- Step 0 initialization of Subroutine 2 (`\label{line.def G0}`–
`\label{line.early termination ms}`): evaluates `(TR_+)` at `σ_- = msSigmaMin M epsG θ` and sets
`earlyTerm = true` if `λ_- ≤ (θ - 1) * σ_-`. -/
noncomputable def msRBInit (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (A M G₀ η θ epsG : ℝ) : MSRBState n :=
  let σLo := msSigmaMin M epsG θ; let σHi := msSigmaMax M G₀ η
  let p := trPlusPair f (msY x v A σLo) σLo (σLo / M)
  if p.2 ≤ (θ - 1) * σLo then ⟨σLo, σHi, σLo, p.1, p.2, true, true, 1⟩
  else ⟨σLo, σHi, σLo, p.1, p.2, false, false, 1⟩

lemma msRBInit_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (A M G₀ η θ epsG : ℝ) :
    msRBInit f x v A M G₀ η θ epsG =
      let σLo := msSigmaMin M epsG θ; let σHi := msSigmaMax M G₀ η
      let p := trPlusPair f (msY x v A σLo) σLo (σLo / M)
      if p.2 ≤ (θ - 1) * σLo then ⟨σLo, σHi, σLo, p.1, p.2, true, true, 1⟩
      else ⟨σLo, σHi, σLo, p.1, p.2, false, false, 1⟩ := rfl

/-- Single midpoint bisection step of Subroutine 2 (`\label{line.goal of bisection ms}`–
`\label{line.call-utr-bisec}`), acting as the identity once `s.done = true`. -/
noncomputable def msRBStep (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (A M η θ : ℝ) (s : MSRBState n) : MSRBState n :=
  if s.done then s else
    let σ := (s.σLo + s.σHi) / 2; let p := trPlusPair f (msY x v A σ) σ (σ / M)
    if p.2 = 0 ∧ ‖p.1‖ < (η / M) * σ then
      { s with σHi := σ, σCur := σ, dCur := p.1, lamCur := p.2, calls := s.calls + 1 }
    else if (θ - 1) * σ < p.2 then
      { s with σLo := σ, σCur := σ, dCur := p.1, lamCur := p.2, calls := s.calls + 1 }
    else { s with σCur := σ, dCur := p.1, lamCur := p.2, done := true, calls := s.calls + 1 }

lemma msRBStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (A M η θ : ℝ) (s : MSRBState n) :
    msRBStep f x v A M η θ s = if s.done then s else
      let σ := (s.σLo + s.σHi) / 2; let p := trPlusPair f (msY x v A σ) σ (σ / M)
      if p.2 = 0 ∧ ‖p.1‖ < (η / M) * σ then
        { s with σHi := σ, σCur := σ, dCur := p.1, lamCur := p.2, calls := s.calls + 1 }
      else if (θ - 1) * σ < p.2 then
        { s with σLo := σ, σCur := σ, dCur := p.1, lamCur := p.2, calls := s.calls + 1 }
      else { s with σCur := σ, dCur := p.1, lamCur := p.2, done := true, calls := s.calls + 1 } :=
  rfl

@[simp, grind =] lemma msRBStep_of_done {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} {A M η θ : ℝ} {s : MSRBState n} (hs : s.done = true) :
    msRBStep f x v A M η θ s = s := by rw [msRBStep_def]; split_ifs; rfl

private lemma msRBStep_of_not_done {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} {A M η θ : ℝ} {s : MSRBState n} (hs : s.done = false) :
    msRBStep f x v A M η θ s =
      let σ := (s.σLo + s.σHi) / 2; let p := trPlusPair f (msY x v A σ) σ (σ / M)
      if p.2 = 0 ∧ ‖p.1‖ < (η / M) * σ then
        { s with σHi := σ, σCur := σ, dCur := p.1, lamCur := p.2, calls := s.calls + 1 }
      else if (θ - 1) * σ < p.2 then
        { s with σLo := σ, σCur := σ, dCur := p.1, lamCur := p.2, calls := s.calls + 1 }
      else
        { s with σCur := σ, dCur := p.1, lamCur := p.2, done := true, calls := s.calls + 1 } := by
  rw [msRBStep_def, hs]; rfl

/-- Structural-fuel runner executing `k` steps of `msRBStep` starting from state `s`. -/
noncomputable def msRBRun (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (A M η θ : ℝ) : ℕ → MSRBState n → MSRBState n
  | 0, s => s
  | k + 1, s => msRBStep f x v A M η θ (msRBRun f x v A M η θ k s)

@[simp, grind =] lemma msRBRun_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (A M η θ : ℝ) (s : MSRBState n) :
    msRBRun f x v A M η θ 0 s = s := rfl
@[simp, grind =] lemma msRBRun_succ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (A M η θ : ℝ) (k : ℕ) (s : MSRBState n) :
    msRBRun f x v A M η θ (k + 1) s =
      msRBStep f x v A M η θ (msRBRun f x v A M η θ k s) := rfl
lemma msRBRun_of_done {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} {A M η θ : ℝ} (k : ℕ) {s : MSRBState n}
    (hs : s.done = true) : msRBRun f x v A M η θ k s = s := by
  induction k with | zero => rfl | succ k ih => rw [msRBRun_succ, ih, msRBStep_of_done hs]

/-- Full Subroutine 2 execution returning `(x_next, σ_out, d_out, λ_out, ET, calls)` using the
computable step upper bound `msRBNumSteps θ η G₀ M₀ M epsG`. -/
noncomputable def msRBExec (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (A θ η G₀ M₀ M epsG : ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) × ℝ × Bool × ℕ :=
  let s := msRBRun f x v A M η θ (msRBNumSteps θ η G₀ M₀ M epsG)
    (msRBInit f x v A M G₀ η θ epsG)
  (msY x v A s.σCur + s.dCur, s.σCur, s.dCur, s.lamCur, s.earlyTerm, s.calls)

lemma msRBExec_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (A θ η G₀ M₀ M epsG : ℝ) :
    msRBExec f x v A θ η G₀ M₀ M epsG =
      let s := msRBRun f x v A M η θ (msRBNumSteps θ η G₀ M₀ M epsG)
        (msRBInit f x v A M G₀ η θ epsG)
      (msY x v A s.σCur + s.dCur, s.σCur, s.dCur, s.lamCur, s.earlyTerm, s.calls) := rfl

end BisectionMachine

/-! ### Section 4: Validity and Complexity of R&B (`sec.validty of bisection`, Appendix C) -/

section ValidityAndComplexity

variable {n : ℕ}

/-- Early-termination gradient bound: if `ET = true` at
`\label{line.early termination ms}`, then `‖∇ f (msY x v A σ_- + d_-)‖ ≤ epsG`. -/
theorem lem_early_termination_ms {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) (x v : EuclideanSpace ℝ (Fin n)) {A θ epsG : ℝ}
    (hθ : 1 < θ) (heps : 0 < epsG)
    {dMinus : EuclideanSpace ℝ (Fin n)} {lamMinus : ℝ}
    (hKKT : IsTRPlusKKT f (msY x v A (msSigmaMin M epsG θ))
      (msSigmaMin M epsG θ) (msSigmaMin M epsG θ / M) dMinus lamMinus)
    (hlam : lamMinus ≤ (θ - 1) * msSigmaMin M epsG θ) :
    IsEpsStatSol f epsG (msY x v A (msSigmaMin M epsG θ) + dMinus) := by
  rw [isEpsStatSol_iff]
  have hM : 0 < M := hf.M_pos
  set σMin := msSigmaMin M epsG θ
  have hσMin_pos : 0 < σMin := msSigmaMin_pos hM heps hθ
  have hgrad := norm_grad_add_le_of_second_order_update hf hKKT.stationarity_add
    (add_nonneg hσMin_pos.le hKKT.lam_nonneg)
  have h1 : (M / 2 : ℝ) * ‖dMinus‖ ^ 2 ≤ (M / 2 : ℝ) * (σMin / M) ^ 2 := by
    have hd_neg : -(σMin / M) ≤ ‖dMinus‖ := by linarith [norm_nonneg dMinus, div_pos hσMin_pos hM]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' hd_neg hKKT.norm_le) (by positivity)
  have h2 : (σMin + lamMinus) * ‖dMinus‖ ≤ (θ * σMin) * (σMin / M) :=
    mul_le_mul (by linarith) hKKT.norm_le (norm_nonneg dMinus) (by positivity)
  have h3 : (M / 2 : ℝ) * (σMin / M) ^ 2 + (θ * σMin) * (σMin / M) = epsG := by
    rw [div_pow, show θ * σMin * (σMin / M) = θ * (σMin ^ 2 / M) by ring]
    dsimp only [σMin]; rw [msSigmaMin_sq (θ := θ) hM.le heps.le (by linarith)]
    field_simp [hM.ne', show 1 + 2 * θ ≠ 0 by linarith]
  linarith

/-- Reduction of the R&B stopping/branching criteria to the scalar function `msPsi`. -/
theorem lem_reduce_line_search {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    {M σ η θ : ℝ} (hM : 0 < M) (hσ : 0 < σ) (hη1 : η < 1) (hθ : 1 < θ)
    (x v : EuclideanSpace ℝ (Fin n)) (A : ℝ) {d : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hKKT : IsTRPlusKKT f (msY x v A σ) σ (σ / M) d lam) :
    ((lam = 0 ∧ ‖d‖ < (η / M) * σ → msPsi f σ (msY x v A σ) < η / M) ∧
     ((θ - 1) * σ < lam → 1 / M < msPsi f σ (msY x v A σ))) ∧
    (η / M ≤ msPsi f σ (msY x v A σ) ∧ msPsi f σ (msY x v A σ) ≤ 1 / M →
      0 ≤ lam ∧ lam ≤ (θ - 1) * σ ∧ (η / M) * σ ≤ ‖d‖) := by
  set y := msY x v A σ
  have hH := isPositive_gradHessian_of_convexOn hf_conv hf_cd y
  have hμ_pos : 0 < σ + lam := add_pos_of_pos_of_nonneg hσ hKKT.lam_nonneg
  have hd_eq : d = -resolventCLM (gradHessian f y) (σ + lam) (∇ f y) := by
    have hs := congrArg (resolventCLM (gradHessian f y) (σ + lam)) hKKT.stationarity_add
    rwa [resolventCLM_apply_shifted hH hμ_pos d, map_neg] at hs
  have hd_norm : ‖d‖ = resolventStepNorm (gradHessian f y) (∇ f y) (σ + lam) := by
    rw [hd_eq, norm_neg, resolventStepNorm_def]
  have hpart1 : lam = 0 ∧ ‖d‖ < (η / M) * σ → msPsi f σ y < η / M := by
    rintro ⟨rfl, hd_lt⟩; rw [add_zero, resolventStepNorm_def] at hd_norm
    rw [msPsi_eq, one_div, ← hd_norm]; exact (inv_mul_lt_iff₀ hσ).mpr (by linarith)
  have hpart2 : (θ - 1) * σ < lam → 1 / M < msPsi f σ y := by
    intro hlam_gt
    have hlam_pos : 0 < lam := lt_trans (mul_pos (sub_pos.mpr hθ) hσ) hlam_gt
    have hg_ne : ∇ f y ≠ 0 := fun hg0 ↦ by
      rw [hg0, resolventStepNorm_zero_grad] at hd_norm
      linarith [hKKT.norm_eq_of_pos hlam_pos, div_pos hσ hM]
    have hanti := strictAntiOn_resolventStepNorm hH hg_ne hσ hμ_pos (by linarith)
    rw [← hd_norm, hKKT.norm_eq_of_pos hlam_pos, resolventStepNorm_def] at hanti
    rw [msPsi_eq]
    calc 1 / M = (σ / M) / σ := by field_simp [hM.ne', hσ.ne']
      _ < ‖resolventCLM (gradHessian f y) σ (∇ f y)‖ / σ := div_lt_div_of_pos_right hanti hσ
      _ = (1 / σ) * ‖resolventCLM (gradHessian f y) σ (∇ f y)‖ := by ring
  refine ⟨⟨hpart1, hpart2⟩, fun ⟨hlo, hhi⟩ ↦ ⟨hKKT.lam_nonneg, ?_, ?_⟩⟩
  · by_contra hgt; push Not at hgt; exact absurd (hpart2 hgt) (not_lt_of_ge hhi)
  · rcases eq_or_lt_of_le hKKT.lam_nonneg with rfl | hlam_pos
    · by_contra hlt; push Not at hlt; exact absurd (hpart1 ⟨rfl, hlt⟩) (not_lt_of_ge hlo)
    · rw [hKKT.norm_eq_of_pos hlam_pos]
      have hη_lt : (η / M) * σ < (1 / M) * σ := by gcongr
      linarith [show (1 / M) * σ = σ / M by ring]

/-- Repaired validation of initial bracketing points: under `‖∇ f(y(σ))‖ ≤ G₀` for all `σ > 0`,
if R&B does not
early terminate at `σ_-`, then `1 / M < msPsi f σ_- (y(σ_-))`, `msPsi f σ_+ (y(σ_+)) ≤ η / M`,
and `σ_- < σ_+`. -/
theorem lem_bracketing_points {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    (x v : EuclideanSpace ℝ (Fin n)) {A M G₀ η θ epsG : ℝ}
    (hM : 0 < M) (hG₀ : 0 < G₀) (hη : 0 < η) (hη1 : η < 1) (hθ : 1 < θ) (heps : 0 < epsG)
    (hgrad : ∀ σ > 0, ‖∇ f (msY x v A σ)‖ ≤ G₀)
    (hnotET : (θ - 1) * msSigmaMin M epsG θ <
      (trPlusPair f (msY x v A (msSigmaMin M epsG θ))
        (msSigmaMin M epsG θ) (msSigmaMin M epsG θ / M)).2) :
    1 / M < msPsi f (msSigmaMin M epsG θ) (msY x v A (msSigmaMin M epsG θ)) ∧
      msPsi f (msSigmaMax M G₀ η) (msY x v A (msSigmaMax M G₀ η)) ≤ η / M ∧
      msSigmaMin M epsG θ < msSigmaMax M G₀ η := by
  set σMin := msSigmaMin M epsG θ; set σMax := msSigmaMax M G₀ η
  have hσMin_pos : 0 < σMin := msSigmaMin_pos hM heps hθ
  have hσMax_pos : 0 < σMax := msSigmaMax_pos hM hG₀ hη
  have hKKT := trPlusPair_isTRPlusKKT hf_conv hf_cd (msY x v A σMin) hσMin_pos.le
    (Or.inl (div_pos hσMin_pos hM))
  have hpsiMin := (lem_reduce_line_search hf_conv hf_cd hM hσMin_pos hη1 hθ x v A hKKT).1.2 hnotET
  have hpsiMax : msPsi f σMax (msY x v A σMax) ≤ η / M := by
    have hdiv := div_le_div_of_nonneg_right (hgrad σMax hσMax_pos) (sq_nonneg σMax)
    have heq : G₀ / σMax ^ 2 = η / M := by
      dsimp only [σMax]; rw [msSigmaMax_sq hM.le hG₀.le hη.le]; field_simp [hM.ne', hG₀.ne', hη.ne']
    exact (msPsi_le_div_sq hf_conv hf_cd hσMax_pos _).trans (hdiv.trans_eq heq)
  have hbracket : σMin < σMax := by
    have hle_min := (msPsi_le_div_sq hf_conv hf_cd hσMin_pos (msY x v A σMin)).trans
      (div_le_div_of_nonneg_right (hgrad σMin hσMin_pos) (sq_nonneg _))
    have hlt_inv : 1 / M < G₀ / σMin ^ 2 := lt_of_lt_of_le hpsiMin hle_min
    have hsq_lt : σMin ^ 2 < M * G₀ := by
      rw [div_lt_div_iff₀ hM (sq_pos_of_pos hσMin_pos)] at hlt_inv; linarith
    have hsq_max : M * G₀ < σMax ^ 2 := by
      dsimp only [σMax]; rw [msSigmaMax_sq hM.le hG₀.le hη.le, lt_div_iff₀ hη]
      nlinarith [mul_pos hM hG₀]
    nlinarith [hσMin_pos, hσMax_pos]
  exact ⟨hpsiMin, hpsiMax, hbracket⟩

/-- Gap bound on `ψ(σ_-, y(σ_-)) - ψ(σ_+, y(σ_+))`. -/
theorem lem_bound_gap_bisection {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    (x v xStar : EuclideanSpace ℝ (Fin n)) {A M₀ σLo σHi : ℝ}
    (hA : 0 ≤ A) (hM₀ : 0 < M₀) (hx : ‖x - xStar‖ ≤ M₀) (hv : ‖v - xStar‖ ≤ M₀)
    (hσLo : 0 < σLo) (hσ : σLo ≤ σHi) :
    let ψLo := msPsi f σLo (msY x v A σLo)
    let ψHi := msPsi f σHi (msY x v A σHi)
    let dy := ‖msY x v A σLo - msY x v A σHi‖
    (ψLo - ψHi ≤ (σHi / σLo) ^ 2 *
      ((1 / σHi) * dy + (M / σHi ^ 2) * dy ^ 2 + (2 * M / σHi) * dy * ψHi) +
      ((σHi / σLo) ^ 2 - 1) * ψHi) ∧
    (ψLo - ψHi ≤ (σHi / σLo ^ 2) *
      (2 * M₀ / σLo + 4 * M * M₀ ^ 2 / σLo ^ 2 + 2 * (2 * M * M₀ / σLo + 1) * ψHi) *
      (σHi - σLo)) := by
  have hσHi : 0 < σHi := lt_of_lt_of_le hσLo hσ
  set yLo := msY x v A σLo; set yHi := msY x v A σHi
  set ψLo := msPsi f σLo yLo; set ψHi := msPsi f σHi yHi; set dy := ‖yLo - yHi‖
  have hsig : ψLo ≤ (σHi / σLo) ^ 2 * msPsi f σHi yLo := by
    have hmul := mul_le_mul_of_nonneg_left
      ((lem_psi_wrt_sigma hf_conv hf.contDiff yLo hσLo hσ).1) (sq_nonneg (σHi / σLo))
    linarith [show (σHi / σLo) ^ 2 * ((σLo / σHi) ^ 2 * ψLo) = ψLo by
      field_simp [hσLo.ne', hσHi.ne']]
  have hfirst : ψLo - ψHi ≤
      (σHi / σLo) ^ 2 * ((1 / σHi) * dy + (M / σHi ^ 2) * dy ^ 2 + (2 * M / σHi) * dy * ψHi) +
        ((σHi / σLo) ^ 2 - 1) * ψHi := by
    linarith [hsig.trans (mul_le_mul_of_nonneg_left
      ((lem_psi_wrt_y hf hf_conv hσHi yLo yHi).2) (sq_nonneg (σHi / σLo)))]
  have hdy : dy ≤ (2 * M₀ / σLo) * (σHi - σLo) := by
    simpa [dy, yLo, yHi, norm_sub_rev] using lem_curve_condition hA hσLo hσ hM₀ hx hv
  have hpsiHi_nn : 0 ≤ ψHi := msPsi_nonneg f hσHi.le yHi
  have hM_nn : 0 ≤ M := hf.M_pos.le
  have hrhs_eq : (σHi / σLo) ^ 2 *
      ((1 / σHi) * dy + (M / σHi ^ 2) * dy ^ 2 + (2 * M / σHi) * dy * ψHi) +
      ((σHi / σLo) ^ 2 - 1) * ψHi =
      (σHi / σLo ^ 2) * dy + (M / σLo ^ 2) * dy ^ 2 +
        (σHi / σLo ^ 2) * (2 * M * ψHi) * dy + ((σHi / σLo) ^ 2 - 1) * ψHi := by
    field_simp [hσLo.ne', hσHi.ne']
  have h1 : (σHi / σLo ^ 2) * dy ≤ (σHi / σLo ^ 2) * (2 * M₀ / σLo) * (σHi - σLo) :=
    (mul_le_mul_of_nonneg_left hdy (by positivity)).trans_eq (by ring)
  have h2 : (M / σLo ^ 2) * dy ^ 2 ≤
      (σHi / σLo ^ 2) * (4 * M * M₀ ^ 2 / σLo ^ 2) * (σHi - σLo) := by
    have hdy_sq := sq_le_sq' (by linarith [norm_nonneg (yLo - yHi)]) hdy
    have hΔ_sq : (σHi - σLo) ^ 2 ≤ σHi * (σHi - σLo) := by nlinarith
    calc (M / σLo ^ 2) * dy ^ 2
        ≤ (M / σLo ^ 2) * ((2 * M₀ / σLo) * (σHi - σLo)) ^ 2 :=
          mul_le_mul_of_nonneg_left hdy_sq (by positivity)
      _ = (4 * M * M₀ ^ 2 / σLo ^ 4) * (σHi - σLo) ^ 2 := by ring
      _ ≤ (4 * M * M₀ ^ 2 / σLo ^ 4) * (σHi * (σHi - σLo)) :=
          mul_le_mul_of_nonneg_left hΔ_sq (by positivity)
      _ = _ := by ring
  have h3 : (σHi / σLo ^ 2) * (2 * M * ψHi) * dy ≤
      (σHi / σLo ^ 2) * (2 * (2 * M * M₀ / σLo) * ψHi) * (σHi - σLo) :=
    (mul_le_mul_of_nonneg_left hdy (by positivity)).trans_eq (by ring)
  have h4 : ((σHi / σLo) ^ 2 - 1) * ψHi ≤ (σHi / σLo ^ 2) * (2 * ψHi) * (σHi - σLo) := by
    have heq4 : (σHi / σLo) ^ 2 - 1 = (σHi - σLo) * (σHi + σLo) / σLo ^ 2 := by
      field_simp [hσLo.ne']; ring
    have hfac : (σHi - σLo) * (σHi + σLo) / σLo ^ 2 ≤ (σHi - σLo) * (2 * σHi) / σLo ^ 2 := by
      have hΔ_nn : 0 ≤ σHi - σLo := sub_nonneg.mpr hσ
      have hsum : σHi + σLo ≤ 2 * σHi := by linarith
      gcongr
    calc ((σHi / σLo) ^ 2 - 1) * ψHi = ((σHi - σLo) * (σHi + σLo) / σLo ^ 2) * ψHi := by rw [heq4]
      _ ≤ ((σHi - σLo) * (2 * σHi) / σLo ^ 2) * ψHi := mul_le_mul_of_nonneg_right hfac hpsiHi_nn
      _ = _ := by ring
  refine ⟨hfirst, ?_⟩
  linarith [hfirst, hrhs_eq, h1, h2, h3, h4, show (σHi / σLo ^ 2) *
      (2 * M₀ / σLo + 4 * M * M₀ ^ 2 / σLo ^ 2 + 2 * (2 * M * M₀ / σLo + 1) * ψHi) *
      (σHi - σLo) = (σHi / σLo ^ 2) * (2 * M₀ / σLo) * (σHi - σLo) +
        (σHi / σLo ^ 2) * (4 * M * M₀ ^ 2 / σLo ^ 2) * (σHi - σLo) +
        (σHi / σLo ^ 2) * (2 * (2 * M * M₀ / σLo) * ψHi) * (σHi - σLo) +
        (σHi / σLo ^ 2) * (2 * ψHi) * (σHi - σLo) by ring]

private lemma rpow_three_halves_sq {a : ℝ} (ha : 0 ≤ a) : (a ^ ((3 : ℝ) / 2)) ^ 2 = a ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

/-- Exact coefficient upper bound inside
`\label{coro.bisection bound}`. -/
theorem lem_bisection_coeff_bound {θ η G₀ M₀ M epsG σLo σHi ψHi : ℝ}
    (hθ : 1 < θ) (hη : 0 < η) (hη1 : η < 1) (hG₀ : 0 < G₀) (hM₀ : 0 ≤ M₀) (hM : 0 < M)
    (heps : 0 < epsG) (hLo : msSigmaMin M epsG θ ≤ σLo) (hσ : σLo ≤ σHi)
    (hHi : σHi ≤ msSigmaMax M G₀ η) (hψ_le : ψHi ≤ η / M) :
    (σHi / σLo ^ 2) *
      (2 * M₀ / σLo + 4 * M * M₀ ^ 2 / σLo ^ 2 + 2 * (2 * M * M₀ / σLo + 1) * ψHi) ≤
      msBisectConst θ η G₀ M₀ M epsG := by
  set σMin := msSigmaMin M epsG θ; set σMax := msSigmaMax M G₀ η
  have hσMin_pos : 0 < σMin := msSigmaMin_pos hM heps hθ
  have hσMax_pos : 0 < σMax := msSigmaMax_pos hM hG₀ hη
  have hσLo_pos : 0 < σLo := lt_of_lt_of_le hσMin_pos hLo
  have hσHi_nn : 0 ≤ σHi := (hσLo_pos.trans_le hσ).le
  have h1p2θ : 0 < 1 + 2 * θ := by linarith
  have hMin_sq : σMin ^ 2 = 2 * M * epsG / (1 + 2 * θ) := msSigmaMin_sq hM.le heps.le h1p2θ
  have hMax_sq : σMax ^ 2 = M * G₀ / η := msSigmaMax_sq hM.le hG₀.le hη.le
  have h1p2θ_3 : (1 : ℝ) ≤ (1 + 2 * θ) ^ 3 := one_le_pow₀ (by linarith)
  have h1p2θ_2 : (1 + 2 * θ) ^ 2 ≤ (1 + 2 * θ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hη3_le : η ^ 3 ≤ 1 := pow_le_one₀ hη.le hη1.le
  have hη4_le : η ^ 4 ≤ 1 := pow_le_one₀ hη.le hη1.le
  have ht1 : 2 * σHi * M₀ / σLo ^ 3 ≤ Real.sqrt G₀ * (((1 + 2 * θ) ^ 3 * M₀) /
      (Real.sqrt 2 * M * η ^ 2 * epsG ^ ((3 : ℝ) / 2))) := by
    refine (show 2 * σHi * M₀ / σLo ^ 3 ≤ 2 * σMax * M₀ / σMin ^ 3 by gcongr).trans
      (le_of_sq_le_sq_nonneg (by positivity) ?_)
    simp only [div_pow, mul_pow, pow_right_comm σMin _ 2, hMax_sq, hMin_sq, Real.sq_sqrt hG₀.le,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), rpow_three_halves_sq heps.le, ← pow_mul]
    calc (2 : ℝ) ^ 2 * (M * G₀ / η) * M₀ ^ 2 / (2 ^ 3 * M ^ 3 * epsG ^ 3 / (1 + 2 * θ) ^ 3)
        = G₀ * M₀ ^ 2 * ((1 + 2 * θ) ^ 3 * η ^ 3) / (2 * M ^ 2 * η ^ 4 * epsG ^ 3) := by
          field_simp [hM.ne', hη.ne', heps.ne', h1p2θ.ne']
      _ ≤ G₀ * M₀ ^ 2 * ((1 + 2 * θ) ^ 6 * 1) / (2 * M ^ 2 * η ^ 4 * epsG ^ 3) := by
          have h1 : (1 + 2 * θ) ^ 3 * η ^ 3 ≤ (1 + 2 * θ) ^ 6 * 1 := by
            calc (1 + 2 * θ) ^ 3 * η ^ 3 ≤ (1 + 2 * θ) ^ 3 * 1 := by gcongr
              _ ≤ (1 + 2 * θ) ^ 3 * (1 + 2 * θ) ^ 3 := by gcongr
              _ = (1 + 2 * θ) ^ 6 * 1 := by ring
          gcongr
      _ = G₀ * ((1 + 2 * θ) ^ (3 * 2) * M₀ ^ 2 / (2 * M ^ 2 * η ^ (2 * 2) * epsG ^ 3)) := by
          ring
  have ht2 : 4 * σHi * M * M₀ ^ 2 / σLo ^ 4 ≤
      Real.sqrt G₀ * (((1 + 2 * θ) ^ 2 * M₀ ^ 2) / (Real.sqrt M * η * epsG ^ 2)) := by
    refine (show 4 * σHi * M * M₀ ^ 2 / σLo ^ 4 ≤ 4 * σMax * M * M₀ ^ 2 / σMin ^ 4 by
      gcongr).trans (le_of_sq_le_sq_nonneg (by positivity) ?_)
    simp only [div_pow, mul_pow, pow_right_comm σMin _ 2, hMax_sq, hMin_sq,
      Real.sq_sqrt hG₀.le, Real.sq_sqrt hM.le, ← pow_mul]
    calc (4 : ℝ) ^ 2 * (M * G₀ / η) * M ^ 2 * M₀ ^ 4 /
          (2 ^ 4 * M ^ 4 * epsG ^ 4 / (1 + 2 * θ) ^ 4)
        = G₀ * M₀ ^ 4 * (1 + 2 * θ) ^ 4 * η / (M * η ^ 2 * epsG ^ 4) := by
          field_simp [hM.ne', hη.ne', heps.ne', h1p2θ.ne']; ring
      _ ≤ G₀ * M₀ ^ 4 * (1 + 2 * θ) ^ 4 * 1 / (M * η ^ 2 * epsG ^ 4) := by gcongr
      _ = G₀ * (((1 + 2 * θ) ^ (2 * 2) * M₀ ^ (2 * 2)) / (M * η ^ 2 * epsG ^ (2 * 2))) := by
          ring
  have ht3 : 4 * σHi * M * M₀ * ψHi / σLo ^ 3 ≤ Real.sqrt G₀ *
      ((Real.sqrt 2 * (1 + 2 * θ) ^ ((3 : ℝ) / 2) * M₀) / (M * epsG ^ ((3 : ℝ) / 2))) := by
    have h1 : 4 * σHi * M * M₀ * ψHi / σLo ^ 3 ≤ 4 * η * σMax * M₀ / σMin ^ 3 := by
      calc _ ≤ 4 * σHi * M * M₀ * (η / M) / σLo ^ 3 := by gcongr
        _ = 4 * η * σHi * M₀ / σLo ^ 3 := by field_simp [hM.ne']
        _ ≤ 4 * η * σMax * M₀ / σMin ^ 3 := by gcongr
    refine h1.trans (le_of_sq_le_sq_nonneg (by positivity) ?_)
    simp only [div_pow, mul_pow, pow_right_comm σMin _ 2, hMax_sq, hMin_sq, Real.sq_sqrt hG₀.le,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), rpow_three_halves_sq h1p2θ.le,
      rpow_three_halves_sq heps.le]
    calc (4 : ℝ) ^ 2 * η ^ 2 * (M * G₀ / η) * M₀ ^ 2 /
          (2 ^ 3 * M ^ 3 * epsG ^ 3 / (1 + 2 * θ) ^ 3)
        = 2 * G₀ * M₀ ^ 2 * (1 + 2 * θ) ^ 3 * η / (M ^ 2 * epsG ^ 3) := by
          field_simp [hM.ne', hη.ne', heps.ne', h1p2θ.ne']; ring
      _ ≤ 2 * G₀ * M₀ ^ 2 * (1 + 2 * θ) ^ 3 * 1 / (M ^ 2 * epsG ^ 3) := by gcongr
      _ = G₀ * ((2 * (1 + 2 * θ) ^ 3 * M₀ ^ 2) / (M ^ 2 * epsG ^ 3)) := by ring
  have ht4 : 2 * σHi * ψHi / σLo ^ 2 ≤
      Real.sqrt G₀ * (((1 + 2 * θ) ^ 2) / (M ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2) * epsG)) := by
    have h1 : 2 * σHi * ψHi / σLo ^ 2 ≤ 2 * η * σMax / (M * σMin ^ 2) := by
      calc _ ≤ 2 * σHi * (η / M) / σLo ^ 2 := by gcongr
        _ = 2 * η * σHi / (M * σLo ^ 2) := by ring
        _ ≤ 2 * η * σMax / (M * σMin ^ 2) := by gcongr
    refine h1.trans (le_of_sq_le_sq_nonneg (by positivity) ?_)
    simp only [div_pow, mul_pow, hMax_sq, hMin_sq, Real.sq_sqrt hG₀.le,
      rpow_three_halves_sq hM.le, rpow_three_halves_sq hη.le, ← pow_mul]
    calc (2 : ℝ) ^ 2 * η ^ 2 * (M * G₀ / η) /
          (M ^ 2 * (2 ^ 2 * M ^ 2 * epsG ^ 2 / (1 + 2 * θ) ^ 2))
        = G₀ * ((1 + 2 * θ) ^ 2 * η ^ 4) / (M ^ 3 * η ^ 3 * epsG ^ 2) := by
          field_simp [hM.ne', hη.ne', heps.ne', h1p2θ.ne']
      _ ≤ G₀ * ((1 + 2 * θ) ^ 4 * 1) / (M ^ 3 * η ^ 3 * epsG ^ 2) := by gcongr
      _ = G₀ * ((1 + 2 * θ) ^ (2 * 2) / (M ^ 3 * η ^ 3 * epsG ^ 2)) := by ring
  rw [show (σHi / σLo ^ 2) *
      (2 * M₀ / σLo + 4 * M * M₀ ^ 2 / σLo ^ 2 + 2 * (2 * M * M₀ / σLo + 1) * ψHi) =
      2 * σHi * M₀ / σLo ^ 3 + 4 * σHi * M * M₀ ^ 2 / σLo ^ 4 +
        4 * σHi * M * M₀ * ψHi / σLo ^ 3 + 2 * σHi * ψHi / σLo ^ 2 by ring, msBisectConst_def]
  linarith

/-- Interval-width lower bound whenever bisection has not
yet terminated (`1 / M < msPsi f σLo (y(σLo))` and `msPsi f σHi (y(σHi)) ≤ η / M`). -/
theorem lem_bisection_gap_lower_bound {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    (x v xStar : EuclideanSpace ℝ (Fin n)) {A M₀ G₀ η θ epsG σLo σHi : ℝ}
    (hA : 0 ≤ A) (hM₀ : 0 < M₀) (hx : ‖x - xStar‖ ≤ M₀) (hv : ‖v - xStar‖ ≤ M₀)
    (hG₀ : 0 < G₀) (hη : 0 < η) (hη1 : η < 1) (hθ : 1 < θ) (heps : 0 < epsG)
    (hLo : msSigmaMin M epsG θ ≤ σLo) (hσ : σLo ≤ σHi) (hHi : σHi ≤ msSigmaMax M G₀ η)
    (hpsiLo : 1 / M < msPsi f σLo (msY x v A σLo))
    (hpsiHi : msPsi f σHi (msY x v A σHi) ≤ η / M) :
    (1 - η) / (M * msBisectConst θ η G₀ M₀ M epsG) < σHi - σLo := by
  have hσLo_pos : 0 < σLo := lt_of_lt_of_le (msSigmaMin_pos hf.M_pos heps hθ) hLo
  have hgap := (lem_bound_gap_bisection hf hf_conv x v xStar hA hM₀ hx hv hσLo_pos hσ).2
  have hcoeff := lem_bisection_coeff_bound hθ hη hη1 hG₀ hM₀.le hf.M_pos heps hLo hσ hHi hpsiHi
  have hC_pos := msBisectConst_pos hθ hη hG₀ hM₀.le hf.M_pos heps
  have hdiff_gt : (1 - η) / M < msPsi f σLo (msY x v A σLo) - msPsi f σHi (msY x v A σHi) := by
    rw [show (1 - η) / M = 1 / M - η / M by ring]; linarith
  have hmul : msPsi f σLo (msY x v A σLo) - msPsi f σHi (msY x v A σHi) ≤
      msBisectConst θ η G₀ M₀ M epsG * (σHi - σLo) := by
    linarith [mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.mpr hσ)]
  rw [div_lt_iff₀ (mul_pos hf.M_pos hC_pos)]
  calc 1 - η = M * ((1 - η) / M) := by field_simp [hf.M_pos.ne']
    _ < M * (msBisectConst θ η G₀ M₀ M epsG * (σHi - σLo)) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le hdiff_gt hmul) hf.M_pos
    _ = (σHi - σLo) * (M * msBisectConst θ η G₀ M₀ M epsG) := by ring

private lemma msRBInit_of_not_et {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} {A M G₀ η θ epsG : ℝ}
    (hnotET : (θ - 1) * msSigmaMin M epsG θ <
      (trPlusPair f (msY x v A (msSigmaMin M epsG θ))
        (msSigmaMin M epsG θ) (msSigmaMin M epsG θ / M)).2) :
    msRBInit f x v A M G₀ η θ epsG =
      ⟨msSigmaMin M epsG θ, msSigmaMax M G₀ η, msSigmaMin M epsG θ,
        (trPlusPair f (msY x v A (msSigmaMin M epsG θ))
          (msSigmaMin M epsG θ) (msSigmaMin M epsG θ / M)).1,
        (trPlusPair f (msY x v A (msSigmaMin M epsG θ))
          (msSigmaMin M epsG θ) (msSigmaMin M epsG θ / M)).2,
        false, false, 1⟩ := by
  rw [msRBInit_def]; dsimp only; split_ifs with h <;> [exact absurd h (not_le_of_gt hnotET); rfl]

private lemma msRBRun_state_prop {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    (x v : EuclideanSpace ℝ (Fin n)) {A M G₀ η θ epsG : ℝ}
    (hM : 0 < M) (hG₀ : 0 < G₀) (hη : 0 < η) (hη1 : η < 1) (hθ : 1 < θ) (heps : 0 < epsG)
    (hgrad : ∀ σ > 0, ‖∇ f (msY x v A σ)‖ ≤ G₀)
    (hnotET : (θ - 1) * msSigmaMin M epsG θ <
      (trPlusPair f (msY x v A (msSigmaMin M epsG θ))
        (msSigmaMin M epsG θ) (msSigmaMin M epsG θ / M)).2)
    (k : ℕ) :
    let s := msRBRun f x v A M η θ k (msRBInit f x v A M G₀ η θ epsG)
    s.earlyTerm = false ∧ 1 ≤ s.calls ∧ s.calls ≤ k + 1 ∧
      msSigmaMin M epsG θ ≤ s.σLo ∧ s.σLo < s.σHi ∧ s.σHi ≤ msSigmaMax M G₀ η ∧
      1 / M < msPsi f s.σLo (msY x v A s.σLo) ∧
      msPsi f s.σHi (msY x v A s.σHi) ≤ η / M ∧
      (s.done = false →
        s.σHi - s.σLo = (msSigmaMax M G₀ η - msSigmaMin M epsG θ) / (2 : ℝ) ^ k ∧
        s.calls = k + 1) ∧
      (s.done = true →
        s.σCur ∈ Set.Icc (msSigmaMin M epsG θ) (msSigmaMax M G₀ η) ∧
        IsTRPlusKKT f (msY x v A s.σCur) s.σCur (s.σCur / M) s.dCur s.lamCur ∧
        0 ≤ s.lamCur ∧ s.lamCur ≤ (θ - 1) * s.σCur ∧ (η / M) * s.σCur ≤ ‖s.dCur‖) := by
  induction k with
  | zero =>
    have hbr := lem_bracketing_points hf_conv hf_cd x v hM hG₀ hη hη1 hθ heps hgrad hnotET
    rw [msRBRun_zero, msRBInit_of_not_et hnotET]
    exact ⟨rfl, le_rfl, le_rfl, le_rfl, hbr.2.2, le_rfl, hbr.1, hbr.2.1,
      fun _ ↦ ⟨by simp, rfl⟩, fun hfalse ↦ Bool.noConfusion hfalse⟩
  | succ k ih =>
    rcases ih with ⟨hET, hcalls1, hcalls_le, hLo, hLoHi, hHi, hpsiLo, hpsiHi, hndone, hdone⟩
    set s := msRBRun f x v A M η θ k (msRBInit f x v A M G₀ η θ epsG)
    rw [msRBRun_succ]
    by_cases hsd : s.done = true
    · rw [msRBStep_of_done hsd]
      exact ⟨hET, hcalls1, hcalls_le.trans (Nat.le_succ _), hLo, hLoHi, hHi, hpsiLo, hpsiHi,
        fun hfalse ↦ absurd hsd (by simp [hfalse]), fun _ ↦ hdone hsd⟩
    · have hsd_false : s.done = false := Bool.eq_false_iff.mpr hsd
      obtain ⟨hwidth, hcalls_eq⟩ := hndone hsd_false
      rw [msRBStep_of_not_done hsd_false]; dsimp only
      set σ := (s.σLo + s.σHi) / 2
      have hσ_pos : 0 < σ := by have := msSigmaMin_pos hM heps hθ; dsimp only [σ]; linarith
      have hσ_lo_lt : s.σLo < σ := by dsimp only [σ]; linarith
      have hσ_lt_hi : σ < s.σHi := by dsimp only [σ]; linarith
      have hKKT := trPlusPair_isTRPlusKKT hf_conv hf_cd (msY x v A σ) hσ_pos.le
        (Or.inl (div_pos hσ_pos hM))
      have hred := lem_reduce_line_search hf_conv hf_cd hM hσ_pos hη1 hθ x v A hKKT
      split_ifs with hcond1 hcond2
      · refine ⟨hET, by dsimp only; omega, by dsimp only; omega, hLo, hσ_lo_lt,
          hσ_lt_hi.le.trans hHi, hpsiLo, (hred.1.1 hcond1).le,
          fun _ ↦ ⟨?_, by dsimp only; omega⟩, fun ht ↦ absurd ht (by simp [hsd_false])⟩
        calc σ - s.σLo = (s.σHi - s.σLo) / 2 := by dsimp only [σ]; ring
          _ = (msSigmaMax M G₀ η - msSigmaMin M epsG θ) / (2 : ℝ) ^ (k + 1) := by
              rw [hwidth, pow_succ]; ring
      · refine ⟨hET, by dsimp only; omega, by dsimp only; omega, hLo.trans hσ_lo_lt.le,
          hσ_lt_hi, hHi, hred.1.2 hcond2, hpsiHi,
          fun _ ↦ ⟨?_, by dsimp only; omega⟩, fun ht ↦ absurd ht (by simp [hsd_false])⟩
        calc s.σHi - σ = (s.σHi - s.σLo) / 2 := by dsimp only [σ]; ring
          _ = (msSigmaMax M G₀ η - msSigmaMin M epsG θ) / (2 : ℝ) ^ (k + 1) := by
              rw [hwidth, pow_succ]; ring
      · refine ⟨hET, by dsimp only; omega, by dsimp only; omega, hLo, hLoHi, hHi, hpsiLo, hpsiHi,
          fun hfalse ↦ absurd hfalse (by simp), fun _ ↦
            ⟨⟨hLo.trans hσ_lo_lt.le, hσ_lt_hi.le.trans hHi⟩, hKKT, hKKT.lam_nonneg,
              not_lt.mp hcond2, ?_⟩⟩
        rcases eq_or_lt_of_le hKKT.lam_nonneg with hlam0 | hlam_pos
        · by_contra hlt; push Not at hlt; exact hcond1 ⟨hlam0.symm, hlt⟩
        · rw [hKKT.norm_eq_of_pos hlam_pos]
          have hη_lt : (η / M) * σ < (1 / M) * σ := by gcongr
          linarith [show (1 / M) * σ = σ / M by ring]

/-- Invariant preservation along `msRBRun` when early termination does not occur (`ET = false`).
-/
theorem msRBRun_invariant {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    (x v : EuclideanSpace ℝ (Fin n)) {A M G₀ η θ epsG : ℝ}
    (hM : 0 < M) (hG₀ : 0 < G₀) (hη : 0 < η) (hη1 : η < 1) (hθ : 1 < θ) (heps : 0 < epsG)
    (hgrad : ∀ σ > 0, ‖∇ f (msY x v A σ)‖ ≤ G₀)
    (hnotET : (θ - 1) * msSigmaMin M epsG θ <
      (trPlusPair f (msY x v A (msSigmaMin M epsG θ))
        (msSigmaMin M epsG θ) (msSigmaMin M epsG θ / M)).2)
    (k : ℕ) :
    let s := msRBRun f x v A M η θ k (msRBInit f x v A M G₀ η θ epsG)
    s.earlyTerm = false ∧ 1 ≤ s.calls ∧ s.calls ≤ k + 1 ∧
      msSigmaMin M epsG θ ≤ s.σLo ∧ s.σLo < s.σHi ∧ s.σHi ≤ msSigmaMax M G₀ η ∧
      1 / M < msPsi f s.σLo (msY x v A s.σLo) ∧
      msPsi f s.σHi (msY x v A s.σHi) ≤ η / M ∧
      (s.done = true →
        s.σCur ∈ Set.Icc (msSigmaMin M epsG θ) (msSigmaMax M G₀ η) ∧
        IsTRPlusKKT f (msY x v A s.σCur) s.σCur (s.σCur / M) s.dCur s.lamCur ∧
        0 ≤ s.lamCur ∧ s.lamCur ≤ (θ - 1) * s.σCur ∧ (η / M) * s.σCur ≤ ‖s.dCur‖) := by
  have h := msRBRun_state_prop hf_conv hf_cd x v hM hG₀ hη hη1 hθ heps hgrad hnotET k
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

private lemma msRBRun_not_done_lt_logb {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    (x v xStar : EuclideanSpace ℝ (Fin n)) {A M₀ G₀ η θ epsG : ℝ}
    (hA : 0 ≤ A) (hM₀ : 0 < M₀) (hx : ‖x - xStar‖ ≤ M₀) (hv : ‖v - xStar‖ ≤ M₀)
    (hG₀ : 0 < G₀) (hη : 0 < η) (hη1 : η < 1) (hθ : 1 < θ) (heps : 0 < epsG)
    (hgrad : ∀ σ > 0, ‖∇ f (msY x v A σ)‖ ≤ G₀)
    (hnotET : (θ - 1) * msSigmaMin M epsG θ <
      (trPlusPair f (msY x v A (msSigmaMin M epsG θ))
        (msSigmaMin M epsG θ) (msSigmaMin M epsG θ / M)).2)
    {k : ℕ}
    (hnd : (msRBRun f x v A M η θ k (msRBInit f x v A M G₀ η θ epsG)).done = false) :
    (k : ℝ) < Real.logb 2
      (M * msSigmaMax M G₀ η * msBisectConst θ η G₀ M₀ M epsG / (1 - η)) := by
  have h := msRBRun_state_prop hf_conv hf.contDiff x v hf.M_pos hG₀ hη hη1 hθ heps hgrad hnotET k
  have hgap := lem_bisection_gap_lower_bound hf hf_conv x v xStar hA hM₀ hx hv hG₀ hη hη1 hθ
    heps h.2.2.2.1 h.2.2.2.2.1.le h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
  have hσMin_pos : 0 < msSigmaMin M epsG θ := msSigmaMin_pos hf.M_pos heps hθ
  have hC_pos := msBisectConst_pos hθ hη hG₀ hM₀.le hf.M_pos heps
  have h1mη_pos : 0 < 1 - η := sub_pos.mpr hη1
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlt_width : (1 - η) / (M * msBisectConst θ η G₀ M₀ M epsG) <
      msSigmaMax M G₀ η / (2 : ℝ) ^ k := by
    have hdiv := div_lt_div_of_pos_right (show msSigmaMax M G₀ η - msSigmaMin M epsG θ <
      msSigmaMax M G₀ η by linarith) hpow_pos
    linarith [hgap, (h.2.2.2.2.2.2.2.2.1 hnd).1, hdiv]
  have hpow_lt : (2 : ℝ) ^ k <
      M * msSigmaMax M G₀ η * msBisectConst θ η G₀ M₀ M epsG / (1 - η) := by
    rw [div_lt_div_iff₀ (mul_pos hf.M_pos hC_pos) hpow_pos] at hlt_width
    rw [lt_div_iff₀ h1mη_pos]; linarith
  rw [show (k : ℝ) = Real.logb 2 ((2 : ℝ) ^ k) by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]]
  exact Real.logb_lt_logb (by norm_num) hpow_pos hpow_lt

private lemma msRBRun_calls_lt_logb {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    (x v xStar : EuclideanSpace ℝ (Fin n)) {A M₀ G₀ η θ epsG : ℝ}
    (hA : 0 ≤ A) (hM₀ : 0 < M₀) (hx : ‖x - xStar‖ ≤ M₀) (hv : ‖v - xStar‖ ≤ M₀)
    (hG₀ : 0 < G₀) (hη : 0 < η) (hη1 : η < 1) (hθ : 1 < θ) (heps : 0 < epsG)
    (hgrad : ∀ σ > 0, ‖∇ f (msY x v A σ)‖ ≤ G₀)
    (hnotET : (θ - 1) * msSigmaMin M epsG θ <
      (trPlusPair f (msY x v A (msSigmaMin M epsG θ))
        (msSigmaMin M epsG θ) (msSigmaMin M epsG θ / M)).2)
    (k : ℕ) :
    ((msRBRun f x v A M η θ k (msRBInit f x v A M G₀ η θ epsG)).calls - 1 : ℕ) <
      Real.logb 2 (M * msSigmaMax M G₀ η * msBisectConst θ η G₀ M₀ M epsG / (1 - η)) + 1 := by
  induction k with
  | zero =>
    have h0 := msRBRun_not_done_lt_logb hf hf_conv x v xStar hA hM₀ hx hv hG₀ hη hη1 hθ heps
      hgrad hnotET (k := 0) (by rw [msRBRun_zero, msRBInit_of_not_et hnotET])
    rw [msRBRun_zero, msRBInit_of_not_et hnotET]; simp only [Nat.sub_self, Nat.cast_zero]; linarith
  | succ k ih =>
    set s := msRBRun f x v A M η θ k (msRBInit f x v A M G₀ η θ epsG)
    by_cases hsd : s.done = true
    · rwa [msRBRun_succ, msRBStep_of_done hsd]
    · have hk := msRBRun_not_done_lt_logb hf hf_conv x v xStar hA hM₀ hx hv hG₀ hη hη1 hθ heps
        hgrad hnotET (Bool.eq_false_iff.mpr hsd)
      have hcalls_le := (msRBRun_state_prop hf_conv hf.contDiff x v hf.M_pos hG₀ hη hη1 hθ heps
        hgrad hnotET (k + 1)).2.2.1
      have hcast : (((msRBRun f x v A M η θ (k + 1)
          (msRBInit f x v A M G₀ η θ epsG)).calls - 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
        exact_mod_cast (by omega : (msRBRun f x v A M η θ (k + 1)
          (msRBInit f x v A M G₀ η θ epsG)).calls - 1 ≤ k + 1)
      linarith

/-- Full bisection validity and oracle-call bound: when `ET = false`, `msRBExec` terminates
within at most
`msRBNumSteps θ η G₀ M₀ M epsG` bisection steps (`< Real.logb 2 (...) + 1`), returning
`(x_next, σ_out, d_out, λ_out, false, calls)` with `σ_out ∈ Set.Icc σ_- σ_+`, `IsTRPlusKKT`,
`0 ≤ λ_out ≤ (θ - 1) * σ_out`, and `(η / M) * σ_out ≤ ‖d_out‖`. -/
theorem lem_bisection_bound {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    (x v xStar : EuclideanSpace ℝ (Fin n)) {A M₀ G₀ η θ epsG : ℝ}
    (hA : 0 ≤ A) (hM₀ : 0 < M₀) (hx : ‖x - xStar‖ ≤ M₀) (hv : ‖v - xStar‖ ≤ M₀)
    (hG₀ : 0 < G₀) (hη : 0 < η) (hη1 : η < 1) (hθ : 1 < θ) (heps : 0 < epsG)
    (hgrad : ∀ σ > 0, ‖∇ f (msY x v A σ)‖ ≤ G₀)
    (hnotET : (θ - 1) * msSigmaMin M epsG θ <
      (trPlusPair f (msY x v A (msSigmaMin M epsG θ))
        (msSigmaMin M epsG θ) (msSigmaMin M epsG θ / M)).2) :
    let N := msRBNumSteps θ η G₀ M₀ M epsG
    let s := msRBRun f x v A M η θ N (msRBInit f x v A M G₀ η θ epsG)
    let res := msRBExec f x v A θ η G₀ M₀ M epsG
    s.done = true ∧ res.2.2.2.2.1 = false ∧ res.1 = msY x v A res.2.1 + res.2.2.1 ∧
      res.2.1 ∈ Set.Icc (msSigmaMin M epsG θ) (msSigmaMax M G₀ η) ∧
      IsTRPlusKKT f (msY x v A res.2.1) res.2.1 (res.2.1 / M) res.2.2.1 res.2.2.2.1 ∧
      0 ≤ res.2.2.2.1 ∧ res.2.2.2.1 ≤ (θ - 1) * res.2.1 ∧
      (η / M) * res.2.1 ≤ ‖res.2.2.1‖ ∧ 1 ≤ res.2.2.2.2.2 ∧ res.2.2.2.2.2 - 1 ≤ N ∧
      ((res.2.2.2.2.2 - 1 : ℕ) : ℝ) <
        Real.logb 2 (M * Real.sqrt (M * G₀ / η) * msBisectConst θ η G₀ M₀ M epsG / (1 - η)) +
          1 := by
  set N := msRBNumSteps θ η G₀ M₀ M epsG
  set s := msRBRun f x v A M η θ N (msRBInit f x v A M G₀ η θ epsG)
  have hinv := msRBRun_invariant hf_conv hf.contDiff x v hf.M_pos hG₀ hη hη1 hθ heps hgrad
    hnotET N
  have hdone : s.done = true := by
    by_contra hnd
    have hlt := msRBRun_not_done_lt_logb hf hf_conv x v xStar hA hM₀ hx hv hG₀ hη hη1 hθ heps
      hgrad hnotET (Bool.eq_false_iff.mpr hnd)
    have hN_gt : Real.logb 2
        (M * msSigmaMax M G₀ η * msBisectConst θ η G₀ M₀ M epsG / (1 - η)) < (N : ℝ) := by
      dsimp only [N, msRBNumSteps]; push_cast; exact Nat.lt_floor_add_one _
    linarith
  have hfin := hinv.2.2.2.2.2.2.2.2 hdone
  have hcalls_lt := msRBRun_calls_lt_logb hf hf_conv x v xStar hA hM₀ hx hv hG₀ hη hη1 hθ heps
    hgrad hnotET N
  rw [msSigmaMax_def] at hcalls_lt
  refine ⟨hdone, hinv.1, rfl, hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2,
    hinv.2.1, ?_, hcalls_lt⟩
  have hle : s.calls ≤ N + 1 := hinv.2.2.1
  dsimp only [msRBExec, s, N] at hle ⊢; omega

/-- Monotonicity-in-`ε_g⁻¹` upper bound for `msBisectConst` when `0 < epsG ≤ 1`:
`msBisectConst θ η G₀ M₀ M epsG ≤ msBisectConst θ η G₀ M₀ M 1 * (1 / epsG) ^ 2`. -/
lemma msBisectConst_le_inv_sq {θ η G₀ M₀ M epsG : ℝ}
    (hθ : 1 < θ) (hη : 0 < η) (hM₀ : 0 ≤ M₀) (hM : 0 < M) (heps : 0 < epsG) (heps1 : epsG ≤ 1) :
    msBisectConst θ η G₀ M₀ M epsG ≤ msBisectConst θ η G₀ M₀ M 1 * (1 / epsG) ^ 2 := by
  have h1p2θ : 0 < 1 + 2 * θ := by linarith
  have heps_1 : epsG ^ 2 ≤ epsG := by nlinarith
  have heps_32 : epsG ^ 2 ≤ epsG ^ ((3 : ℝ) / 2) := by
    simpa [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_ge heps heps1 (by norm_num : ((3 : ℝ) / 2) ≤ 2)
  have hterm : ∀ {num den q : ℝ}, 0 ≤ num → 0 < den → epsG ^ 2 ≤ q →
      num / (den * q) ≤ num / den * (1 / epsG) ^ 2 := by
    intro num den q hnum hden hq
    calc num / (den * q) ≤ num / (den * epsG ^ 2) :=
          div_le_div_of_nonneg_left hnum (by positivity) (mul_le_mul_of_nonneg_left hq hden.le)
      _ = num / den * (1 / epsG) ^ 2 := by ring
  have ht1 := hterm (by positivity : 0 ≤ (1 + 2 * θ) ^ 3 * M₀)
    (by positivity : 0 < Real.sqrt 2 * M * η ^ 2) heps_32
  have ht2 : ((1 + 2 * θ) ^ 2 * M₀ ^ 2) / (Real.sqrt M * η * epsG ^ 2) =
      ((1 + 2 * θ) ^ 2 * M₀ ^ 2) / (Real.sqrt M * η) * (1 / epsG) ^ 2 := by ring
  have ht3 := hterm (by positivity : 0 ≤ Real.sqrt 2 * (1 + 2 * θ) ^ ((3 : ℝ) / 2) * M₀)
    hM heps_32
  have ht4 := hterm (by positivity : 0 ≤ (1 + 2 * θ) ^ 2)
    (by positivity : 0 < M ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2)) heps_1
  rw [msBisectConst_def, msBisectConst_def]
  simp only [Real.one_rpow, one_pow, mul_one]
  rw [mul_assoc (Real.sqrt G₀)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg G₀)
  rw [add_mul, add_mul, add_mul]
  exact add_le_add (add_le_add (add_le_add ht1 ht2.le) ht3) ht4

/-- Summary `O(log(1 / ε_g))` oracle-call complexity theorem for Subroutine 2. -/
theorem lem_complexity_bisection {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {x v xStar : EuclideanSpace ℝ (Fin n)} {A M₀ G₀ η θ : ℝ}
    (hA : 0 ≤ A) (hM₀ : 0 < M₀) (hx : ‖x - xStar‖ ≤ M₀) (hv : ‖v - xStar‖ ≤ M₀)
    (hG₀ : 0 < G₀) (hgrad : ∀ σ > 0, ‖∇ f (msY x v A σ)‖ ≤ G₀)
    (hη : 0 < η) (hη1 : η < 1) (hθ : 1 < θ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {epsG : ℝ}, 0 < epsG → epsG < 1 →
      let res := msRBExec f x v A θ η G₀ M₀ M epsG
      (res.2.2.2.2.1 = true → IsEpsStatSol f epsG res.1 ∧ res.2.2.2.2.2 = 1) ∧
      (res.2.2.2.2.1 = false →
        res.1 = msY x v A res.2.1 + res.2.2.1 ∧
        res.2.1 ∈ Set.Icc (msSigmaMin M epsG θ) (msSigmaMax M G₀ η) ∧
        IsTRPlusKKT f (msY x v A res.2.1) res.2.1 (res.2.1 / M) res.2.2.1 res.2.2.2.1 ∧
        0 ≤ res.2.2.2.1 ∧ res.2.2.2.1 ≤ (θ - 1) * res.2.1 ∧
        (η / M) * res.2.1 ≤ ‖res.2.2.1‖ ∧
        ((res.2.2.2.2.2 - 1 : ℕ) : ℝ) <
          Real.logb 2 (M * Real.sqrt (M * G₀ / η) * msBisectConst θ η G₀ M₀ M epsG / (1 - η)) +
            1) ∧
      (res.2.2.2.2.2 : ℝ) ≤ C₁ * Real.logb 2 (1 / epsG) + C₂ := by
  have hMp : 0 < M := hf.M_pos
  have h1mη : 0 < 1 - η := sub_pos.mpr hη1
  let K := msBisectConst θ η G₀ M₀ M 1
  have hK_pos : 0 < K := msBisectConst_pos hθ hη hG₀ hM₀.le hMp one_pos
  let C₀ : ℝ := M * Real.sqrt (M * G₀ / η) * K / (1 - η)
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨2, by norm_num, max 0 (Real.logb 2 C₀) + 2, by positivity, fun {epsG} heps heps1 ↦ ?_⟩
  set σMin := msSigmaMin M epsG θ
  set p0 := trPlusPair f (msY x v A σMin) σMin (σMin / M)
  have hlog_inv_pos : 0 ≤ Real.logb 2 (1 / epsG) :=
    Real.logb_nonneg (by norm_num) ((one_le_div heps).mpr heps1.le)
  by_cases hET : p0.2 ≤ (θ - 1) * σMin
  · have hinit_eq : msRBInit f x v A M G₀ η θ epsG =
        ⟨σMin, msSigmaMax M G₀ η, σMin, p0.1, p0.2, true, true, 1⟩ := by
      rw [msRBInit_def]; dsimp only; split_ifs with h <;> [rfl; exact absurd hET h]
    have hexec : msRBExec f x v A θ η G₀ M₀ M epsG =
        (msY x v A σMin + p0.1, σMin, p0.1, p0.2, true, 1) := by
      rw [msRBExec_def, hinit_eq, msRBRun_of_done _ rfl]
    have hσMin_pos : 0 < σMin := msSigmaMin_pos hMp heps hθ
    have hKKT := trPlusPair_isTRPlusKKT hf_conv hf.contDiff (msY x v A σMin) hσMin_pos.le
      (Or.inl (div_pos hσMin_pos hMp))
    rw [hexec]
    refine ⟨fun _ ↦ ⟨lem_early_termination_ms hf x v hθ heps hKKT hET, rfl⟩,
      fun hfalse ↦ absurd hfalse (by simp), ?_⟩
    simp only [Nat.cast_one]; linarith [le_max_left (0 : ℝ) (Real.logb 2 C₀)]
  · have hnotET : (θ - 1) * σMin < p0.2 := lt_of_not_ge hET
    have hbound := lem_bisection_bound hf hf_conv x v xStar hA hM₀ hx hv hG₀ hη hη1 hθ heps
      hgrad hnotET
    set res := msRBExec f x v A θ η G₀ M₀ M epsG
    refine ⟨fun htrue ↦ absurd hbound.2.1 (by simp [htrue]),
      fun _ ↦ ⟨hbound.2.2.1, hbound.2.2.2.1, hbound.2.2.2.2.1, hbound.2.2.2.2.2.1,
        hbound.2.2.2.2.2.2.1, hbound.2.2.2.2.2.2.2.1, hbound.2.2.2.2.2.2.2.2.2.2⟩, ?_⟩
    have hcalls_lt := hbound.2.2.2.2.2.2.2.2.2.2
    have hcalls_cast : ((res.2.2.2.2.2 - 1 : ℕ) : ℝ) = (res.2.2.2.2.2 : ℝ) - 1 := by
      rw [Nat.cast_sub hbound.2.2.2.2.2.2.2.2.1, Nat.cast_one]
    have hC_pos := msBisectConst_pos hθ hη hG₀ hM₀.le hMp heps
    have hC_bound := msBisectConst_le_inv_sq (G₀ := G₀) hθ hη hM₀.le hMp heps heps1.le
    have harg_pos :
        0 < M * Real.sqrt (M * G₀ / η) * msBisectConst θ η G₀ M₀ M epsG / (1 - η) := by
      positivity
    have harg_le : M * Real.sqrt (M * G₀ / η) * msBisectConst θ η G₀ M₀ M epsG / (1 - η) ≤
        C₀ * (1 / epsG) ^ 2 := by
      calc M * Real.sqrt (M * G₀ / η) * msBisectConst θ η G₀ M₀ M epsG / (1 - η)
          ≤ M * Real.sqrt (M * G₀ / η) * (K * (1 / epsG) ^ 2) / (1 - η) := by gcongr
        _ = C₀ * (1 / epsG) ^ 2 := by dsimp only [C₀]; ring
    have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) harg_pos harg_le
    have hlog_expand : Real.logb 2 (C₀ * (1 / epsG) ^ 2) =
        Real.logb 2 C₀ + 2 * Real.logb 2 (1 / epsG) := by
      rw [Real.logb_mul hC₀_pos.ne' (pow_ne_zero 2 (one_div_ne_zero heps.ne')), Real.logb_pow]
      simp
    linarith [le_max_right (0 : ℝ) (Real.logb 2 C₀)]

end ValidityAndComplexity

end Papers.arxiv_2511_00680
