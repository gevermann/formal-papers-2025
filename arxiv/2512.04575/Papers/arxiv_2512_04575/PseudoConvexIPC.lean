/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Li, Deren Han, Tanxing Wang, Xingju
   Cai, "Research on the descent direction of prediction correction algorithms for
   pseudo-convex/convex optimization problems", arXiv:2512.04575,
   https://arxiv.org/abs/2512.04575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04575.Algorithms
public import Papers.arxiv_2512_04575.Preliminaries

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Convergence and Ergodic Rates of Pseudo-Convex Prediction-Correction Algorithms

This module formalizes Section 3.1 of Li, Han, Wang, and Cai (`arXiv:2512.04575v1`), establishing
Fejér monotonicity, global convergence to stationary points, finite termination under positive
stopping tolerances, and $O(1/K)$ ergodic gradient-norm-squared convergence rates for both the
constant-stepsize (`alg1Iter`) and adaptive-stepsize (`alg2X`) improved prediction-correction
algorithms on real inner product spaces.

## Main declarations

- **Standing problem assumption**: `IsPseudoConvexOptProblem`, `isPseudoConvexOptProblem_def`,
  `isPseudoConvexOptProblem_iff`, `IsPseudoConvexOptProblem.nonempty`,
  `IsPseudoConvexOptProblem.isPseudoConvex`, `IsPseudoConvexOptProblem.hasLipschitzGrad`.
- **Shared pseudo-monotone Fejér inequality**: `norm_ipcStep_sub_sq_le`.
- **Constant-stepsize IPC (`alg1Iter`)**: `alg1_fejer_decrease`, `alg1BetaLower`,
  `alg1BetaLower_def`, `tendsto_alg1BetaLower_half`, `alg1Next_eq_ipcStep`,
  `alg1Next_half_eq_ipcStep`, `norm_alg1Next_sub_ipcStep_half`, `alg1_tendsto_grad_zero`,
  `alg1_finite_termination`, `alg1_tendsto_stationary`, `alg1_sum_grad_norm_sq_le`,
  `alg1_ergodic_rate`.
- **Adaptive-stepsize IPC (`alg2X`)**: `alg2Hmin`, `alg2Hmin_def`, `alg2Hmin_pos`,
  `alg2HminRepaired`, `alg2HminRepaired_def`, `alg2HminRepaired_pos`,
  `alg2HminRepaired_eq_alg2Hmin_of_one_le`, `alg2_h_ge_hmin_repaired`,
  `alg2_h_ge_hmin_of_one_le`, `alg2_lineSearch_terminates`,
  `alg2H_lt_alg2Hmin_counterexample`, `alg2_fejer_decrease`, `alg2_tendsto_grad_zero`,
  `alg2_finite_termination`, `alg2_tendsto_stationary`, `alg2_sum_grad_norm_sq_le`,
  `alg2_ergodic_rate`, `alg2_ergodic_rate_of_one_le`.

## Source correspondence

Anchored to `cas-sc-sample.tex`, Section 3.1:

- `\label{as1}`: `IsPseudoConvexOptProblem`, `isPseudoConvexOptProblem_def`,
  `isPseudoConvexOptProblem_iff`.
- `\label{eqn3-2-4}`: `norm_ipcStep_sub_sq_le`.
- `\label{prop3-2-1}`: `alg1_fejer_decrease`.
- `\label{remark1}`: `alg1BetaLower`, `alg1BetaLower_def`, `tendsto_alg1BetaLower_half`,
  `alg1Next_eq_ipcStep`, `alg1Next_half_eq_ipcStep`, `norm_alg1Next_sub_ipcStep_half`.
- `\label{the3-1}`: `alg1_tendsto_grad_zero`, `alg1_finite_termination`,
  `alg1_tendsto_stationary`.
- `\label{the3-2}`: `alg1_sum_grad_norm_sq_le`, `alg1_ergodic_rate`.
- `\label{lem3-1-1}`: proved in `Papers.arxiv_2512_04575.LineSearch` (`lineSearch_terminates`)
  and bridged here via `alg2_lineSearch_terminates`.
- `\label{lem3-1-2}`: `alg2Hmin`, `alg2HminRepaired`, `alg2HminRepaired_pos`,
  `alg2HminRepaired_eq_alg2Hmin_of_one_le`, `alg2_h_ge_hmin_repaired`,
  `alg2_h_ge_hmin_of_one_le`, `alg2H_lt_alg2Hmin_counterexample`.
- `\label{prop3-1}`: `alg2_fejer_decrease`.
- `\label{the3-3}`: `alg2_tendsto_grad_zero`, `alg2_finite_termination`,
  `alg2_tendsto_stationary`.
- `\label{the3-5}`: `alg2_sum_grad_norm_sq_le`, `alg2_ergodic_rate`,
  `alg2_ergodic_rate_of_one_le`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2512_04575

/-! ### Standing Assumption for Smooth Pseudo-Convex Optimization -/

section StandingAssumption

/-- Standing smooth pseudo-convex optimization hypotheses on a real inner product space:
the stationary set `{x | g x = 0}` is nonempty, `(f, g)` is globally pseudo-convex, and `f`
has `L`-Lipschitz Fréchet gradient `g`. -/
def IsPseudoConvexOptProblem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  (stationarySet g).Nonempty ∧ Optimization.IsPseudoConvex f g ∧ TauCeti.HasLipschitzGrad L f g

/-- Definitional equality for `IsPseudoConvexOptProblem`. -/
lemma isPseudoConvexOptProblem_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : E → ℝ) (g : E → E) :
    IsPseudoConvexOptProblem L f g =
      ((stationarySet g).Nonempty ∧
        Optimization.IsPseudoConvex f g ∧ TauCeti.HasLipschitzGrad L f g) :=
  rfl

/-- Logical equivalence unfolding `IsPseudoConvexOptProblem`. -/
@[simp, grind =]
lemma isPseudoConvexOptProblem_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E} :
    IsPseudoConvexOptProblem L f g ↔
      (stationarySet g).Nonempty ∧
        Optimization.IsPseudoConvex f g ∧ TauCeti.HasLipschitzGrad L f g :=
  Iff.rfl

/-- Nonemptiness of the stationary point set extracted from `IsPseudoConvexOptProblem`. -/
lemma IsPseudoConvexOptProblem.nonempty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsPseudoConvexOptProblem L f g) : (stationarySet g).Nonempty :=
  h.1

/-- Global pseudo-convexity extracted from `IsPseudoConvexOptProblem`. -/
lemma IsPseudoConvexOptProblem.isPseudoConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsPseudoConvexOptProblem L f g) : Optimization.IsPseudoConvex f g :=
  h.2.1

/-- Gradient `L`-Lipschitz smoothness extracted from `IsPseudoConvexOptProblem`. -/
lemma IsPseudoConvexOptProblem.hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsPseudoConvexOptProblem L f g) : TauCeti.HasLipschitzGrad L f g :=
  h.2.2

end StandingAssumption

/-! ### Shared Single-Step Pseudo-Monotone Fejér Inequality -/

section SharedFejerStep

/-- Single-step squared-norm Fejér estimate for `ipcStep h β g x` under global
pseudo-monotonicity of `g`, valid for any `0 ≤ h`, `0 ≤ β ≤ 1`, and stationary point
`g xStar = 0`. -/
theorem norm_ipcStep_sub_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → E} (hpm : GameTheory.IsPseudoMonotoneOperatorOn Set.univ g)
    {h β : ℝ} (hh : 0 ≤ h) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : E) {xStar : E} (hxStar : g xStar = 0) :
    ‖ipcStep h β g x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 + (1 - 2 * β) * ‖x - (x - h • g x)‖ ^ 2 +
        β ^ 2 * h ^ 2 * ‖g x - g (x - h • g x)‖ ^ 2 := by
  set z : E := x - h • g x
  set xNext : E := ipcStep h β g x
  have hminty : ∀ y : E, 0 ≤ ⟪g y, y - xStar⟫_ℝ := fun y ↦
    hpm xStar (Set.mem_univ xStar) y (Set.mem_univ y) (by simp [hxStar])
  have hgx_nn : 0 ≤ ⟪g x, x - xStar⟫_ℝ := hminty x
  have hgz_nn : 0 ≤ ⟪g z, z - xStar⟫_ℝ := hminty z
  have hxNext_sub_x : xNext - x = (z - x) + (β * h) • (g x - g z) := by
    dsimp only [xNext, z]
    rw [ipcStep_def]
    module
  have hxNext_sub_x_alt : xNext - x = (h * (β - 1)) • g x - (h * β) • g z := by
    dsimp only [xNext, z]
    rw [ipcStep_def]
    module
  have hsplit_inner : ⟪xNext - x, x - xStar⟫_ℝ =
      h * (β - 1) * ⟪g x, x - xStar⟫_ℝ - h * β * ⟪g z, z - xStar⟫_ℝ -
        h * β * ⟪g z, x - z⟫_ℝ := by
    have hxz : x - xStar = (z - xStar) + (x - z) := by abel
    rw [hxNext_sub_x_alt, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    conv_lhs => rhs; rw [hxz, inner_add_right]
    ring
  have hterm1 : 2 * (h * (β - 1) * ⟪g x, x - xStar⟫_ℝ) ≤ 0 := by
    have h1 : h * (β - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr hβ1)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 hgx_nn]
  have hterm2 : 0 ≤ 2 * (h * β * ⟪g z, z - xStar⟫_ℝ) := by
    have h2 : 0 ≤ h * β := mul_nonneg hh hβ0
    nlinarith [mul_nonneg h2 hgz_nn]
  have hnorm_expand : ‖xNext - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 + ‖xNext - x‖ ^ 2 + 2 * ⟪xNext - x, x - xStar⟫_ℝ := by
    have hs : xNext - xStar = (x - xStar) + (xNext - x) := by abel
    rw [hs, norm_add_sq_real]
    rw [real_inner_comm]
    ring
  have hfejer_mid : ‖xNext - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 + ‖xNext - x‖ ^ 2 - 2 * (h * β) * ⟪g z, x - z⟫_ℝ := by
    rw [hnorm_expand, hsplit_inner]
    linarith
  have hnorm_step : ‖xNext - x‖ ^ 2 =
      ‖x - z‖ ^ 2 + β ^ 2 * h ^ 2 * ‖g x - g z‖ ^ 2 +
        2 * (β * h) * ⟪z - x, g x - g z⟫_ℝ := by
    rw [hxNext_sub_x, norm_add_sq_real, norm_sub_rev z x, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, real_inner_smul_right]
    ring
  have hcross_eq : -(2 * (h * β) * ⟪g z, x - z⟫_ℝ) =
      -2 * β * ‖x - z‖ ^ 2 - 2 * (β * h) * ⟪z - x, g x - g z⟫_ℝ := by
    have hneg_gz : -(h • g z) = (z - x) + h • (g x - g z) := by
      dsimp only [z]
      module
    have hinner_gz : -(h * ⟪g z, x - z⟫_ℝ) = ⟪-(h • g z), x - z⟫_ℝ := by
      rw [inner_neg_left, real_inner_smul_left]
    have hsub_xz : x - z = -(z - x) := by abel
    calc -(2 * (h * β) * ⟪g z, x - z⟫_ℝ)
        = 2 * β * (-(h * ⟪g z, x - z⟫_ℝ)) := by ring
      _ = 2 * β * ⟪(z - x) + h • (g x - g z), x - z⟫_ℝ := by rw [hinner_gz, hneg_gz]
      _ = 2 * β * (⟪z - x, x - z⟫_ℝ + h * ⟪g x - g z, x - z⟫_ℝ) := by
          rw [inner_add_left, real_inner_smul_left]
      _ = 2 * β * (-‖x - z‖ ^ 2 - h * ⟪z - x, g x - g z⟫_ℝ) := by
          rw [hsub_xz, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg, norm_sub_rev z x,
            inner_neg_right, real_inner_comm (z - x) (g x - g z)]
          ring
      _ = -2 * β * ‖x - z‖ ^ 2 - 2 * (β * h) * ⟪z - x, g x - g z⟫_ℝ := by ring
  linarith [hfejer_mid, hnorm_step, hcross_eq]

end SharedFejerStep

/-! ### Constant-Stepsize Pseudo-Convex IPC (Algorithm 1) -/

section Algorithm1Analysis

private lemma tendsto_grad_norm_of_scaled_sq_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {seq : ℕ → E} {c : ℝ} (hc : 0 < c)
    (htend : Tendsto (fun k ↦ c * ‖g (seq k)‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖g (seq k)‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖g (seq k)‖ ^ 2) atTop (𝓝 0) := by
    have hdiv := htend.div_const c
    simpa only [mul_div_cancel_left₀ _ hc.ne', zero_div] using hdiv
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖g (seq k)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma not_eventually_ge_of_tendsto_zero {r : ℕ → ℝ}
    (htend : Tendsto r atTop (𝓝 0)) :
    ¬ ∃ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ε ≤ r n := by
  rintro ⟨ε, hε, N, hN⟩
  have hle : ε ≤ 0 := ge_of_tendsto htend (eventually_atTop.mpr ⟨N, hN⟩)
  linarith

/-- Single-step Fejér descent inequality for the constant-stepsize pseudo-convex IPC iteration
`alg1Iter g p x0` relative to any stationary point `xStar ∈ stationarySet g`. -/
theorem alg1_fejer_decrease {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} (p : Alg1Params)
    (hpc : Optimization.IsPseudoConvex f g) (hsmooth : TauCeti.HasLipschitzGrad p.L f g)
    (x0 : E) {xStar : E} (hxStar : xStar ∈ stationarySet g) (k : ℕ) :
    ‖alg1Iter g p x0 (k + 1) - xStar‖ ^ 2 ≤
      ‖alg1Iter g p x0 k - xStar‖ ^ 2 -
        alg1Kappa1 p * ‖alg1Iter g p x0 k - alg1Pred g p (alg1Iter g p x0 k)‖ ^ 2 := by
  set x : E := alg1Iter g p x0 k
  have hpm : GameTheory.IsPseudoMonotoneOperatorOn Set.univ g :=
    (isPseudoConvex_iff_grad_pseudoMonotone hsmooth.hasFDerivAt).mp hpc
  have hstep := norm_ipcStep_sub_sq_le hpm p.h_pos.le p.beta_pos.le p.beta_le x
    (mem_stationarySet_iff.mp hxStar)
  have hnext : alg1Iter g p x0 (k + 1) = ipcStep p.h p.beta g x := by
    rw [alg1Iter_succ, alg1Next_def, alg1Pred_def, ipcStep_def]
  have hpred : x - p.h • g x = alg1Pred g p x := (alg1Pred_def g p x).symm
  have hlip : ‖g x - g (alg1Pred g p x)‖ ≤ p.L * ‖x - alg1Pred g p x‖ :=
    hsmooth.lipschitz x (alg1Pred g p x)
  have hlip_sq : ‖g x - g (alg1Pred g p x)‖ ^ 2 ≤ p.L ^ 2 * ‖x - alg1Pred g p x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
    simpa only [mul_pow] using hsq
  have hscale : p.beta ^ 2 * p.h ^ 2 * ‖g x - g (alg1Pred g p x)‖ ^ 2 ≤
      p.beta ^ 2 * p.h ^ 2 * p.L ^ 2 * ‖x - alg1Pred g p x‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlip_sq (mul_nonneg (sq_nonneg p.beta) (sq_nonneg p.h))
    simpa only [mul_assoc] using hmul
  rw [hnext]
  rw [hpred] at hstep
  rw [alg1Kappa1_def]
  linarith

/-- Lower endpoint `(1 - √(1 - h^2 * L^2)) / (h^2 * L^2)` of the admissible adjustment
coefficient interval in the constant-stepsize pseudo-convex IPC method. -/
noncomputable def alg1BetaLower (h L : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - h ^ 2 * L ^ 2)) / (h ^ 2 * L ^ 2)

/-- Definitional formula for `alg1BetaLower`. -/
lemma alg1BetaLower_def (h L : ℝ) :
    alg1BetaLower h L = (1 - Real.sqrt (1 - h ^ 2 * L ^ 2)) / (h ^ 2 * L ^ 2) :=
  rfl

/-- As the stepsize `h → 0+`, the lower bound `alg1BetaLower h L` converges to `1 / 2`. -/
theorem tendsto_alg1BetaLower_half {L : ℝ} (hL : 0 < L) :
    Tendsto (fun h ↦ alg1BetaLower h L) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  let φ : ℝ → ℝ := fun h ↦ 1 / (1 + Real.sqrt (1 - h ^ 2 * L ^ 2))
  have hcont : ContinuousAt φ 0 := by
    have hrad : ContinuousAt (fun h : ℝ ↦ 1 - h ^ 2 * L ^ 2) 0 := by fun_prop
    have hden : 1 + Real.sqrt (1 - (0 : ℝ) ^ 2 * L ^ 2) ≠ 0 := by norm_num
    exact continuousAt_const.div (continuousAt_const.add (hrad.sqrt)) hden
  have hφ_lim : Tendsto φ (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have h0 : φ 0 = 1 / 2 := by simp [φ]; norm_num
    rw [← h0]
    exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  refine hφ_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hL)] with h hh
  have hh_pos : 0 < h := hh.1
  have hL_lt : h * L < 1 := (lt_div_iff₀ hL).mp hh.2
  have hsq_pos : 0 < h ^ 2 * L ^ 2 := mul_pos (sq_pos_of_pos hh_pos) (sq_pos_of_pos hL)
  have hsq_lt : h ^ 2 * L ^ 2 < 1 := by
    rw [show h ^ 2 * L ^ 2 = (h * L) ^ 2 by ring]
    nlinarith [mul_pos hh_pos hL]
  have h1_nn : 0 ≤ 1 - h ^ 2 * L ^ 2 := by linarith
  have hden_pos : 0 < 1 + Real.sqrt (1 - h ^ 2 * L ^ 2) :=
    add_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith))
  have hprod : (1 - Real.sqrt (1 - h ^ 2 * L ^ 2)) * (1 + Real.sqrt (1 - h ^ 2 * L ^ 2)) =
      h ^ 2 * L ^ 2 := by
    have hsq := Real.sq_sqrt h1_nn
    linarith [show (1 - Real.sqrt (1 - h ^ 2 * L ^ 2)) * (1 + Real.sqrt (1 - h ^ 2 * L ^ 2)) =
      1 - Real.sqrt (1 - h ^ 2 * L ^ 2) ^ 2 by ring]
  dsimp only [φ]
  rw [alg1BetaLower_def, div_eq_div_iff hden_pos.ne' hsq_pos.ne', one_mul, hprod]

/-- Identification of the constant-stepsize IPC update `alg1Next g p x` with `ipcStep`. -/
theorem alg1Next_eq_ipcStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E) (p : Alg1Params) (x : E) :
    alg1Next g p x = ipcStep p.h p.beta g x := by
  rw [alg1Next_def, alg1Pred_def, ipcStep_def]

/-- At the limiting parameter `β = 1 / 2`, the explicit trapezoidal prediction-correction update
coincides with `ipcStep h (1 / 2) g x`. -/
theorem alg1Next_half_eq_ipcStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (g : E → E) (x : E) :
    x - (h / 2) • (g x + g (x - h • g x)) = ipcStep h (1 / 2) g x :=
  (ipcStep_half_beta h g x).symm

/-- Norm distance between the `Alg1Params` update `alg1Next g p x` and the `β = 1 / 2` trapezoidal
step `ipcStep p.h (1 / 2) g x`. -/
theorem norm_alg1Next_sub_ipcStep_half {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (p : Alg1Params) (x : E) :
    ‖alg1Next g p x - ipcStep p.h (1 / 2) g x‖ =
      |p.beta - 1 / 2| * p.h * ‖g x - g (alg1Pred g p x)‖ := by
  have hdiff : alg1Next g p x - ipcStep p.h (1 / 2) g x =
      ((p.beta - 1 / 2) * p.h) • (g x - g (alg1Pred g p x)) := by
    rw [alg1Next_def, ipcStep_def, alg1Pred_def]
    module
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg p.h_pos.le]

private lemma alg1_fejer_grad_sq_decrease {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} (p : Alg1Params)
    (hpc : Optimization.IsPseudoConvex f g) (hsmooth : TauCeti.HasLipschitzGrad p.L f g)
    (x0 : E) {xStar : E} (hxStar : xStar ∈ stationarySet g) (k : ℕ) :
    ‖alg1Iter g p x0 (k + 1) - xStar‖ ^ 2 ≤
      ‖alg1Iter g p x0 k - xStar‖ ^ 2 -
        (alg1Kappa1 p * p.h ^ 2) * ‖g (alg1Iter g p x0 k)‖ ^ 2 := by
  have hk := alg1_fejer_decrease p hpc hsmooth x0 hxStar k
  have hnorm : ‖alg1Iter g p x0 k - alg1Pred g p (alg1Iter g p x0 k)‖ ^ 2 =
      p.h ^ 2 * ‖g (alg1Iter g p x0 k)‖ ^ 2 := by
    rw [sub_alg1Pred, norm_smul, Real.norm_of_nonneg p.h_pos.le, mul_pow]
  rw [hnorm] at hk
  linarith

/-- Along `alg1Iter g p x0`, the gradient norm `‖g (alg1Iter g p x0 k)‖` converges to `0`
on any real inner product space (without requiring `ProperSpace E`). -/
theorem alg1_tendsto_grad_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} (p : Alg1Params)
    (hpc : Optimization.IsPseudoConvex f g) (hsmooth : TauCeti.HasLipschitzGrad p.L f g)
    (hne : (stationarySet g).Nonempty) (x0 : E) :
    Tendsto (fun k ↦ ‖g (alg1Iter g p x0 k)‖) atTop (𝓝 0) := by
  obtain ⟨xStar, hxStar⟩ := hne
  have hc_pos : 0 < alg1Kappa1 p * p.h ^ 2 := mul_pos p.kappa1_pos (sq_pos_of_pos p.h_pos)
  have htend := MonotoneEquation.tendsto_zero_of_fejer_decrease
    (fun k ↦ mul_nonneg hc_pos.le (sq_nonneg _))
    (alg1_fejer_grad_sq_decrease p hpc hsmooth x0 hxStar)
  exact tendsto_grad_norm_of_scaled_sq_tendsto_zero hc_pos htend

/-- Finite termination of the constant-stepsize pseudo-convex IPC iteration for any tolerance
`0 < ε` on an arbitrary real inner product space. -/
theorem alg1_finite_termination {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} (p : Alg1Params)
    (hpc : Optimization.IsPseudoConvex f g) (hsmooth : TauCeti.HasLipschitzGrad p.L f g)
    (hne : (stationarySet g).Nonempty) (x0 : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, alg1StoppedAt g p x0 ε k :=
  exists_alg1StoppedAt_of_tendsto (alg1_tendsto_grad_zero p hpc hsmooth hne x0) hε

/-- Global convergence of `alg1Iter g p x0` to a stationary point `xStar ∈ stationarySet g`
in any proper real inner product space under smooth pseudo-convexity. -/
theorem alg1_tendsto_stationary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {f : E → ℝ} {g : E → E} (p : Alg1Params)
    (hpc : Optimization.IsPseudoConvex f g) (hsmooth : TauCeti.HasLipschitzGrad p.L f g)
    (hne : (stationarySet g).Nonempty) (x0 : E) :
    ∃ xStar ∈ stationarySet g, Tendsto (alg1Iter g p x0) atTop (𝓝 xStar) := by
  have hfejer : Metric.IsFejerMonotone (MonotoneEquation.zeroSet g) (alg1Iter g p x0) := by
    rw [Metric.isFejerMonotone_iff]
    intro z hz k
    have hz' : z ∈ stationarySet g := by rwa [stationarySet_eq_zeroSet]
    have hsq := alg1_fejer_decrease p hpc hsmooth x0 hz' k
    have hdiss : 0 ≤ alg1Kappa1 p * ‖alg1Iter g p x0 k - alg1Pred g p (alg1Iter g p x0 k)‖ ^ 2 :=
      mul_nonneg p.kappa1_pos.le (sq_nonneg _)
    have hsq_le : ‖alg1Iter g p x0 (k + 1) - z‖ ^ 2 ≤ ‖alg1Iter g p x0 k - z‖ ^ 2 := by linarith
    simpa only [dist_eq_norm] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
  have hne' : (MonotoneEquation.zeroSet g).Nonempty := by rwa [← stationarySet_eq_zeroSet]
  have hnot := not_eventually_ge_of_tendsto_zero (alg1_tendsto_grad_zero p hpc hsmooth hne x0)
  obtain ⟨xStar, hxStar, htend⟩ := MonotoneEquation.exists_mem_zeroSet_tendsto_of_isFejerMonotone
    hsmooth.continuous_grad hfejer hne' hnot
  exact ⟨xStar, by rwa [stationarySet_eq_zeroSet], htend⟩

/-- Partial-sum bound for squared gradient norms along `alg1Iter g p x0`, valid for every `K : ℕ`
on any real inner product space. -/
theorem alg1_sum_grad_norm_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} (p : Alg1Params)
    (hpc : Optimization.IsPseudoConvex f g) (hsmooth : TauCeti.HasLipschitzGrad p.L f g)
    (x0 : E) {xStar : E} (hxStar : xStar ∈ stationarySet g) (K : ℕ) :
    ∑ k ∈ Finset.range K, ‖g (alg1Iter g p x0 k)‖ ^ 2 ≤
      ‖x0 - xStar‖ ^ 2 / (alg1Kappa1 p * p.h ^ 2) := by
  have hsum := MonotoneEquation.sum_le_norm_sub_sq_sub_of_fejer_decrease
    (alg1_fejer_grad_sq_decrease p hpc hsmooth x0 hxStar) K
  rw [alg1Iter_zero, ← Finset.mul_sum] at hsum
  have hc_pos : 0 < alg1Kappa1 p * p.h ^ 2 := mul_pos p.kappa1_pos (sq_pos_of_pos p.h_pos)
  refine (le_div_iff₀' hc_pos).mpr ?_
  linarith [sq_nonneg ‖alg1Iter g p x0 K - xStar‖]

/-- Ergodic $O(1/K)$ convergence rate for `alg1Iter g p x0` over `0 < K` iterations on any
real inner product space. -/
theorem alg1_ergodic_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} (p : Alg1Params)
    (hpc : Optimization.IsPseudoConvex f g) (hsmooth : TauCeti.HasLipschitzGrad p.L f g)
    (x0 : E) {xStar : E} (hxStar : xStar ∈ stationarySet g) {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖g (alg1Iter g p x0 k)‖ ^ 2 ≤
      ‖x0 - xStar‖ ^ 2 / ((K : ℝ) * alg1Kappa1 p * p.h ^ 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsum := alg1_sum_grad_norm_sq_le p hpc hsmooth x0 hxStar K
  have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hK_pos.le)
  calc (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖g (alg1Iter g p x0 k)‖ ^ 2
      ≤ (1 / (K : ℝ)) * (‖x0 - xStar‖ ^ 2 / (alg1Kappa1 p * p.h ^ 2)) := hmul
    _ = ‖x0 - xStar‖ ^ 2 / ((K : ℝ) * alg1Kappa1 p * p.h ^ 2) := by ring

end Algorithm1Analysis

/-! ### Adaptive-Stepsize Pseudo-Convex IPC (Algorithm 2) -/

section Algorithm2Analysis

/-- Nominal lower stepsize expression `min underlineH (nu * theta / (overlineH * L ^ 2))` for
the adaptive-stepsize IPC method. -/
noncomputable def alg2Hmin (L : ℝ) (p : Alg2Params) : ℝ :=
  min p.underlineH (p.nu * p.theta / (p.overlineH * L ^ 2))

/-- Definitional formula for `alg2Hmin`. -/
lemma alg2Hmin_def (L : ℝ) (p : Alg2Params) :
    alg2Hmin L p = min p.underlineH (p.nu * p.theta / (p.overlineH * L ^ 2)) :=
  rfl

/-- Positivity of `alg2Hmin L p` whenever `0 < L`. -/
theorem alg2Hmin_pos {L : ℝ} (hL : 0 < L) (p : Alg2Params) : 0 < alg2Hmin L p :=
  lt_min p.underlineH_pos
    (div_pos (mul_pos p.nu_pos p.theta_pos) (mul_pos p.overlineH_pos (sq_pos_of_pos hL)))

/-- Repaired unconditional lower stepsize bound
`min underlineH (min (nu * theta / L) (nu * theta / (overlineH * L ^ 2)))` for the adaptive
line search of `alg2H`, valid for every `0 < L`. -/
noncomputable def alg2HminRepaired (L : ℝ) (p : Alg2Params) : ℝ :=
  min p.underlineH (min (p.nu * p.theta / L) (p.nu * p.theta / (p.overlineH * L ^ 2)))

/-- Definitional formula for `alg2HminRepaired`. -/
lemma alg2HminRepaired_def (L : ℝ) (p : Alg2Params) :
    alg2HminRepaired L p =
      min p.underlineH (min (p.nu * p.theta / L) (p.nu * p.theta / (p.overlineH * L ^ 2))) :=
  rfl

/-- Positivity of `alg2HminRepaired L p` whenever `0 < L`. -/
theorem alg2HminRepaired_pos {L : ℝ} (hL : 0 < L) (p : Alg2Params) :
    0 < alg2HminRepaired L p :=
  lt_min p.underlineH_pos
    (lt_min (div_pos (mul_pos p.nu_pos p.theta_pos) hL)
      (div_pos (mul_pos p.nu_pos p.theta_pos) (mul_pos p.overlineH_pos (sq_pos_of_pos hL))))

/-- Agreement of `alg2HminRepaired L p` with `alg2Hmin L p` whenever `1 ≤ p.overlineH * L`. -/
theorem alg2HminRepaired_eq_alg2Hmin_of_one_le {L : ℝ} (hL : 0 < L) (p : Alg2Params)
    (h1oL : 1 ≤ p.overlineH * L) :
    alg2HminRepaired L p = alg2Hmin L p := by
  have hle : p.nu * p.theta / (p.overlineH * L ^ 2) ≤ p.nu * p.theta / L := by
    have hL2 : L ≤ p.overlineH * L ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (mul_nonneg p.nu_pos.le p.theta_pos.le) hL hL2
  rw [alg2HminRepaired_def, alg2Hmin_def, min_eq_right hle]

/-- Unconditional uniform lower bound `alg2HminRepaired L p ≤ alg2H g p x0 k` for any
`L`-Lipschitz gradient field (`0 < L`). -/
theorem alg2_h_ge_hmin_repaired {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → E} {L : ℝ} (hL : 0 < L) (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (p : Alg2Params) (x0 : E) (k : ℕ) :
    alg2HminRepaired L p ≤ alg2H g p x0 k :=
  alg2H_ge_min hL hg p x0 k

/-- Simplified uniform lower bound `alg2Hmin L p ≤ alg2H g p x0 k` under `0 < L` and
`1 ≤ p.overlineH * L`. -/
theorem alg2_h_ge_hmin_of_one_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → E} {L : ℝ} (hL : 0 < L) (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (p : Alg2Params) (x0 : E) (k : ℕ) (h1oL : 1 ≤ p.overlineH * L) :
    alg2Hmin L p ≤ alg2H g p x0 k :=
  alg2H_ge_min_of_one_le hL hg p x0 k h1oL

/-- Finite termination of the adaptive line search at every outer iteration `k` of
`alg2X g p x0` when `g` is `L`-Lipschitz. -/
theorem alg2_lineSearch_terminates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → E} {L : ℝ} (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (p : Alg2Params) (x0 : E) (k : ℕ) :
    ∃ l : ℕ, lineSearchRatio g (alg2X g p x0 k)
      (lineSearchGamma g p.theta (alg2X g p x0 k) (alg2Gamma0 g p x0 k) l) ≤ p.nu :=
  lineSearch_terminates hg p.theta_pos p.theta_lt_one p.nu_pos (alg2X g p x0 k)
    (alg2Gamma0_pos g p x0 k)

/-- Counterexample showing that `alg2Hmin L p ≤ alg2H g p x0 k` can fail when `p.overlineH * L < 1`:
on `ℝ` with `f x = (2 / 5) * x ^ 2`, `g x = (4 / 5) * x`, and `L = 4 / 5`, all standing
smooth pseudo-convex optimization assumptions (`IsPseudoConvexOptProblem`) and `Alg2Params`
constraints hold, yet `alg2H g p 1 0 = 1 / 2 < 75 / 128 = alg2Hmin (4 / 5) p`. -/
theorem alg2H_lt_alg2Hmin_counterexample :
    ∃ (f : ℝ → ℝ) (g : ℝ → ℝ) (p : Alg2Params),
      IsPseudoConvexOptProblem (4 / 5) f g ∧
        p.overlineH * (4 / 5) < 1 ∧
        alg2H g p 1 0 < alg2Hmin (4 / 5) p := by
  let f : ℝ → ℝ := fun x ↦ (2 / 5 : ℝ) * x ^ 2
  let g : ℝ → ℝ := fun x ↦ (4 / 5 : ℝ) * x
  let p : Alg2Params :=
    { mu := 1 / 2
      nu := 3 / 4
      underlineH := 3 / 4
      gamma00 := 1
      overlineH := 1
      theta := 1 / 2
      tau := 2
      beta := 9 / 10
      mu_pos := by norm_num
      mu_lt_nu := by norm_num
      nu_lt_one := by norm_num
      underlineH_pos := by norm_num
      underlineH_lt_one := by norm_num
      one_le_gamma00 := by norm_num
      gamma00_le_overlineH := by norm_num
      theta_pos := by norm_num
      theta_lt_one := by norm_num
      one_lt_tau := by norm_num
      beta_gt := by
        have hsqrt : (1 / 2 : ℝ) < Real.sqrt (1 - (3 / 4 : ℝ) ^ 2) := by
          rw [Real.lt_sqrt (by norm_num)]
          norm_num
        have hnum : 1 - Real.sqrt (1 - (3 / 4 : ℝ) ^ 2) < 1 / 2 := by linarith
        have hdiv : (1 - Real.sqrt (1 - (3 / 4 : ℝ) ^ 2)) / (3 / 4 : ℝ) ^ 2 <
            (1 / 2 : ℝ) / (3 / 4 : ℝ) ^ 2 :=
          div_lt_div_of_pos_right hnum (by norm_num)
        linarith [show (1 / 2 : ℝ) / (3 / 4 : ℝ) ^ 2 = 8 / 9 by norm_num]
      beta_le := by norm_num }
  refine ⟨f, g, p, ?_, by norm_num [p], ?_⟩
  · refine ⟨⟨0, by simp [mem_stationarySet_iff, g]⟩, ?_, ?_⟩
    · rw [Optimization.isPseudoConvex_iff]
      intro x y hxy
      simp only [RCLike.inner_apply, conj_trivial, g] at hxy
      dsimp only [f]
      have hxy' : 0 ≤ x * (y - x) := by linarith
      nlinarith [sq_nonneg (y - x)]
    · refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
      · have hd :=
          ((TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)).hasFDerivAt x).const_smul (4 / 5 : ℝ)
        have hfeq : ((4 / 5 : ℝ) • fun y : ℝ ↦ ‖y‖ ^ 2 / 2) = f := by
          ext y
          simp [f]
          ring
        have hdeq : (4 / 5 : ℝ) • innerSL ℝ (id x) = innerSL ℝ (g x) := by
          ext
          simp [g]
        rwa [hfeq, hdeq] at hd
      · dsimp only [g]
        rw [show (4 / 5 : ℝ) * x - (4 / 5 : ℝ) * y = (4 / 5 : ℝ) * (x - y) by ring,
          norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  · have hlip : ∀ u v : ℝ, ‖g u - g v‖ ≤ (4 / 5 : ℝ) * ‖u - v‖ := fun u v ↦ by
      dsimp only [g]
      rw [show (4 / 5 : ℝ) * u - (4 / 5 : ℝ) * v = (4 / 5 : ℝ) * (u - v) by ring,
        norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    have hr0 : lineSearchRatio g 1 1 = 4 / 5 := by
      rw [lineSearchRatio_def, lineSearchZ_def]
      dsimp only [g]
      norm_num
    have hgamma1 : lineSearchGamma g (1 / 2) 1 1 1 = 1 / 2 := by
      rw [lineSearchGamma_succ, lineSearchGamma_zero, hr0]
      norm_num
    have hh_le : alg2H g p 1 0 ≤ 1 / 2 := by
      rcases alg2H_eq_init_or_succ hlip p 1 0 with ⟨_, hbad⟩ | ⟨l, hl, _⟩
      · simp only [alg2X_zero, alg2Gamma0_zero] at hbad
        change lineSearchRatio g 1 1 ≤ 3 / 4 at hbad
        rw [hr0] at hbad
        norm_num at hbad
      · simp only [alg2X_zero, alg2Gamma0_zero] at hl
        change alg2H g p 1 0 = lineSearchGamma g (1 / 2) 1 1 (l + 1) at hl
        have hant : lineSearchGamma g (1 / 2) 1 1 (l + 1) ≤
            lineSearchGamma g (1 / 2) 1 1 1 :=
          lineSearchGamma_antitone g (by norm_num) (by norm_num) 1 zero_le_one
            (Nat.succ_le_succ (Nat.zero_le l))
        linarith
    have hhmin : alg2Hmin (4 / 5) p = 75 / 128 := by
      rw [alg2Hmin_def]
      dsimp only [p]
      norm_num
    linarith

/-- Single-step Fejér descent inequality for the adaptive-stepsize pseudo-convex IPC iteration
`alg2X g p x0` relative to any stationary point `xStar ∈ stationarySet g`. -/
theorem alg2_fejer_decrease {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E} (hpc : Optimization.IsPseudoConvex f g)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (p : Alg2Params) (x0 : E)
    {xStar : E} (hxStar : xStar ∈ stationarySet g) (k : ℕ) :
    ‖alg2X g p x0 (k + 1) - xStar‖ ^ 2 ≤
      ‖alg2X g p x0 k - xStar‖ ^ 2 -
        alg2Kappa2 p * ‖alg2X g p x0 k - alg2Z g p x0 k‖ ^ 2 := by
  set x : E := alg2X g p x0 k
  set h : ℝ := alg2H g p x0 k
  set z : E := alg2Z g p x0 k
  have hpm : GameTheory.IsPseudoMonotoneOperatorOn Set.univ g :=
    (isPseudoConvex_iff_grad_pseudoMonotone hsmooth.hasFDerivAt).mp hpc
  have hh_pos : 0 < h := alg2H_pos g p x0 k
  have hstep := norm_ipcStep_sub_sq_le hpm hh_pos.le p.beta_pos.le p.beta_le x
    (mem_stationarySet_iff.mp hxStar)
  have hnext : alg2X g p x0 (k + 1) = ipcStep h p.beta g x := by
    rw [alg2X_succ, alg2Z_eq, ipcStep_def]
  have hz_eq : x - h • g x = z := (alg2Z_eq g p x0 k).symm
  have hrat : h * ‖g x - g z‖ ≤ p.nu * ‖x - z‖ := by
    have hmul := alg2H_mul_norm_grad_sub_le hsmooth.lipschitz p x0 k
    change h * ‖g z - g x‖ ≤ p.nu * ‖z - x‖ at hmul
    simpa only [norm_sub_rev (g z) (g x), norm_sub_rev z x] using hmul
  have hrat_sq : h ^ 2 * ‖g x - g z‖ ^ 2 ≤ p.nu ^ 2 * ‖x - z‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hh_pos.le (norm_nonneg _)) hrat 2
    simpa only [mul_pow] using hsq
  have hscale : p.beta ^ 2 * h ^ 2 * ‖g x - g z‖ ^ 2 ≤
      p.beta ^ 2 * p.nu ^ 2 * ‖x - z‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hrat_sq (sq_nonneg p.beta)
    simpa only [mul_assoc] using hmul
  rw [hnext]
  rw [hz_eq] at hstep
  rw [alg2Kappa2_def]
  linarith

private lemma alg2_fejer_grad_sq_decrease {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hpc : Optimization.IsPseudoConvex f g) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (p : Alg2Params) (x0 : E) {xStar : E} (hxStar : xStar ∈ stationarySet g) (k : ℕ) :
    ‖alg2X g p x0 (k + 1) - xStar‖ ^ 2 ≤
      ‖alg2X g p x0 k - xStar‖ ^ 2 -
        (alg2Kappa2 p * alg2HminRepaired L p ^ 2) * ‖g (alg2X g p x0 k)‖ ^ 2 := by
  have hk := alg2_fejer_decrease hpc hsmooth p x0 hxStar k
  have hhmin_pos : 0 < alg2HminRepaired L p := alg2HminRepaired_pos hL p
  have hlower : alg2HminRepaired L p ≤ alg2H g p x0 k :=
    alg2_h_ge_hmin_repaired hL hsmooth.lipschitz p x0 k
  have hlower_sq : alg2HminRepaired L p ^ 2 ≤ alg2H g p x0 k ^ 2 :=
    pow_le_pow_left₀ hhmin_pos.le hlower 2
  have hnorm : ‖alg2X g p x0 k - alg2Z g p x0 k‖ ^ 2 =
      alg2H g p x0 k ^ 2 * ‖g (alg2X g p x0 k)‖ ^ 2 := by
    rw [alg2X_sub_alg2Z, norm_smul, Real.norm_of_nonneg (alg2H_pos g p x0 k).le, mul_pow]
  have hmul : alg2HminRepaired L p ^ 2 * ‖g (alg2X g p x0 k)‖ ^ 2 ≤
      ‖alg2X g p x0 k - alg2Z g p x0 k‖ ^ 2 := by
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right hlower_sq (sq_nonneg _)
  have hscaled := mul_le_mul_of_nonneg_left hmul p.kappa2_pos.le
  linarith

/-- Along `alg2X g p x0`, the gradient norm `‖g (alg2X g p x0 k)‖` converges to `0` on any real
inner product space (without requiring `ProperSpace E`), handling both `L = 0` and `0 < L`. -/
theorem alg2_tendsto_grad_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E} (hpc : Optimization.IsPseudoConvex f g)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hne : (stationarySet g).Nonempty)
    (p : Alg2Params) (x0 : E) :
    Tendsto (fun k ↦ ‖g (alg2X g p x0 k)‖) atTop (𝓝 0) := by
  obtain ⟨xStar, hxStar⟩ := hne
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hL_pos
  · have hzero : ∀ k : ℕ, ‖g (alg2X g p x0 k)‖ = 0 := fun k ↦ by
      have hlip := hsmooth.lipschitz (alg2X g p x0 k) xStar
      rw [← hL0, zero_mul, mem_stationarySet_iff.mp hxStar, sub_zero] at hlip
      exact le_antisymm hlip (norm_nonneg _)
    simp_rw [hzero]
    exact tendsto_const_nhds
  · have hc_pos : 0 < alg2Kappa2 p * alg2HminRepaired L p ^ 2 :=
      mul_pos p.kappa2_pos (sq_pos_of_pos (alg2HminRepaired_pos hL_pos p))
    have htend := MonotoneEquation.tendsto_zero_of_fejer_decrease
      (fun k ↦ mul_nonneg hc_pos.le (sq_nonneg _))
      (alg2_fejer_grad_sq_decrease hL_pos hpc hsmooth p x0 hxStar)
    exact tendsto_grad_norm_of_scaled_sq_tendsto_zero hc_pos htend

/-- Finite termination of the adaptive-stepsize pseudo-convex IPC iteration for any tolerance
`0 < ε` on an arbitrary real inner product space. -/
theorem alg2_finite_termination {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E} (hpc : Optimization.IsPseudoConvex f g)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hne : (stationarySet g).Nonempty)
    (p : Alg2Params) (x0 : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, alg2StoppedAt g p x0 ε k :=
  exists_alg2StoppedAt_of_tendsto (alg2_tendsto_grad_zero hpc hsmooth hne p x0) hε

/-- Global convergence of `alg2X g p x0` to a stationary point `xStar ∈ stationarySet g` in any
proper real inner product space under smooth pseudo-convexity (for all `L ≥ 0`). -/
theorem alg2_tendsto_stationary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (hpc : Optimization.IsPseudoConvex f g) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hne : (stationarySet g).Nonempty) (p : Alg2Params) (x0 : E) :
    ∃ xStar ∈ stationarySet g, Tendsto (alg2X g p x0) atTop (𝓝 xStar) := by
  have hfejer : Metric.IsFejerMonotone (MonotoneEquation.zeroSet g) (alg2X g p x0) := by
    rw [Metric.isFejerMonotone_iff]
    intro z hz k
    have hz' : z ∈ stationarySet g := by rwa [stationarySet_eq_zeroSet]
    have hsq := alg2_fejer_decrease hpc hsmooth p x0 hz' k
    have hdiss : 0 ≤ alg2Kappa2 p * ‖alg2X g p x0 k - alg2Z g p x0 k‖ ^ 2 :=
      mul_nonneg p.kappa2_pos.le (sq_nonneg _)
    have hsq_le : ‖alg2X g p x0 (k + 1) - z‖ ^ 2 ≤ ‖alg2X g p x0 k - z‖ ^ 2 := by linarith
    simpa only [dist_eq_norm] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
  have hne' : (MonotoneEquation.zeroSet g).Nonempty := by rwa [← stationarySet_eq_zeroSet]
  have hnot := not_eventually_ge_of_tendsto_zero (alg2_tendsto_grad_zero hpc hsmooth hne p x0)
  obtain ⟨xStar, hxStar, htend⟩ := MonotoneEquation.exists_mem_zeroSet_tendsto_of_isFejerMonotone
    hsmooth.continuous_grad hfejer hne' hnot
  exact ⟨xStar, by rwa [stationarySet_eq_zeroSet], htend⟩

/-- Partial-sum bound for squared gradient norms along `alg2X g p x0` using `alg2HminRepaired`,
valid for all `0 < L` and all `K : ℕ` on any real inner product space. -/
theorem alg2_sum_grad_norm_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hpc : Optimization.IsPseudoConvex f g) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (p : Alg2Params) (x0 : E) {xStar : E} (hxStar : xStar ∈ stationarySet g) (K : ℕ) :
    ∑ k ∈ Finset.range K, ‖g (alg2X g p x0 k)‖ ^ 2 ≤
      ‖x0 - xStar‖ ^ 2 / (alg2Kappa2 p * alg2HminRepaired L p ^ 2) := by
  have hsum := MonotoneEquation.sum_le_norm_sub_sq_sub_of_fejer_decrease
    (alg2_fejer_grad_sq_decrease hL hpc hsmooth p x0 hxStar) K
  rw [alg2X_zero, ← Finset.mul_sum] at hsum
  have hc_pos : 0 < alg2Kappa2 p * alg2HminRepaired L p ^ 2 :=
    mul_pos p.kappa2_pos (sq_pos_of_pos (alg2HminRepaired_pos hL p))
  refine (le_div_iff₀' hc_pos).mpr ?_
  linarith [sq_nonneg ‖alg2X g p x0 K - xStar‖]

/-- Unconditional ergodic $O(1/K)$ convergence rate for `alg2X g p x0` over `0 < K` iterations
and `0 < L`, using `alg2HminRepaired L p`. -/
theorem alg2_ergodic_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hpc : Optimization.IsPseudoConvex f g) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (p : Alg2Params) (x0 : E) {xStar : E} (hxStar : xStar ∈ stationarySet g)
    {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖g (alg2X g p x0 k)‖ ^ 2 ≤
      ‖x0 - xStar‖ ^ 2 / ((K : ℝ) * alg2Kappa2 p * alg2HminRepaired L p ^ 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsum := alg2_sum_grad_norm_sq_le hL hpc hsmooth p x0 hxStar K
  have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hK_pos.le)
  calc (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖g (alg2X g p x0 k)‖ ^ 2
      ≤ (1 / (K : ℝ)) * (‖x0 - xStar‖ ^ 2 / (alg2Kappa2 p * alg2HminRepaired L p ^ 2)) := hmul
    _ = ‖x0 - xStar‖ ^ 2 / ((K : ℝ) * alg2Kappa2 p * alg2HminRepaired L p ^ 2) := by ring

/-- Ergodic $O(1/K)$ convergence rate for `alg2X g p x0` using the simplified nominal lower
stepsize `alg2Hmin L p` under the additional condition `1 ≤ p.overlineH * L`. -/
theorem alg2_ergodic_rate_of_one_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hpc : Optimization.IsPseudoConvex f g) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (p : Alg2Params) (x0 : E) {xStar : E} (hxStar : xStar ∈ stationarySet g)
    (h1oL : 1 ≤ p.overlineH * L) {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖g (alg2X g p x0 k)‖ ^ 2 ≤
      ‖x0 - xStar‖ ^ 2 / ((K : ℝ) * alg2Kappa2 p * alg2Hmin L p ^ 2) := by
  rw [← alg2HminRepaired_eq_alg2Hmin_of_one_le hL p h1oL]
  exact alg2_ergodic_rate hL hpc hsmooth p x0 hxStar hK

end Algorithm2Analysis

end Papers.arxiv_2512_04575
