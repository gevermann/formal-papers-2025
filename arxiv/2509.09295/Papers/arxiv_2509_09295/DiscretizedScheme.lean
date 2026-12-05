module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kansei Ushiyama, "A $\sqrt{2}$-accelerated
   FISTA for composite strongly convex problems", arXiv:2509.09295,
   https://arxiv.org/abs/2509.09295. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09295.ItemOde
public import Papers.arxiv_2509_09295.ParameterSchedule
public import Papers.arxiv_2509_09295.WeakDiscreteGradient

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Implicit Discretized ITEM Scheme, SR2 Strongly Convex FISTA, and Discrete Lyapunov Theory

This module formalizes the implicit weak-discrete-gradient discretization of the ITEM ODE, its
exact equivalence to the explicit SR2 strongly convex FISTA algorithm (Algorithm 1), the discrete
Lyapunov energy and its one-step decrease (Lemmas 4 and 5), adaptive smoothness step selection, and
the singular limit $L_g = \mu_g$ as $A_1 \to \infty$ (Appendix A) from Kansei Ushiyama,
*A $\sqrt{2}$-accelerated FISTA for composite strongly convex problems* (`arXiv:2509.09295`),
proved under standard Lean axioms.

## Main declarations

* **Implicit discretized ITEM scheme and norm-square cancellation (`Papers.arxiv_2509_09295`)**:
  `IsItemSchemeStep`, `isItemSchemeStep_def`, `isItemSchemeStep_iff`,
  `IsItemSchemeStep.v_next_eq_x_next_of_zero`, `IsItemSchemeStep.z_curr_eq_v_curr_of_zero`,
  `IsItemSchemeStep.x_next_sub_x_curr_eq`, `IsItemSchemeStep.v_next_sub_x_next_eq`,
  `isItemSchemeStep_sinh_sq_div_iff`, `isItemSchemeStep_itemSinhSqDiv_of_pos_iff`,
  `v_next_sub_v_curr_eq_smul_sub`, `IsItemSchemeStep.v_next_sub_v_curr_eq`,
  `lemma5_norm_sq_cancel`, `lemma5_sinh_sq_cancel`.
* **Explicit SR2 strongly convex FISTA and equivalence to the scheme**:
  `sr2ExtrapolateZ`, `sr2ExtrapolateZ_def`, `sr2ExtrapolateZ_of_eq_zero`,
  `sr2ProxCenterY`, `sr2ProxCenterY_def`, `sr2StepWithSeq`, `sr2StepWithSeq_def`,
  `sr2FistaState`, `sr2FistaState_def`, `sr2FistaState_zero`, `sr2FistaState_succ`,
  `sr2FistaX`, `sr2FistaX_def`, `sr2FistaX_zero`, `sr2FistaX_succ`,
  `sr2FistaV`, `sr2FistaV_def`, `sr2FistaV_zero`, `sr2FistaV_succ`,
  `sr2FistaState_eq_pair`, `sr2StepWithSeq_sr2WeightSeq_zero_snd`,
  `sr2FistaV_one_eq_sr2FistaX_one`, `isItemSchemeStep_iff_eq_sr2StepWithSeq`,
  `isItemSchemeStep_sr2StepWithSeq_of_isAdmissibleStepSeq`,
  `isItemSchemeStep_sr2Fista`, `apply_sr2FistaX_succ_ne_top`.
* **Discrete Lyapunov energy, monotonicity, and Bregman/velocity bounds**:
  `itemDiscreteLyapunov`, `itemDiscreteLyapunov_def`, `itemDiscreteLyapunov_zero_weight`,
  `itemDiscreteLyapunov_erealCompositeObj`, `itemDiscreteLyapunov_sinh_cosh`,
  `itemDiscreteLyapunov_le_of_isWeakDiscreteGradient`,
  `toReal_sub_half_norm_sq_nonneg_of_isMinOn`, `apply_succ_ne_top_of_isItemSchemeStep_seq`,
  `antitone_itemDiscreteLyapunov_seq`, `bregman_excess_le_div_of_isItemSchemeStep_seq`,
  `bregman_excess_le_sinh_sq_of_isItemSchemeStep_seq`,
  `norm_v_sub_sq_le_div_of_isItemSchemeStep_seq`,
  `norm_v_sub_sq_le_cosh_sq_of_isItemSchemeStep_seq`,
  `antitone_itemDiscreteLyapunov_sr2Fista`, `bregman_excess_sr2FistaX_le`,
  `norm_sr2FistaV_sub_sq_le`.
* **Adaptive smoothness and nonsmooth quadratic upper-bound counterexample**:
  `itemDiscreteLyapunov_le_of_local_smoothness`, `not_exists_quad_upper_bound_norm`.
* **Equal smoothness and strong convexity ($L_g = \mu_g$, $A_1 \to \infty$)**:
  `exists_eq_quad_of_lipschitz_eq_strongConvex`, `IsLimitItemSchemeStep`,
  `isLimitItemSchemeStep_def`, `isLimitItemSchemeStep_iff`,
  `isMinOn_of_isLimitItemSchemeStep`, `sr2FirstStepSeq`, `sr2FirstStepSeq_def`,
  `sr2FirstStepSeq_zero`, `sr2FirstStepSeq_succ`,
  `tendsto_sr2FirstStep_proxCenter_and_step`,
  `isLimitItemSchemeStep_and_isMinOn_proximalMap_inv`.

## Source correspondence

Anchored to `main.tex`:

* `\label{ITEMscheme}`, `\label{ITEMSchemeabb}` (lines 605–621, 734–746):
  `IsItemSchemeStep`, `isItemSchemeStep_def`,
  `isItemSchemeStep_iff`, `IsItemSchemeStep.v_next_eq_x_next_of_zero`,
  `IsItemSchemeStep.x_next_sub_x_curr_eq`,
  `isItemSchemeStep_sinh_sq_div_iff`,
  `isItemSchemeStep_itemSinhSqDiv_of_pos_iff`,
  `v_next_sub_v_curr_eq_smul_sub`.
* `\label{lem:betas}`, `\label{lemma5}` (lines 798–824):
  `lemma5_norm_sq_cancel`, `lemma5_sinh_sq_cancel`.
* `\label{alg}`, `\label{line:9}` (lines 670–700):
  `sr2ExtrapolateZ`, `sr2ProxCenterY`, `sr2StepWithSeq`,
  `sr2FistaState`, `sr2FistaX`, `sr2FistaV`,
  `sr2FistaV_one_eq_sr2FistaX_one`,
  `isItemSchemeStep_iff_eq_sr2StepWithSeq`,
  `isItemSchemeStep_sr2Fista`.
* `\label{sec:convergence}`,
  `\label{thm:convergence}` (lines 701–841):
  `itemDiscreteLyapunov`, `itemDiscreteLyapunov_sinh_cosh`,
  `itemDiscreteLyapunov_le_of_isWeakDiscreteGradient`,
  `antitone_itemDiscreteLyapunov_seq`,
  `bregman_excess_le_div_of_isItemSchemeStep_seq`,
  `bregman_excess_le_sinh_sq_of_isItemSchemeStep_seq`,
  `norm_v_sub_sq_le_div_of_isItemSchemeStep_seq`,
  `norm_v_sub_sq_le_cosh_sq_of_isItemSchemeStep_seq`,
  `antitone_itemDiscreteLyapunov_sr2Fista`,
  `bregman_excess_sr2FistaX_le`, `norm_sr2FistaV_sub_sq_le`.
* `\label{sec:remarks}` (lines 929–970):
  `itemDiscreteLyapunov_le_of_local_smoothness`,
  `not_exists_quad_upper_bound_norm`.
* `\label{app:Lmu}`, `\label{t1infty}` (lines 1038–1055):
  `exists_eq_quad_of_lipschitz_eq_strongConvex`,
  `IsLimitItemSchemeStep`, `isMinOn_of_isLimitItemSchemeStep`,
  `tendsto_sr2FirstStep_proxCenter_and_step`,
  `isLimitItemSchemeStep_and_isMinOn_proximalMap_inv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Set
open scoped NNReal Gradient Topology

namespace Papers.arxiv_2509_09295

/-! ### 1. Implicit Discretized ITEM Scheme and Norm-Square Cancellation -/

section SchemeModule

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Single-step predicate for the implicit weak-discrete-gradient ITEM discretization with
component convexity parameters `(μ_g, μ_h)` and weight transition `a_curr → a_next`:
* `(a_next - a_curr) • (v_next - x_next) = a_curr • (x_next - x_curr)` (which reduces at
  `a_curr = 0`, `a_next ≠ 0` to `v_next = x_next`),
* `z_curr - x_curr = ((a_next - a_curr) / a_next) • (v_curr - x_curr)`,
* `∃ u ∈ wdg x_next z_curr`,
  `v_next - v_curr = ((a_next - a_curr) / (2 * (1 + (μ_g + μ_h) * a_curr))) •
    (μ_g • z_curr + μ_h • x_next - (μ_g + μ_h) • v_next - u)`. -/
def IsItemSchemeStep (μ_g μ_h : ℝ) (wdg : H → H → Set H) (a_curr a_next : ℝ)
    (x_curr v_curr z_curr x_next v_next : H) : Prop :=
  (a_next - a_curr) • (v_next - x_next) = a_curr • (x_next - x_curr) ∧
    z_curr - x_curr = ((a_next - a_curr) / a_next) • (v_curr - x_curr) ∧
    ∃ u ∈ wdg x_next z_curr,
      v_next - v_curr =
        ((a_next - a_curr) / (2 * (1 + (μ_g + μ_h) * a_curr))) •
          (μ_g • z_curr + μ_h • x_next - (μ_g + μ_h) • v_next - u)

theorem isItemSchemeStep_def (μ_g μ_h : ℝ) (wdg : H → H → Set H) (a_curr a_next : ℝ)
    (x_curr v_curr z_curr x_next v_next : H) :
    IsItemSchemeStep μ_g μ_h wdg a_curr a_next x_curr v_curr z_curr x_next v_next ↔
      (a_next - a_curr) • (v_next - x_next) = a_curr • (x_next - x_curr) ∧
        z_curr - x_curr = ((a_next - a_curr) / a_next) • (v_curr - x_curr) ∧
        ∃ u ∈ wdg x_next z_curr,
          v_next - v_curr =
            ((a_next - a_curr) / (2 * (1 + (μ_g + μ_h) * a_curr))) •
              (μ_g • z_curr + μ_h • x_next - (μ_g + μ_h) • v_next - u) := Iff.rfl

@[simp, grind =]
theorem isItemSchemeStep_iff {μ_g μ_h : ℝ} {wdg : H → H → Set H} {a_curr a_next : ℝ}
    {x_curr v_curr z_curr x_next v_next : H} :
    IsItemSchemeStep μ_g μ_h wdg a_curr a_next x_curr v_curr z_curr x_next v_next ↔
      (a_next - a_curr) • (v_next - x_next) = a_curr • (x_next - x_curr) ∧
        z_curr - x_curr = ((a_next - a_curr) / a_next) • (v_curr - x_curr) ∧
        ∃ u ∈ wdg x_next z_curr,
          v_next - v_curr =
            ((a_next - a_curr) / (2 * (1 + (μ_g + μ_h) * a_curr))) •
              (μ_g • z_curr + μ_h • x_next - (μ_g + μ_h) • v_next - u) := Iff.rfl

namespace IsItemSchemeStep

/-- First coupling identity `(a_next - a_curr) • (v_next - x_next) = a_curr • (x_next - x_curr)`. -/
theorem smul_v_sub_x_eq {μ_g μ_h : ℝ} {wdg : H → H → Set H} {a_curr a_next : ℝ}
    {x_curr v_curr z_curr x_next v_next : H}
    (h : IsItemSchemeStep μ_g μ_h wdg a_curr a_next x_curr v_curr z_curr x_next v_next) :
    (a_next - a_curr) • (v_next - x_next) = a_curr • (x_next - x_curr) := h.1

/-- Extrapolation identity `z_curr - x_curr = ((a_next - a_curr) / a_next) • (v_curr - x_curr)`. -/
theorem z_sub_x_eq {μ_g μ_h : ℝ} {wdg : H → H → Set H} {a_curr a_next : ℝ}
    {x_curr v_curr z_curr x_next v_next : H}
    (h : IsItemSchemeStep μ_g μ_h wdg a_curr a_next x_curr v_curr z_curr x_next v_next) :
    z_curr - x_curr = ((a_next - a_curr) / a_next) • (v_curr - x_curr) := h.2.1

/-- Implicit velocity update witness in `wdg x_next z_curr`. -/
theorem exists_mem_wdg {μ_g μ_h : ℝ} {wdg : H → H → Set H} {a_curr a_next : ℝ}
    {x_curr v_curr z_curr x_next v_next : H}
    (h : IsItemSchemeStep μ_g μ_h wdg a_curr a_next x_curr v_curr z_curr x_next v_next) :
    ∃ u ∈ wdg x_next z_curr,
      v_next - v_curr =
        ((a_next - a_curr) / (2 * (1 + (μ_g + μ_h) * a_curr))) •
          (μ_g • z_curr + μ_h • x_next - (μ_g + μ_h) • v_next - u) := h.2.2

/-- At `a_curr = 0` with `a_next ≠ 0`, the first scheme equation gives `v_next = x_next`. -/
theorem v_next_eq_x_next_of_zero {μ_g μ_h : ℝ} {wdg : H → H → Set H} {a_next : ℝ}
    {x_curr v_curr z_curr x_next v_next : H}
    (h : IsItemSchemeStep μ_g μ_h wdg 0 a_next x_curr v_curr z_curr x_next v_next)
    (ha_next : a_next ≠ 0) : v_next = x_next := by
  have h1 := h.smul_v_sub_x_eq
  rw [sub_zero, zero_smul, smul_eq_zero] at h1
  exact sub_eq_zero.1 (h1.resolve_left ha_next)

/-- At `a_curr = 0` with `a_next ≠ 0`, the extrapolation point satisfies `z_curr = v_curr`. -/
theorem z_curr_eq_v_curr_of_zero {μ_g μ_h : ℝ} {wdg : H → H → Set H} {a_next : ℝ}
    {x_curr v_curr z_curr x_next v_next : H}
    (h : IsItemSchemeStep μ_g μ_h wdg 0 a_next x_curr v_curr z_curr x_next v_next)
    (ha_next : a_next ≠ 0) : z_curr = v_curr := by
  have hz := h.z_sub_x_eq
  rw [sub_zero, div_self ha_next, one_smul] at hz
  exact sub_left_inj.1 hz

/-- When `a_curr ≠ 0`, `x_next - x_curr = ((a_next - a_curr) / a_curr) • (v_next - x_next)`. -/
theorem x_next_sub_x_curr_eq {μ_g μ_h : ℝ} {wdg : H → H → Set H} {a_curr a_next : ℝ}
    {x_curr v_curr z_curr x_next v_next : H}
    (h : IsItemSchemeStep μ_g μ_h wdg a_curr a_next x_curr v_curr z_curr x_next v_next)
    (ha_curr : a_curr ≠ 0) :
    x_next - x_curr = ((a_next - a_curr) / a_curr) • (v_next - x_next) := by
  have h1 := congrArg (fun w : H ↦ a_curr⁻¹ • w) h.smul_v_sub_x_eq.symm
  rwa [inv_smul_smul₀ ha_curr, smul_smul, inv_mul_eq_div] at h1

/-- When `a_next - a_curr ≠ 0`,
`v_next - x_next = (a_curr / (a_next - a_curr)) • (x_next - x_curr)`. -/
theorem v_next_sub_x_next_eq {μ_g μ_h : ℝ} {wdg : H → H → Set H} {a_curr a_next : ℝ}
    {x_curr v_curr z_curr x_next v_next : H}
    (h : IsItemSchemeStep μ_g μ_h wdg a_curr a_next x_curr v_curr z_curr x_next v_next)
    (hsub : a_next - a_curr ≠ 0) :
    v_next - x_next = (a_curr / (a_next - a_curr)) • (x_next - x_curr) := by
  have h1 := congrArg (fun w : H ↦ (a_next - a_curr)⁻¹ • w) h.smul_v_sub_x_eq
  rwa [inv_smul_smul₀ hsub, smul_smul, inv_mul_eq_div] at h1

end IsItemSchemeStep

/-- Velocity-increment identity eliminating `v_curr` and `x_curr`: if
`(a_next - a_curr) • (v_next - x_next) = a_curr • (x_next - x_curr)` and
`z_curr - x_curr = ((a_next - a_curr) / a_next) • (v_curr - x_curr)` with `a_next ≠ 0` and
`a_next - a_curr ≠ 0`, then `v_next - v_curr = (a_next / (a_next - a_curr)) • (x_next - z_curr)`. -/
theorem v_next_sub_v_curr_eq_smul_sub {a_curr a_next : ℝ} {x_curr v_curr z_curr x_next v_next : H}
    (hx : (a_next - a_curr) • (v_next - x_next) = a_curr • (x_next - x_curr))
    (hz : z_curr - x_curr = ((a_next - a_curr) / a_next) • (v_curr - x_curr))
    (ha_next : a_next ≠ 0) (hsub : a_next - a_curr ≠ 0) :
    v_next - v_curr = (a_next / (a_next - a_curr)) • (x_next - z_curr) := by
  have hz' : (a_next - a_curr) • (v_curr - x_curr) = a_next • (z_curr - x_curr) := by
    have hmul := congrArg (fun w : H ↦ a_next • w) hz.symm
    rwa [smul_smul, mul_div_cancel₀ _ ha_next] at hmul
  have hcomb : (a_next - a_curr) • (v_next - v_curr) = a_next • (x_next - z_curr) := by
    have hsplit : v_next - v_curr = (v_next - x_next) + (x_next - x_curr) - (v_curr - x_curr) := by
      abel
    rw [hsplit, smul_sub, smul_add, hx, hz']
    module
  have hinv := congrArg (fun w : H ↦ (a_next - a_curr)⁻¹ • w) hcomb
  rwa [inv_smul_smul₀ hsub, smul_smul, inv_mul_eq_div] at hinv

/-- Velocity-increment identity along any `IsItemSchemeStep` with `a_next ≠ 0` and
`a_next - a_curr ≠ 0`. -/
theorem IsItemSchemeStep.v_next_sub_v_curr_eq {μ_g μ_h : ℝ} {wdg : H → H → Set H}
    {a_curr a_next : ℝ} {x_curr v_curr z_curr x_next v_next : H}
    (h : IsItemSchemeStep μ_g μ_h wdg a_curr a_next x_curr v_curr z_curr x_next v_next)
    (ha_next : a_next ≠ 0) (hsub : a_next - a_curr ≠ 0) :
    v_next - v_curr = (a_next / (a_next - a_curr)) • (x_next - z_curr) :=
  v_next_sub_v_curr_eq_smul_sub h.smul_v_sub_x_eq h.z_sub_x_eq ha_next hsub

/-- Hyperbolic time characterization of `IsItemSchemeStep` for `0 < μ_g + μ_h` and nonzero times
`t_curr ≠ 0`, `t_next ≠ 0`, matching the hyperbolic discretized ITEM scheme verbatim. -/
theorem isItemSchemeStep_sinh_sq_div_iff {μ_g μ_h t_curr t_next : ℝ} {wdg : H → H → Set H}
    {x_curr v_curr z_curr x_next v_next : H}
    (hμ : 0 < μ_g + μ_h) (ht_curr : t_curr ≠ 0) (ht_next : t_next ≠ 0) :
    IsItemSchemeStep μ_g μ_h wdg
        (Real.sinh (Real.sqrt (μ_g + μ_h) * t_curr) ^ 2 / (μ_g + μ_h))
        (Real.sinh (Real.sqrt (μ_g + μ_h) * t_next) ^ 2 / (μ_g + μ_h))
        x_curr v_curr z_curr x_next v_next ↔
      x_next - x_curr =
          ((Real.sinh (Real.sqrt (μ_g + μ_h) * t_next) ^ 2 -
              Real.sinh (Real.sqrt (μ_g + μ_h) * t_curr) ^ 2) /
            Real.sinh (Real.sqrt (μ_g + μ_h) * t_curr) ^ 2) • (v_next - x_next) ∧
        z_curr - x_curr =
          ((Real.sinh (Real.sqrt (μ_g + μ_h) * t_next) ^ 2 -
              Real.sinh (Real.sqrt (μ_g + μ_h) * t_curr) ^ 2) /
            Real.sinh (Real.sqrt (μ_g + μ_h) * t_next) ^ 2) • (v_curr - x_curr) ∧
        ∃ u ∈ wdg x_next z_curr,
          v_next - v_curr =
            ((Real.cosh (Real.sqrt (μ_g + μ_h) * t_next) ^ 2 -
                Real.cosh (Real.sqrt (μ_g + μ_h) * t_curr) ^ 2) /
              (2 * (μ_g + μ_h) * Real.cosh (Real.sqrt (μ_g + μ_h) * t_curr) ^ 2)) •
              (μ_g • z_curr + μ_h • x_next - (μ_g + μ_h) • v_next - u) := by
  set μ := μ_g + μ_h
  set s_curr := Real.sinh (Real.sqrt μ * t_curr) ^ 2
  set s_next := Real.sinh (Real.sqrt μ * t_next) ^ 2
  set c_curr := Real.cosh (Real.sqrt μ * t_curr) ^ 2
  set c_next := Real.cosh (Real.sqrt μ * t_next) ^ 2
  have hsq_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  have hs_curr_ne : s_curr ≠ 0 :=
    pow_ne_zero 2 (Real.sinh_ne_zero.2 (mul_ne_zero hsq_ne ht_curr))
  have hs_next_ne : s_next ≠ 0 :=
    pow_ne_zero 2 (Real.sinh_ne_zero.2 (mul_ne_zero hsq_ne ht_next))
  have ha_curr_ne : s_curr / μ ≠ 0 := div_ne_zero hs_curr_ne hμ.ne'
  have hrat_z : (s_next / μ - s_curr / μ) / (s_next / μ) = (s_next - s_curr) / s_next := by
    field_simp [hμ.ne', hs_next_ne]
  have hc_curr_eq : 1 + μ * (s_curr / μ) = c_curr := by
    rw [mul_div_cancel₀ _ hμ.ne']; linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt μ * t_curr)]
  have hc_diff : s_next - s_curr = c_next - c_curr := by
    linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt μ * t_curr),
      Real.cosh_sq_sub_sinh_sq (Real.sqrt μ * t_next)]
  have hrat_v : (s_next / μ - s_curr / μ) / (2 * (1 + μ * (s_curr / μ))) =
      (c_next - c_curr) / (2 * μ * c_curr) := by
    rw [hc_curr_eq, ← sub_div, hc_diff]
    field_simp [hμ.ne', (sq_pos_of_pos (Real.cosh_pos (Real.sqrt μ * t_curr))).ne']
  have hrat_x : (s_next / μ - s_curr / μ) / (s_curr / μ) = (s_next - s_curr) / s_curr := by
    field_simp [hμ.ne', hs_curr_ne]
  have hfirst_iff :
      (s_next / μ - s_curr / μ) • (v_next - x_next) = (s_curr / μ) • (x_next - x_curr) ↔
        x_next - x_curr = ((s_next - s_curr) / s_curr) • (v_next - x_next) := by
    rw [← hrat_x]
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ by rw [h1, smul_smul, mul_div_cancel₀ _ ha_curr_ne]⟩
    have h2 := congrArg (fun w : H ↦ (s_curr / μ)⁻¹ • w) h1.symm
    rwa [inv_smul_smul₀ ha_curr_ne, smul_smul, inv_mul_eq_div] at h2
  rw [isItemSchemeStep_iff, hfirst_iff, hrat_z, hrat_v]

/-- Hyperbolic time characterization of `IsItemSchemeStep` written in terms of
`itemSinhSqDiv` for `0 < μ_g + μ_h` and nonzero times `t_curr ≠ 0`, `t_next ≠ 0`. -/
theorem isItemSchemeStep_itemSinhSqDiv_of_pos_iff {μ_g μ_h t_curr t_next : ℝ}
    {wdg : H → H → Set H} {x_curr v_curr z_curr x_next v_next : H}
    (hμ : 0 < μ_g + μ_h) (ht_curr : t_curr ≠ 0) (ht_next : t_next ≠ 0) :
    IsItemSchemeStep μ_g μ_h wdg
        (itemSinhSqDiv (μ_g + μ_h) t_curr) (itemSinhSqDiv (μ_g + μ_h) t_next)
        x_curr v_curr z_curr x_next v_next ↔
      x_next - x_curr =
          ((Real.sinh (Real.sqrt (μ_g + μ_h) * t_next) ^ 2 -
              Real.sinh (Real.sqrt (μ_g + μ_h) * t_curr) ^ 2) /
            Real.sinh (Real.sqrt (μ_g + μ_h) * t_curr) ^ 2) • (v_next - x_next) ∧
        z_curr - x_curr =
          ((Real.sinh (Real.sqrt (μ_g + μ_h) * t_next) ^ 2 -
              Real.sinh (Real.sqrt (μ_g + μ_h) * t_curr) ^ 2) /
            Real.sinh (Real.sqrt (μ_g + μ_h) * t_next) ^ 2) • (v_curr - x_curr) ∧
        ∃ u ∈ wdg x_next z_curr,
          v_next - v_curr =
            ((Real.cosh (Real.sqrt (μ_g + μ_h) * t_next) ^ 2 -
                Real.cosh (Real.sqrt (μ_g + μ_h) * t_curr) ^ 2) /
              (2 * (μ_g + μ_h) * Real.cosh (Real.sqrt (μ_g + μ_h) * t_curr) ^ 2)) •
              (μ_g • z_curr + μ_h • x_next - (μ_g + μ_h) • v_next - u) := by
  rw [itemSinhSqDiv_of_pos hμ t_curr, itemSinhSqDiv_of_pos hμ t_next]
  exact isItemSchemeStep_sinh_sq_div_iff hμ ht_curr ht_next

/-- Auxiliary extrapolation step `z_k = x_k + ((A_{k+1} - A_k) / A_{k+1}) • (v_k - x_k)`,
parameterized by an arbitrary step sequence `A : ℕ → ℝ`. -/
def sr2ExtrapolateZ (A : ℕ → ℝ) (k : ℕ) (x v : H) : H :=
  x + ((A (k + 1) - A k) / A (k + 1)) • (v - x)

theorem sr2ExtrapolateZ_def (A : ℕ → ℝ) (k : ℕ) (x v : H) :
    sr2ExtrapolateZ A k x v = x + ((A (k + 1) - A k) / A (k + 1)) • (v - x) :=
  rfl

/-- At `A k = 0` and `A (k + 1) ≠ 0`, `sr2ExtrapolateZ A k x v = v`. -/
theorem sr2ExtrapolateZ_of_eq_zero {A : ℕ → ℝ} {k : ℕ} (hAk : A k = 0) (hAk1 : A (k + 1) ≠ 0)
    (x v : H) :
    sr2ExtrapolateZ A k x v = v := by
  rw [sr2ExtrapolateZ_def, hAk, sub_zero, div_self hAk1, one_smul, add_sub_cancel]

end SchemeModule

section NormSqCancel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Weight-parameterized norm-square cancellation identity.** Whenever
`(a_next - a_curr) • (v_next - x_next) = a_curr • (x_next - x_curr)` and `a_next - a_curr ≠ 0`,
for any auxiliary vector `z_curr : H`,
`((a_next - a_curr) / 2) * (‖v_next - x_next‖ ^ 2 - ‖v_next - z_curr‖ ^ 2) +
  (a_curr / 2) * (-‖z_curr - x_curr‖ ^ 2 + ‖x_next - x_curr‖ ^ 2) =
  -(a_next / 2) * ‖x_next - z_curr‖ ^ 2`. -/
theorem lemma5_norm_sq_cancel {a_curr a_next : ℝ} {x_curr z_curr x_next v_next : H}
    (hx : (a_next - a_curr) • (v_next - x_next) = a_curr • (x_next - x_curr))
    (hsub : a_next - a_curr ≠ 0) :
    ((a_next - a_curr) / 2) * (‖v_next - x_next‖ ^ 2 - ‖v_next - z_curr‖ ^ 2) +
        (a_curr / 2) * (-‖z_curr - x_curr‖ ^ 2 + ‖x_next - x_curr‖ ^ 2) =
      -(a_next / 2) * ‖x_next - z_curr‖ ^ 2 := by
  set d := a_next - a_curr
  set u₁ := x_next - x_curr
  set u₂ := x_next - z_curr
  have hd_vx : d ^ 2 * ‖v_next - x_next‖ ^ 2 = a_curr ^ 2 * ‖u₁‖ ^ 2 := by
    calc d ^ 2 * ‖v_next - x_next‖ ^ 2
        = ‖d • (v_next - x_next)‖ ^ 2 := by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      _ = ‖a_curr • u₁‖ ^ 2 := by rw [hx]
      _ = a_curr ^ 2 * ‖u₁‖ ^ 2 := by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hd_vz_vec : d • (v_next - z_curr) = a_curr • u₁ + d • u₂ := by
    have hvz : v_next - z_curr = (v_next - x_next) + u₂ := by dsimp [u₂]; abel
    rw [hvz, smul_add, hx]
  have hd_vz : d ^ 2 * ‖v_next - z_curr‖ ^ 2 =
      a_curr ^ 2 * ‖u₁‖ ^ 2 + 2 * a_curr * d * ⟪u₁, u₂⟫_ℝ + d ^ 2 * ‖u₂‖ ^ 2 := by
    calc d ^ 2 * ‖v_next - z_curr‖ ^ 2
        = ‖d • (v_next - z_curr)‖ ^ 2 := by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      _ = ‖a_curr • u₁ + d • u₂‖ ^ 2 := by rw [hd_vz_vec]
      _ = _ := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
        ring
  have hzx : ‖z_curr - x_curr‖ ^ 2 = ‖u₁‖ ^ 2 - 2 * ⟪u₁, u₂⟫_ℝ + ‖u₂‖ ^ 2 := by
    have hdiff : z_curr - x_curr = u₁ - u₂ := by dsimp [u₁, u₂]; abel
    rw [hdiff, norm_sub_sq_real]
  have h2d_ne : 2 * d ≠ 0 := mul_ne_zero two_ne_zero hsub
  apply mul_left_cancel₀ h2d_ne
  have hlhs : 2 * d * (((d / 2) * (‖v_next - x_next‖ ^ 2 - ‖v_next - z_curr‖ ^ 2)) +
      (a_curr / 2) * (-‖z_curr - x_curr‖ ^ 2 + ‖u₁‖ ^ 2)) =
      d ^ 2 * ‖v_next - x_next‖ ^ 2 - d ^ 2 * ‖v_next - z_curr‖ ^ 2 +
        a_curr * d * (-‖z_curr - x_curr‖ ^ 2 + ‖u₁‖ ^ 2) := by ring
  rw [hlhs, hd_vx, hd_vz, hzx]
  dsimp [d]
  ring

/-- **Hyperbolic `sinh^2` norm-square cancellation identity.** With `s_curr = sinh(√μ t_curr)^2`
and `s_next = sinh(√μ t_next)^2`, if `s_curr ≠ 0`, `s_next ≠ s_curr`, and
`x_next - x_curr = ((s_next - s_curr) / s_curr) • (v_next - x_next)`, then
`((s_next - s_curr) / 2) * (‖v_next - x_next‖ ^ 2 - ‖v_next - z_curr‖ ^ 2) +
  (s_curr / 2) * (-‖z_curr - x_curr‖ ^ 2 + ‖x_next - x_curr‖ ^ 2) =
  -(s_next / 2) * ‖x_next - z_curr‖ ^ 2`. -/
theorem lemma5_sinh_sq_cancel {μ t_curr t_next : ℝ} {x_curr z_curr x_next v_next : H}
    (hs_curr : Real.sinh (Real.sqrt μ * t_curr) ^ 2 ≠ 0)
    (hs_ne : Real.sinh (Real.sqrt μ * t_next) ^ 2 ≠ Real.sinh (Real.sqrt μ * t_curr) ^ 2)
    (hx : x_next - x_curr =
      ((Real.sinh (Real.sqrt μ * t_next) ^ 2 - Real.sinh (Real.sqrt μ * t_curr) ^ 2) /
        Real.sinh (Real.sqrt μ * t_curr) ^ 2) • (v_next - x_next)) :
    ((Real.sinh (Real.sqrt μ * t_next) ^ 2 - Real.sinh (Real.sqrt μ * t_curr) ^ 2) / 2) *
        (‖v_next - x_next‖ ^ 2 - ‖v_next - z_curr‖ ^ 2) +
      (Real.sinh (Real.sqrt μ * t_curr) ^ 2 / 2) *
        (-‖z_curr - x_curr‖ ^ 2 + ‖x_next - x_curr‖ ^ 2) =
      -(Real.sinh (Real.sqrt μ * t_next) ^ 2 / 2) * ‖x_next - z_curr‖ ^ 2 := by
  have hx_smul :
      (Real.sinh (Real.sqrt μ * t_next) ^ 2 - Real.sinh (Real.sqrt μ * t_curr) ^ 2) •
        (v_next - x_next) =
      Real.sinh (Real.sqrt μ * t_curr) ^ 2 • (x_next - x_curr) := by
    rw [hx, smul_smul, mul_div_cancel₀ _ hs_curr]
  exact lemma5_norm_sq_cancel hx_smul (sub_ne_zero.2 hs_ne)

end NormSqCancel

/-! ### 2. Explicit SR2 Strongly Convex FISTA and Scheme Equivalence -/

section AlgorithmOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Proximal center `y_{k+1}` of SR2 strongly convex FISTA parameterized by an arbitrary step
sequence `A : ℕ → ℝ`. -/
def sr2ProxCenterY (g : H → ℝ) (μ_g μ_h : ℝ) (A : ℕ → ℝ) (k : ℕ) (x v z : H) : H :=
  (sr2CoeffB μ_g μ_h A k)⁻¹ •
    ((A k / (A (k + 1) - A k) +
        (μ_g + μ_h) * A k / (2 * (1 + (μ_g + μ_h) * A k))) • x +
      v +
      ((A (k + 1) - A k) / (2 * (1 + (μ_g + μ_h) * A k))) • (μ_g • z - ∇ g z))

theorem sr2ProxCenterY_def (g : H → ℝ) (μ_g μ_h : ℝ) (A : ℕ → ℝ) (k : ℕ) (x v z : H) :
    sr2ProxCenterY g μ_g μ_h A k x v z =
      (sr2CoeffB μ_g μ_h A k)⁻¹ •
        ((A k / (A (k + 1) - A k) +
            (μ_g + μ_h) * A k / (2 * (1 + (μ_g + μ_h) * A k))) • x +
          v +
          ((A (k + 1) - A k) / (2 * (1 + (μ_g + μ_h) * A k))) • (μ_g • z - ∇ g z)) := rfl

/-- Single explicit SR2 FISTA iteration `(x_k, v_k) ↦ (x_{k+1}, v_{k+1})` parameterized by an
arbitrary step sequence `A : ℕ → ℝ`. -/
def sr2StepWithSeq (g : H → ℝ) (h : H → EReal) (μ_g μ_h : ℝ) (A : ℕ → ℝ) (k : ℕ)
    (xv : H × H) : H × H :=
  let z := sr2ExtrapolateZ A k xv.1 xv.2
  let y := sr2ProxCenterY g μ_g μ_h A k xv.1 xv.2 z
  let x_next := TauCeti.proximalMap h (Real.toNNReal (sr2ProxStep μ_g μ_h A k)) y
  let v_next := x_next + (A k / (A (k + 1) - A k)) • (x_next - xv.1)
  (x_next, v_next)

theorem sr2StepWithSeq_def (g : H → ℝ) (h : H → EReal) (μ_g μ_h : ℝ) (A : ℕ → ℝ) (k : ℕ)
    (xv : H × H) :
    sr2StepWithSeq g h μ_g μ_h A k xv =
      let z := sr2ExtrapolateZ A k xv.1 xv.2
      let y := sr2ProxCenterY g μ_g μ_h A k xv.1 xv.2 z
      let x_next := TauCeti.proximalMap h (Real.toNNReal (sr2ProxStep μ_g μ_h A k)) y
      let v_next := x_next + (A k / (A (k + 1) - A k)) • (x_next - xv.1)
      (x_next, v_next) := rfl

/-- State-velocity sequence `(x_k, v_k)` generated by SR2 strongly convex FISTA initialized at
`(x₀, x₀)` with canonical weight schedule `sr2WeightSeq L_g μ_g μ_h`. -/
def sr2FistaState (g : H → ℝ) (h : H → EReal) (L_g μ_g μ_h : ℝ) (x₀ : H) : ℕ → H × H
  | 0 => (x₀, x₀)
  | k + 1 =>
    sr2StepWithSeq g h μ_g μ_h (sr2WeightSeq L_g μ_g μ_h) k
      (sr2FistaState g h L_g μ_g μ_h x₀ k)

theorem sr2FistaState_def (g : H → ℝ) (h : H → EReal) (L_g μ_g μ_h : ℝ) (x₀ : H) :
    ∀ k : ℕ, sr2FistaState g h L_g μ_g μ_h x₀ k =
      match k with
      | 0 => (x₀, x₀)
      | k + 1 =>
        sr2StepWithSeq g h μ_g μ_h (sr2WeightSeq L_g μ_g μ_h) k
          (sr2FistaState g h L_g μ_g μ_h x₀ k)
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =]
theorem sr2FistaState_zero (g : H → ℝ) (h : H → EReal) (L_g μ_g μ_h : ℝ) (x₀ : H) :
    sr2FistaState g h L_g μ_g μ_h x₀ 0 = (x₀, x₀) := rfl

@[simp, grind =]
theorem sr2FistaState_succ (g : H → ℝ) (h : H → EReal) (L_g μ_g μ_h : ℝ) (x₀ : H) (k : ℕ) :
    sr2FistaState g h L_g μ_g μ_h x₀ (k + 1) =
      sr2StepWithSeq g h μ_g μ_h (sr2WeightSeq L_g μ_g μ_h) k
        (sr2FistaState g h L_g μ_g μ_h x₀ k) := rfl

/-- Primal iterate sequence `x_k` of SR2 strongly convex FISTA. -/
def sr2FistaX (g : H → ℝ) (h : H → EReal) (L_g μ_g μ_h : ℝ) (x₀ : H) (k : ℕ) : H :=
  (sr2FistaState g h L_g μ_g μ_h x₀ k).1

theorem sr2FistaX_def (g : H → ℝ) (h : H → EReal) (L_g μ_g μ_h : ℝ) (x₀ : H) (k : ℕ) :
    sr2FistaX g h L_g μ_g μ_h x₀ k = (sr2FistaState g h L_g μ_g μ_h x₀ k).1 := rfl

@[simp, grind =]
theorem sr2FistaX_zero (g : H → ℝ) (h : H → EReal) (L_g μ_g μ_h : ℝ) (x₀ : H) :
    sr2FistaX g h L_g μ_g μ_h x₀ 0 = x₀ := rfl

/-- Auxiliary velocity sequence `v_k` of SR2 strongly convex FISTA. -/
def sr2FistaV (g : H → ℝ) (h : H → EReal) (L_g μ_g μ_h : ℝ) (x₀ : H) (k : ℕ) : H :=
  (sr2FistaState g h L_g μ_g μ_h x₀ k).2

theorem sr2FistaV_def (g : H → ℝ) (h : H → EReal) (L_g μ_g μ_h : ℝ) (x₀ : H) (k : ℕ) :
    sr2FistaV g h L_g μ_g μ_h x₀ k = (sr2FistaState g h L_g μ_g μ_h x₀ k).2 := rfl

@[simp, grind =]
theorem sr2FistaV_zero (g : H → ℝ) (h : H → EReal) (L_g μ_g μ_h : ℝ) (x₀ : H) :
    sr2FistaV g h L_g μ_g μ_h x₀ 0 = x₀ := rfl

/-- Pair reconstruction `(sr2FistaX ... k, sr2FistaV ... k) = sr2FistaState ... k`. -/
theorem sr2FistaState_eq_pair (g : H → ℝ) (h : H → EReal) (L_g μ_g μ_h : ℝ) (x₀ : H) (k : ℕ) :
    (sr2FistaX g h L_g μ_g μ_h x₀ k, sr2FistaV g h L_g μ_g μ_h x₀ k) =
      sr2FistaState g h L_g μ_g μ_h x₀ k := rfl

@[simp, grind =]
theorem sr2FistaX_succ (g : H → ℝ) (h : H → EReal) (L_g μ_g μ_h : ℝ) (x₀ : H) (k : ℕ) :
    sr2FistaX g h L_g μ_g μ_h x₀ (k + 1) =
      (sr2StepWithSeq g h μ_g μ_h (sr2WeightSeq L_g μ_g μ_h) k
        (sr2FistaX g h L_g μ_g μ_h x₀ k, sr2FistaV g h L_g μ_g μ_h x₀ k)).1 := rfl

@[simp, grind =]
theorem sr2FistaV_succ (g : H → ℝ) (h : H → EReal) (L_g μ_g μ_h : ℝ) (x₀ : H) (k : ℕ) :
    sr2FistaV g h L_g μ_g μ_h x₀ (k + 1) =
      (sr2StepWithSeq g h μ_g μ_h (sr2WeightSeq L_g μ_g μ_h) k
        (sr2FistaX g h L_g μ_g μ_h x₀ k, sr2FistaV g h L_g μ_g μ_h x₀ k)).2 := rfl

@[simp, grind =]
theorem sr2StepWithSeq_sr2WeightSeq_zero_snd
    (g : H → ℝ) (h : H → EReal) (L_g μ_g μ_h : ℝ) (xv : H × H) :
    (sr2StepWithSeq g h μ_g μ_h (sr2WeightSeq L_g μ_g μ_h) 0 xv).2 =
      (sr2StepWithSeq g h μ_g μ_h (sr2WeightSeq L_g μ_g μ_h) 0 xv).1 := by
  rw [sr2StepWithSeq_def]; simp

/-- At the first iteration `k = 1`, `sr2FistaV ... 1 = sr2FistaX ... 1` since `A 0 = 0`. -/
theorem sr2FistaV_one_eq_sr2FistaX_one (g : H → ℝ) (h : H → EReal) (L_g μ_g μ_h : ℝ) (x₀ : H) :
    sr2FistaV g h L_g μ_g μ_h x₀ 1 = sr2FistaX g h L_g μ_g μ_h x₀ 1 := by
  simp

/-- **Exact equivalence between the implicit discretized ITEM scheme and the explicit forward-
backward step `sr2StepWithSeq`.** Under properness, lower semicontinuity, and `μ_h`-geodesic
convexity of `h` with `0 ≤ μ_g + μ_h`, `0 ≤ A k`, `A k < A (k + 1)`, and
`0 < sr2CoeffB μ_g μ_h A k`, the implicit weak-discrete-gradient step holds iff `z_curr` is given
by `sr2ExtrapolateZ` and `(x_next, v_next)` equals
`sr2StepWithSeq g h μ_g μ_h A k (x_curr, v_curr)`. -/
theorem isItemSchemeStep_iff_eq_sr2StepWithSeq
    {g : H → ℝ} {h : H → EReal} {μ_g μ_h : ℝ} {A : ℕ → ℝ} {k : ℕ}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hμ : 0 ≤ μ_g + μ_h)
    (hAk : 0 ≤ A k) (hAk_lt : A k < A (k + 1)) (hB : 0 < sr2CoeffB μ_g μ_h A k)
    {x_curr v_curr z_curr x_next v_next : H} :
    IsItemSchemeStep μ_g μ_h (compositeWdg g h) (A k) (A (k + 1))
        x_curr v_curr z_curr x_next v_next ↔
      z_curr = sr2ExtrapolateZ A k x_curr v_curr ∧
        (x_next, v_next) = sr2StepWithSeq g h μ_g μ_h A k (x_curr, v_curr) := by
  set d := A (k + 1) - A k
  set μ := μ_g + μ_h
  set c := 2 * (1 + μ * A k)
  set B := sr2CoeffB μ_g μ_h A k
  set η := sr2ProxStep μ_g μ_h A k
  have hd_pos : 0 < d := sub_pos.2 hAk_lt
  have hAk1_pos : 0 < A (k + 1) := lt_of_le_of_lt hAk hAk_lt
  have hc_pos : 0 < c := by dsimp [c, μ]; positivity
  have hη_pos : 0 < η := by
    rw [show η = d / (c * B) from sr2ProxStep_def μ_g μ_h A k]
    positivity
  have hstrong : 0 < 1 + η * μ_h := by
    have hpos_div : 0 < μ_h * η + 1 := by
      rw [show η = sr2ProxStep μ_g μ_h A k from rfl,
        one_add_mul_sr2ProxStep_eq_div hAk hAk_lt hμ hB.ne']
      exact div_pos (by positivity) (by positivity)
    linarith
  have hv_iff :
      d • (v_next - x_next) = A k • (x_next - x_curr) ↔
        v_next = x_next + (A k / d) • (x_next - x_curr) := by
    refine ⟨fun hv ↦ ?_, fun hv ↦ by
      rw [hv, add_sub_cancel_left, smul_smul, mul_div_cancel₀ _ hd_pos.ne']⟩
    have h1 := congrArg (fun w : H ↦ d⁻¹ • w) hv
    rwa [inv_smul_smul₀ hd_pos.ne', smul_smul, inv_mul_eq_div, sub_eq_iff_eq_add'] at h1
  have hz_iff :
      z_curr - x_curr = (d / A (k + 1)) • (v_curr - x_curr) ↔
        z_curr = sr2ExtrapolateZ A k x_curr v_curr := by
    rw [sr2ExtrapolateZ_def, sub_eq_iff_eq_add']
  have hB_def : B = A (k + 1) / d + (μ_g * A (k + 1) + μ_h * A k) / c :=
    sr2CoeffB_def μ_g μ_h A k
  have hη_eq : B⁻¹ * (d / c) = η := by
    rw [show η = d / (c * B) from sr2ProxStep_def μ_g μ_h A k]; field_simp [hc_pos.ne', hB.ne']
  have hvec_equiv : ∀ (w : H),
      v_next = x_next + (A k / d) • (x_next - x_curr) →
        (v_next - v_curr = (d / c) •
            (μ_g • z_curr + μ_h • x_next - μ • v_next - (∇ g z_curr + w)) ↔
          x_next = sr2ProxCenterY g μ_g μ_h A k x_curr v_curr z_curr - η • w) := by
    intro w hv_eq
    have hv_lin : v_next = (A (k + 1) / d) • x_next - (A k / d) • x_curr := by
      have hcoef : (1 : ℝ) + A k / d = A (k + 1) / d := by dsimp [d]; field_simp [hd_pos.ne']; ring
      rw [hv_eq, smul_sub, ← hcoef, add_smul, one_smul]; abel
    have hrhs_lin :
        (d / c) • (μ_g • z_curr + μ_h • x_next - μ • v_next - (∇ g z_curr + w)) =
          (d / c) • (μ_g • z_curr - ∇ g z_curr) - (d / c) • w -
            ((μ_g * A (k + 1) + μ_h * A k) / c) • x_next + (μ * A k / c) • x_curr := by
      have hc1 : (d / c) * (μ_h - μ * (A (k + 1) / d)) = -((μ_g * A (k + 1) + μ_h * A k) / c) := by
        dsimp [d, μ]; field_simp [hd_pos.ne', hc_pos.ne']; ring
      have hc2 : (d / c) * (μ * (A k / d)) = μ * A k / c := by field_simp [hd_pos.ne', hc_pos.ne']
      have hcomb_in :
          μ_g • z_curr + μ_h • x_next -
              μ • ((A (k + 1) / d) • x_next - (A k / d) • x_curr) - (∇ g z_curr + w) =
            (μ_g • z_curr - ∇ g z_curr) - w +
              (μ_h - μ * (A (k + 1) / d)) • x_next + (μ * (A k / d)) • x_curr := by module
      rw [hv_lin, hcomb_in, smul_add, smul_add, smul_sub, smul_smul, smul_smul, hc1, hc2, neg_smul]
      abel
    rw [hrhs_lin, hv_lin]
    set rhs_y := (A k / d + μ * A k / c) • x_curr + v_curr + (d / c) • (μ_g • z_curr - ∇ g z_curr)
    have hrew :
        ((A (k + 1) / d) • x_next - (A k / d) • x_curr - v_curr) -
          ((d / c) • (μ_g • z_curr - ∇ g z_curr) - (d / c) • w -
            ((μ_g * A (k + 1) + μ_h * A k) / c) • x_next + (μ * A k / c) • x_curr) =
        B • x_next - (rhs_y - (d / c) • w) := by rw [hB_def, add_smul]; dsimp [rhs_y]; module
    rw [← sub_eq_zero, hrew, sub_eq_zero, sr2ProxCenterY_def]
    refine ⟨fun hBx ↦ ?_, fun hx_eq ↦ ?_⟩
    · have hinv := congrArg (fun u : H ↦ B⁻¹ • u) hBx
      rwa [inv_smul_smul₀ hB.ne', smul_sub, smul_smul, hη_eq] at hinv
    · have hmul := congrArg (fun u : H ↦ B • u) hx_eq
      rwa [smul_sub, smul_inv_smul₀ hB.ne', ← hη_eq, ← smul_smul, smul_inv_smul₀ hB.ne'] at hmul
  rw [isItemSchemeStep_iff, hv_iff, hz_iff, sr2StepWithSeq_def, Prod.mk.injEq]
  constructor
  · rintro ⟨hv_eq, rfl, u, hu, hv_step⟩
    obtain ⟨w, hw, rfl⟩ := mem_compositeWdg_iff_exists.1 hu
    have hx_prox : x_next =
        TauCeti.proximalMap h (Real.toNNReal η)
          (sr2ProxCenterY g μ_g μ_h A k x_curr v_curr (sr2ExtrapolateZ A k x_curr v_curr)) :=
      (eq_proximalMap_iff_mem_innerFrechetSubdiff hh hlsc hgc hη_pos hstrong).1
        ⟨w, hw, (hvec_equiv w hv_eq).1 hv_step⟩
    subst hx_prox
    exact ⟨rfl, rfl, hv_eq⟩
  · rintro ⟨rfl, rfl, hv_eq⟩
    obtain ⟨w, hw, hx_step⟩ :=
      (eq_proximalMap_iff_mem_innerFrechetSubdiff hh hlsc hgc hη_pos hstrong).2 rfl
    refine ⟨hv_eq, rfl, ∇ g (sr2ExtrapolateZ A k x_curr v_curr) + w,
      mem_compositeWdg_iff_exists.2 ⟨w, hw, rfl⟩, (hvec_equiv w hv_eq).2 hx_step⟩

/-- Every step of `sr2StepWithSeq` along an admissible step sequence `IsAdmissibleStepSeq` with
`0 < L_g` and `0 ≤ μ_g + μ_h` satisfies `IsItemSchemeStep` and lands inside `dom(h)`. -/
theorem isItemSchemeStep_sr2StepWithSeq_of_isAdmissibleStepSeq
    {g : H → ℝ} {h : H → EReal} {L_g μ_g μ_h : ℝ} {A : ℕ → ℝ}
    (hL : 0 < L_g) (hμ : 0 ≤ μ_g + μ_h) (hA : IsAdmissibleStepSeq L_g μ_g μ_h A)
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (k : ℕ) (x_curr v_curr : H) :
    let xv_next := sr2StepWithSeq g h μ_g μ_h A k (x_curr, v_curr)
    IsItemSchemeStep μ_g μ_h (compositeWdg g h) (A k) (A (k + 1))
        x_curr v_curr (sr2ExtrapolateZ A k x_curr v_curr) xv_next.1 xv_next.2 ∧
      h xv_next.1 ≠ ⊤ := by
  intro xv_next
  have hB : 0 < sr2CoeffB μ_g μ_h A k := sr2CoeffB_pos_of_isAdmissibleStepSeq hL hμ hA k
  have hη : 0 < sr2ProxStep μ_g μ_h A k := sr2ProxStep_pos_of_isAdmissibleStepSeq hL hμ hA k
  have hstrong : 0 < 1 + sr2ProxStep μ_g μ_h A k * μ_h := by
    linarith [one_add_mul_sr2ProxStep_pos_of_isAdmissibleStepSeq hL hμ hA k]
  have hstep : IsItemSchemeStep μ_g μ_h (compositeWdg g h) (A k) (A (k + 1))
      x_curr v_curr (sr2ExtrapolateZ A k x_curr v_curr) xv_next.1 xv_next.2 :=
    (isItemSchemeStep_iff_eq_sr2StepWithSeq hh hlsc hgc hμ (hA.nonneg k)
      (hA.strictMono (Nat.lt_succ_self k)) hB).2 ⟨rfl, Prod.eta xv_next⟩
  have hdom : h xv_next.1 ≠ ⊤ := by
    dsimp only [xv_next]
    rw [sr2StepWithSeq_def]
    exact apply_proximalMap_ne_top_of_geodesicallyConvex hh hlsc hgc hη hstrong _
  exact ⟨hstep, hdom⟩

/-- The SR2 strongly convex FISTA iterates `(sr2FistaX, sr2FistaV)` satisfy `IsItemSchemeStep` at
every iteration `k : ℕ`, and `h (sr2FistaX g h L_g μ_g μ_h x₀ (k + 1)) ≠ ⊤` for all `k : ℕ` (for
any initial point `x₀ : H`, even outside `dom(h)`). -/
theorem isItemSchemeStep_sr2Fista
    {g : H → ℝ} {h : H → EReal} {L_g μ_g μ_h : ℝ}
    (hL : 0 < L_g) (hμL : μ_g < L_g) (hμ : 0 ≤ μ_g + μ_h)
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (x₀ : H) (k : ℕ) :
    IsItemSchemeStep μ_g μ_h (compositeWdg g h)
        (sr2WeightSeq L_g μ_g μ_h k) (sr2WeightSeq L_g μ_g μ_h (k + 1))
        (sr2FistaX g h L_g μ_g μ_h x₀ k) (sr2FistaV g h L_g μ_g μ_h x₀ k)
        (sr2ExtrapolateZ (sr2WeightSeq L_g μ_g μ_h) k
          (sr2FistaX g h L_g μ_g μ_h x₀ k) (sr2FistaV g h L_g μ_g μ_h x₀ k))
        (sr2FistaX g h L_g μ_g μ_h x₀ (k + 1)) (sr2FistaV g h L_g μ_g μ_h x₀ (k + 1)) ∧
      h (sr2FistaX g h L_g μ_g μ_h x₀ (k + 1)) ≠ ⊤ := by
  have hadm := isAdmissibleStepSeq_sr2WeightSeq hμL hμ
  simpa only [sr2FistaX_succ, sr2FistaV_succ] using
    isItemSchemeStep_sr2StepWithSeq_of_isAdmissibleStepSeq hL hμ hadm hh hlsc hgc k
      (sr2FistaX g h L_g μ_g μ_h x₀ k) (sr2FistaV g h L_g μ_g μ_h x₀ k)

/-- Every post-initial iterate `sr2FistaX g h L_g μ_g μ_h x₀ (k + 1)` lies in the effective domain
of `h`. -/
theorem apply_sr2FistaX_succ_ne_top
    {g : H → ℝ} {h : H → EReal} {L_g μ_g μ_h : ℝ}
    (hL : 0 < L_g) (hμL : μ_g < L_g) (hμ : 0 ≤ μ_g + μ_h)
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (x₀ : H) (k : ℕ) :
    h (sr2FistaX g h L_g μ_g μ_h x₀ (k + 1)) ≠ ⊤ :=
  (isItemSchemeStep_sr2Fista hL hμL hμ hh hlsc hgc x₀ k).2

end AlgorithmOne

/-! ### 3. Discrete Lyapunov Energy, Monotonicity, and Convergence Bounds -/

section DiscreteLyapunovDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- Discrete-time Lyapunov energy associated with weight `a : ℝ`, primal iterate `x : H`, and
velocity iterate `v : H` relative to a reference point `xStar : H`:
`a * ((f x).toReal - (f xStar).toReal - μ / 2 * ‖x - xStar‖ ^ 2) + (1 + μ * a) * ‖v - xStar‖ ^ 2`.
-/
def itemDiscreteLyapunov (f : H → EReal) (μ : ℝ) (xStar : H) (a : ℝ) (x v : H) : ℝ :=
  a * ((f x).toReal - (f xStar).toReal - μ / 2 * ‖x - xStar‖ ^ 2) +
    (1 + μ * a) * ‖v - xStar‖ ^ 2

theorem itemDiscreteLyapunov_def (f : H → EReal) (μ : ℝ) (xStar : H) (a : ℝ) (x v : H) :
    itemDiscreteLyapunov f μ xStar a x v =
      a * ((f x).toReal - (f xStar).toReal - μ / 2 * ‖x - xStar‖ ^ 2) +
        (1 + μ * a) * ‖v - xStar‖ ^ 2 := rfl

@[simp, grind =]
theorem itemDiscreteLyapunov_zero_weight (f : H → EReal) (μ : ℝ) (xStar x v : H) :
    itemDiscreteLyapunov f μ xStar 0 x v = ‖v - xStar‖ ^ 2 := by
  simp [itemDiscreteLyapunov_def]

/-- Evaluation of `itemDiscreteLyapunov` on `erealCompositeObj g h` via `compositeObj g h` when
both `x` and `xStar` lie in `dom(h)` and `h` avoids `⊥`. -/
theorem itemDiscreteLyapunov_erealCompositeObj {g : H → ℝ} {h : H → EReal} {μ : ℝ}
    {xStar x : H} (hh_bot : ∀ w, h w ≠ ⊥) (hx : h x ≠ ⊤) (hxStar : h xStar ≠ ⊤)
    (a : ℝ) (v : H) :
    itemDiscreteLyapunov (TauCeti.erealCompositeObj g h) μ xStar a x v =
      a * (TauCeti.compositeObj g h x - TauCeti.compositeObj g h xStar -
        μ / 2 * ‖x - xStar‖ ^ 2) + (1 + μ * a) * ‖v - xStar‖ ^ 2 := by
  rw [itemDiscreteLyapunov_def, toReal_erealCompositeObj (hh_bot x) hx,
    toReal_erealCompositeObj (hh_bot xStar) hxStar]

/-- Hyperbolic form of `itemDiscreteLyapunov` when `0 < μ` and `a = itemSinhSqDiv μ t`, matching
the discrete-time hyperbolic Lyapunov energy with prefactors `sinh^2(√μ t) / μ` and `cosh^2(√μ t)`.
-/
theorem itemDiscreteLyapunov_sinh_cosh (f : H → EReal) {μ : ℝ} (hμ : 0 < μ) (xStar : H)
    (t : ℝ) (x v : H) :
    itemDiscreteLyapunov f μ xStar (itemSinhSqDiv μ t) x v =
      Real.sinh (Real.sqrt μ * t) ^ 2 / μ *
          ((f x).toReal - (f xStar).toReal - μ / 2 * ‖x - xStar‖ ^ 2) +
        Real.cosh (Real.sqrt μ * t) ^ 2 * ‖v - xStar‖ ^ 2 := by
  rw [itemDiscreteLyapunov_def, one_add_mul_itemSinhSqDiv hμ.le t, itemSinhSqDiv_of_pos hμ t]

end DiscreteLyapunovDefs

section DiscreteLyapunovDecrease

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_sub_sq_sub_norm_sub_sq (p q r : H) :
    ‖p - r‖ ^ 2 - ‖q - r‖ ^ 2 = 2 * ⟪p - r, p - q⟫_ℝ - ‖p - q‖ ^ 2 := by
  have hsplit : q - r = (p - r) - (p - q) := by abel
  rw [hsplit, norm_sub_sq_real (p - r) (p - q)]
  ring

private lemma lyapunov_inner_rearrange (β γ : ℝ) (x_next v_next z_curr xStar u : H) :
    -((β + γ) / 2) * ‖x_next - xStar‖ ^ 2 +
        ⟪u - (β + γ) • (x_next - xStar), v_next - x_next⟫_ℝ +
        (β + γ) * ‖v_next - xStar‖ ^ 2 +
        ⟪v_next - xStar, β • z_curr + γ • x_next - (β + γ) • v_next - u⟫_ℝ =
      -⟪u, x_next - xStar⟫_ℝ + β / 2 * ‖z_curr - xStar‖ ^ 2 + γ / 2 * ‖x_next - xStar‖ ^ 2 +
        β / 2 * (‖v_next - x_next‖ ^ 2 - ‖v_next - z_curr‖ ^ 2) := by
  set X := x_next - xStar
  set V := v_next - xStar
  set Z := z_curr - xStar
  have hvx : v_next - x_next = V - X := by dsimp [V, X]; abel
  have hvz : v_next - z_curr = V - Z := by dsimp [V, Z]; abel
  have hrhs_vec :
      β • z_curr + γ • x_next - (β + γ) • v_next - u = β • Z + γ • X - (β + γ) • V - u := by
    dsimp [X, V, Z]; module
  rw [hvx, hvz, hrhs_vec]
  change -((β + γ) / 2) * ‖X‖ ^ 2 + ⟪u - (β + γ) • X, V - X⟫_ℝ + (β + γ) * ‖V‖ ^ 2 +
      ⟪V, β • Z + γ • X - (β + γ) • V - u⟫_ℝ =
    -⟪u, X⟫_ℝ + β / 2 * ‖Z‖ ^ 2 + γ / 2 * ‖X‖ ^ 2 + β / 2 * (‖V - X‖ ^ 2 - ‖V - Z‖ ^ 2)
  rw [inner_sub_left, inner_sub_right u V X, inner_sub_right ((β + γ) • X) V X,
    real_inner_smul_left, real_inner_smul_left]
  rw [inner_sub_right V _ u, inner_sub_right V _ ((β + γ) • V), inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
  rw [norm_sub_sq_real V X, norm_sub_sq_real V Z]
  rw [real_inner_self_eq_norm_sq X, real_inner_self_eq_norm_sq V]
  rw [real_inner_comm X V, real_inner_comm V u]
  ring

private lemma itemDiscreteLyapunov_le_of_pointwise_wdg
    {f : H → EReal} {α β γ : ℝ} {xStar : H}
    {a_curr a_next : ℝ} {x_curr v_curr z_curr x_next v_next u : H}
    (hμ : 0 ≤ β + γ) (ha_curr : 0 ≤ a_curr) (ha_lt : a_curr < a_next)
    (hadm : (α - β) * (a_next - a_curr) ^ 2 - 2 * (1 + (β + γ) * a_curr) * a_next ≤ 0)
    (hx : (a_next - a_curr) • (v_next - x_next) = a_curr • (x_next - x_curr))
    (hz : z_curr - x_curr = ((a_next - a_curr) / a_next) • (v_curr - x_curr))
    (hv : v_next - v_curr =
      ((a_next - a_curr) / (2 * (1 + (β + γ) * a_curr))) •
        (β • z_curr + γ • x_next - (β + γ) • v_next - u))
    (hconv_star :
      (f x_next).toReal - (f xStar).toReal - ⟪u, x_next - xStar⟫_ℝ +
          β / 2 * ‖z_curr - xStar‖ ^ 2 + γ / 2 * ‖x_next - xStar‖ ^ 2 ≤
        α / 2 * ‖x_next - z_curr‖ ^ 2)
    (hchain_scaled :
      a_curr * ((f x_next).toReal - (f x_curr).toReal) ≤
        a_curr * (⟪u, x_next - x_curr⟫_ℝ + α / 2 * ‖x_next - z_curr‖ ^ 2 -
          β / 2 * ‖z_curr - x_curr‖ ^ 2 - γ / 2 * ‖x_next - x_curr‖ ^ 2)) :
    itemDiscreteLyapunov f (β + γ) xStar a_next x_next v_next ≤
      itemDiscreteLyapunov f (β + γ) xStar a_curr x_curr v_curr := by
  set μ := β + γ
  set d := a_next - a_curr
  set c := 1 + μ * a_curr
  have hd_pos : 0 < d := sub_pos.2 ha_lt
  have ha_next_pos : 0 < a_next := lt_of_le_of_lt ha_curr ha_lt
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hdiff_E :
      itemDiscreteLyapunov f μ xStar a_next x_next v_next -
        itemDiscreteLyapunov f μ xStar a_curr x_curr v_curr =
      d * ((f x_next).toReal - (f xStar).toReal - μ / 2 * ‖x_next - xStar‖ ^ 2) +
        a_curr * ((f x_next).toReal - (f x_curr).toReal) -
        a_curr * (μ / 2) * (‖x_next - xStar‖ ^ 2 - ‖x_curr - xStar‖ ^ 2) +
        μ * d * ‖v_next - xStar‖ ^ 2 +
        c * (‖v_next - xStar‖ ^ 2 - ‖v_curr - xStar‖ ^ 2) := by
    rw [itemDiscreteLyapunov_def, itemDiscreteLyapunov_def]
    dsimp [d, c]
    ring
  have hx_norm := norm_sub_sq_sub_norm_sub_sq x_next x_curr xStar
  have hv_norm := norm_sub_sq_sub_norm_sub_sq v_next v_curr xStar
  have hcouple_x :
      a_curr * ⟪u - μ • (x_next - xStar), x_next - x_curr⟫_ℝ =
        d * ⟪u - μ • (x_next - xStar), v_next - x_next⟫_ℝ := by
    rw [← real_inner_smul_right, ← hx, real_inner_smul_right]
  have hcouple_v :
      2 * c * ⟪v_next - xStar, v_next - v_curr⟫_ℝ =
        d * ⟪v_next - xStar, β • z_curr + γ • x_next - μ • v_next - u⟫_ℝ := by
    have hv_smul : (2 * c) • (v_next - v_curr) =
        d • (β • z_curr + γ • x_next - μ • v_next - u) := by
      rw [hv, smul_smul, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hc_pos.ne')]
    rw [← real_inner_smul_right, hv_smul, real_inner_smul_right]
  have hstep_circ :
      itemDiscreteLyapunov f μ xStar a_next x_next v_next -
        itemDiscreteLyapunov f μ xStar a_curr x_curr v_curr ≤
      d * ((f x_next).toReal - (f xStar).toReal +
          (-μ / 2 * ‖x_next - xStar‖ ^ 2 +
            ⟪u - μ • (x_next - xStar), v_next - x_next⟫_ℝ +
            μ * ‖v_next - xStar‖ ^ 2 +
            ⟪v_next - xStar, β • z_curr + γ • x_next - μ • v_next - u⟫_ℝ)) +
        a_curr * (α / 2 * ‖x_next - z_curr‖ ^ 2 - β / 2 * ‖z_curr - x_curr‖ ^ 2 +
          β / 2 * ‖x_next - x_curr‖ ^ 2) -
        c * ‖v_next - v_curr‖ ^ 2 := by
    have hin_split :
        ⟪u - μ • (x_next - xStar), x_next - x_curr⟫_ℝ =
          ⟪u, x_next - x_curr⟫_ℝ - μ * ⟪x_next - xStar, x_next - x_curr⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left]
    rw [hdiff_E, hx_norm, hv_norm]
    have hmu_eq : γ = μ - β := by dsimp [μ]; ring
    linarith [hchain_scaled, hcouple_x, hcouple_v,
      show a_curr * (⟪u, x_next - x_curr⟫_ℝ - μ * ⟪x_next - xStar, x_next - x_curr⟫_ℝ) =
        a_curr * ⟪u - μ • (x_next - xStar), x_next - x_curr⟫_ℝ by rw [hin_split],
      show a_curr * (-γ / 2 * ‖x_next - x_curr‖ ^ 2 + μ / 2 * ‖x_next - x_curr‖ ^ 2) =
        a_curr * (β / 2 * ‖x_next - x_curr‖ ^ 2) by dsimp [μ]; ring]
  have hrearr := lyapunov_inner_rearrange β γ x_next v_next z_curr xStar u
  have hneg_half : -(β + γ) / 2 = -((β + γ) / 2) := by ring
  have hstep_star :
      d * ((f x_next).toReal - (f xStar).toReal +
          (-μ / 2 * ‖x_next - xStar‖ ^ 2 +
            ⟪u - μ • (x_next - xStar), v_next - x_next⟫_ℝ +
            μ * ‖v_next - xStar‖ ^ 2 +
            ⟪v_next - xStar, β • z_curr + γ • x_next - μ • v_next - u⟫_ℝ)) ≤
        d * (α / 2 * ‖x_next - z_curr‖ ^ 2 +
          β / 2 * (‖v_next - x_next‖ ^ 2 - ‖v_next - z_curr‖ ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ hd_pos.le
    dsimp [μ]
    rw [hneg_half, hrearr]
    linarith [hconv_star]
  have hlem5 := lemma5_norm_sq_cancel (z_curr := z_curr) hx hd_pos.ne'
  have hv_inc := v_next_sub_v_curr_eq_smul_sub hx hz ha_next_pos.ne' hd_pos.ne'
  have hv_inc_sq : ‖v_next - v_curr‖ ^ 2 = (a_next / d) ^ 2 * ‖x_next - z_curr‖ ^ 2 := by
    rw [hv_inc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have herr_eq :
      d * (α / 2 * ‖x_next - z_curr‖ ^ 2 +
          β / 2 * (‖v_next - x_next‖ ^ 2 - ‖v_next - z_curr‖ ^ 2)) +
        a_curr * (α / 2 * ‖x_next - z_curr‖ ^ 2 - β / 2 * ‖z_curr - x_curr‖ ^ 2 +
          β / 2 * ‖x_next - x_curr‖ ^ 2) -
        c * ‖v_next - v_curr‖ ^ 2 =
      (a_next / (2 * d ^ 2)) * ((α - β) * d ^ 2 - 2 * c * a_next) * ‖x_next - z_curr‖ ^ 2 := by
    rw [hv_inc_sq, div_pow]
    have hbal :
        (a_next / (2 * d ^ 2)) * ((α - β) * d ^ 2 - 2 * c * a_next) =
          a_next * (α - β) / 2 - c * (a_next ^ 2 / d ^ 2) := by field_simp [hd_pos.ne']
    rw [hbal]
    dsimp [d] at hlem5 ⊢
    linear_combination β * hlem5
  have herr_nonpos :
      (a_next / (2 * d ^ 2)) * ((α - β) * d ^ 2 - 2 * c * a_next) * ‖x_next - z_curr‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hadm) (sq_nonneg _)
  linarith [hstep_circ, hstep_star, herr_eq, herr_nonpos]

/-- **General weak-discrete-gradient one-step Lyapunov decrease.** For any function
`f : H → EReal` avoiding `⊥`, weak discrete gradient `IsWeakDiscreteGradient f α β γ wdg`,
reference point `xStar` with `f xStar ≠ ⊤`, and step `IsItemSchemeStep β γ wdg a_curr a_next ...`
satisfying `0 ≤ a_curr`, `a_curr < a_next`, `a_curr = 0 ∨ f x_curr ≠ ⊤`, and the admissibility
inequality `(α - β) * (a_next - a_curr) ^ 2 - 2 * (1 + (β + γ) * a_curr) * a_next ≤ 0`, the new
iterate satisfies `f x_next ≠ ⊤` and `E_{k+1} ≤ E_k` (allowing `f x_curr = ⊤` at `a_curr = 0`). -/
theorem itemDiscreteLyapunov_le_of_isWeakDiscreteGradient
    {f : H → EReal} {α β γ : ℝ} {wdg : H → H → Set H} {xStar : H}
    {a_curr a_next : ℝ} {x_curr v_curr z_curr x_next v_next : H}
    (hf_bot : ∀ w, f w ≠ ⊥) (hwdg : IsWeakDiscreteGradient f α β γ wdg)
    (hxStar : f xStar ≠ ⊤) (hcurr : a_curr = 0 ∨ f x_curr ≠ ⊤)
    (ha_curr : 0 ≤ a_curr) (ha_lt : a_curr < a_next)
    (hadm : (α - β) * (a_next - a_curr) ^ 2 - 2 * (1 + (β + γ) * a_curr) * a_next ≤ 0)
    (hstep : IsItemSchemeStep β γ wdg a_curr a_next x_curr v_curr z_curr x_next v_next) :
    f x_next ≠ ⊤ ∧
      itemDiscreteLyapunov f (β + γ) xStar a_next x_next v_next ≤
        itemDiscreteLyapunov f (β + γ) xStar a_curr x_curr v_curr := by
  obtain ⟨u, hu, hv⟩ := hstep.exists_mem_wdg
  have hx_next_top : f x_next ≠ ⊤ := hwdg.apply_ne_top hu
  refine ⟨hx_next_top, itemDiscreteLyapunov_le_of_pointwise_wdg hwdg.beta_add_gamma_nonneg
    ha_curr ha_lt hadm hstep.smul_v_sub_x_eq hstep.z_sub_x_eq hv
    (hwdg.discrete_convexity_le hf_bot hu hxStar) ?_⟩
  rcases hcurr with rfl | hx_curr
  · simp
  · exact mul_le_mul_of_nonneg_left (hwdg.discrete_chain_rule hf_bot hu hx_curr) ha_curr

/-- Bregman-excess nonnegativity `(f x).toReal - (f xStar).toReal - μ / 2 * ‖x - xStar‖ ^ 2 ≥ 0`
around any global minimizer `xStar` of a proper `μ`-geodesically convex `f : H → EReal` (`0 ≤ μ`)
at any point `x` with `f x ≠ ⊤`. -/
theorem toReal_sub_half_norm_sq_nonneg_of_isMinOn
    {f : H → EReal} {μ : ℝ} {xStar x : H}
    (hf : TauCeti.IsProper f) (hμ : 0 ≤ μ) (hgc : TauCeti.GeodesicallyConvex μ f)
    (hmin : IsMinOn f Set.univ xStar) (hx : f x ≠ ⊤) :
    0 ≤ (f x).toReal - (f xStar).toReal - μ / 2 * ‖x - xStar‖ ^ 2 := by
  have h0 : (0 : H) ∈ VariationalAnalysis.innerFrechetSubdiff f xStar :=
    (zero_mem_innerFrechetSubdiff_iff_isMinOn hf hμ hgc).2 hmin
  have hsub := toReal_sub_toReal_le_of_mem_innerFrechetSubdiff hf.ne_bot hgc h0 hx
  rw [inner_zero_left, norm_sub_rev] at hsub
  linarith

/-- Along any sequence `(x, v, z)` generated by `IsItemSchemeStep` with an admissible step
sequence `IsAdmissibleStepSeq L_g μ_g μ_h A` and a weak discrete gradient `wdg`, every iterate
`x (k + 1)` has `f (x (k + 1)) ≠ ⊤` (without requiring `f (x 0) ≠ ⊤`). -/
theorem apply_succ_ne_top_of_isItemSchemeStep_seq
    {f : H → EReal} {L_g μ_g μ_h : ℝ} {wdg : H → H → Set H} {A : ℕ → ℝ}
    {x v z : ℕ → H}
    (hwdg : IsWeakDiscreteGradient f L_g μ_g μ_h wdg)
    (hsteps : ∀ k : ℕ, IsItemSchemeStep μ_g μ_h wdg (A k) (A (k + 1))
      (x k) (v k) (z k) (x (k + 1)) (v (k + 1)))
    (k : ℕ) :
    f (x (k + 1)) ≠ ⊤ := by
  obtain ⟨u, hu, -⟩ := (hsteps k).exists_mem_wdg
  exact hwdg.apply_ne_top hu

/-- **Trajectory monotonicity of `itemDiscreteLyapunov`** along any sequence `(x, v, z)` generated
by `IsItemSchemeStep` with `IsAdmissibleStepSeq L_g μ_g μ_h A` and `IsWeakDiscreteGradient`, valid
from any initial point `x 0 : H` whenever `f` avoids `⊥` and `f xStar ≠ ⊤`. -/
theorem antitone_itemDiscreteLyapunov_seq
    {f : H → EReal} {L_g μ_g μ_h : ℝ} {wdg : H → H → Set H} {A : ℕ → ℝ}
    {x v z : ℕ → H} {xStar : H}
    (hf_bot : ∀ w, f w ≠ ⊥) (hwdg : IsWeakDiscreteGradient f L_g μ_g μ_h wdg)
    (hxStar : f xStar ≠ ⊤) (hA : IsAdmissibleStepSeq L_g μ_g μ_h A)
    (hsteps : ∀ k : ℕ, IsItemSchemeStep μ_g μ_h wdg (A k) (A (k + 1))
      (x k) (v k) (z k) (x (k + 1)) (v (k + 1))) :
    Antitone (fun k ↦ itemDiscreteLyapunov f (μ_g + μ_h) xStar (A k) (x k) (v k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hcurr : A k = 0 ∨ f (x k) ≠ ⊤ := by
    rcases k with _ | k
    · exact Or.inl hA.zero
    · exact Or.inr (apply_succ_ne_top_of_isItemSchemeStep_seq hwdg hsteps k)
  exact (itemDiscreteLyapunov_le_of_isWeakDiscreteGradient hf_bot hwdg hxStar hcurr
    (hA.nonneg k) (hA.strictMono (Nat.lt_succ_self k)) (hA.step_le k) (hsteps k)).2

/-- **Bregman-excess rate (general sequence form).** Along any sequence `(x, v, z)` generated by
`IsItemSchemeStep` with `v 0 = x 0` and `IsAdmissibleStepSeq`, for all `k ≥ 1`,
`(f (x k)).toReal - (f xStar).toReal - (μ_g + μ_h) / 2 * ‖x k - xStar‖ ^ 2 ≤
  ‖x 0 - xStar‖ ^ 2 / A k`. -/
theorem bregman_excess_le_div_of_isItemSchemeStep_seq
    {f : H → EReal} {L_g μ_g μ_h : ℝ} {wdg : H → H → Set H} {A : ℕ → ℝ}
    {x v z : ℕ → H} {xStar : H}
    (hf_bot : ∀ w, f w ≠ ⊥) (hwdg : IsWeakDiscreteGradient f L_g μ_g μ_h wdg)
    (hxStar : f xStar ≠ ⊤) (hA : IsAdmissibleStepSeq L_g μ_g μ_h A) (hv0 : v 0 = x 0)
    (hsteps : ∀ j : ℕ, IsItemSchemeStep μ_g μ_h wdg (A j) (A (j + 1))
      (x j) (v j) (z j) (x (j + 1)) (v (j + 1)))
    {k : ℕ} (hk : 1 ≤ k) :
    (f (x k)).toReal - (f xStar).toReal - (μ_g + μ_h) / 2 * ‖x k - xStar‖ ^ 2 ≤
      ‖x 0 - xStar‖ ^ 2 / A k := by
  have hanti := antitone_itemDiscreteLyapunov_seq hf_bot hwdg hxStar hA hsteps (Nat.zero_le k)
  dsimp only at hanti
  rw [hA.zero, itemDiscreteLyapunov_zero_weight, hv0, itemDiscreteLyapunov_def] at hanti
  have hAk_pos : 0 < A k := (show k = k - 1 + 1 by omega) ▸ hA.pos_succ (k - 1)
  have hμ : 0 ≤ μ_g + μ_h := hwdg.beta_add_gamma_nonneg
  rw [le_div_iff₀ hAk_pos, mul_comm]
  linarith [show 0 ≤ (1 + (μ_g + μ_h) * A k) * ‖v k - xStar‖ ^ 2 by positivity]

/-- **Bregman-excess rate (hyperbolic `sinh^2` form for `0 < μ_g + μ_h`).** When
`A k = itemSinhSqDiv (μ_g + μ_h) (t k)` with `0 < μ_g + μ_h` and `1 ≤ k`,
`(f (x k)).toReal - (f xStar).toReal - (μ_g + μ_h) / 2 * ‖x k - xStar‖ ^ 2 ≤
  (μ_g + μ_h) * ‖x 0 - xStar‖ ^ 2 / Real.sinh (Real.sqrt (μ_g + μ_h) * t k) ^ 2`. -/
theorem bregman_excess_le_sinh_sq_of_isItemSchemeStep_seq
    {f : H → EReal} {L_g μ_g μ_h : ℝ} {wdg : H → H → Set H} {t : ℕ → ℝ}
    {x v z : ℕ → H} {xStar : H}
    (hf_bot : ∀ w, f w ≠ ⊥) (hwdg : IsWeakDiscreteGradient f L_g μ_g μ_h wdg)
    (hxStar : f xStar ≠ ⊤) (hμ : 0 < μ_g + μ_h)
    (hA : IsAdmissibleStepSeq L_g μ_g μ_h (fun j ↦ itemSinhSqDiv (μ_g + μ_h) (t j)))
    (hv0 : v 0 = x 0)
    (hsteps : ∀ j : ℕ, IsItemSchemeStep μ_g μ_h wdg
      (itemSinhSqDiv (μ_g + μ_h) (t j)) (itemSinhSqDiv (μ_g + μ_h) (t (j + 1)))
      (x j) (v j) (z j) (x (j + 1)) (v (j + 1)))
    {k : ℕ} (hk : 1 ≤ k) :
    (f (x k)).toReal - (f xStar).toReal - (μ_g + μ_h) / 2 * ‖x k - xStar‖ ^ 2 ≤
      (μ_g + μ_h) * ‖x 0 - xStar‖ ^ 2 / Real.sinh (Real.sqrt (μ_g + μ_h) * t k) ^ 2 := by
  have h := bregman_excess_le_div_of_isItemSchemeStep_seq hf_bot hwdg hxStar hA hv0 hsteps hk
  rwa [itemSinhSqDiv_of_pos hμ (t k), div_div_eq_mul_div, mul_comm (‖x 0 - xStar‖ ^ 2)] at h

/-- **Velocity convergence rate (general sequence form).** Along any sequence `(x, v, z)` generated
by `IsItemSchemeStep` with `v 0 = x 0`, `IsAdmissibleStepSeq`, and global minimizer `xStar` of a
proper `(μ_g + μ_h)`-geodesically convex `f`, for all `k : ℕ`,
`‖v k - xStar‖ ^ 2 ≤ ‖x 0 - xStar‖ ^ 2 / (1 + (μ_g + μ_h) * A k)`. -/
theorem norm_v_sub_sq_le_div_of_isItemSchemeStep_seq
    {f : H → EReal} {L_g μ_g μ_h : ℝ} {wdg : H → H → Set H} {A : ℕ → ℝ}
    {x v z : ℕ → H} {xStar : H}
    (hf : TauCeti.IsProper f) (hgc : TauCeti.GeodesicallyConvex (μ_g + μ_h) f)
    (hwdg : IsWeakDiscreteGradient f L_g μ_g μ_h wdg)
    (hmin : IsMinOn f Set.univ xStar) (hA : IsAdmissibleStepSeq L_g μ_g μ_h A)
    (hv0 : v 0 = x 0)
    (hsteps : ∀ j : ℕ, IsItemSchemeStep μ_g μ_h wdg (A j) (A (j + 1))
      (x j) (v j) (z j) (x (j + 1)) (v (j + 1)))
    (k : ℕ) :
    ‖v k - xStar‖ ^ 2 ≤ ‖x 0 - xStar‖ ^ 2 / (1 + (μ_g + μ_h) * A k) := by
  obtain ⟨w₀, hw₀⟩ := hf.exists_ne_top
  have hxStar_top : f xStar ≠ ⊤ := ne_top_of_le_ne_top hw₀ (hmin (mem_univ w₀))
  have hanti := antitone_itemDiscreteLyapunov_seq hf.ne_bot hwdg hxStar_top hA hsteps
    (Nat.zero_le k)
  dsimp only at hanti
  rw [hA.zero, itemDiscreteLyapunov_zero_weight, hv0, itemDiscreteLyapunov_def] at hanti
  have hμ : 0 ≤ μ_g + μ_h := hwdg.beta_add_gamma_nonneg
  have hAk_nonneg : 0 ≤ A k := hA.nonneg k
  have hbreg_nonneg :
      0 ≤ A k * ((f (x k)).toReal - (f xStar).toReal - (μ_g + μ_h) / 2 * ‖x k - xStar‖ ^ 2) := by
    rcases k with _ | j
    · rw [hA.zero, zero_mul]
    · exact mul_nonneg hAk_nonneg (toReal_sub_half_norm_sq_nonneg_of_isMinOn hf hμ hgc hmin
        (apply_succ_ne_top_of_isItemSchemeStep_seq hwdg hsteps j))
  rw [le_div_iff₀ (by positivity), mul_comm]
  linarith

/-- **Velocity convergence rate (hyperbolic `cosh^2` form).** When
`A k = itemSinhSqDiv (μ_g + μ_h) (t k)`, for all `k : ℕ`,
`‖v k - xStar‖ ^ 2 ≤ ‖x 0 - xStar‖ ^ 2 / Real.cosh (Real.sqrt (μ_g + μ_h) * t k) ^ 2`. -/
theorem norm_v_sub_sq_le_cosh_sq_of_isItemSchemeStep_seq
    {f : H → EReal} {L_g μ_g μ_h : ℝ} {wdg : H → H → Set H} {t : ℕ → ℝ}
    {x v z : ℕ → H} {xStar : H}
    (hf : TauCeti.IsProper f) (hgc : TauCeti.GeodesicallyConvex (μ_g + μ_h) f)
    (hwdg : IsWeakDiscreteGradient f L_g μ_g μ_h wdg)
    (hmin : IsMinOn f Set.univ xStar)
    (hA : IsAdmissibleStepSeq L_g μ_g μ_h (fun j ↦ itemSinhSqDiv (μ_g + μ_h) (t j)))
    (hv0 : v 0 = x 0)
    (hsteps : ∀ j : ℕ, IsItemSchemeStep μ_g μ_h wdg
      (itemSinhSqDiv (μ_g + μ_h) (t j)) (itemSinhSqDiv (μ_g + μ_h) (t (j + 1)))
      (x j) (v j) (z j) (x (j + 1)) (v (j + 1)))
    (k : ℕ) :
    ‖v k - xStar‖ ^ 2 ≤ ‖x 0 - xStar‖ ^ 2 / Real.cosh (Real.sqrt (μ_g + μ_h) * t k) ^ 2 := by
  have h := norm_v_sub_sq_le_div_of_isItemSchemeStep_seq hf hgc hwdg hmin hA hv0 hsteps k
  rwa [one_add_mul_itemSinhSqDiv hwdg.beta_add_gamma_nonneg (t k)] at h

end DiscreteLyapunovDecrease

section AlgorithmOneConvergenceBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Lyapunov monotonicity for SR2 strongly convex FISTA (`sr2FistaX`, `sr2FistaV`)** on composite
objective `f = erealCompositeObj g h` from any initial point `x₀ : H`. -/
theorem antitone_itemDiscreteLyapunov_sr2Fista
    {g : H → ℝ} {h : H → EReal} {L_g μ_g μ_h : ℝ} {xStar : H}
    (hg_diff : Differentiable ℝ g) (hg_conv : StrongConvexOn Set.univ μ_g g)
    (hL : 0 < L_g) (hμL : μ_g < L_g) (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖)
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hμ : 0 ≤ μ_g + μ_h)
    (hxStar : TauCeti.erealCompositeObj g h xStar ≠ ⊤) (x₀ : H) :
    Antitone (fun k ↦
      itemDiscreteLyapunov (TauCeti.erealCompositeObj g h) (μ_g + μ_h) xStar
        (sr2WeightSeq L_g μ_g μ_h k)
        (sr2FistaX g h L_g μ_g μ_h x₀ k) (sr2FistaV g h L_g μ_g μ_h x₀ k)) :=
  antitone_itemDiscreteLyapunov_seq (TauCeti.erealCompositeObj_ne_bot hh.ne_bot)
    (isWeakDiscreteGradient_compositeWdg hg_diff hg_conv hL.le hg_lip hh.ne_bot hgc hμ) hxStar
    (isAdmissibleStepSeq_sr2WeightSeq hμL hμ)
    (fun k ↦ (isItemSchemeStep_sr2Fista hL hμL hμ hh hlsc hgc x₀ k).1)

/-- **Bregman-excess bound specialized to SR2 strongly convex FISTA (`sr2FistaX`)** for `k ≥ 1`,
expressed in terms of `TauCeti.compositeObj g h`. -/
theorem bregman_excess_sr2FistaX_le
    {g : H → ℝ} {h : H → EReal} {L_g μ_g μ_h : ℝ} {xStar : H}
    (hg_diff : Differentiable ℝ g) (hg_conv : StrongConvexOn Set.univ μ_g g)
    (hL : 0 < L_g) (hμL : μ_g < L_g) (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖)
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hμ : 0 ≤ μ_g + μ_h)
    (hmin : IsMinOn (TauCeti.erealCompositeObj g h) Set.univ xStar)
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj g h (sr2FistaX g h L_g μ_g μ_h x₀ k) -
        TauCeti.compositeObj g h xStar -
        (μ_g + μ_h) / 2 * ‖sr2FistaX g h L_g μ_g μ_h x₀ k - xStar‖ ^ 2 ≤
      ‖x₀ - xStar‖ ^ 2 / sr2WeightSeq L_g μ_g μ_h k := by
  have hf_prop := isProper_erealCompositeObj g hh
  obtain ⟨w₀, hw₀⟩ := hf_prop.exists_ne_top
  have hxStar_top : TauCeti.erealCompositeObj g h xStar ≠ ⊤ :=
    ne_top_of_le_ne_top hw₀ (hmin (mem_univ w₀))
  have hh_xStar_top : h xStar ≠ ⊤ := mt TauCeti.erealCompositeObj_eq_top_iff.2 hxStar_top
  have hh_xk_top : h (sr2FistaX g h L_g μ_g μ_h x₀ k) ≠ ⊤ :=
    (show k = k - 1 + 1 by omega) ▸ apply_sr2FistaX_succ_ne_top hL hμL hμ hh hlsc hgc x₀ (k - 1)
  have hwdg := isWeakDiscreteGradient_compositeWdg hg_diff hg_conv hL.le hg_lip hh.ne_bot hgc hμ
  have hbound := bregman_excess_le_div_of_isItemSchemeStep_seq
    (x := sr2FistaX g h L_g μ_g μ_h x₀) (v := sr2FistaV g h L_g μ_g μ_h x₀)
    (z := fun j ↦ sr2ExtrapolateZ (sr2WeightSeq L_g μ_g μ_h) j
      (sr2FistaX g h L_g μ_g μ_h x₀ j) (sr2FistaV g h L_g μ_g μ_h x₀ j))
    hf_prop.ne_bot hwdg hxStar_top (isAdmissibleStepSeq_sr2WeightSeq hμL hμ) rfl
    (fun j ↦ (isItemSchemeStep_sr2Fista hL hμL hμ hh hlsc hgc x₀ j).1) hk
  rwa [toReal_erealCompositeObj (hh.ne_bot _) hh_xk_top,
    toReal_erealCompositeObj (hh.ne_bot _) hh_xStar_top, sr2FistaX_zero] at hbound

/-- **Velocity convergence bound specialized to SR2 strongly convex FISTA (`sr2FistaV`).** -/
theorem norm_sr2FistaV_sub_sq_le
    {g : H → ℝ} {h : H → EReal} {L_g μ_g μ_h : ℝ} {xStar : H}
    (hg_diff : Differentiable ℝ g) (hg_conv : StrongConvexOn Set.univ μ_g g)
    (hL : 0 < L_g) (hμL : μ_g < L_g) (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖)
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hμ : 0 ≤ μ_g + μ_h)
    (hmin : IsMinOn (TauCeti.erealCompositeObj g h) Set.univ xStar)
    (x₀ : H) (k : ℕ) :
    ‖sr2FistaV g h L_g μ_g μ_h x₀ k - xStar‖ ^ 2 ≤
      ‖x₀ - xStar‖ ^ 2 / (1 + (μ_g + μ_h) * sr2WeightSeq L_g μ_g μ_h k) := by
  have hbound := norm_v_sub_sq_le_div_of_isItemSchemeStep_seq
    (x := sr2FistaX g h L_g μ_g μ_h x₀) (v := sr2FistaV g h L_g μ_g μ_h x₀)
    (z := fun j ↦ sr2ExtrapolateZ (sr2WeightSeq L_g μ_g μ_h) j
      (sr2FistaX g h L_g μ_g μ_h x₀ j) (sr2FistaV g h L_g μ_g μ_h x₀ j))
    (isProper_erealCompositeObj g hh) (geodesicallyConvex_erealCompositeObj hg_conv hh.ne_bot hgc)
    (isWeakDiscreteGradient_compositeWdg hg_diff hg_conv hL.le hg_lip hh.ne_bot hgc hμ)
    hmin (isAdmissibleStepSeq_sr2WeightSeq hμL hμ) rfl
    (fun j ↦ (isItemSchemeStep_sr2Fista hL hμL hμ hh hlsc hgc x₀ j).1) k
  rwa [sr2FistaX_zero] at hbound

end AlgorithmOneConvergenceBounds

/-! ### 4. Adaptive Smoothness Selection and Nonsmooth Quadratic Bound -/

section AdaptiveSmoothness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasFDerivAt_innerSL_of_diff {g : H → ℝ} (hg : Differentiable ℝ g) (z : H) :
    HasFDerivAt g (innerSL ℝ (∇ g z)) z := by
  have hdual : InnerProductSpace.toDual ℝ H (∇ g z) = innerSL ℝ (∇ g z) := by ext w; simp
  rw [← hdual]
  exact (hg z).hasGradientAt.hasFDerivAt

/-- **Adaptive / backtracking smoothness Lyapunov decrease.** Without assuming a global Lipschitz
constant for `∇ g`, suppose `g : H → ℝ` is differentiable and `μ_g`-convex, `h` is proper, lower
semicontinuous, and `μ_h`-geodesically convex with `0 ≤ μ_g + μ_h`, and at step `k` a local
backtracking smoothness constant `L_local` satisfies `0 < sr2CoeffB μ_g μ_h A k`, the local
admissibility bound
`(L_local - μ_g) * (A (k + 1) - A k) ^ 2 - 2 * (1 + (μ_g + μ_h) * A k) * A (k + 1) ≤ 0`, and the
local quadratic upper bound
`g x_next - g z_k ≤ ⟪∇ g z_k, x_next - z_k⟫_ℝ + L_local / 2 * ‖x_next - z_k‖ ^ 2` for
`z_k = sr2ExtrapolateZ A k x_k v_k` and
`(x_next, v_next) = sr2StepWithSeq g h μ_g μ_h A k (x_k, v_k)`.
Then `h x_next ≠ ⊤` and the discrete Lyapunov energy decreases: `E_{k+1} ≤ E_k`. -/
theorem itemDiscreteLyapunov_le_of_local_smoothness
    {g : H → ℝ} {h : H → EReal} {L_local μ_g μ_h : ℝ} {A : ℕ → ℝ} {k : ℕ}
    {xStar x_k v_k : H}
    (hg_diff : Differentiable ℝ g) (hg_conv : StrongConvexOn Set.univ μ_g g)
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hμ : 0 ≤ μ_g + μ_h)
    (hxStar : TauCeti.erealCompositeObj g h xStar ≠ ⊤)
    (hcurr : A k = 0 ∨ TauCeti.erealCompositeObj g h x_k ≠ ⊤)
    (hAk : 0 ≤ A k) (hAk_lt : A k < A (k + 1)) (hB : 0 < sr2CoeffB μ_g μ_h A k)
    (hadm : (L_local - μ_g) * (A (k + 1) - A k) ^ 2 -
      2 * (1 + (μ_g + μ_h) * A k) * A (k + 1) ≤ 0)
    (hlocal :
      let z_k := sr2ExtrapolateZ A k x_k v_k
      let x_next := (sr2StepWithSeq g h μ_g μ_h A k (x_k, v_k)).1
      g x_next - g z_k ≤ ⟪∇ g z_k, x_next - z_k⟫_ℝ + L_local / 2 * ‖x_next - z_k‖ ^ 2) :
    let xv_next := sr2StepWithSeq g h μ_g μ_h A k (x_k, v_k)
    h xv_next.1 ≠ ⊤ ∧
      itemDiscreteLyapunov (TauCeti.erealCompositeObj g h) (μ_g + μ_h) xStar
          (A (k + 1)) xv_next.1 xv_next.2 ≤
        itemDiscreteLyapunov (TauCeti.erealCompositeObj g h) (μ_g + μ_h) xStar
          (A k) x_k v_k := by
  intro xv_next
  set z_k := sr2ExtrapolateZ A k x_k v_k
  have hstep : IsItemSchemeStep μ_g μ_h (compositeWdg g h) (A k) (A (k + 1))
      x_k v_k z_k xv_next.1 xv_next.2 :=
    (isItemSchemeStep_iff_eq_sr2StepWithSeq hh hlsc hgc hμ hAk hAk_lt hB).2
      ⟨rfl, Prod.eta xv_next⟩
  obtain ⟨u, hu, hv⟩ := hstep.exists_mem_wdg
  have hw : u - ∇ g z_k ∈ VariationalAnalysis.innerFrechetSubdiff h xv_next.1 :=
    mem_compositeWdg_iff.1 hu
  have hx_next_h : h xv_next.1 ≠ ⊤ := (VariationalAnalysis.mem_frechetSubdiff_iff.1
    (VariationalAnalysis.mem_innerFrechetSubdiff_iff.1 hw)).2.1
  have hpt_ineq : ∀ x : H, TauCeti.erealCompositeObj g h x ≠ ⊤ →
      (TauCeti.erealCompositeObj g h xv_next.1).toReal -
          (TauCeti.erealCompositeObj g h x).toReal ≤
        ⟪u, xv_next.1 - x⟫_ℝ + L_local / 2 * ‖xv_next.1 - z_k‖ ^ 2 -
          μ_g / 2 * ‖z_k - x‖ ^ 2 - μ_h / 2 * ‖xv_next.1 - x‖ ^ 2 := by
    intro x hx_top
    have hx_h : h x ≠ ⊤ := mt TauCeti.erealCompositeObj_eq_top_iff.2 hx_top
    have hgz_raw : g z_k + ⟪∇ g z_k, x - z_k⟫_ℝ + μ_g / 2 * ‖x - z_k‖ ^ 2 ≤ g x :=
      hg_conv.add_inner_add_half_le_of_hasFDerivAt (hasFDerivAt_innerSL_of_diff hg_diff z_k) x
    have hgz : g z_k - g x ≤ ⟪∇ g z_k, z_k - x⟫_ℝ - μ_g / 2 * ‖z_k - x‖ ^ 2 := by
      have hin : ⟪∇ g z_k, x - z_k⟫_ℝ = -⟪∇ g z_k, z_k - x⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      rw [hin, norm_sub_rev] at hgz_raw
      linarith
    have hh_sub : (h xv_next.1).toReal - (h x).toReal ≤
        ⟪u - ∇ g z_k, xv_next.1 - x⟫_ℝ - μ_h / 2 * ‖xv_next.1 - x‖ ^ 2 :=
      toReal_sub_toReal_le_of_mem_innerFrechetSubdiff hh.ne_bot hgc hw hx_h
    have hin_sum :
        ⟪∇ g z_k, xv_next.1 - z_k⟫_ℝ + ⟪∇ g z_k, z_k - x⟫_ℝ +
          ⟪u - ∇ g z_k, xv_next.1 - x⟫_ℝ = ⟪u, xv_next.1 - x⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel, inner_sub_left]
      ring
    rw [toReal_erealCompositeObj (hh.ne_bot _) hx_next_h,
      toReal_erealCompositeObj (hh.ne_bot _) hx_h, TauCeti.compositeObj_def,
      TauCeti.compositeObj_def]
    have hloc : g xv_next.1 - g z_k ≤
        ⟪∇ g z_k, xv_next.1 - z_k⟫_ℝ + L_local / 2 * ‖xv_next.1 - z_k‖ ^ 2 := hlocal
    linarith
  refine ⟨hx_next_h, itemDiscreteLyapunov_le_of_pointwise_wdg hμ hAk hAk_lt hadm
    hstep.smul_v_sub_x_eq hstep.z_sub_x_eq hv (by linarith [hpt_ineq xStar hxStar]) ?_⟩
  rcases hcurr with hAk0 | hxk_top
  · rw [hAk0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hpt_ineq x_k hxk_top) hAk

end AdaptiveSmoothness

section NonsmoothQuadraticCounterexample

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Failure of global quadratic upper bounds for nonsmooth convex objectives.**
On any nontrivial real normed space `H`, the convex continuous nonsmooth objective `x ↦ ‖x‖` has
unique global minimizer `0`, yet admits no constant `C : ℝ` satisfying
`‖x‖ - ‖(0 : H)‖ ≤ C * ‖x - 0‖ ^ 2` for all `x : H`. -/
theorem not_exists_quad_upper_bound_norm [Nontrivial H] :
    IsMinOn (fun x : H ↦ ‖x‖) Set.univ (0 : H) ∧
      (∀ x : H, ‖x‖ ≤ ‖(0 : H)‖ → x = 0) ∧
      ¬ ∃ C : ℝ, ∀ x : H, ‖x‖ - ‖(0 : H)‖ ≤ C * ‖x - 0‖ ^ 2 := by
  refine ⟨fun x _ ↦ by simp, fun x hx ↦ norm_le_zero_iff.1 (by simpa using hx), ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set r : ℝ := (max C 1 + 1)⁻¹
  have hr_pos : 0 < r := inv_pos.2 (by positivity)
  set x : H := (r / ‖v‖) • v
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hv_pos.le),
      div_mul_cancel₀ _ hv_pos.ne']
  have hineq := hC x
  rw [norm_zero, sub_zero, sub_zero, hx_norm] at hineq
  have hle_one : C * r ≤ C * r := le_rfl
  have hCr : C * r < 1 := by
    have hC_lt : C < max C 1 + 1 := lt_of_le_of_lt (le_max_left C 1) (lt_add_one _)
    have hden_pos : 0 < max C 1 + 1 := by positivity
    dsimp [r]
    rw [← div_eq_mul_inv, div_lt_one hden_pos]
    exact hC_lt
  nlinarith [mul_pos hr_pos (sub_pos.2 hCr)]

end NonsmoothQuadraticCounterexample

/-! ### 5. Singular Limit $L_g = \mu_g$ and $A_1 \to \infty$ Single-Step Optimality -/

section LimitSchemeStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Limiting discretized ITEM system at $k = 0$ as $A_1 \to +\infty$ when
$g(x) = \frac{\mu_g}{2}\|x - a\|^2 + b$:
* `0 = v₁ - x₁`,
* `∃ u : H, u - μ_g • (z₀ - a) ∈ VariationalAnalysis.innerFrechetSubdiff h x₁ ∧
    0 = μ_g • z₀ + μ_h • x₁ - (μ_g + μ_h) • v₁ - u`,
* `z₀ - x₀ = v₀ - x₀`. -/
def IsLimitItemSchemeStep (μ_g μ_h : ℝ) (a : H) (h : H → EReal)
    (x₀ v₀ z₀ x₁ v₁ : H) : Prop :=
  0 = v₁ - x₁ ∧
    (∃ u : H, u - μ_g • (z₀ - a) ∈ VariationalAnalysis.innerFrechetSubdiff h x₁ ∧
      (0 : H) = μ_g • z₀ + μ_h • x₁ - (μ_g + μ_h) • v₁ - u) ∧
    z₀ - x₀ = v₀ - x₀

theorem isLimitItemSchemeStep_def (μ_g μ_h : ℝ) (a : H) (h : H → EReal)
    (x₀ v₀ z₀ x₁ v₁ : H) :
    IsLimitItemSchemeStep μ_g μ_h a h x₀ v₀ z₀ x₁ v₁ ↔
      0 = v₁ - x₁ ∧
        (∃ u : H, u - μ_g • (z₀ - a) ∈ VariationalAnalysis.innerFrechetSubdiff h x₁ ∧
          (0 : H) = μ_g • z₀ + μ_h • x₁ - (μ_g + μ_h) • v₁ - u) ∧
        z₀ - x₀ = v₀ - x₀ := Iff.rfl

@[simp, grind =]
theorem isLimitItemSchemeStep_iff {μ_g μ_h : ℝ} {a : H} {h : H → EReal}
    {x₀ v₀ z₀ x₁ v₁ : H} :
    IsLimitItemSchemeStep μ_g μ_h a h x₀ v₀ z₀ x₁ v₁ ↔
      0 = v₁ - x₁ ∧
        (∃ u : H, u - μ_g • (z₀ - a) ∈ VariationalAnalysis.innerFrechetSubdiff h x₁ ∧
          (0 : H) = μ_g • z₀ + μ_h • x₁ - (μ_g + μ_h) • v₁ - u) ∧
        z₀ - x₀ = v₀ - x₀ := Iff.rfl

end LimitSchemeStep

section EqualSmoothnessStrongConvex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasGradientAt_quad_add_const (μ_g b : ℝ) (a x : H) :
    HasGradientAt (fun y : H ↦ μ_g / 2 * ‖y - a‖ ^ 2 + b) (μ_g • (x - a)) x := by
  have hq : HasGradientAt (fun y : H ↦ (μ_g / 2) * ‖y - a‖ ^ 2) (μ_g • (x - a)) x := by
    simpa only [gradient_half_mul_norm_sub_sq] using
      (differentiable_half_mul_norm_sub_sq μ_g a x).hasGradientAt
  exact hq.hasFDerivAt.add_const b

/-- Any differentiable `μ_g`-strongly convex function `g : H → ℝ` (`0 < μ_g`) whose gradient is
`μ_g`-Lipschitz continuous is an isotropic quadratic `g x = μ_g / 2 * ‖x - a‖ ^ 2 + b` with
`∇ g x = μ_g • (x - a)`. -/
theorem exists_eq_quad_of_lipschitz_eq_strongConvex
    {μ_g : ℝ} {g : H → ℝ} (hμg : 0 < μ_g) (hg_diff : Differentiable ℝ g)
    (hg_conv : StrongConvexOn Set.univ μ_g g)
    (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ μ_g * ‖x - y‖) :
    ∃ (a : H) (b : ℝ),
      (∀ x : H, g x = μ_g / 2 * ‖x - a‖ ^ 2 + b) ∧
        (∀ x : H, ∇ g x = μ_g • (x - a)) := by
  have hsmooth := hasLipschitzGrad_of_differentiable_of_lipschitz hg_diff hμg.le hg_lip
  have htaylor : ∀ x y : H, g y = g x + ⟪∇ g x, y - x⟫_ℝ + μ_g / 2 * ‖y - x‖ ^ 2 := fun x y ↦
    le_antisymm (hsmooth.apply_le_add_inner_add_div_norm_sq x y)
      (hg_conv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) y)
  set a : H := -(μ_g⁻¹ • ∇ g 0)
  set b : ℝ := g 0 - μ_g / 2 * ‖a‖ ^ 2
  have ha_grad : ∇ g 0 = -(μ_g • a) := by
    dsimp [a]; rw [smul_neg, neg_neg, smul_inv_smul₀ hμg.ne']
  have hg_eq : ∀ x : H, g x = μ_g / 2 * ‖x - a‖ ^ 2 + b := fun x ↦ by
    rw [htaylor 0 x, sub_zero, norm_sub_sq_real, ha_grad, inner_neg_left, real_inner_smul_left,
      real_inner_comm a x]
    dsimp [b]; ring
  exact ⟨a, b, hg_eq, fun x ↦ funext hg_eq ▸ (hasGradientAt_quad_add_const μ_g b a x).gradient⟩

/-- Any solution `x₁` of `IsLimitItemSchemeStep` for `g x = μ_g / 2 * ‖x - a‖ ^ 2 + b` and proper
`μ_h`-geodesically convex `h` with `0 ≤ μ_g + μ_h` satisfies the composite Fermat optimality
condition `0 ∈ ∂(g + h)(x₁)` and globally minimizes `erealCompositeObj g h`. -/
theorem isMinOn_of_isLimitItemSchemeStep
    {μ_g μ_h b : ℝ} {a : H} {g : H → ℝ} {h : H → EReal}
    {x₀ v₀ z₀ x₁ v₁ : H}
    (hg_eq : ∀ x : H, g x = μ_g / 2 * ‖x - a‖ ^ 2 + b)
    (hh : TauCeti.IsProper h) (hgc : TauCeti.GeodesicallyConvex μ_h h) (hμ : 0 ≤ μ_g + μ_h)
    (hlim : IsLimitItemSchemeStep μ_g μ_h a h x₀ v₀ z₀ x₁ v₁) :
    (0 : H) ∈ VariationalAnalysis.innerFrechetSubdiff (TauCeti.erealCompositeObj g h) x₁ ∧
      IsMinOn (TauCeti.erealCompositeObj g h) Set.univ x₁ := by
  obtain ⟨hv1, ⟨u, hu_mem, hu_eq⟩, -⟩ := isLimitItemSchemeStep_iff.1 hlim
  have hvx : v₁ = x₁ := sub_eq_zero.1 hv1.symm
  rw [hvx] at hu_eq
  have hu_val : u = μ_g • (z₀ - x₁) := sub_eq_zero.1 <| by
    rw [show u - μ_g • (z₀ - x₁) = -(μ_g • z₀ + μ_h • x₁ - (μ_g + μ_h) • x₁ - u) by module,
      ← hu_eq, neg_zero]
  have hsub_eq : u - μ_g • (z₀ - a) = (0 : H) - μ_g • (x₁ - a) := by rw [hu_val]; module
  rw [hsub_eq] at hu_mem
  have hfn : g = fun x ↦ μ_g / 2 * ‖x - a‖ ^ 2 + b := funext hg_eq
  have h0_mem :
      (0 : H) ∈ VariationalAnalysis.innerFrechetSubdiff (TauCeti.erealCompositeObj g h) x₁ :=
    (mem_innerFrechetSubdiff_erealCompositeObj_iff_of_hasGradientAt
      (hfn ▸ hasGradientAt_quad_add_const μ_g b a x₁)).2 hu_mem
  have hg_conv : StrongConvexOn Set.univ μ_g g := by
    rw [hfn, strongConvexOn_iff_convex]
    have hconst : (fun x : H ↦ μ_g / 2 * ‖x - a‖ ^ 2 + b - μ_g / 2 * ‖x‖ ^ 2) =
        fun x ↦ (μ_g / 2 * ‖x - a‖ ^ 2 - μ_g / 2 * ‖x‖ ^ 2) + b := by ext x; ring
    rw [hconst]
    exact (strongConvexOn_iff_convex.1 (strongConvexOn_half_mul_norm_sub_sq μ_g a)).add_const b
  exact ⟨h0_mem, (zero_mem_innerFrechetSubdiff_iff_isMinOn (isProper_erealCompositeObj g hh) hμ
    (geodesicallyConvex_erealCompositeObj hg_conv hh.ne_bot hgc)).1 h0_mem⟩

/-- Two-point weight sequence `0, a₁, a₁, ...` parameterizing the first step (`k = 0`) of the
explicit SR2 FISTA operator by `a₁ > 0`. -/
def sr2FirstStepSeq (a₁ : ℝ) : ℕ → ℝ
  | 0 => 0
  | _ + 1 => a₁

theorem sr2FirstStepSeq_def (a₁ : ℝ) :
    ∀ k : ℕ, sr2FirstStepSeq a₁ k = match k with | 0 => 0 | _ + 1 => a₁
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =]
theorem sr2FirstStepSeq_zero (a₁ : ℝ) : sr2FirstStepSeq a₁ 0 = 0 := rfl

@[simp, grind =]
theorem sr2FirstStepSeq_succ (a₁ : ℝ) (k : ℕ) : sr2FirstStepSeq a₁ (k + 1) = a₁ := rfl

/-- As `a₁ → +∞`, the first-step (`k = 0`, `A 0 = 0`, `v₀ = x₀`) proximal center
`sr2ProxCenterY` for `g x = μ_g / 2 * ‖x - a‖ ^ 2 + b` (`0 < μ_g`) converges to `a` and the
proximal step size `sr2ProxStep` converges to `μ_g⁻¹`. -/
theorem tendsto_sr2FirstStep_proxCenter_and_step
    {μ_g μ_h b : ℝ} {a x₀ : H} {g : H → ℝ} (hμg : 0 < μ_g)
    (hg_eq : ∀ x : H, g x = μ_g / 2 * ‖x - a‖ ^ 2 + b) :
    Tendsto (fun a₁ : ℝ ↦
        sr2ProxCenterY g μ_g μ_h (sr2FirstStepSeq a₁) 0 x₀ x₀
          (sr2ExtrapolateZ (sr2FirstStepSeq a₁) 0 x₀ x₀))
      atTop (𝓝 a) ∧
      Tendsto (fun a₁ : ℝ ↦ sr2ProxStep μ_g μ_h (sr2FirstStepSeq a₁) 0)
        atTop (𝓝 μ_g⁻¹) := by
  have hgrad_x0 : ∇ g x₀ = μ_g • (x₀ - a) :=
    funext hg_eq ▸ (hasGradientAt_quad_add_const μ_g b a x₀).gradient
  have hden_atTop : Tendsto (fun a₁ : ℝ ↦ 2 + μ_g * a₁) atTop atTop :=
    tendsto_atTop_add_const_left atTop 2 (Filter.Tendsto.const_mul_atTop hμg tendsto_id)
  have hinv_zero : Tendsto (fun a₁ : ℝ ↦ 2 / (2 + μ_g * a₁)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden_atTop)
  have hB : ∀ {a₁ : ℝ}, a₁ ≠ 0 → sr2CoeffB μ_g μ_h (sr2FirstStepSeq a₁) 0 = (2 + μ_g * a₁) / 2 :=
    fun {a₁} ha₁ ↦ by
      rw [sr2CoeffB_def, sr2FirstStepSeq_zero, sr2FirstStepSeq_succ]; field_simp [ha₁]; ring
  constructor
  · have hy_lim : Tendsto (fun a₁ : ℝ ↦ a + (2 / (2 + μ_g * a₁)) • (x₀ - a)) atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.add (hinv_zero.smul_const (x₀ - a))
    refine hy_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a₁ ha₁
    have hden_pos : 0 < 2 + μ_g * a₁ := by positivity
    have hz : sr2ExtrapolateZ (sr2FirstStepSeq a₁) 0 x₀ x₀ = x₀ := by simp [sr2ExtrapolateZ_def]
    rw [hz, sr2ProxCenterY_def, hB ha₁.ne', sr2FirstStepSeq_zero, sr2FirstStepSeq_succ, hgrad_x0]
    simp only [sub_zero, zero_div, mul_zero, add_zero, zero_smul, zero_add, mul_one, inv_div]
    have hc : 2 / (2 + μ_g * a₁) * (a₁ / 2) * μ_g = 1 - 2 / (2 + μ_g * a₁) := by
      field_simp [hden_pos.ne']; ring
    have hvec : μ_g • x₀ - μ_g • (x₀ - a) = μ_g • a := by module
    rw [hvec, smul_add, smul_smul, smul_smul, hc]
    module
  · have h2inv : Tendsto (fun a₁ : ℝ ↦ (2 / a₁ + μ_g)⁻¹) atTop (𝓝 μ_g⁻¹) := by
      have h0 : Tendsto (fun a₁ : ℝ ↦ 2 / a₁ + μ_g) atTop (𝓝 (2 * 0 + μ_g)) := by
        simpa [div_eq_mul_inv] using
          ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_zero).add tendsto_const_nhds
      rw [mul_zero, zero_add] at h0
      exact h0.inv₀ hμg.ne'
    refine h2inv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a₁ ha₁
    have hden_pos : 0 < 2 + μ_g * a₁ := by positivity
    have hsum_pos : 0 < 2 / a₁ + μ_g := by positivity
    rw [sr2ProxStep_def, hB ha₁.ne', sr2FirstStepSeq_zero, sr2FirstStepSeq_succ, inv_eq_one_div]
    field_simp [ha₁.ne', hden_pos.ne', hsum_pos.ne']
    ring

/-- When `0 < μ_g`, `0 < μ_g + μ_h`, and `g x = μ_g / 2 * ‖x - a‖ ^ 2 + b`, the limiting
first-step point `x₁_inf = proximalMap h (Real.toNNReal μ_g⁻¹) a` satisfies
`IsLimitItemSchemeStep μ_g μ_h a h x₀ x₀ x₀ x₁_inf x₁_inf` and globally minimizes
`erealCompositeObj g h`. -/
theorem isLimitItemSchemeStep_and_isMinOn_proximalMap_inv
    {μ_g μ_h b : ℝ} {a : H} {g : H → ℝ} {h : H → EReal}
    (hμg : 0 < μ_g) (hμ : 0 < μ_g + μ_h)
    (hg_eq : ∀ x : H, g x = μ_g / 2 * ‖x - a‖ ^ 2 + b)
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (x₀ : H) :
    let x₁_inf := TauCeti.proximalMap h (Real.toNNReal μ_g⁻¹) a
    IsLimitItemSchemeStep μ_g μ_h a h x₀ x₀ x₀ x₁_inf x₁_inf ∧
      IsMinOn (TauCeti.erealCompositeObj g h) Set.univ x₁_inf := by
  intro x₁_inf
  have hη : 0 < μ_g⁻¹ := inv_pos.2 hμg
  have hstrong : 0 < 1 + μ_g⁻¹ * μ_h := by
    rw [show 1 + μ_g⁻¹ * μ_h = (μ_g + μ_h) / μ_g by field_simp [hμg.ne']]
    exact div_pos hμ hμg
  have hsub : μ_g • (a - x₁_inf) ∈ VariationalAnalysis.innerFrechetSubdiff h x₁_inf := by
    have hmem := (smul_sub_mem_innerFrechetSubdiff_iff_eq_proximalMap hh hlsc hgc hη hstrong).2
      (rfl : x₁_inf = TauCeti.proximalMap h (Real.toNNReal μ_g⁻¹) a)
    rwa [inv_inv] at hmem
  have hlim : IsLimitItemSchemeStep μ_g μ_h a h x₀ x₀ x₀ x₁_inf x₁_inf := by
    rw [isLimitItemSchemeStep_iff]
    refine ⟨(sub_self x₁_inf).symm, ⟨μ_g • (x₀ - x₁_inf), ?_, ?_⟩, rfl⟩
    · convert hsub using 1; module
    · module
  exact ⟨hlim, (isMinOn_of_isLimitItemSchemeStep hg_eq hh hgc hμ.le hlim).2⟩

end EqualSmoothnessStrongConvex

end Papers.arxiv_2509_09295

end

end
