module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Yukalov, E. P. Yukalova, D. Sornette,
   "Self-Similar Bridge between Regular and Critical Regions", arXiv:2503.23386 (v1),
   https://arxiv.org/abs/2503.23386v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2503_23386.MultiModeCondensation
public import Papers.arxiv_2503_23386.SingleModeLogBridge

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parameter Sensitivity of Multi-Mode Log-Periodic Bridges

Formalization under standard Lean axioms of the parameter sensitivity analysis across
Figures 7–10 in Section 4 of Yukalov, Yukalova, and Sornette, *"Self-Similar Bridge between
Regular and Critical Regions"* (`arXiv:2503.23386v1`).

## Main declarations

- `fig7_phase_relocation`: phase-shift relocation `x * exp ((φ₁ - φ₂) / ω)`, strict peak
  enhancement at shifted anti-resonances and trough softening at shifted resonances for
  `cos φ₀ < 1`, and uniform exponential envelopes for arbitrary phase sequences.
- `fig8_negative_a_monotonicity`: strict monotonicity of truncated and infinite multi-mode
  bridges with respect to `a` and exact exponential ratio `exp ((a₂ - a₁) * x ^ α)`.
- `fig9_exponent_growth_rate`: contraction of `x ^ α` on `(0, 1)` as `α` increases, monotonicity
  of the multi-mode bridge on negative modulation profiles, and critical-point convergence to `1`.
- `fig10_omega_mode_density`: exact resonance trough locations `x_k(ω) = exp (2 * k * π / ω)`,
  constant log-spacing `2 * π / ω`, and trough compression as `ω` increases.

## Source correspondence

- `self_sim_bridge_Arxiv.tex` (`arXiv:2503.23386v1`, Section 4):
  - Figures 7–10 (`\label{fig:Fig.7}`–`\label{fig:Fig.10}`):
    `fig7_phase_relocation`, `fig8_negative_a_monotonicity`, `fig9_exponent_growth_rate`,
    `fig10_omega_mode_density`.

## Formalization Notes

None in Figures 7–10.
-/

@[expose] public section

open scoped Topology Real

namespace Papers.arxiv_2503_23386

/-- Phase-shift relocation and peak enhancement:
1. Shifting `x` by `exp ((φ₁ - φ₂) / ω)` (`ω ≠ 0`, `0 < x`) relocates the fundamental mode phase
   `ω * log x + φ₁ = ω * log (x * exp ((φ₁ - φ₂) / ω)) + φ₂`;
2. For `1 < μ`, `b < 0`, and `cos φ₀ < 1`, at the shifted anti-resonance
   `ω * log x = (2 * k + 1) * π - φ₀`, the profile strictly exceeds the zero-phase peak ceiling
   `a - b * μ / (μ + 1)`, and at the shifted resonance `ω * log x = 2 * k * π - φ₀`, the trough
   is strictly shallower than `a + b * μ / (μ - 1)`;
3. For any phase sequence `φ : ℕ → ℝ`, `1 < μ`, and `0 ≤ x`, `multiModeBridge α a b μ ω φ x`
   remains within `[exp (x ^ α * (a - |b| * μ / (μ - 1))),
     exp (x ^ α * (a + |b| * μ / (μ - 1)))]`. -/
theorem fig7_phase_relocation (a b : ℝ) {μ : ℝ} (hμ : 1 < μ) (ω : ℝ) :
    (ω ≠ 0 → ∀ {x : ℝ}, 0 < x → ∀ (φ₁ φ₂ : ℝ),
      ω * Real.log (x * Real.exp ((φ₁ - φ₂) / ω)) + φ₂ = ω * Real.log x + φ₁) ∧
    (b < 0 → ∀ {φ₀ : ℝ}, Real.cos φ₀ < 1 →
      (∀ (k : ℤ) {x : ℝ}, ω * Real.log x = (2 * k + 1) * Real.pi - φ₀ →
        a - b * μ / (μ + 1) < multiModeProfile a b μ ω (fun _ ↦ φ₀) x) ∧
      (∀ (k : ℤ) {x : ℝ}, ω * Real.log x = 2 * k * Real.pi - φ₀ →
        a + b * μ / (μ - 1) < multiModeProfile a b μ ω (fun _ ↦ φ₀) x)) ∧
    (∀ (α : ℝ) (φ : ℕ → ℝ) {x : ℝ}, 0 ≤ x →
      Real.exp (x ^ α * (a - |b| * μ / (μ - 1))) ≤ multiModeBridge α a b μ ω φ x ∧
        multiModeBridge α a b μ ω φ x ≤ Real.exp (x ^ α * (a + |b| * μ / (μ - 1)))) := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have hsub_pos : 0 < μ - 1 := sub_pos.mpr hμ
  have hadd_pos : 0 < μ + 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hω x hx φ₁ φ₂
    rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp]
    field_simp [hω]
    ring
  · intro hb φ₀ hcos_lt
    set c : ℝ := Real.cos φ₀
    have hc_lo : -1 ≤ c := Real.neg_one_le_cos φ₀
    have hc_lt : c < 1 := hcos_lt
    refine ⟨?_, ?_⟩
    · intro k x hx
      rw [multiModeProfile_const_phase a b hμ ω φ₀ x]
      have harg1 : ω * Real.log x + φ₀ = (2 * (k : ℝ) + 1) * Real.pi := by
        rw [hx]
        ring
      have hcos1 : Real.cos (ω * Real.log x + φ₀) = -1 := by
        rw [harg1]
        have harg' : (2 * (k : ℝ) + 1) * Real.pi = Real.pi + (k : ℝ) * (2 * Real.pi) := by ring
        rw [harg', Real.cos_add_int_mul_two_pi, Real.cos_pi]
      have hcos2 : Real.cos (ω * Real.log x) = -c := by
        rw [hx]
        have harg' :
            (2 * (k : ℝ) + 1) * Real.pi - φ₀ = (Real.pi - φ₀) + (k : ℝ) * (2 * Real.pi) := by
          ring
        rw [harg', Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
      rw [hcos1, hcos2]
      have hd1 : 0 < μ ^ 2 - 2 * μ * -c + 1 := by nlinarith
      have hk_lt : (μ ^ 2 * -1 - μ * c) / (μ ^ 2 - 2 * μ * -c + 1) < -μ / (μ + 1) := by
        rw [div_lt_div_iff₀ hd1 hadd_pos]
        have hpos : 0 < μ * (μ - 1) * (1 - c) :=
          mul_pos (mul_pos hμ_pos hsub_pos) (sub_pos.mpr hc_lt)
        linarith
      have hmul :
          -(b * μ / (μ + 1)) < b * (μ ^ 2 * -1 - μ * c) / (μ ^ 2 - 2 * μ * -c + 1) := by
        have h := mul_lt_mul_of_neg_left hk_lt hb
        rw [← mul_div_assoc, ← mul_div_assoc, mul_neg, neg_div] at h
        exact h
      linarith
    · intro k x hx
      rw [multiModeProfile_const_phase a b hμ ω φ₀ x]
      have harg1 : ω * Real.log x + φ₀ = (k : ℝ) * (2 * Real.pi) := by
        rw [hx]
        ring
      have hcos1 : Real.cos (ω * Real.log x + φ₀) = 1 := by
        rw [harg1, Real.cos_int_mul_two_pi]
      have hcos2 : Real.cos (ω * Real.log x) = c := by
        rw [hx]
        have harg' : 2 * (k : ℝ) * Real.pi - φ₀ = -φ₀ + (k : ℝ) * (2 * Real.pi) := by ring
        rw [harg', Real.cos_add_int_mul_two_pi, Real.cos_neg]
      rw [hcos1, hcos2]
      have hd1 : 0 < μ ^ 2 - 2 * μ * c + 1 := by nlinarith
      have hk_lt : (μ ^ 2 * 1 - μ * c) / (μ ^ 2 - 2 * μ * c + 1) < μ / (μ - 1) := by
        rw [div_lt_div_iff₀ hd1 hsub_pos]
        have hpos : 0 < μ * (μ + 1) * (1 - c) :=
          mul_pos (mul_pos hμ_pos hadd_pos) (sub_pos.mpr hc_lt)
        linarith
      have hmul := mul_lt_mul_of_neg_left hk_lt hb
      rw [← mul_div_assoc, ← mul_div_assoc] at hmul
      linarith
  · intro α φ x hx
    have habs := abs_le.mp (multiModeProfile_abs_sub_le a b hμ ω φ x)
    have hxpow : 0 ≤ x ^ α := Real.rpow_nonneg hx α
    rw [multiModeBridge_apply, selfSimilarExpBridge_apply]
    exact ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hxpow),
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hxpow)⟩

/-- Parameter-`a` monotonicity: for `x > 0` and `a₁ < a₂` (in particular negative `a₁ < a₂ < 0`
with `|a₂| < |a₁|`), both `multiModeBridgePartial` and `multiModeBridge` strictly increase with
exact exponential ratio `exp ((a₂ - a₁) * x ^ α)`, and `|a₂| < |a₁|`. -/
theorem fig8_negative_a_monotonicity (N : ℕ) {α a₁ a₂ b μ ω x : ℝ}
    (hx : 0 < x) (ha : a₁ < a₂) (φ : ℕ → ℝ) :
    multiModeBridgePartial N α a₁ b μ ω φ x < multiModeBridgePartial N α a₂ b μ ω φ x ∧
      multiModeBridge α a₁ b μ ω φ x < multiModeBridge α a₂ b μ ω φ x ∧
      multiModeBridge α a₂ b μ ω φ x =
        Real.exp ((a₂ - a₁) * x ^ α) * multiModeBridge α a₁ b μ ω φ x ∧
      (a₂ < 0 → |a₂| < |a₁|) := by
  have hxpow : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hpart :
      multiModeBridgePartial N α a₁ b μ ω φ x < multiModeBridgePartial N α a₂ b μ ω φ x := by
    rw [multiModeBridgePartial_apply, multiModeBridgePartial_apply, selfSimilarExpBridge_apply,
      selfSimilarExpBridge_apply, Real.exp_lt_exp, multiModeProfilePartial_apply,
      multiModeProfilePartial_apply]
    exact mul_lt_mul_of_pos_left (by linarith) hxpow
  have hfull : multiModeBridge α a₁ b μ ω φ x < multiModeBridge α a₂ b μ ω φ x := by
    rw [multiModeBridge_apply, multiModeBridge_apply, selfSimilarExpBridge_apply,
      selfSimilarExpBridge_apply, Real.exp_lt_exp, multiModeProfile_apply,
      multiModeProfile_apply]
    exact mul_lt_mul_of_pos_left (by linarith) hxpow
  have hratio :
      multiModeBridge α a₂ b μ ω φ x =
        Real.exp ((a₂ - a₁) * x ^ α) * multiModeBridge α a₁ b μ ω φ x := by
    rw [multiModeBridge_apply, multiModeBridge_apply, selfSimilarExpBridge_apply,
      selfSimilarExpBridge_apply, ← Real.exp_add, multiModeProfile_apply,
      multiModeProfile_apply]
    congr 1
    ring
  refine ⟨hpart, hfull, hratio, fun ha₂ ↦ ?_⟩
  rw [abs_of_neg ha₂, abs_of_neg (ha.trans ha₂)]
  linarith

/-- Critical-exponent amplitude contraction and growth on `(0, 1)`: for `0 < x < 1` and
`0 < α₁ < α₂`, `x ^ α₂ < x ^ α₁`, so the oscillatory log-amplitude contracts, both
`multiModeBridgePartial` and `multiModeBridge` strictly increase when the modulation profile is
negative (in particular whenever `1 < μ` and `a + |b| * μ / (μ - 1) < 0`), and
`multiModeBridge α a b μ ω φ x → 1` as `x → 0⁺` for `0 < α` and `1 < μ`. -/
theorem fig9_exponent_growth_rate (N : ℕ) {α₁ α₂ a b μ ω x : ℝ}
    (hx₀ : 0 < x) (hx₁ : x < 1) (hα₁ : 0 < α₁) (hα : α₁ < α₂) (φ : ℕ → ℝ) :
    x ^ α₂ < x ^ α₁ ∧
      (multiModeProfilePartial N a b μ ω φ x < 0 →
        multiModeBridgePartial N α₁ a b μ ω φ x < multiModeBridgePartial N α₂ a b μ ω φ x) ∧
      (multiModeProfile a b μ ω φ x < 0 →
        multiModeBridge α₁ a b μ ω φ x < multiModeBridge α₂ a b μ ω φ x) ∧
      (1 < μ → a + |b| * μ / (μ - 1) < 0 →
        multiModeBridge α₁ a b μ ω φ x < multiModeBridge α₂ a b μ ω φ x) ∧
      (1 < μ → Filter.Tendsto (multiModeBridge α₁ a b μ ω φ) (𝓝[>] 0) (𝓝 1)) := by
  have hdiv : 1 < α₂ / α₁ := (one_lt_div hα₁).mpr hα
  have hbase : x ^ (α₂ / α₁) < x := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hx₀ hx₁ hdiv
  have hrpow_lt : (x ^ (α₂ / α₁)) ^ α₁ < x ^ α₁ :=
    Real.rpow_lt_rpow (Real.rpow_nonneg hx₀.le _) hbase hα₁
  have hrpow_eq : (x ^ (α₂ / α₁)) ^ α₁ = x ^ α₂ := by
    rw [← Real.rpow_mul hx₀.le, div_mul_cancel₀ _ hα₁.ne']
  have hrpow : x ^ α₂ < x ^ α₁ := hrpow_eq ▸ hrpow_lt
  refine ⟨hrpow, ?_, ?_, ?_, ?_⟩
  · intro hy
    rw [multiModeBridgePartial_apply, multiModeBridgePartial_apply, selfSimilarExpBridge_apply,
      selfSimilarExpBridge_apply, Real.exp_lt_exp]
    exact mul_lt_mul_of_neg_right hrpow hy
  · intro hy
    rw [multiModeBridge_apply, multiModeBridge_apply, selfSimilarExpBridge_apply,
      selfSimilarExpBridge_apply, Real.exp_lt_exp]
    exact mul_lt_mul_of_neg_right hrpow hy
  · intro hμ hab
    have htail := multiModeProfile_abs_sub_le a b hμ ω φ x
    have hy_neg : multiModeProfile a b μ ω φ x < 0 := by linarith [(abs_le.mp htail).2]
    rw [multiModeBridge_apply, multiModeBridge_apply, selfSimilarExpBridge_apply,
      selfSimilarExpBridge_apply, Real.exp_lt_exp]
    exact mul_lt_mul_of_neg_right hrpow hy_neg
  · intro hμ
    refine tendsto_selfSimilarExpBridge_zero hα₁ ⟨|a| + |b| * μ / (μ - 1), fun u _ ↦ ?_⟩
    have htail := multiModeProfile_abs_sub_le a b hμ ω φ u
    have habs1 : |multiModeProfile a b μ ω φ u| ≤ |multiModeProfile a b μ ω φ u - a| + |a| := by
      simpa only [sub_add_cancel] using abs_add_le (multiModeProfile a b μ ω φ u - a) a
    linarith

/-- Log-frequency oscillation density: for `ω > 0` and `1 < μ`, the resonance troughs
`x_k(ω) = exp (2 * k * π / ω)` (`k : ℤ`) attain the exact condensation value
`multiModeProfile a b μ ω (fun _ ↦ 0) (x_k ω) = a + b * μ / (μ - 1)` with consecutive
log-spacing `log (x_{k + 1} ω) - log (x_k ω) = 2 * π / ω`, and increasing `0 < ω₁ < ω₂`
strictly compresses the log-period `2 * π / ω₂ < 2 * π / ω₁` and shifts the first trough
`1 - exp (-2 * π / ω)` closer to `0`. -/
theorem fig10_omega_mode_density (a b : ℝ) {μ : ℝ} (hμ : 1 < μ) {ω : ℝ} (hω : 0 < ω) :
    (∀ k : ℤ,
      let xk : ℝ → ℤ → ℝ := fun ω' j ↦ Real.exp (2 * j * Real.pi / ω')
      0 < xk ω k ∧
        multiModeProfile a b μ ω (fun _ ↦ 0) (xk ω k) = a + b * μ / (μ - 1) ∧
        Real.log (xk ω (k + 1)) - Real.log (xk ω k) = 2 * Real.pi / ω) ∧
    (∀ {ω₁ ω₂ : ℝ}, 0 < ω₁ → ω₁ < ω₂ →
      2 * Real.pi / ω₂ < 2 * Real.pi / ω₁ ∧
        1 - Real.exp (-2 * Real.pi / ω₂) < 1 - Real.exp (-2 * Real.pi / ω₁)) := by
  refine ⟨fun k ↦ ?_, fun {ω₁ ω₂} hω₁ hω₁₂ ↦ ?_⟩
  · intro xk
    have hxk_pos : 0 < xk ω k := Real.exp_pos _
    have harg : ω * Real.log (xk ω k) = 2 * (k : ℝ) * Real.pi := by
      dsimp [xk]
      rw [Real.log_exp]
      field_simp [hω.ne']
    have hprof := (modeCondensation_resonance_values a b hμ ω).1 k harg
    have hspacing : Real.log (xk ω (k + 1)) - Real.log (xk ω k) = 2 * Real.pi / ω := by
      dsimp [xk]
      rw [Real.log_exp, Real.log_exp]
      push_cast
      field_simp [hω.ne']
      ring
    exact ⟨hxk_pos, hprof, hspacing⟩
  · have hper : 2 * Real.pi / ω₂ < 2 * Real.pi / ω₁ :=
      div_lt_div_of_pos_left (by positivity) hω₁ hω₁₂
    have hneg_lt : -2 * Real.pi / ω₁ < -2 * Real.pi / ω₂ := by
      rw [neg_mul, neg_div, neg_div, neg_lt_neg_iff]
      exact hper
    exact ⟨hper, by linarith [Real.exp_lt_exp.mpr hneg_lt]⟩

end Papers.arxiv_2503_23386
