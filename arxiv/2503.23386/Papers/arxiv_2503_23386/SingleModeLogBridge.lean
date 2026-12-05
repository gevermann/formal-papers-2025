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

public import PaperLib.Analysis.FunctionalEquation.DiscreteScaleInvariance
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2503_23386.LogPeriodicBridge

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Self-Similar Exponential Bridge and Single-Mode Log-Periodic Sensitivity

Formalization under standard Lean axioms of the single-mode self-similar exponential bridge
extrapolation in Section 4 (Equations `\label{24}`–`\label{30}` and Figures 1–5) of Yukalov,
Yukalova, and Sornette, *"Self-Similar Bridge between Regular and Critical Regions"*
(`arXiv:2503.23386v1`), developing critical asymptotic partial sums, the self-similar exponential
bridge approximant, its sharp `O(x ^ (2 * α))` matching bound, three-mode harmonic phase
identities, the continuous-scaling limit `b → 0`, uniform log-amplitude envelopes, and parameter
sensitivity across Figures 1–5.

## Main declarations

- `criticalAsympPartial`, `criticalAsympPartial_def`, `criticalAsympPartial_apply`,
  `criticalAsympPartial_zero`, `criticalAsympPartial_one`, `selfSimilarExpBridge`,
  `selfSimilarExpBridge_def`, `selfSimilarExpBridge_apply`, `selfSimilarExpBridge_pos`,
  `tendsto_selfSimilarExpBridge_zero`, `selfSimilarExpBridge_sub_linear_bound`: critical asymptotic
  partial sums, self-similar exponential bridge positivity, critical limit `1`, and sharp
  `O(x ^ (2 * α))` asymptotic matching bound.
- `threeModeLogProfile`, `threeModeLogProfile_def`, `threeModeLogProfile_apply`,
  `threeModeFourier_re_eq`, `threeModeLogProfile_eq_re_fourier`,
  `threeModeLogProfile_eq_phaseShift`, `erratum_28_counterexample`: three-mode Fourier polynomial
  real part, repaired harmonic amplitude-phase identity, and counterexample to the un-scaled
  phase-shift formula.
- `singleModeBridge`, `singleModeBridge_def`, `singleModeBridge_apply`, `singleModeBridge_pos`,
  `singleModeBridge_zero_amp`, `singleModeBridge_at_zero`, `continuousScaleBridge`,
  `continuousScaleBridge_def`, `continuousScaleBridge_apply`, `continuousScaleBridge_pos`,
  `continuousScaleBridge_at_zero`, `tendsto_singleModeBridge_zero`,
  `singleModeBridge_envelope_bounds`, `singleModeBridge_eq_continuousScaleBridge_iff`,
  `fig1_crossing_points`, `fig2_phase_envelope_invariance`, `fig3_exponent_smoothing_and_growth`,
  `fig4_parameter_a_monotonicity`, `fig5_parameter_b_spread`: single-mode extrapolated bridge,
  continuous-scaling limit `b → 0`, uniform log-amplitude envelopes, and parameter dependence
  theorems corresponding to Figures 1–5.

## Source correspondence

- `self_sim_bridge_Arxiv.tex` (`arXiv:2503.23386v1`, Section 4):
  - `\label{24}`–`\label{28}`: `criticalAsympPartial`, `selfSimilarExpBridge`,
    `selfSimilarExpBridge_pos`, `tendsto_selfSimilarExpBridge_zero`,
    `selfSimilarExpBridge_sub_linear_bound`, `threeModeLogProfile`, `threeModeFourier_re_eq`,
    `threeModeLogProfile_eq_re_fourier`, `threeModeLogProfile_eq_phaseShift`,
    `erratum_28_counterexample`.
  - `\label{29}`–`\label{30}` and Figures 1–5 (`\label{fig:Fig.1}`–`\label{fig:Fig.5}`):
    `singleModeBridge`, `continuousScaleBridge`, `tendsto_singleModeBridge_zero`,
    `singleModeBridge_envelope_bounds`, `singleModeBridge_eq_continuousScaleBridge_iff`,
    `fig1_crossing_points`, `fig2_phase_envelope_invariance`,
    `fig3_exponent_smoothing_and_growth`, `fig4_parameter_a_monotonicity`,
    `fig5_parameter_b_spread`.

## Formalization Notes

- **Equation `\label{28}` (`arXiv:2503.23386v1`, lines 738–747)**: From
  `y(x) = a + b \cos(\omega \ln x) - c \sin(\omega \ln x)`, the source writes
  `y(x) = a + b \cos(\omega \ln x + \varphi)` with `\varphi = \arctan(c / b)`, omitting the
  signed Euclidean amplitude `(b / |b|) \sqrt{b^2 + c^2}` for `b ≠ 0`. Repaired in
  `threeModeLogProfile_eq_phaseShift`, with explicit counterexample `erratum_28_counterexample`
  (`a = 0`, `b = 1`, `c = 1`, `\omega = 1`, `x = 1`).
-/

@[expose] public section

open scoped Topology Real

namespace Papers.arxiv_2503_23386

section AsymptoticSeriesAndSelfSimilarBridge

/-- Truncated critical asymptotic series `∑ m ∈ Finset.range (M + 1), (x ^ α * y x) ^ m`. -/
noncomputable def criticalAsympPartial (M : ℕ) (α : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (M + 1), (x ^ α * y x) ^ m

/-- Definitional equality for `criticalAsympPartial`. -/
theorem criticalAsympPartial_def (M : ℕ) (α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    criticalAsympPartial M α y x = ∑ m ∈ Finset.range (M + 1), (x ^ α * y x) ^ m :=
  rfl

/-- Simp lemma unfolding `criticalAsympPartial`. -/
@[simp, grind =]
theorem criticalAsympPartial_apply (M : ℕ) (α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    criticalAsympPartial M α y x = ∑ m ∈ Finset.range (M + 1), (x ^ α * y x) ^ m :=
  rfl

/-- Zeroth-order truncation of the critical asymptotic series equals `1`. -/
theorem criticalAsympPartial_zero (α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    criticalAsympPartial 0 α y x = 1 := by
  simp [criticalAsympPartial]

/-- First-order truncation of the critical asymptotic series equals `1 + x ^ α * y x`. -/
theorem criticalAsympPartial_one (α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    criticalAsympPartial 1 α y x = 1 + x ^ α * y x := by
  simp [criticalAsympPartial, Finset.sum_range_succ]

/-- Self-similar exponential bridge approximant `f x = exp (x ^ α * y x)` extrapolating the
critical expansion `1 + x ^ α * y x` to arbitrary `x ≥ 0`. -/
noncomputable def selfSimilarExpBridge (α : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (x ^ α * y x)

/-- Definitional equality for `selfSimilarExpBridge`. -/
theorem selfSimilarExpBridge_def (α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    selfSimilarExpBridge α y x = Real.exp (x ^ α * y x) :=
  rfl

/-- Simp lemma unfolding `selfSimilarExpBridge`. -/
@[simp, grind =]
theorem selfSimilarExpBridge_apply (α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    selfSimilarExpBridge α y x = Real.exp (x ^ α * y x) :=
  rfl

/-- Strict positivity of the self-similar exponential bridge approximant everywhere on `ℝ`. -/
theorem selfSimilarExpBridge_pos (α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    0 < selfSimilarExpBridge α y x :=
  Real.exp_pos (x ^ α * y x)

/-- Critical-point limit: if `α > 0` and `y` is bounded on `(0, ∞)`, then
`selfSimilarExpBridge α y x → 1` as `x → 0⁺`. -/
theorem tendsto_selfSimilarExpBridge_zero {α : ℝ} (hα : 0 < α) {y : ℝ → ℝ}
    (hy : ∃ C : ℝ, ∀ x : ℝ, 0 < x → |y x| ≤ C) :
    Filter.Tendsto (selfSimilarExpBridge α y) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨C, hC⟩ := hy
  have hrpow_tendsto : Filter.Tendsto (fun x : ℝ ↦ x ^ α) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousWithinAt (fun x : ℝ ↦ x ^ α) (Set.Ioi 0) 0 :=
      (continuous_id.rpow_const (fun _ ↦ Or.inr hα.le)).continuousWithinAt
    simpa only [ContinuousWithinAt, Real.zero_rpow hα.ne'] using hcont
  have hupper : Filter.Tendsto (fun x : ℝ ↦ C * x ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hrpow_tendsto.const_mul C
  have hlower : Filter.Tendsto (fun x : ℝ ↦ -(C * x ^ α)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using hupper.neg
  have hprod : Filter.Tendsto (fun x : ℝ ↦ x ^ α * y x) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hxpow : 0 ≤ x ^ α := (Real.rpow_pos_of_pos hx α).le
      have hy_le := abs_le.mp (hC x hx)
      nlinarith
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hxpow : 0 ≤ x ^ α := (Real.rpow_pos_of_pos hx α).le
      have hy_le := abs_le.mp (hC x hx)
      nlinarith
  have hexp :
      Filter.Tendsto (fun x : ℝ ↦ Real.exp (x ^ α * y x)) (𝓝[>] 0) (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hprod
  rw [Real.exp_zero] at hexp
  exact hexp

/-- Sharp `O(x ^ (2 * α))` asymptotic matching bound near `x = 0⁺`: whenever `0 ≤ α`, `0 < x`,
`|y x| ≤ C`, and `C * x ^ α ≤ 1`, the difference between `selfSimilarExpBridge α y x` and its
critical linear approximation `1 + x ^ α * y x` is bounded by `(3 / 4) * C ^ 2 * x ^ (2 * α)`. -/
theorem selfSimilarExpBridge_sub_linear_bound {α : ℝ} (C : ℝ) {x : ℝ} (hα : 0 ≤ α) (hx : 0 < x)
    {y : ℝ → ℝ} (hy : |y x| ≤ C) (hsmall : C * x ^ α ≤ 1) :
    |selfSimilarExpBridge α y x - (1 + x ^ α * y x)| ≤ (3 / 4) * C ^ 2 * x ^ (2 * α) := by
  have hxpow_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hu_abs : |x ^ α * y x| ≤ C * x ^ α := by
    rw [abs_mul, abs_of_pos hxpow_pos]
    calc
      x ^ α * |y x| ≤ x ^ α * C := mul_le_mul_of_nonneg_left hy hxpow_pos.le
      _ = C * x ^ α := mul_comm _ _
  have hu_le_one : |x ^ α * y x| ≤ 1 := hu_abs.trans hsmall
  have hexp := Real.exp_bound hu_le_one (n := 2) (by norm_num)
  have hsum2 :
      (∑ m ∈ Finset.range 2, (x ^ α * y x) ^ m / (m.factorial : ℝ)) = 1 + x ^ α * y x := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hconst : ((Nat.succ 2 : ℕ) : ℝ) / ((Nat.factorial 2 : ℕ) * (2 : ℕ)) = 3 / 4 := by
    norm_num
  rw [hsum2, hconst] at hexp
  have hbound : |x ^ α * y x| ^ 2 ≤ C ^ 2 * x ^ (2 * α) := by
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · simp only [Real.rpow_zero, one_mul, mul_zero]
      have hC_nonneg : 0 ≤ C := (abs_nonneg (y x)).trans hy
      calc
        |y x| ^ 2 ≤ C ^ 2 := by gcongr
        _ = C ^ 2 * 1 := (mul_one _).symm
    · by_cases hy0 : y x = 0
      · simp only [hy0, mul_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        positivity
      · have hy_pos : 0 < |y x| := abs_pos.mpr hy0
        have hC_pos : 0 < C := hy_pos.trans_le hy
        have hinv_nonneg : 0 ≤ 1 / α := one_div_nonneg.mpr hα_pos.le
        have h2α_nonneg : 0 ≤ 2 * α := mul_nonneg zero_le_two hα_pos.le
        have hbase_le : |y x| ^ (1 / α) * x ≤ C ^ (1 / α) * x :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy_pos.le hy hinv_nonneg) hx.le
        have hrpow_le :
            (|y x| ^ (1 / α) * x) ^ (2 * α) ≤ (C ^ (1 / α) * x) ^ (2 * α) :=
          Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hy_pos.le _) hx.le)
            hbase_le h2α_nonneg
        have hexp_cancel : (1 / α) * (2 * α) = 2 := by
          field_simp [hα_pos.ne']
        have hlhs_eq : (|y x| ^ (1 / α) * x) ^ (2 * α) = |x ^ α * y x| ^ 2 := by
          rw [Real.mul_rpow (Real.rpow_nonneg hy_pos.le _) hx.le,
            ← Real.rpow_mul hy_pos.le, hexp_cancel,
            abs_mul, abs_of_pos hxpow_pos, mul_pow,
            ← Real.rpow_natCast (x ^ α) 2, Nat.cast_ofNat, ← Real.rpow_mul hx.le,
            mul_comm α 2, mul_comm (|y x| ^ 2), Real.rpow_two]
        have hrhs_eq : (C ^ (1 / α) * x) ^ (2 * α) = C ^ 2 * x ^ (2 * α) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hC_pos.le _) hx.le,
            ← Real.rpow_mul hC_pos.le, hexp_cancel,
            ← Real.rpow_natCast C 2]
          push_cast
          ring
        rwa [hlhs_eq, hrhs_eq] at hrpow_le
  calc
    |selfSimilarExpBridge α y x - (1 + x ^ α * y x)|
      = |Real.exp (x ^ α * y x) - (1 + x ^ α * y x)| := rfl
    _ ≤ |x ^ α * y x| ^ 2 * (3 / 4) := hexp
    _ ≤ (C ^ 2 * x ^ (2 * α)) * (3 / 4) := by gcongr
    _ = (3 / 4) * C ^ 2 * x ^ (2 * α) := by ring

/-- Three-mode log-periodic modulation profile
`y x = a + b * cos (ω * log x) - c * sin (ω * log x)`. -/
noncomputable def threeModeLogProfile (a b c ω x : ℝ) : ℝ :=
  a + b * Real.cos (ω * Real.log x) - c * Real.sin (ω * Real.log x)

/-- Definitional equality for `threeModeLogProfile`. -/
theorem threeModeLogProfile_def (a b c ω x : ℝ) :
    threeModeLogProfile a b c ω x =
      a + b * Real.cos (ω * Real.log x) - c * Real.sin (ω * Real.log x) :=
  rfl

/-- Simp lemma unfolding `threeModeLogProfile`. -/
@[simp, grind =]
theorem threeModeLogProfile_apply (a b c ω x : ℝ) :
    threeModeLogProfile a b c ω x =
      a + b * Real.cos (ω * Real.log x) - c * Real.sin (ω * Real.log x) :=
  rfl

/-- Real part of a Hermitian three-mode Fourier polynomial `B₀ + B₁ exp (I θ) + star B₁ exp (-I θ)`
with `θ = ω * log x` equals `threeModeLogProfile B₀ (2 * B₁.re) (2 * B₁.im) ω x`. -/
theorem threeModeFourier_re_eq (B₀ : ℝ) (B₁ : ℂ) (ω x : ℝ) :
    ((B₀ : ℂ) + B₁ * Complex.exp (Complex.I * (ω * Real.log x)) +
        star B₁ * Complex.exp (-Complex.I * (ω * Real.log x))).re =
      threeModeLogProfile B₀ (2 * B₁.re) (2 * B₁.im) ω x := by
  have hpos :
      Complex.exp (Complex.I * (ω * Real.log x)) =
        (Real.cos (ω * Real.log x) : ℂ) + Complex.I * (Real.sin (ω * Real.log x) : ℂ) := by
    have harg :
        Complex.I * ((ω : ℂ) * (Real.log x : ℂ)) = ((ω * Real.log x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hneg :
      Complex.exp (-Complex.I * (ω * Real.log x)) =
        (Real.cos (ω * Real.log x) : ℂ) - Complex.I * (Real.sin (ω * Real.log x) : ℂ) := by
    have harg :
        -Complex.I * ((ω : ℂ) * (Real.log x : ℂ)) =
          ((-(ω * Real.log x) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hpos, hneg]
  simp only [Complex.star_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_im, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_im]
  dsimp [threeModeLogProfile]
  ring

/-- Three-mode real trigonometric profile equals the real part of the complex three-mode Fourier
polynomial with `B₀ = a`, `B₁ = (b + c * I) / 2`, and `B_{-1} = (b - c * I) / 2`. -/
theorem threeModeLogProfile_eq_re_fourier (a b c ω x : ℝ) :
    let B₀ : ℂ := a
    let B₁ : ℂ := ((b : ℂ) + c * Complex.I) / 2
    let B_neg : ℂ := ((b : ℂ) - c * Complex.I) / 2
    threeModeLogProfile a b c ω x =
      (B₀ + B₁ * Complex.exp (Complex.I * (ω * Real.log x)) +
        B_neg * Complex.exp (-Complex.I * (ω * Real.log x))).re := by
  intro B₀ B₁ B_neg
  have hB₁_re : B₁.re = b / 2 := by
    simp [B₁]
  have hB₁_im : B₁.im = c / 2 := by
    simp [B₁]
  have hstar : star B₁ = B_neg := by
    apply Complex.ext <;> simp [B₁, B_neg]
  have h := threeModeFourier_re_eq a B₁ ω x
  rw [hstar, hB₁_re, hB₁_im] at h
  have hb2 : 2 * (b / 2) = b := by ring
  have hc2 : 2 * (c / 2) = c := by ring
  rw [hb2, hc2] at h
  exact h.symm

/-- Repaired phase-shifted single-mode identity: for `b ≠ 0`,
`threeModeLogProfile a b c ω x` equals
`a + (b / |b|) * √(b ^ 2 + c ^ 2) * cos (ω * log x + arctan (c / b))`. -/
theorem threeModeLogProfile_eq_phaseShift (a : ℝ) {b c : ℝ} (hb : b ≠ 0) (ω x : ℝ) :
    threeModeLogProfile a b c ω x =
      a + (b / |b|) * Real.sqrt (b ^ 2 + c ^ 2) *
        Real.cos (ω * Real.log x + Real.arctan (c / b)) := by
  dsimp [threeModeLogProfile]
  rw [add_sub_assoc, Real.cos_sub_sin_eq_sign_sqrt_cos_add_arctan hb]

/-- Counterexample showing that replacing the signed amplitude `(b / |b|) * √(b ^ 2 + c ^ 2)` by
`b` fails even for `b > 0`: at `a = 0`, `b = 1`, `c = 1`, `ω = 1`, `x = 1`,
`threeModeLogProfile 0 1 1 1 1 = 1`, whereas `0 + 1 * cos (1 * log 1 + arctan (1 / 1)) = √2 / 2`.
-/
theorem erratum_28_counterexample :
    threeModeLogProfile 0 1 1 1 1 = 1 ∧
      0 + 1 * Real.cos (1 * Real.log 1 + Real.arctan (1 / 1)) = Real.sqrt 2 / 2 ∧
      threeModeLogProfile 0 1 1 1 1 ≠
        0 + 1 * Real.cos (1 * Real.log 1 + Real.arctan (1 / 1)) := by
  have hlhs : threeModeLogProfile 0 1 1 1 1 = 1 := by
    simp [threeModeLogProfile]
  have hrhs : 0 + 1 * Real.cos (1 * Real.log 1 + Real.arctan (1 / 1)) = Real.sqrt 2 / 2 := by
    simp [Real.cos_pi_div_four]
  have hne : (1 : ℝ) ≠ Real.sqrt 2 / 2 := by
    intro h
    have hsq : (1 : ℝ) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := congrArg (· ^ 2) h
    have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, hsqrt_sq]
      norm_num
    linarith
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  exact hne

end AsymptoticSeriesAndSelfSimilarBridge

section SingleModeBridgeAndFigures

/-- Single-mode extrapolated bridge function
`f x = exp (x ^ α * (a + b * cos (ω * log x + φ)))`. -/
noncomputable def singleModeBridge (α a b ω φ x : ℝ) : ℝ :=
  Real.exp (x ^ α * (a + b * Real.cos (ω * Real.log x + φ)))

/-- Definitional equality for `singleModeBridge`. -/
theorem singleModeBridge_def (α a b ω φ x : ℝ) :
    singleModeBridge α a b ω φ x =
      Real.exp (x ^ α * (a + b * Real.cos (ω * Real.log x + φ))) :=
  rfl

/-- Simp lemma unfolding `singleModeBridge`. -/
@[simp, grind =]
theorem singleModeBridge_apply (α a b ω φ x : ℝ) :
    singleModeBridge α a b ω φ x =
      Real.exp (x ^ α * (a + b * Real.cos (ω * Real.log x + φ))) :=
  rfl

/-- Strict positivity of `singleModeBridge` everywhere on `ℝ`. -/
theorem singleModeBridge_pos (α a b ω φ x : ℝ) :
    0 < singleModeBridge α a b ω φ x :=
  Real.exp_pos _

/-- Continuous-scaling limit bridge `f₀ x = exp (a * x ^ α)`. -/
noncomputable def continuousScaleBridge (α a x : ℝ) : ℝ :=
  Real.exp (a * x ^ α)

/-- Definitional equality for `continuousScaleBridge`. -/
theorem continuousScaleBridge_def (α a x : ℝ) :
    continuousScaleBridge α a x = Real.exp (a * x ^ α) :=
  rfl

/-- Simp lemma unfolding `continuousScaleBridge`. -/
@[simp, grind =]
theorem continuousScaleBridge_apply (α a x : ℝ) :
    continuousScaleBridge α a x = Real.exp (a * x ^ α) :=
  rfl

/-- Strict positivity of `continuousScaleBridge` everywhere on `ℝ`. -/
theorem continuousScaleBridge_pos (α a x : ℝ) :
    0 < continuousScaleBridge α a x :=
  Real.exp_pos _

/-- Vanishing log-periodic amplitude `b = 0` reduces `singleModeBridge` identically to
`continuousScaleBridge`. -/
theorem singleModeBridge_zero_amp (α a ω φ x : ℝ) :
    singleModeBridge α a 0 ω φ x = continuousScaleBridge α a x := by
  simp [singleModeBridge, continuousScaleBridge, mul_comm]

/-- Critical-point normalization `f 0 = 1` of `singleModeBridge` for `α > 0`. -/
theorem singleModeBridge_at_zero {α : ℝ} (hα : 0 < α) (a b ω φ : ℝ) :
    singleModeBridge α a b ω φ 0 = 1 := by
  simp [singleModeBridge, Real.zero_rpow hα.ne']

/-- Critical-point normalization `f₀ 0 = 1` of `continuousScaleBridge` for `α > 0`. -/
theorem continuousScaleBridge_at_zero {α : ℝ} (hα : 0 < α) (a : ℝ) :
    continuousScaleBridge α a 0 = 1 := by
  simp [continuousScaleBridge, Real.zero_rpow hα.ne']

/-- Continuous-scaling limit: as `b → 0`, `singleModeBridge α a b ω φ x` converges to
`continuousScaleBridge α a x`. -/
theorem tendsto_singleModeBridge_zero (α a ω φ x : ℝ) :
    Filter.Tendsto (fun b : ℝ ↦ singleModeBridge α a b ω φ x)
      (𝓝 0) (𝓝 (continuousScaleBridge α a x)) := by
  have hcont : Continuous (fun b : ℝ ↦ singleModeBridge α a b ω φ x) := by
    dsimp [singleModeBridge]
    fun_prop
  simpa only [singleModeBridge_zero_amp] using hcont.tendsto 0

/-- Uniform log-amplitude envelope bounds on `[0, ∞)`:
`exp (x ^ α * (a - |b|)) ≤ singleModeBridge α a b ω φ x ≤ exp (x ^ α * (a + |b|))`. -/
theorem singleModeBridge_envelope_bounds (α a b ω φ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (x ^ α * (a - |b|)) ≤ singleModeBridge α a b ω φ x ∧
      singleModeBridge α a b ω φ x ≤ Real.exp (x ^ α * (a + |b|)) := by
  have hxpow : 0 ≤ x ^ α := Real.rpow_nonneg hx α
  have hcos : |b * Real.cos (ω * Real.log x + φ)| ≤ |b| := by
    rw [abs_mul]
    calc
      |b| * |Real.cos (ω * Real.log x + φ)| ≤ |b| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg b)
      _ = |b| := mul_one |b|
  have hbounds := abs_le.mp hcos
  have hlo : x ^ α * (a - |b|) ≤ x ^ α * (a + b * Real.cos (ω * Real.log x + φ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hxpow
  have hhi : x ^ α * (a + b * Real.cos (ω * Real.log x + φ)) ≤ x ^ α * (a + |b|) :=
    mul_le_mul_of_nonneg_left (by linarith) hxpow
  exact ⟨Real.exp_le_exp.mpr hlo, Real.exp_le_exp.mpr hhi⟩

/-- Crossing condition between the oscillatory bridge `singleModeBridge` and the monotonic
continuous-scaling curve `continuousScaleBridge` for `b ≠ 0` and `x > 0`. -/
theorem singleModeBridge_eq_continuousScaleBridge_iff {α a b ω φ x : ℝ}
    (hb : b ≠ 0) (hx : 0 < x) :
    singleModeBridge α a b ω φ x = continuousScaleBridge α a x ↔
      Real.cos (ω * Real.log x + φ) = 0 := by
  have hxpow_ne : x ^ α ≠ 0 := (Real.rpow_pos_of_pos hx α).ne'
  rw [singleModeBridge_apply, continuousScaleBridge_apply, Real.exp_eq_exp]
  constructor
  · intro h
    have hmul : x ^ α * (b * Real.cos (ω * Real.log x + φ)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact absurd h1 hxpow_ne
    · exact (mul_eq_zero.mp h2).resolve_left hb
  · intro hcos
    rw [hcos]
    ring

/-- Crossing-point and frequency-spacing analysis for the log-frequency parameter `ω > 0`:
for `b ≠ 0` and `x > 0`, `singleModeBridge α a b ω φ x = continuousScaleBridge α a x` iff
`cos (ω * log x + φ) = 0`, the explicit crossing points `x_k = exp ((π / 2 + k * π - φ) / ω)`
satisfy `singleModeBridge α a b ω φ (x_k) = continuousScaleBridge α a (x_k)` with consecutive
log-spacing `log (x_{k + 1}) - log (x_k) = π / ω`, and `π / ω` strictly decreases as `ω`
increases. -/
theorem fig1_crossing_points {α a b ω φ x : ℝ} (hb : b ≠ 0) (hω : 0 < ω) (hx : 0 < x) :
    (singleModeBridge α a b ω φ x = continuousScaleBridge α a x ↔
      Real.cos (ω * Real.log x + φ) = 0) ∧
    (∀ k : ℤ,
      let xk : ℝ → ℤ → ℝ := fun ω' j ↦ Real.exp ((Real.pi / 2 + j * Real.pi - φ) / ω')
      0 < xk ω k ∧
        singleModeBridge α a b ω φ (xk ω k) = continuousScaleBridge α a (xk ω k) ∧
        Real.log (xk ω (k + 1)) - Real.log (xk ω k) = Real.pi / ω) ∧
    (∀ {ω₁ ω₂ : ℝ}, 0 < ω₁ → ω₁ < ω₂ → Real.pi / ω₂ < Real.pi / ω₁) := by
  refine ⟨singleModeBridge_eq_continuousScaleBridge_iff hb hx, fun k ↦ ?_,
    fun hω₁ hω₁₂ ↦ div_lt_div_of_pos_left Real.pi_pos hω₁ hω₁₂⟩
  intro xk
  have hxk_pos : 0 < xk ω k := Real.exp_pos _
  have hcos_zero : Real.cos (ω * Real.log (xk ω k) + φ) = 0 := by
    dsimp [xk]
    rw [Real.log_exp]
    have harg : ω * ((Real.pi / 2 + (k : ℝ) * Real.pi - φ) / ω) + φ =
        Real.pi / 2 + (k : ℝ) * Real.pi := by
      field_simp [hω.ne']
      ring
    rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.sin_int_mul_pi]
    ring
  refine ⟨hxk_pos,
    (singleModeBridge_eq_continuousScaleBridge_iff hb hxk_pos).mpr hcos_zero, ?_⟩
  dsimp [xk]
  rw [Real.log_exp, Real.log_exp]
  push_cast
  field_simp [hω.ne']
  ring

/-- Phase-shift envelope invariance: for any two phase shifts `φ₁, φ₂`, `continuousScaleBridge` is
independent of phase and both oscillatory curves lie within the exact same `(α, a, |b|, x)`
envelope bounds `[exp (x ^ α * (a - |b|)), exp (x ^ α * (a + |b|))]`. -/
theorem fig2_phase_envelope_invariance (α a b ω φ₁ φ₂ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (Real.exp (x ^ α * (a - |b|)) ≤ singleModeBridge α a b ω φ₁ x ∧
      singleModeBridge α a b ω φ₁ x ≤ Real.exp (x ^ α * (a + |b|))) ∧
    (Real.exp (x ^ α * (a - |b|)) ≤ singleModeBridge α a b ω φ₂ x ∧
      singleModeBridge α a b ω φ₂ x ≤ Real.exp (x ^ α * (a + |b|))) ∧
    (Real.exp (x ^ α * (a - |b|)) ≤ continuousScaleBridge α a x ∧
      continuousScaleBridge α a x ≤ Real.exp (x ^ α * (a + |b|))) := by
  refine ⟨singleModeBridge_envelope_bounds α a b ω φ₁ hx,
    singleModeBridge_envelope_bounds α a b ω φ₂ hx, ?_⟩
  have hxpow : 0 ≤ x ^ α := Real.rpow_nonneg hx α
  have hlo : Real.exp (x ^ α * (a - |b|)) ≤ continuousScaleBridge α a x := by
    rw [continuousScaleBridge_apply]
    exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg b])
  have hhi : continuousScaleBridge α a x ≤ Real.exp (x ^ α * (a + |b|)) := by
    rw [continuousScaleBridge_apply]
    exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg b])
  exact ⟨hlo, hhi⟩

/-- Critical-exponent smoothing and growth on `(0, 1)`: for `0 < x < 1` and `0 < α₁ < α₂`,
increasing the exponent strictly diminishes the oscillation log-amplitude
`|b| * x ^ α₂ < |b| * x ^ α₁` when `b ≠ 0`, and strictly increases the bridge value
`singleModeBridge α₁ a b ω φ x < singleModeBridge α₂ a b ω φ x` whenever `a + |b| < 0`. -/
theorem fig3_exponent_smoothing_and_growth {α₁ α₂ a b ω φ x : ℝ}
    (hx₀ : 0 < x) (hx₁ : x < 1) (hα₁ : 0 < α₁) (hα : α₁ < α₂) :
    (b ≠ 0 → |b| * x ^ α₂ < |b| * x ^ α₁) ∧
    (a + |b| < 0 → singleModeBridge α₁ a b ω φ x < singleModeBridge α₂ a b ω φ x) := by
  have hdiv : 1 < α₂ / α₁ := (one_lt_div hα₁).mpr hα
  have hbase : x ^ (α₂ / α₁) < x := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hx₀ hx₁ hdiv
  have hrpow_lt : (x ^ (α₂ / α₁)) ^ α₁ < x ^ α₁ :=
    Real.rpow_lt_rpow (Real.rpow_nonneg hx₀.le _) hbase hα₁
  have hrpow_eq : (x ^ (α₂ / α₁)) ^ α₁ = x ^ α₂ := by
    rw [← Real.rpow_mul hx₀.le, div_mul_cancel₀ _ hα₁.ne']
  have hrpow : x ^ α₂ < x ^ α₁ := hrpow_eq ▸ hrpow_lt
  refine ⟨fun hb ↦ mul_lt_mul_of_pos_left hrpow (abs_pos.mpr hb), fun hab ↦ ?_⟩
  have hcos : b * Real.cos (ω * Real.log x + φ) ≤ |b| := by
    calc
      b * Real.cos (ω * Real.log x + φ) ≤ |b * Real.cos (ω * Real.log x + φ)| := le_abs_self _
      _ = |b| * |Real.cos (ω * Real.log x + φ)| := abs_mul _ _
      _ ≤ |b| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg b)
      _ = |b| := mul_one |b|
  have hu_neg : a + b * Real.cos (ω * Real.log x + φ) < 0 := by linarith
  rw [singleModeBridge_apply, singleModeBridge_apply, Real.exp_lt_exp]
  exact mul_lt_mul_of_neg_right hrpow hu_neg

/-- Monotonicity in `a`: for `x > 0` and `a₁ < a₂`,
`singleModeBridge α a₁ b ω φ x < singleModeBridge α a₂ b ω φ x`. -/
theorem fig4_parameter_a_monotonicity {α a₁ a₂ b ω φ x : ℝ}
    (hx : 0 < x) (ha : a₁ < a₂) :
    singleModeBridge α a₁ b ω φ x < singleModeBridge α a₂ b ω φ x := by
  have hxpow : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  rw [singleModeBridge_apply, singleModeBridge_apply, Real.exp_lt_exp]
  exact mul_lt_mul_of_pos_left (by linarith) hxpow

/-- Amplitude-spread monotonicity in `|b|`: for `x > 0` and `|b₁| < |b₂|`, both the
log-amplitude envelope `|b₁| * x ^ α < |b₂| * x ^ α` and the peak-to-trough ratio
`exp (2 * |b₁| * x ^ α) < exp (2 * |b₂| * x ^ α)` strictly increase. -/
theorem fig5_parameter_b_spread {α b₁ b₂ x : ℝ} (hx : 0 < x) (hb : |b₁| < |b₂|) :
    |b₁| * x ^ α < |b₂| * x ^ α ∧
      Real.exp (2 * |b₁| * x ^ α) < Real.exp (2 * |b₂| * x ^ α) := by
  have hxpow : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hamp : |b₁| * x ^ α < |b₂| * x ^ α := mul_lt_mul_of_pos_right hb hxpow
  have hratio : Real.exp (2 * |b₁| * x ^ α) < Real.exp (2 * |b₂| * x ^ α) := by
    rw [Real.exp_lt_exp]
    linarith
  exact ⟨hamp, hratio⟩

end SingleModeBridgeAndFigures

end Papers.arxiv_2503_23386
