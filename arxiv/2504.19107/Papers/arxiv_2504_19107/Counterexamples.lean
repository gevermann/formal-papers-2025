module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takiko Sasaki, Kerun Shao, Hiroyuki Takamura, "Slicing method for nonlinear integral inequalities
related to critical nonlinear wave equations", arXiv:2504.19107 (published in AIMS Mathematics,
10(7) (2025), 16796-16803, DOI: 10.3934/math.2025754), https://arxiv.org/abs/2504.19107.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2504_19107.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Omitted Hypotheses in the Lifespan Bound

Proves rigorous counterexamples showing that the lifespan bound `T ≤ lifespanBound` of Sasaki,
Shao, and Takamura (`arXiv:2504.19107`, Theorem 2.1, Eq. (2.1)) cannot hold under Eq. (1.2)
alone without two additional hypotheses:

1. **Positivity of the effective logarithmic exponent**
   `0 < x + z + 1 + (c - b) * (p - 1)` (`lifespanExponent b c x z p > 0`).
   - When `lifespanExponent < 0` (witness: `a = 1`, `b = 2`, `c = 0`, `x = -2`, `y = -3`, `z = 0`,
     `p = 2`, `A = 1`, `B = 1`, `R = exp 1`), the continuous function `H(t) = t / log t` satisfies
     Eq. (1.1) on `[exp 1, T)` for *every* `T > exp 1`, and in particular violates
     `T ≤ lifespanBound` at `T = exp 5`.
   - When `lifespanExponent = 0` (witness: `a = 1`, `b = 0`, `c = 0`, `x = -1`, `y = -3`, `z = 0`,
     `p = 2`, `A = 1`, `B = 1`, `R = exp 1`), the continuous function `H(t) = t` satisfies
     Eq. (1.1) on `[exp 1, T)` for *every* `T > exp 1`, and the exponent
     `(p - 1) / (x + z + 1 + (c - b) * (p - 1))` has a zero denominator.
2. **Non-negativity of the logarithmic weight exponent** `0 ≤ z`.
   - When `z = -1` and `c = 1 / 50000` (with `a = 1`, `b = 0`, `x = 0`, `y = -3`, `p = 2`,
     `B = 1`, `R = exp 1`, `A = slicingConstD 1 (1 / 50000) (-1) 2`), all hypotheses of
     Eq. (1.2) *and* `0 < lifespanExponent` hold, yet the continuous function
     `H(t) = t * (A * (log (t / exp 1)) ^ c + (1 / 16) * log (t / exp 1))` satisfies
     Eq. (1.1) on `[exp 1, exp 5)` while `lifespanBound ≤ exp 4 < exp 5`.

## Main declarations

- `Papers.arxiv_2504_19107.counterexample_neg_lifespanExponent`: counterexample with
  `lifespanExponent < 0` (and `z = 0 ≥ 0`) violating `T ≤ lifespanBound`.
- `Papers.arxiv_2504_19107.counterexample_zero_lifespanExponent`: global counterexample
  with `lifespanExponent = 0` (and `z = 0 ≥ 0`), where no finite upper bound on `T` exists.
- `Papers.arxiv_2504_19107.counterexample_neg_z`: closed-form counterexample with
  `z = -1 < 0` and `0 < lifespanExponent` violating `T ≤ lifespanBound`.

## Source correspondence

All references are to `arXiv:2504.19107`:
- System Eq. (1.1), exponent conditions Eq. (1.2), and Theorem 2.1 / Eq. (2.1).
  See `README.md#formalization-notes` for full discussion of the omitted hypotheses.
-/

open MeasureTheory Set Real Filter
open scoped Topology

namespace Papers.arxiv_2504_19107

section Helpers

private lemma two_mul_log_slicingRadius_exp_one_le :
    2 * log (slicingRadius (exp 1)) ≤ 4 := by
  have he : 0 < exp 1 := Real.exp_pos 1
  have hle : slicingRadius (exp 1) ≤ exp 2 := by
    rw [slicingRadius_def, show exp 2 = exp 1 * exp 1 by rw [← Real.exp_add]; norm_num]
    exact mul_le_mul_of_nonneg_left slicingProd_le_exp_one he.le
  have hlog : log (slicingRadius (exp 1)) ≤ 2 := by
    calc log (slicingRadius (exp 1)) ≤ log (exp 2) :=
          Real.log_le_log (slicingRadius_pos (Real.one_lt_exp_iff.mpr (by norm_num))) hle
      _ = 2 := Real.log_exp 2
  linarith

private lemma integral_inv_mul_log_div_rpow_neg {R₀ s α : ℝ}
    (hR₀ : 0 < R₀) (hs : R₀ ≤ s) (hα : -1 < α) (hα_lt : α < 0) :
    IntervalIntegrable (fun r ↦ r⁻¹ * (log (r / R₀)) ^ α) volume R₀ s ∧
      ∫ r in R₀..s, r⁻¹ * (log (r / R₀)) ^ α = (log (s / R₀)) ^ (α + 1) / (α + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  by_cases hEq : R₀ = s
  · subst hEq
    exact ⟨IntervalIntegrable.refl, by simp [Real.zero_rpow hα1.ne']⟩
  · have hlt : R₀ < s := lt_of_le_of_ne hs hEq
    have hspos : 0 < s := hR₀.trans hlt
    have hlog_ge : ∀ r ∈ Ioc R₀ s, (r - R₀) / s ≤ log (r / R₀) := by
      intro r hr
      have hrpos : 0 < r := hR₀.trans hr.1
      have h1 : 1 - (r / R₀)⁻¹ ≤ log (r / R₀) := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (div_pos hrpos hR₀))
        rw [Real.log_inv] at h
        linarith
      have h2 : (r - R₀) / s ≤ (r - R₀) / r :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hr.1.le) hrpos hr.2
      have h3 : (r - R₀) / r = 1 - (r / R₀)⁻¹ := by
        rw [inv_div]
        field_simp [hrpos.ne']
      linarith
    have hbound : ∀ r ∈ Ioc R₀ s,
        ‖r⁻¹ * (log (r / R₀)) ^ α‖ ≤ R₀⁻¹ * s ^ (-α) * (r - R₀) ^ α := by
      intro r hr
      have hrpos : 0 < r := hR₀.trans hr.1
      have hsubpos : 0 < r - R₀ := sub_pos.mpr hr.1
      have hlogpos : 0 < log (r / R₀) := Real.log_pos ((one_lt_div hR₀).mpr hr.1)
      have hnn : 0 ≤ r⁻¹ * (log (r / R₀)) ^ α := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hinv_le : r⁻¹ ≤ R₀⁻¹ := inv_anti₀ hR₀ hr.1.le
      have hrpow_le : (log (r / R₀)) ^ α ≤ ((r - R₀) / s) ^ α :=
        Real.rpow_le_rpow_of_nonpos (div_pos hsubpos hspos) (hlog_ge r hr) hα_lt.le
      have hdiv_rpow : ((r - R₀) / s) ^ α = s ^ (-α) * (r - R₀) ^ α := by
        rw [Real.div_rpow hsubpos.le hspos.le, Real.rpow_neg hspos.le, div_eq_mul_inv, mul_comm]
      rw [hdiv_rpow] at hrpow_le
      calc r⁻¹ * (log (r / R₀)) ^ α
          ≤ R₀⁻¹ * (s ^ (-α) * (r - R₀) ^ α) :=
            mul_le_mul hinv_le hrpow_le (Real.rpow_nonneg hlogpos.le _) (inv_nonneg.mpr hR₀.le)
        _ = R₀⁻¹ * s ^ (-α) * (r - R₀) ^ α := by ring
    have hint_dom :
        IntervalIntegrable (fun r : ℝ ↦ R₀⁻¹ * s ^ (-α) * (r - R₀) ^ α) volume R₀ s := by
      apply IntervalIntegrable.const_mul
      have hbase : IntervalIntegrable (fun u : ℝ ↦ u ^ α) volume (R₀ - R₀) (s - R₀) := by
        rw [sub_self]
        exact intervalIntegral.intervalIntegrable_rpow' hα
      simpa using hbase.comp_sub_right R₀
    have hae_meas : AEStronglyMeasurable (fun r ↦ r⁻¹ * (log (r / R₀)) ^ α)
        (volume.restrict (uIoc R₀ s)) := by
      rw [uIoc_of_le hs]
      have hcont : ContinuousOn (fun r ↦ r⁻¹ * (log (r / R₀)) ^ α) (Ioc R₀ s) := by
        intro r hr
        have hrpos : 0 < r := hR₀.trans hr.1
        have hlogpos : 0 < log (r / R₀) := Real.log_pos ((one_lt_div hR₀).mpr hr.1)
        have h1 : ContinuousAt (fun x : ℝ ↦ x⁻¹) r := continuousAt_inv₀ hrpos.ne'
        have h2 : ContinuousAt (fun x : ℝ ↦ (log (x / R₀)) ^ α) r :=
          ((continuousAt_id.div_const R₀).log
            (div_pos hrpos hR₀).ne').rpow_const (Or.inl hlogpos.ne')
        exact (h1.mul h2).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    have hint : IntervalIntegrable (fun r ↦ r⁻¹ * (log (r / R₀)) ^ α) volume R₀ s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
      have hdom' : IntegrableOn (fun r : ℝ ↦ R₀⁻¹ * s ^ (-α) * (r - R₀) ^ α) (Ioc R₀ s) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp hint_dom
      refine hdom'.mono' (by rw [uIoc_of_le hs] at hae_meas; exact hae_meas) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hbound r hr
    let F : ℝ → ℝ := fun r ↦ (log (r / R₀)) ^ (α + 1) / (α + 1)
    have hF_deriv : ∀ r ∈ Ioo R₀ s,
        HasDerivAt F (r⁻¹ * (log (r / R₀)) ^ α) r := by
      intro r hr
      have hrpos : 0 < r := hR₀.trans hr.1
      have hlogpos : 0 < log (r / R₀) := Real.log_pos ((one_lt_div hR₀).mpr hr.1)
      have h1 : HasDerivAt (fun x ↦ log (x / R₀)) r⁻¹ r := by
        have hdiv : HasDerivAt (fun x ↦ x / R₀) (1 / R₀) r := (hasDerivAt_id r).div_const R₀
        have := hdiv.log (div_pos hrpos hR₀).ne'
        convert this using 1
        field_simp
      have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (α + 1))
          ((α + 1) * (log (r / R₀)) ^ ((α + 1) - 1)) (log (r / R₀)) :=
        Real.hasDerivAt_rpow_const (Or.inl hlogpos.ne')
      have hcomp : HasDerivAt (fun x ↦ (log (x / R₀)) ^ (α + 1))
          ((α + 1) * (log (r / R₀)) ^ ((α + 1) - 1) * r⁻¹) r := by
        simpa [Function.comp_def] using hpow.comp r h1
      have h2 := hcomp.div_const (α + 1)
      convert h2 using 1
      rw [add_sub_cancel_right]
      field_simp [hα1.ne']
    have hF_cont : ContinuousOn F (Icc R₀ s) := by
      apply ContinuousOn.div_const
      apply ContinuousOn.rpow_const
      · intro r hr
        have hrpos : 0 < r := lt_of_lt_of_le hR₀ hr.1
        exact ((continuousAt_id.div_const R₀).log (div_pos hrpos hR₀).ne').continuousWithinAt
      · intro _ _; exact Or.inr hα1.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hF_cont hF_deriv hint
    have hFR₀ : F R₀ = 0 := by
      dsimp [F]
      rw [div_self hR₀.ne', Real.log_one, Real.zero_rpow hα1.ne', zero_div]
    exact ⟨hint, by rw [hftc, hFR₀, sub_zero]⟩

private lemma satisfiesNII_div_log (T : ℝ) :
    SatisfiesNII (fun t ↦ t / log t) 1 1 (exp 1) T 1 2 0 (-2) (-3) 0 2 := by
  have he : 1 < exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hepos : 0 < exp 1 := zero_lt_one.trans he
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hepos ht.1
    have hlogt : 1 ≤ log t := by simpa using Real.log_le_log hepos ht.1
    have hlogne : log t ≠ 0 := by linarith
    exact (continuousAt_id.div (continuousAt_id.log htpos.ne') hlogne).continuousWithinAt
  · intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hepos ht.1
    have hlogt : 1 ≤ log t := by simpa using Real.log_le_log hepos ht.1
    have hlogt_pos : 0 < log t := by linarith
    dsimp only
    rw [one_mul, Real.rpow_one, Real.rpow_zero, mul_one,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogt_pos.le,
      Real.rpow_natCast, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hlogt_pos (by nlinarith)) htpos.le
  · intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hepos ht.1
    have hlogt : 1 ≤ log t := by simpa using Real.log_le_log hepos ht.1
    have hlogt_pos : 0 < log t := by linarith
    have hsimp : ∀ r ∈ Icc (exp 1) t,
        r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (0 : ℝ) * |r / log r| ^ (2 : ℝ) =
          r⁻¹ * (log r) ^ (-2 : ℝ) := by
      intro r hr
      have hrpos : 0 < r := lt_of_lt_of_le hepos hr.1
      have hlogr : 1 ≤ log r := by simpa using Real.log_le_log hepos hr.1
      have hlogr_pos : 0 < log r := by linarith
      rw [Real.rpow_zero, mul_one, abs_of_nonneg (div_nonneg hrpos.le hlogr_pos.le),
        Real.div_rpow hrpos.le hlogr_pos.le]
      have hr1 : r ^ (-3 : ℝ) * r ^ (2 : ℝ) = r⁻¹ := by
        rw [← Real.rpow_add hrpos, show (-3 : ℝ) + 2 = -1 by norm_num, Real.rpow_neg_one]
      rw [mul_div_assoc', hr1, Real.rpow_neg hlogr_pos.le, div_eq_mul_inv]
    have hInner_eval : ∀ s ∈ Icc (exp 1) t,
        IntervalIntegrable
          (fun r ↦ r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (0 : ℝ) * |r / log r| ^ (2 : ℝ))
          volume (exp 1) s ∧
        ∫ r in (exp 1)..s,
          r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (0 : ℝ) * |r / log r| ^ (2 : ℝ) =
          1 - (log s)⁻¹ := by
      intro s hs
      have hcont : ContinuousOn (fun r ↦ r⁻¹ * (log r) ^ (-2 : ℝ)) (uIcc (exp 1) s) := by
        rw [uIcc_of_le hs.1]
        intro r hr
        have hrpos : 0 < r := lt_of_lt_of_le hepos hr.1
        have hlogr : 1 ≤ log r := by simpa using Real.log_le_log hepos hr.1
        have hlogne : log r ≠ 0 := by linarith
        exact ((continuousAt_inv₀ hrpos.ne').mul
          ((continuousAt_id.log hrpos.ne').rpow_const (Or.inl hlogne))).continuousWithinAt
      have hint : IntervalIntegrable
          (fun r ↦ r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (0 : ℝ) * |r / log r| ^ (2 : ℝ))
          volume (exp 1) s := by
        refine hcont.intervalIntegrable.congr fun r hr ↦ ?_
        rw [uIoc_of_le hs.1] at hr
        exact (hsimp r ⟨hr.1.le, hr.2.trans hs.2⟩).symm
      have hcongr : ∫ r in (exp 1)..s,
          r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (0 : ℝ) * |r / log r| ^ (2 : ℝ) =
          ∫ r in (exp 1)..s, r⁻¹ * (log r) ^ (-2 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hs.1] at hr
        exact hsimp r ⟨hr.1, hr.2.trans hs.2⟩
      have hderiv : ∀ r ∈ uIcc (exp 1) s,
          HasDerivAt (fun x ↦ -(log x)⁻¹) (r⁻¹ * (log r) ^ (-2 : ℝ)) r := by
        intro r hr
        rw [uIcc_of_le hs.1] at hr
        have hrpos : 0 < r := lt_of_lt_of_le hepos hr.1
        have hlogr : 1 ≤ log r := by simpa using Real.log_le_log hepos hr.1
        have hlogr_pos : 0 < log r := by linarith
        have h2 : HasDerivAt (fun x ↦ -(log x)⁻¹) (-(-r⁻¹ / (log r) ^ 2)) r :=
          ((Real.hasDerivAt_log hrpos.ne').inv hlogr_pos.ne').neg
        convert h2 using 1
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogr_pos.le,
          Real.rpow_natCast]
        field_simp [hrpos.ne', hlogr_pos.ne']
      have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      rw [Real.log_exp, inv_one] at heval
      exact ⟨hint, by rw [hcongr, heval]; ring⟩
    have hOuter_cont : ContinuousOn (fun s : ℝ ↦ 1 - (log s)⁻¹) (uIcc (exp 1) t) := by
      rw [uIcc_of_le ht.1]
      intro s hs
      have hspos : 0 < s := lt_of_lt_of_le hepos hs.1
      have hlogs : 1 ≤ log s := by simpa using Real.log_le_log hepos hs.1
      have hlogs_ne : log s ≠ 0 := by linarith
      exact (continuousAt_const.sub ((continuousAt_id.log hspos.ne').inv₀
        hlogs_ne)).continuousWithinAt
    have hOuterInt : IntervalIntegrable
        (fun s ↦ ∫ r in (exp 1)..s,
          r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (0 : ℝ) * |r / log r| ^ (2 : ℝ))
        volume (exp 1) t := by
      refine hOuter_cont.intervalIntegrable.congr fun s hs ↦ ?_
      rw [uIoc_of_le ht.1] at hs
      exact (hInner_eval s ⟨hs.1.le, hs.2⟩).2.symm
    refine ⟨fun s hs ↦ (hInner_eval s hs).1, hOuterInt, ?_⟩
    have hOuter_eq :
        ∫ s in (exp 1)..t,
          (∫ r in (exp 1)..s,
            r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (0 : ℝ) * |r / log r| ^ (2 : ℝ)) =
        ∫ s in (exp 1)..t, (1 - (log s)⁻¹) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact (hInner_eval s hs).2
    rw [hOuter_eq]
    have hle_t : ∫ s in (exp 1)..t, (1 - (log s)⁻¹) ≤ t := by
      have h1 : ∫ s in (exp 1)..t, (1 - (log s)⁻¹) ≤ ∫ _s in (exp 1)..t, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on ht.1 hOuter_cont.intervalIntegrable
          intervalIntegrable_const
        intro s hs
        have hlogs : 1 ≤ log s := by simpa using Real.log_le_log hepos hs.1
        linarith [inv_pos.mpr (by linarith : (0 : ℝ) < log s)]
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
      linarith
    have hlogt_pow : (log t) ^ (-2 : ℝ) ≤ (log t)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogt_pos.le,
        Real.rpow_natCast]
      exact inv_anti₀ hlogt_pos (by nlinarith)
    calc (1 : ℝ) * (log t) ^ (-2 : ℝ) * (∫ s in (exp 1)..t, (1 - (log s)⁻¹))
        = (log t) ^ (-2 : ℝ) * (∫ s in (exp 1)..t, (1 - (log s)⁻¹)) := by ring
      _ ≤ (log t) ^ (-2 : ℝ) * t :=
          mul_le_mul_of_nonneg_left hle_t (Real.rpow_nonneg hlogt_pos.le _)
      _ ≤ (log t)⁻¹ * t := mul_le_mul_of_nonneg_right hlogt_pow htpos.le
      _ = t / log t := by rw [div_eq_mul_inv, mul_comm]

private lemma neg_z_inner_bound {A c M t : ℝ} (hA_pos : 0 < A) (hc_pos : 0 < c)
    (hc_lt : 2 * c < 1) (hM_pos : 0 < M) (ht : exp 1 ≤ t) :
    let H : ℝ → ℝ := fun r ↦ r * (A * (log (r / exp 1)) ^ c + M * log (r / exp 1))
    let g : ℝ → ℝ := fun r ↦ r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (-1 : ℝ) * |H r| ^ (2 : ℝ)
    (∀ s ∈ Icc (exp 1) t, IntervalIntegrable g volume (exp 1) s) ∧
    IntervalIntegrable (fun s ↦ ∫ r in (exp 1)..s, g r) volume (exp 1) t ∧
    (∀ s ∈ Icc (exp 1) t,
      ∫ r in (exp 1)..s, g r ≤
        (A ^ 2 / c) * (log (s / exp 1)) ^ (2 * c) + M ^ 2 * (log (s / exp 1)) ^ 2) := by
  intro H g
  have he : 1 < exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hepos : 0 < exp 1 := zero_lt_one.trans he
  let g_dom : ℝ → ℝ := fun r ↦
    (2 * A ^ 2) * (r⁻¹ * (log (r / exp 1)) ^ (2 * c - 1)) +
    (2 * M ^ 2) * (r⁻¹ * log (r / exp 1))
  have hg_le_dom : ∀ r ∈ Ioc (exp 1) t, g r ≤ g_dom r := by
    intro r hr
    have hrpos : 0 < r := hepos.trans hr.1
    have hu_pos : 0 < log (r / exp 1) := Real.log_pos ((one_lt_div hepos).mpr hr.1)
    set u : ℝ := log (r / exp 1)
    have hH_nn : 0 ≤ H r := by dsimp [H]; positivity
    have hHr_eq : |H r| ^ (2 : ℝ) = r ^ (2 : ℝ) * (A * u ^ c + M * u) ^ (2 : ℕ) := by
      rw [abs_of_nonneg hH_nn]; dsimp [H]
      rw [Real.mul_rpow hrpos.le (by positivity)]
      congr 1; exact Real.rpow_two _
    have hsq : (A * u ^ c + M * u) ^ 2 ≤ 2 * A ^ 2 * (u ^ c) ^ 2 + 2 * M ^ 2 * u ^ 2 := by
      nlinarith [sq_nonneg (A * u ^ c - M * u)]
    have huc2 : (u ^ c) ^ 2 = u ^ (2 * c) := by
      rw [← Real.rpow_natCast (u ^ c) 2, ← Real.rpow_mul hu_pos.le]; push_cast; ring_nf
    have hr1 : r ^ (-3 : ℝ) * r ^ (2 : ℝ) = r⁻¹ := by
      rw [← Real.rpow_add hrpos, show (-3 : ℝ) + 2 = -1 by norm_num, Real.rpow_neg_one]
    have hu1 : u ^ (-1 : ℝ) * u ^ (2 * c) = u ^ (2 * c - 1) := by
      rw [← Real.rpow_add hu_pos]; ring_nf
    have hu2 : u ^ (-1 : ℝ) * u ^ (2 : ℕ) = u := by
      rw [Real.rpow_neg_one]; field_simp [hu_pos.ne']
    dsimp [g, g_dom]; rw [hHr_eq]
    calc r ^ (-3 : ℝ) * u ^ (-1 : ℝ) * (r ^ (2 : ℝ) * (A * u ^ c + M * u) ^ 2)
        = (r ^ (-3 : ℝ) * r ^ (2 : ℝ)) * u ^ (-1 : ℝ) * (A * u ^ c + M * u) ^ 2 := by ring
      _ = r⁻¹ * u ^ (-1 : ℝ) * (A * u ^ c + M * u) ^ 2 := by rw [hr1]
      _ ≤ r⁻¹ * u ^ (-1 : ℝ) * (2 * A ^ 2 * (u ^ c) ^ 2 + 2 * M ^ 2 * u ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (2 * A ^ 2) * (r⁻¹ * (u ^ (-1 : ℝ) * u ^ (2 * c))) +
          (2 * M ^ 2) * (r⁻¹ * (u ^ (-1 : ℝ) * u ^ 2)) := by rw [huc2]; ring
      _ = (2 * A ^ 2) * (r⁻¹ * u ^ (2 * c - 1)) + (2 * M ^ 2) * (r⁻¹ * u) := by rw [hu1, hu2]
  have hg_nonneg : ∀ r ∈ Ioc (exp 1) t, 0 ≤ g r := fun r hr ↦ by
    have hrpos : 0 < r := hepos.trans hr.1
    have hu_pos : 0 < log (r / exp 1) := Real.log_pos ((one_lt_div hepos).mpr hr.1)
    dsimp [g]; positivity
  have hInner_dom_int_eval : ∀ s ∈ Icc (exp 1) t,
      IntervalIntegrable g_dom volume (exp 1) s ∧
      ∫ r in (exp 1)..s, g_dom r =
        (A ^ 2 / c) * (log (s / exp 1)) ^ (2 * c) + M ^ 2 * (log (s / exp 1)) ^ 2 := by
    intro s hs
    have h1 := integral_inv_mul_log_div_rpow_neg hepos hs.1
      (by linarith : (-1 : ℝ) < 2 * c - 1) (by linarith : 2 * c - 1 < 0)
    have h2_cont : ContinuousOn (fun r : ℝ ↦ r⁻¹ * log (r / exp 1)) (uIcc (exp 1) s) := by
      rw [uIcc_of_le hs.1]; intro r hr
      have hrpos : 0 < r := lt_of_lt_of_le hepos hr.1
      exact ((continuousAt_inv₀ hrpos.ne').mul
        ((continuousAt_id.div_const (exp 1)).log (div_pos hrpos hepos).ne')).continuousWithinAt
    have h2_deriv : ∀ r ∈ uIcc (exp 1) s,
        HasDerivAt (fun x ↦ (log (x / exp 1)) ^ 2 / 2) (r⁻¹ * log (r / exp 1)) r := by
      intro r hr; rw [uIcc_of_le hs.1] at hr
      have hrpos : 0 < r := lt_of_lt_of_le hepos hr.1
      have hlogd : HasDerivAt (fun x ↦ log (x / exp 1)) r⁻¹ r := by
        have hdiv : HasDerivAt (fun x ↦ x / exp 1) (1 / exp 1) r :=
          (hasDerivAt_id r).div_const (exp 1)
        convert hdiv.log (div_pos hrpos hepos).ne' using 1
        field_simp [hepos.ne']
      convert (hlogd.pow 2).div_const 2 using 1; ring
    have h2_eval : ∫ r in (exp 1)..s, r⁻¹ * log (r / exp 1) = (log (s / exp 1)) ^ 2 / 2 := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt h2_deriv h2_cont.intervalIntegrable
      rw [div_self hepos.ne', Real.log_one] at this; simpa using this
    refine ⟨(h1.1.const_mul (2 * A ^ 2)).add (h2_cont.intervalIntegrable.const_mul (2 * M ^ 2)), ?_⟩
    dsimp [g_dom]
    rw [intervalIntegral.integral_add (h1.1.const_mul _) (h2_cont.intervalIntegrable.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      h1.2, h2_eval, show 2 * c - 1 + 1 = 2 * c by ring]
    field_simp [hc_pos.ne']
  have hInner_int : ∀ s ∈ Icc (exp 1) t, IntervalIntegrable g volume (exp 1) s := by
    intro s hs
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
    have hdom_on : IntegrableOn g_dom (Ioc (exp 1) s) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp (hInner_dom_int_eval s hs).1
    have hae : AEStronglyMeasurable g (volume.restrict (Ioc (exp 1) s)) := by
      have hcont : ContinuousOn g (Ioc (exp 1) s) := by
        intro r hr
        have hrpos : 0 < r := hepos.trans hr.1
        have hu_pos : 0 < log (r / exp 1) := Real.log_pos ((one_lt_div hepos).mpr hr.1)
        have hlog_c : ContinuousAt (fun x : ℝ ↦ log (x / exp 1)) r :=
          (continuousAt_id.div_const (exp 1)).log (div_pos hrpos hepos).ne'
        have hH_c : ContinuousAt H r :=
          continuousAt_id.mul ((continuousAt_const.mul
            (hlog_c.rpow_const (Or.inr hc_pos.le))).add (continuousAt_const.mul hlog_c))
        exact (((continuousAt_id.rpow_const (Or.inl hrpos.ne')).mul
          (hlog_c.rpow_const (Or.inl hu_pos.ne'))).mul
          (hH_c.abs.rpow_const (Or.inr (by norm_num)))).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    refine hdom_on.mono' hae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (hg_nonneg r ⟨hr.1, hr.2.trans hs.2⟩)]
    exact hg_le_dom r ⟨hr.1, hr.2.trans hs.2⟩
  have hInner_le : ∀ s ∈ Icc (exp 1) t,
      ∫ r in (exp 1)..s, g r ≤
        (A ^ 2 / c) * (log (s / exp 1)) ^ (2 * c) + M ^ 2 * (log (s / exp 1)) ^ 2 := by
    intro s hs
    rw [← (hInner_dom_int_eval s hs).2, intervalIntegral.integral_of_le hs.1,
      intervalIntegral.integral_of_le hs.1]
    apply setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp (hInner_int s hs))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp (hInner_dom_int_eval s hs).1)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hg_le_dom r ⟨hr.1, hr.2.trans hs.2⟩
  have hInner_mono : MonotoneOn (fun s ↦ ∫ r in (exp 1)..s, g r) (uIcc (exp 1) t) := by
    rw [uIcc_of_le ht]; intro s₁ hs₁ s₂ hs₂ hs₁₂; dsimp only
    have h2 : IntervalIntegrable g volume s₁ s₂ :=
      (hInner_int s₂ hs₂).mono_set (uIcc_subset_uIcc_right (by
        rw [uIcc_of_le hs₂.1]; exact ⟨hs₁.1, hs₁₂⟩))
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInner_int s₁ hs₁) h2]
    have hnn : 0 ≤ ∫ r in s₁..s₂, g r := by
      rw [intervalIntegral.integral_of_le hs₁₂]
      apply setIntegral_nonneg_of_ae_restrict
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hg_nonneg r ⟨lt_of_le_of_lt hs₁.1 hr.1, hr.2.trans hs₂.2⟩
    linarith
  exact ⟨hInner_int, hInner_mono.intervalIntegrable, hInner_le⟩

private lemma neg_z_outer_bound {A c M t : ℝ} (hc_pos : 0 < c) (ht : exp 1 ≤ t) :
    ∫ s in (exp 1)..t,
        ((A ^ 2 / c) * (log (s / exp 1)) ^ (2 * c) + M ^ 2 * (log (s / exp 1)) ^ 2) ≤
      t * ((A ^ 2 / c) * ((log (t / exp 1)) ^ (2 * c + 1) / (2 * c + 1)) +
        M ^ 2 * ((log (t / exp 1)) ^ 3 / 3)) := by
  have hepos : 0 < exp 1 := Real.exp_pos 1
  let U_dom : ℝ → ℝ := fun s ↦
    (A ^ 2 / c) * (log (s / exp 1)) ^ (2 * c) + M ^ 2 * (log (s / exp 1)) ^ 2
  let V_dom : ℝ → ℝ := fun s ↦
    t * ((A ^ 2 / c) * (s⁻¹ * (log (s / exp 1)) ^ (2 * c)) +
      M ^ 2 * (s⁻¹ * (log (s / exp 1)) ^ 2))
  have hU_cont : ContinuousOn U_dom (uIcc (exp 1) t) := by
    rw [uIcc_of_le ht]; intro s hs
    have hspos : 0 < s := lt_of_lt_of_le hepos hs.1
    have hlog_c : ContinuousAt (fun x : ℝ ↦ log (x / exp 1)) s :=
      (continuousAt_id.div_const (exp 1)).log (div_pos hspos hepos).ne'
    exact ((continuousAt_const.mul (hlog_c.rpow_const (Or.inr (by positivity)))).add
      (continuousAt_const.mul (hlog_c.pow 2))).continuousWithinAt
  have hV_cont : ContinuousOn V_dom (uIcc (exp 1) t) := by
    rw [uIcc_of_le ht]; intro s hs
    have hspos : 0 < s := lt_of_lt_of_le hepos hs.1
    have hlog_c : ContinuousAt (fun x : ℝ ↦ log (x / exp 1)) s :=
      (continuousAt_id.div_const (exp 1)).log (div_pos hspos hepos).ne'
    have hinv_c : ContinuousAt (fun x : ℝ ↦ x⁻¹) s := continuousAt_inv₀ hspos.ne'
    exact (continuousAt_const.mul
      ((continuousAt_const.mul (hinv_c.mul (hlog_c.rpow_const (Or.inr (by positivity))))).add
      (continuousAt_const.mul (hinv_c.mul (hlog_c.pow 2))))).continuousWithinAt
  have hOuter_le2 : ∫ s in (exp 1)..t, U_dom s ≤ ∫ s in (exp 1)..t, V_dom s := by
    apply intervalIntegral.integral_mono_on ht hU_cont.intervalIntegrable hV_cont.intervalIntegrable
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le hepos hs.1
    have hst : 1 ≤ t * s⁻¹ := by rw [← div_eq_mul_inv]; exact (one_le_div hspos).mpr hs.2
    have hU_nn : 0 ≤ U_dom s := by
      dsimp [U_dom]
      have : 0 ≤ log (s / exp 1) := Real.log_nonneg ((one_le_div hepos).mpr hs.1)
      positivity
    have hV_eq : V_dom s = (t * s⁻¹) * U_dom s := by dsimp [V_dom, U_dom]; ring
    rw [hV_eq]; nlinarith
  let FV : ℝ → ℝ := fun s ↦
    t * ((A ^ 2 / c) * ((log (s / exp 1)) ^ (2 * c + 1) / (2 * c + 1)) +
      M ^ 2 * ((log (s / exp 1)) ^ 3 / 3))
  have hFV_deriv : ∀ s ∈ Ioo (exp 1) t, HasDerivAt FV (V_dom s) s := by
    intro s hs
    have hspos : 0 < s := hepos.trans hs.1
    have hu_pos : 0 < log (s / exp 1) := Real.log_pos ((one_lt_div hepos).mpr hs.1)
    have hlogd : HasDerivAt (fun x ↦ log (x / exp 1)) s⁻¹ s := by
      have hdiv : HasDerivAt (fun x ↦ x / exp 1) (1 / exp 1) s :=
        (hasDerivAt_id s).div_const (exp 1)
      convert hdiv.log (div_pos hspos hepos).ne' using 1
      field_simp [hepos.ne']
    have h1d : HasDerivAt (fun x ↦ (log (x / exp 1)) ^ (2 * c + 1) / (2 * c + 1))
        (s⁻¹ * (log (s / exp 1)) ^ (2 * c)) s := by
      have hp : HasDerivAt (fun y : ℝ ↦ y ^ (2 * c + 1))
          ((2 * c + 1) * (log (s / exp 1)) ^ ((2 * c + 1) - 1)) (log (s / exp 1)) :=
        Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
      have hcomp : HasDerivAt (fun x ↦ (log (x / exp 1)) ^ (2 * c + 1))
          ((2 * c + 1) * (log (s / exp 1)) ^ ((2 * c + 1) - 1) * s⁻¹) s := by
        simpa [Function.comp_def] using hp.comp s hlogd
      convert hcomp.div_const (2 * c + 1) using 1
      rw [add_sub_cancel_right]
      have h2c1 : 2 * c + 1 ≠ 0 := by positivity
      field_simp [h2c1]
    have h2d : HasDerivAt (fun x ↦ (log (x / exp 1)) ^ 3 / 3)
        (s⁻¹ * (log (s / exp 1)) ^ 2) s := by
      convert (hlogd.pow 3).div_const 3 using 1; ring
    exact ((h1d.const_mul (A ^ 2 / c)).add (h2d.const_mul (M ^ 2))).const_mul t
  have hFV_cont : ContinuousOn FV (Icc (exp 1) t) := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le hepos hs.1
    have hlog_c : ContinuousAt (fun x : ℝ ↦ log (x / exp 1)) s :=
      (continuousAt_id.div_const (exp 1)).log (div_pos hspos hepos).ne'
    exact (continuousAt_const.mul
      ((continuousAt_const.mul
        ((hlog_c.rpow_const (Or.inr (by positivity))).div_const (2 * c + 1))).add
      (continuousAt_const.mul ((hlog_c.pow 3).div_const 3)))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    hFV_cont hFV_deriv hV_cont.intervalIntegrable
  have hFe : FV (exp 1) = 0 := by
    dsimp [FV]
    rw [div_self hepos.ne', Real.log_one,
      Real.zero_rpow (by positivity : (2 * c + 1 : ℝ) ≠ 0)]
    norm_num
  rw [hftc, hFe, sub_zero] at hOuter_le2
  exact hOuter_le2

end Helpers

public section

/-- Counterexample showing that the lifespan bound `T ≤ lifespanBound` fails without the positivity
condition `0 < lifespanExponent b c x z p` (negative case `lifespanExponent = -3 < 0`,
with `z = 0 ≥ 0`): for `a = 1`, `b = 2`, `c = 0`, `x = -2`, `y = -3`, `z = 0`, `p = 2`,
`A = 1`, `B = 1`, `R = exp 1`, `T = exp 5`, the continuous function `H(t) = t / log t` satisfies
`SatisfiesNII` on `[exp 1, exp 5)`, while `lifespanBound < exp 5`. -/
theorem counterexample_neg_lifespanExponent :
    ∃ (H : ℝ → ℝ) (A B R T a b c x y z p : ℝ),
      0 < A ∧ 0 < B ∧ 1 < R ∧ R < T ∧
      ExponentCond a b c x y z p ∧
      0 ≤ z ∧
      lifespanExponent b c x z p < 0 ∧
      SatisfiesNII H A B R T a b c x y z p ∧
      lifespanBound A B R b c x z p < T := by
  refine ⟨fun t ↦ t / log t, 1, 1, exp 1, exp 5, 1, 2, 0, -2, -3, 0, 2,
    by norm_num, by norm_num, Real.one_lt_exp_iff.mpr (by norm_num),
    Real.exp_lt_exp.mpr (by norm_num), ?_, le_rfl, ?_, satisfiesNII_div_log (exp 5), ?_⟩
  · rw [exponentCond_def]
    refine ⟨by norm_num, le_rfl, ?_, by norm_num, by norm_num, by norm_num⟩
    norm_num
  · rw [lifespanExponent_def]
    norm_num
  · rw [lifespanBound_def]
    apply Real.exp_lt_exp.mpr
    have h1 : 2 * log (slicingRadius (exp 1)) ≤ 4 := two_mul_log_slicingRadius_exp_one_le
    have hC : slicingConstC 1 0 0 2 = 1 := by rw [slicingConstC_def]; norm_num
    have hD : slicingConstD 1 0 0 2 = 32 := by rw [slicingConstD_def, hC]; norm_num
    have hE : lifespanExponent 2 0 (-2) 0 2 = -3 := by rw [lifespanExponent_def]; norm_num
    have h2 : ((1 : ℝ)⁻¹ * slicingConstD 1 0 0 2) ^
        (((2 : ℝ) - 1) / lifespanExponent 2 0 (-2) 0 2) ≤ 1 := by
      rw [hD, hE, inv_one, one_mul]
      calc (32 : ℝ) ^ (((2 : ℝ) - 1) / (-3 : ℝ))
          ≤ (32 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 1 := Real.rpow_zero _
    have hmax : max (2 * log (slicingRadius (exp 1)))
        (((1 : ℝ)⁻¹ * slicingConstD 1 0 0 2) ^
          (((2 : ℝ) - 1) / lifespanExponent 2 0 (-2) 0 2)) ≤ 4 :=
      max_le h1 (by linarith)
    linarith

/-- Counterexample showing that no finite lifespan bound holds in the boundary case
`lifespanExponent = 0` (with `z = 0 ≥ 0`): for `a = 1`, `b = 0`, `c = 0`, `x = -1`, `y = -3`,
`z = 0`, `p = 2`, `A = 1`, `B = 1`, `R = exp 1`, the continuous function `H(t) = t` satisfies
`SatisfiesNII` on `[exp 1, T)` for *every* `T > exp 1`, so no finite upper bound on `T` exists
(and the exponent denominator `lifespanExponent` vanishes). -/
theorem counterexample_zero_lifespanExponent :
    ∃ (H : ℝ → ℝ) (A B R a b c x y z p : ℝ),
      0 < A ∧ 0 < B ∧ 1 < R ∧
      ExponentCond a b c x y z p ∧
      0 ≤ z ∧
      lifespanExponent b c x z p = 0 ∧
      ∀ T : ℝ, R < T → SatisfiesNII H A B R T a b c x y z p := by
  refine ⟨id, 1, 1, exp 1, 1, 0, 0, -1, -3, 0, 2,
    by norm_num, by norm_num, Real.one_lt_exp_iff.mpr (by norm_num),
    ?_, le_rfl, ?_, ?_⟩
  · rw [exponentCond_def]
    refine ⟨by norm_num, le_rfl, ?_, by norm_num, by norm_num, by norm_num⟩
    norm_num
  · rw [lifespanExponent_def]
    norm_num
  · intro T _hRT
    have he : 1 < exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    have hepos : 0 < exp 1 := zero_lt_one.trans he
    refine ⟨continuousOn_id, ?_, ?_⟩
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hepos ht.1
      simp [Real.rpow_one, Real.rpow_zero]
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hepos ht.1
      have hlogt : 1 ≤ log t := by simpa using Real.log_le_log hepos ht.1
      have hlogt_pos : 0 < log t := by linarith
      have hsimp : ∀ r ∈ Icc (exp 1) t,
          r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (0 : ℝ) * |r| ^ (2 : ℝ) = r⁻¹ := by
        intro r hr
        have hrpos : 0 < r := lt_of_lt_of_le hepos hr.1
        rw [Real.rpow_zero, mul_one, abs_of_nonneg hrpos.le,
          ← Real.rpow_add hrpos, show (-3 : ℝ) + 2 = -1 by norm_num, Real.rpow_neg_one]
      have hInner_eval : ∀ s ∈ Icc (exp 1) t,
          IntervalIntegrable
            (fun r ↦ r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (0 : ℝ) * |r| ^ (2 : ℝ))
            volume (exp 1) s ∧
          ∫ r in (exp 1)..s,
            r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (0 : ℝ) * |r| ^ (2 : ℝ) = log s - 1 := by
        intro s hs
        have hcont : ContinuousOn (fun r : ℝ ↦ r⁻¹) (uIcc (exp 1) s) := by
          rw [uIcc_of_le hs.1]
          intro r hr
          exact (continuousAt_inv₀ (lt_of_lt_of_le hepos hr.1).ne').continuousWithinAt
        have hint : IntervalIntegrable
            (fun r ↦ r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (0 : ℝ) * |r| ^ (2 : ℝ))
            volume (exp 1) s := by
          refine hcont.intervalIntegrable.congr fun r hr ↦ ?_
          rw [uIoc_of_le hs.1] at hr
          exact (hsimp r ⟨hr.1.le, hr.2.trans hs.2⟩).symm
        have hcongr : ∫ r in (exp 1)..s,
            r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (0 : ℝ) * |r| ^ (2 : ℝ) =
            ∫ r in (exp 1)..s, r⁻¹ := by
          apply intervalIntegral.integral_congr
          intro r hr
          rw [uIcc_of_le hs.1] at hr
          exact hsimp r ⟨hr.1, hr.2.trans hs.2⟩
        have hderiv : ∀ r ∈ uIcc (exp 1) s, HasDerivAt log r⁻¹ r := fun r hr ↦ by
          rw [uIcc_of_le hs.1] at hr
          exact Real.hasDerivAt_log (lt_of_lt_of_le hepos hr.1).ne'
        have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
        rw [Real.log_exp] at heval
        exact ⟨hint, by rw [hcongr, heval]⟩
      have hOuter_cont : ContinuousOn (fun s : ℝ ↦ log s - 1) (uIcc (exp 1) t) := by
        rw [uIcc_of_le ht.1]
        intro s hs
        have hspos : 0 < s := lt_of_lt_of_le hepos hs.1
        exact ((continuousAt_id.log hspos.ne').sub continuousAt_const).continuousWithinAt
      have hOuterInt : IntervalIntegrable
          (fun s ↦ ∫ r in (exp 1)..s,
            r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (0 : ℝ) * |r| ^ (2 : ℝ))
          volume (exp 1) t := by
        refine hOuter_cont.intervalIntegrable.congr fun s hs ↦ ?_
        rw [uIoc_of_le ht.1] at hs
        exact (hInner_eval s ⟨hs.1.le, hs.2⟩).2.symm
      refine ⟨fun s hs ↦ (hInner_eval s hs).1, hOuterInt, ?_⟩
      have hOuter_eq :
          ∫ s in (exp 1)..t,
            (∫ r in (exp 1)..s,
              r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (0 : ℝ) * |id r| ^ (2 : ℝ)) =
          ∫ s in (exp 1)..t, (log s - 1) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht.1] at hs
        simpa only [id_eq] using (hInner_eval s hs).2
      rw [hOuter_eq]
      have hle : ∫ s in (exp 1)..t, (log s - 1) ≤ (t - exp 1) * log t := by
        have h1 : ∫ s in (exp 1)..t, (log s - 1) ≤ ∫ _s in (exp 1)..t, log t := by
          apply intervalIntegral.integral_mono_on ht.1 hOuter_cont.intervalIntegrable
            intervalIntegrable_const
          intro s hs
          have hspos : 0 < s := lt_of_lt_of_le hepos hs.1
          linarith [Real.log_le_log hspos hs.2]
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        exact h1
      rw [one_mul, Real.rpow_neg_one]
      have hmul : (log t)⁻¹ * (∫ s in (exp 1)..t, (log s - 1)) ≤ t - exp 1 := by
        calc (log t)⁻¹ * (∫ s in (exp 1)..t, (log s - 1))
            ≤ (log t)⁻¹ * ((t - exp 1) * log t) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hlogt_pos.le)
          _ = t - exp 1 := by field_simp [hlogt_pos.ne']
      dsimp [id]
      linarith

/-- Counterexample showing that the lifespan bound `T ≤ lifespanBound` fails without the
non-negativity condition `0 ≤ z`, even when `ExponentCond a b c x y z p` and
`0 < lifespanExponent b c x z p` both hold: for `a = 1`, `b = 0`, `c = 1 / 50000`, `x = 0`,
`y = -3`, `z = -1`, `p = 2`, `B = 1`, `R = exp 1`, `T = exp 5`,
`A = slicingConstD 1 (1 / 50000) (-1) 2`, the continuous function
`H(t) = t * (A * (log (t / exp 1)) ^ c + (1 / 16) * log (t / exp 1))` satisfies `SatisfiesNII`
on `[exp 1, exp 5)`, while `lifespanBound ≤ exp 4 < exp 5`. -/
theorem counterexample_neg_z :
    ∃ (H : ℝ → ℝ) (A B R T a b c x y z p : ℝ),
      0 < A ∧ 0 < B ∧ 1 < R ∧ R < T ∧
      ExponentCond a b c x y z p ∧
      z < 0 ∧
      0 < lifespanExponent b c x z p ∧
      SatisfiesNII H A B R T a b c x y z p ∧
      lifespanBound A B R b c x z p < T := by
  let c : ℝ := 1 / 50000
  let A : ℝ := slicingConstD 1 c (-1) 2
  let M : ℝ := 1 / 16
  let H : ℝ → ℝ := fun t ↦ t * (A * (log (t / exp 1)) ^ c + M * log (t / exp 1))
  have hc_pos : 0 < c := by dsimp [c]; norm_num
  have hExp : ExponentCond 1 0 c 0 (-3) (-1) 2 := by
    rw [exponentCond_def]; dsimp [c]
    refine ⟨by norm_num, le_rfl, ?_, by norm_num, by norm_num, by norm_num⟩
    norm_num
  have hC_eq : slicingConstC 1 c (-1) 2 = c := by rw [slicingConstC_def]; norm_num
  have hA_eq : A = (2 : ℝ) ^ (c + 2) * 4 * c := by
    dsimp [A]; rw [slicingConstD_def, hC_eq]
    rw [show (c + (2 + (-1 + 1) * (2 - 1)) / (2 - 1) ^ 2 : ℝ) = c + 2 by ring,
      show (2 / (2 - 1) ^ 2 : ℝ) = 2 by norm_num,
      show (1 / (2 - 1) : ℝ) = 1 by norm_num, Real.rpow_one,
      show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  have hA_pos : 0 < A := by rw [hA_eq]; positivity
  have h2c_le2 : (2 : ℝ) ^ c ≤ 2 := by
    calc (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [c]; norm_num)
      _ = 2 := Real.rpow_one 2
  have hA_le : A ≤ 32 * c := by
    rw [hA_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    nlinarith [h2c_le2, hc_pos]
  have h4_2c_le2 : (4 : ℝ) ^ (2 * c) ≤ 2 := by
    calc (4 : ℝ) ^ (2 * c) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [c]; norm_num)
      _ = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
  have hEff : 0 < lifespanExponent 0 c 0 (-1) 2 := by
    rw [lifespanExponent_def]; dsimp [c]; norm_num
  refine ⟨H, A, 1, exp 1, exp 5, 1, 0, c, 0, -3, -1, 2,
    hA_pos, by norm_num, Real.one_lt_exp_iff.mpr (by norm_num),
    Real.exp_lt_exp.mpr (by norm_num), hExp, by norm_num, hEff, ?_, ?_⟩
  · have hepos : 0 < exp 1 := Real.exp_pos 1
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hepos ht.1
      have hlog_cont : ContinuousAt (fun x : ℝ ↦ log (x / exp 1)) t :=
        (continuousAt_id.div_const (exp 1)).log (div_pos htpos hepos).ne'
      exact (continuousAt_id.mul
        ((continuousAt_const.mul (hlog_cont.rpow_const (Or.inr hc_pos.le))).add
          (continuousAt_const.mul hlog_cont))).continuousWithinAt
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hepos ht.1
      have hlog_nn : 0 ≤ log (t / exp 1) := Real.log_nonneg ((one_le_div hepos).mpr ht.1)
      rw [Real.rpow_one, neg_zero, Real.rpow_zero, mul_one]; dsimp [H]
      have hMnn : 0 ≤ M * log (t / exp 1) := by dsimp [M]; positivity
      nlinarith
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hepos ht.1
      have hlogt_lt5 : log t < 5 := by simpa using Real.log_lt_log htpos ht.2
      have hlog_tr : log (t / exp 1) = log t - 1 := by
        rw [Real.log_div htpos.ne' hepos.ne', Real.log_exp]
      have hlog_tr_nn : 0 ≤ log (t / exp 1) := Real.log_nonneg ((one_le_div hepos).mpr ht.1)
      have hlog_tr_le4 : log (t / exp 1) ≤ 4 := by linarith
      rcases neg_z_inner_bound (M := M) hA_pos hc_pos (by dsimp [c]; norm_num)
          (by dsimp [M]; norm_num) ht.1 with ⟨hInner_int, hOuter_int, hInner_le⟩
      refine ⟨hInner_int, hOuter_int, ?_⟩
      let g : ℝ → ℝ := fun r ↦ r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (-1 : ℝ) * |H r| ^ (2 : ℝ)
      let U_dom : ℝ → ℝ := fun s ↦
        (A ^ 2 / c) * (log (s / exp 1)) ^ (2 * c) + M ^ 2 * (log (s / exp 1)) ^ 2
      have hU_cont : ContinuousOn U_dom (uIcc (exp 1) t) := by
        rw [uIcc_of_le ht.1]; intro s hs
        have hspos : 0 < s := lt_of_lt_of_le hepos hs.1
        have hlog_c : ContinuousAt (fun x : ℝ ↦ log (x / exp 1)) s :=
          (continuousAt_id.div_const (exp 1)).log (div_pos hspos hepos).ne'
        exact ((continuousAt_const.mul (hlog_c.rpow_const (Or.inr (by positivity)))).add
          (continuousAt_const.mul (hlog_c.pow 2))).continuousWithinAt
      have hOuter_le1 : ∫ s in (exp 1)..t, (∫ r in (exp 1)..s, g r) ≤
          ∫ s in (exp 1)..t, U_dom s :=
        intervalIntegral.integral_mono_on ht.1 hOuter_int hU_cont.intervalIntegrable hInner_le
      have hOuter_le2 := neg_z_outer_bound (A := A) (M := M) hc_pos ht.1
      rw [one_mul, Real.rpow_zero, one_mul]
      set u : ℝ := log (t / exp 1)
      have hu_pow : u ^ (2 * c + 1) = u ^ (2 * c) * u :=
        Real.rpow_add_one' hlog_tr_nn (by positivity)
      have hu2c_le : u ^ (2 * c) ≤ 2 :=
        (Real.rpow_le_rpow hlog_tr_nn hlog_tr_le4 (by positivity)).trans h4_2c_le2
      have hterm1 : (A ^ 2 / c) * (u ^ (2 * c + 1) / (2 * c + 1)) ≤ (2048 * c) * u := by
        rw [hu_pow]
        have h1 : u ^ (2 * c) * u / (2 * c + 1) ≤ u ^ (2 * c) * u :=
          div_le_self (by positivity) (by linarith)
        have h2 : A ^ 2 / c ≤ 1024 * c := by
          rw [div_le_iff₀ hc_pos]; nlinarith [hA_le, hA_pos]
        have h3 : u ^ (2 * c) * u ≤ 2 * u := mul_le_mul_of_nonneg_right hu2c_le hlog_tr_nn
        have h4 : (A ^ 2 / c) * (u ^ (2 * c) * u / (2 * c + 1)) ≤ (1024 * c) * (2 * u) :=
          mul_le_mul h2 (h1.trans h3) (by positivity) (by positivity)
        linarith
      have hterm2 : M ^ 2 * (u ^ 3 / 3) ≤ (1 / 48 : ℝ) * u := by
        have hu2 : u ^ 2 ≤ 16 := by nlinarith
        rw [show u ^ 3 = u ^ 2 * u by ring]; dsimp [M]; nlinarith [hlog_tr_nn]
      have hsum_le : (A ^ 2 / c) * (u ^ (2 * c + 1) / (2 * c + 1)) + M ^ 2 * (u ^ 3 / 3) ≤
          M * u := by
        have hc_num : 2048 * c + 1 / 48 ≤ M := by dsimp [c, M]; norm_num
        nlinarith [hterm1, hterm2, hc_num, hlog_tr_nn]
      calc ∫ s in (exp 1)..t, (∫ r in (exp 1)..s, g r)
          ≤ ∫ s in (exp 1)..t, U_dom s := hOuter_le1
        _ ≤ t * ((A ^ 2 / c) * (u ^ (2 * c + 1) / (2 * c + 1)) + M ^ 2 * (u ^ 3 / 3)) := hOuter_le2
        _ ≤ t * (M * u) := mul_le_mul_of_nonneg_left hsum_le htpos.le
        _ ≤ H t := by
            dsimp [H, u]
            apply mul_le_mul_of_nonneg_left _ htpos.le
            have hpow_nn : 0 ≤ A * (log (t / exp 1)) ^ c :=
              mul_nonneg hA_pos.le (Real.rpow_nonneg hlog_tr_nn c)
            linarith
  · rw [lifespanBound_def]
    apply Real.exp_lt_exp.mpr
    have h1 : 2 * log (slicingRadius (exp 1)) ≤ 4 := two_mul_log_slicingRadius_exp_one_le
    have hAD : A⁻¹ * slicingConstD 1 c (-1) 2 = 1 := inv_mul_cancel₀ hA_pos.ne'
    rw [hAD, Real.one_rpow]
    have hmax : max (2 * log (slicingRadius (exp 1))) 1 ≤ 4 := max_le h1 (by norm_num)
    linarith

end

end Papers.arxiv_2504_19107
