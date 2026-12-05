module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18428.ZygmundSpace

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Logarithmic Modulus of Continuity in `L^∞(0, T; L log L(I))`

This module formalizes the logarithmic modulus `logModulus` (`r ↦ 1 / log (1 + 1 / r)` for `r > 0`)
and Appendix A's space-time modulus-of-continuity lemma (`\label{modulus of continuity}`),
together with specializations to closed intervals `I = [A, B]` of length `≥ h`, to `I = univ` (`ℝ`),
and to `2 P`-periodic profiles on `[-P, P)`, plus a compiling counterexample showing necessity of
`h ≤ |I|` on short non-periodic intervals.

## Main declarations

* `logModulus`: logarithmic modulus `r ↦ 1 / log (1 + 1 / r)` (`r > 0`) and `0` (`r ≤ 0`), with
  `continuous_logModulus`, `monotone_logModulus`, `tendsto_logModulus_nhdsWithin_zero`, and
  `self_le_logModulus`.
* `setIntegral_abs_le_three_mul_llogLNorm_mul_logModulus`: sharp small-set `L¹` bound in terms of
  `llogLNorm` and `logModulus`.
* `abs_sub_le_six_mul_logModulus_of_interval`, `abs_sub_le_six_mul_logModulus_Icc`,
  `abs_sub_le_six_mul_logModulus_univ`, `abs_sub_le_six_mul_logModulus_periodic`,
  `abs_sub_le_six_mul_logModulus_periodic_all_gamma`: space-time modulus of continuity.
* `modulus_of_continuity_counterexample_short_interval`: compiling counterexample showing failure
  of the unguarded modulus of continuity on a short open interval when `h > |I|`.

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* `\label{modulus of continuity}`: `logModulus`,
  `setIntegral_abs_le_three_mul_llogLNorm_mul_logModulus`,
  `abs_sub_le_six_mul_logModulus_of_interval`, `abs_sub_le_six_mul_logModulus_Icc`,
  `abs_sub_le_six_mul_logModulus_univ`, `abs_sub_le_six_mul_logModulus_periodic`,
  `abs_sub_le_six_mul_logModulus_periodic_all_gamma`,
  `modulus_of_continuity_counterexample_short_interval`.

## Formalization notes

* In `\label{modulus of continuity}`, the spatial averaging step averages in `x` over an interval
  of length `h` inside `I`; on a bounded interval `I` (or period cell `I_P`) of length `< h`, no
  such subinterval exists and the stated bound fails
  (`modulus_of_continuity_counterexample_short_interval`). When `I` contains an interval of length
  `h` around `x` (in particular for `I = ℝ`, for `I = [A, B]` with `h ≤ B - A`, or for
  `2 P`-periodic functions with `h ≤ 2 P` and arbitrary `γ ≥ 0`), the bound holds with the exact
  constant `6`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_18428

/-! ### Logarithmic modulus `logModulus` -/

/-- Logarithmic modulus of continuity `ω(r) = 1 / log (1 + 1 / r)` for `r > 0` and `0` for
`r ≤ 0`. -/
noncomputable def logModulus (r : ℝ) : ℝ :=
  if 0 < r then 1 / Real.log (1 + 1 / r) else 0

/-- Definitional unfolding of `logModulus`. -/
theorem logModulus_def :
    logModulus = fun r : ℝ ↦ if 0 < r then 1 / Real.log (1 + 1 / r) else 0 := by rfl

@[simp, grind =]
theorem logModulus_of_pos {r : ℝ} (hr : 0 < r) :
    logModulus r = 1 / Real.log (1 + 1 / r) := by simp [logModulus, hr]

theorem logModulus_nonpos_eq_zero {r : ℝ} (hr : r ≤ 0) : logModulus r = 0 := by
  simp [logModulus, not_lt.2 hr]

@[simp, grind =]
theorem logModulus_zero : logModulus 0 = 0 := logModulus_nonpos_eq_zero le_rfl

/-- Strict positivity of `logModulus r` for `r > 0`. -/
theorem logModulus_pos {r : ℝ} (hr : 0 < r) : 0 < logModulus r := by
  rw [logModulus_of_pos hr]
  exact div_pos zero_lt_one (Real.log_pos (lt_add_of_pos_right 1 (div_pos zero_lt_one hr)))

/-- Nonnegativity of `logModulus r` for all `r : ℝ`. -/
theorem logModulus_nonneg (r : ℝ) : 0 ≤ logModulus r := by
  by_cases hr : 0 < r
  · exact (logModulus_pos hr).le
  · rw [logModulus_nonpos_eq_zero (not_lt.1 hr)]

/-- Monotonicity of `logModulus` on all of `ℝ`. -/
theorem monotone_logModulus : Monotone logModulus := by
  intro a b hab
  by_cases ha : 0 < a
  · have hb : 0 < b := ha.trans_le hab
    rw [logModulus_of_pos ha, logModulus_of_pos hb]
    have h1b : 1 < 1 + 1 / b := lt_add_of_pos_right 1 (div_pos zero_lt_one hb)
    have hdiv : 1 + 1 / b ≤ 1 + 1 / a := add_le_add_right (one_div_le_one_div_of_le ha hab) 1
    exact one_div_le_one_div_of_le (Real.log_pos h1b) (Real.log_le_log (zero_lt_one.trans h1b) hdiv)
  · rw [logModulus_nonpos_eq_zero (not_lt.1 ha)]
    exact logModulus_nonneg b

/-- Monotonicity of `logModulus` on `[0, ∞)`. -/
theorem monotoneOn_logModulus : MonotoneOn logModulus (Ici 0) :=
  monotone_logModulus.monotoneOn _

/-- Vanishing of `logModulus r` as `r → 0⁺`. -/
theorem tendsto_logModulus_nhdsWithin_zero :
    Tendsto logModulus (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ ↦ 1 + r⁻¹) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left (𝓝[>] 0) 1 tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun r : ℝ ↦ (Real.log (1 + r⁻¹))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp h1)
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [logModulus_of_pos hr, one_div]

/-- Global continuity of `logModulus` on `ℝ`. -/
theorem continuous_logModulus : Continuous logModulus := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht
    exact (logModulus_nonpos_eq_zero ht.le).symm
  · rw [ContinuousAt, logModulus_zero, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ :=
      Metric.tendsto_nhdsWithin_nhds.1 tendsto_logModulus_nhdsWithin_zero ε hε
    refine ⟨δ, hδ, fun t ht_dist ↦ ?_⟩
    by_cases ht0 : 0 < t
    · exact hclose ht0 ht_dist
    · rw [logModulus_nonpos_eq_zero (not_lt.1 ht0), dist_self]; exact hε
  · have hev : logModulus =ᶠ[𝓝 r] fun t ↦ 1 / Real.log (1 + 1 / t) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact logModulus_of_pos ht
    have h1r : 1 < 1 + 1 / r := lt_add_of_pos_right 1 (div_pos zero_lt_one hgt)
    have h_in : ContinuousAt (fun t : ℝ ↦ 1 + 1 / t) r :=
      continuousAt_const.add (continuousAt_const.div continuousAt_id hgt.ne')
    have h_log : ContinuousAt (fun t : ℝ ↦ Real.log (1 + 1 / t)) r :=
      (Real.continuousAt_log (zero_lt_one.trans h1r).ne').comp_of_eq h_in rfl
    exact (continuousAt_const.div h_log (Real.log_pos h1r).ne').congr hev.symm

/-- Continuity of `logModulus` on `[0, ∞)`. -/
theorem continuousOn_logModulus : ContinuousOn logModulus (Ici 0) :=
  continuous_logModulus.continuousOn

/-- Pointwise linear lower bound `r ≤ logModulus r` for all `r ≥ 0`. -/
theorem self_le_logModulus {r : ℝ} (hr : 0 ≤ r) : r ≤ logModulus r := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · rw [logModulus_of_pos hpos]
    have h1r : 1 < 1 + 1 / r := lt_add_of_pos_right 1 (div_pos zero_lt_one hpos)
    have hlog_le : Real.log (1 + 1 / r) ≤ 1 / r := by
      have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans h1r)
      linarith
    rw [le_div_iff₀ (Real.log_pos h1r)]
    have hmul := mul_le_mul_of_nonneg_left hlog_le hpos.le
    linarith [mul_one_div_cancel hpos.ne']

/-! ### Small-set `L log L` integrability bound -/

private lemma log_le_two_div_exp_mul_sqrt {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ (2 / Real.exp 1) * Real.sqrt t := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.2 ht) (Real.exp_pos 1))
  rw [Real.log_div (Real.sqrt_pos.2 ht).ne' (Real.exp_ne_zero 1), Real.log_sqrt ht.le,
    Real.log_exp] at h1
  linarith [show 2 * (Real.sqrt t / Real.exp 1) = (2 / Real.exp 1) * Real.sqrt t by ring]

private lemma half_log_one_add_le_log_exp_add_div_log {y : ℝ} (hy : 0 < y) :
    (1 / 2) * Real.log (1 + y) ≤ Real.log (Real.exp 1 + y / Real.log (1 + y)) := by
  have h1y : 1 < 1 + y := lt_add_of_pos_right 1 hy
  have hlogy_pos : 0 < Real.log (1 + y) := Real.log_pos h1y
  have hsqrt_le : Real.sqrt (1 + y) ≤ Real.exp 1 + y / Real.log (1 + y) := by
    by_cases hge : Real.exp 1 ≤ 1 + y
    · have hmul_le : Real.sqrt (1 + y) * Real.log (1 + y) ≤
          Real.exp 1 * Real.log (1 + y) + y := by
        have hbound := log_le_two_div_exp_mul_sqrt (zero_lt_one.trans h1y)
        have hsq : Real.sqrt (1 + y) * ((2 / Real.exp 1) * Real.sqrt (1 + y)) =
            (2 / Real.exp 1) * (1 + y) := by
          rw [mul_left_comm, Real.mul_self_sqrt (zero_lt_one.trans h1y).le]
        have he2 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
        have h2e_le1 : 2 / Real.exp 1 ≤ 1 := (div_le_one (Real.exp_pos 1)).2 he2
        have hlog1 : 1 ≤ Real.log (1 + y) := by
          have h := Real.log_le_log (Real.exp_pos 1) hge; rwa [Real.log_exp] at h
        calc Real.sqrt (1 + y) * Real.log (1 + y)
            ≤ Real.sqrt (1 + y) * ((2 / Real.exp 1) * Real.sqrt (1 + y)) :=
              mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)
          _ = (2 / Real.exp 1) * (1 + y) := hsq
          _ ≤ 1 * (1 + y) := mul_le_mul_of_nonneg_right h2e_le1 (zero_lt_one.trans h1y).le
          _ ≤ Real.exp 1 * Real.log (1 + y) + y := by nlinarith [Real.exp_pos 1]
      have hdiv := (le_div_iff₀ hlogy_pos).2 hmul_le
      have hrhs : (Real.exp 1 * Real.log (1 + y) + y) / Real.log (1 + y) =
          Real.exp 1 + y / Real.log (1 + y) := by field_simp [hlogy_pos.ne']
      linarith
    · have hlt : 1 + y < Real.exp 1 := not_le.1 hge
      have hsq_e : Real.sqrt (1 + y) ≤ Real.exp 1 := by
        calc Real.sqrt (1 + y)
            ≤ Real.sqrt (Real.exp 1 * Real.exp 1) :=
              Real.sqrt_le_sqrt (hlt.le.trans
                (le_mul_of_one_le_right (Real.exp_pos 1).le (Real.one_le_exp zero_le_one)))
          _ = Real.exp 1 := Real.sqrt_mul_self (Real.exp_pos 1).le
      linarith [div_pos hy hlogy_pos]
  have hlog := Real.log_le_log (Real.sqrt_pos.2 (zero_lt_one.trans h1y)) hsqrt_le
  rw [Real.log_sqrt (zero_lt_one.trans h1y).le] at hlog
  linarith

private lemma one_le_log_exp_add_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ Real.log (Real.exp 1 + x) := by
  have h := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ Real.exp 1 + x)
  rwa [Real.log_exp] at h

/-- Small-set `L¹` integrability bound in terms of `llogLNorm` and `logModulus`:
for any set `s` with `μ s ≤ ENNReal.ofReal δ` (`δ > 0`) and `g ∈ L log L(μ)`,
`∫ x in s, |g x| ∂μ ≤ 3 * llogLNorm g μ * logModulus δ`. -/
theorem setIntegral_abs_le_three_mul_llogLNorm_mul_logModulus {α : Type*} [MeasurableSpace α]
    {g : α → ℝ} {μ : Measure α} (hg : MemLlogL g μ) {s : Set α}
    {δ : ℝ} (hδ : 0 < δ) (hμs : μ s ≤ ENNReal.ofReal δ) :
    ∫ x in s, |g x| ∂μ ≤ 3 * llogLNorm g μ * logModulus δ := by
  have hg_int : Integrable g μ := hg.integrable
  have hμs_fin : μ s < ∞ := hμs.trans_lt ENNReal.ofReal_lt_top
  suffices h_eps : ∀ c : ℝ, 0 < c → llogLNorm g μ ≤ c →
      ∫ x in s, |g x| ∂μ ≤ 3 * c * logModulus δ by
    by_cases hM0 : llogLNorm g μ = 0
    · rw [hM0, mul_zero, zero_mul]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hmod0 : logModulus δ ≠ 0 := (logModulus_pos hδ).ne'
      have hmod_pos : 0 < 3 * logModulus δ := mul_pos (by norm_num) (logModulus_pos hδ)
      set c := ε / (3 * logModulus δ)
      have hc0 : 0 < c := div_pos hε hmod_pos
      have hle := h_eps c hc0 (hM0 ▸ hc0.le)
      have heq : 3 * c * logModulus δ = ε := by simp only [c]; field_simp [hmod0]
      linarith
    · exact h_eps (llogLNorm g μ) (lt_of_le_of_ne (llogLNorm_nonneg g μ) (Ne.symm hM0)) le_rfl
  intro c hc0 hc_ge
  set cNN : ℝ≥0 := ⟨c, hc0.le⟩
  have hlint_le : ∫⁻ x, zygmundYoung (‖g x‖₊ / cNN) ∂μ ≤ 1 :=
    lintegral_zygmund_div_le_one hg hc0 hc_ge
  set y : ℝ := 1 / δ
  have hy_pos : 0 < y := div_pos zero_lt_one hδ
  have hlog_pos : 0 < Real.log (1 + y) := Real.log_pos (lt_add_of_pos_right 1 hy_pos)
  set lam : ℝ := y / Real.log (1 + y)
  have hlam_pos : 0 < lam := div_pos hy_pos hlog_pos
  have hpt : ∀ x : α, |g x| ≤
      c * lam + c * (2 / Real.log (1 + y)) *
        ((|g x| / c) * Real.log (Real.exp 1 + |g x| / c)) := fun x ↦ by
    set u : ℝ := |g x| / c
    have hu_nn : 0 ≤ u := div_nonneg (abs_nonneg _) hc0.le
    have hx_eq : |g x| = c * u := by simp only [u]; field_simp [hc0.ne']
    have hlog_u_nn : 0 ≤ Real.log (Real.exp 1 + u) :=
      zero_le_one.trans (one_le_log_exp_add_nonneg hu_nn)
    by_cases hle : u ≤ lam
    · have hterm2 : 0 ≤ c * (2 / Real.log (1 + y)) * (u * Real.log (Real.exp 1 + u)) :=
        mul_nonneg (mul_nonneg hc0.le (div_nonneg zero_le_two hlog_pos.le))
          (mul_nonneg hu_nn hlog_u_nn)
      linarith [mul_le_mul_of_nonneg_left hle hc0.le]
    · have hlog_ge : (1 / 2) * Real.log (1 + y) ≤ Real.log (Real.exp 1 + u) :=
        (half_log_one_add_le_log_exp_add_div_log hy_pos).trans
          (Real.log_le_log (add_pos (Real.exp_pos 1) hlam_pos) (by linarith [not_le.1 hle]))
      have hu_le : u ≤ (2 / Real.log (1 + y)) * (u * Real.log (Real.exp 1 + u)) := by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_ge hu_nn)
          (div_nonneg zero_le_two hlog_pos.le)
        have hlhs : (2 / Real.log (1 + y)) * (u * ((1 / 2) * Real.log (1 + y))) = u := by
          field_simp [hlog_pos.ne']
        linarith
      linarith [mul_le_mul_of_nonneg_left hu_le hc0.le, mul_nonneg hc0.le hlam_pos.le]
  have hmeas_z : AEStronglyMeasurable
      (fun x ↦ (|g x| / c) * Real.log (Real.exp 1 + |g x| / c)) μ := by
    have hcont : Continuous (fun z : ℝ ↦ (|z| / c) * Real.log (Real.exp 1 + |z| / c)) :=
      (continuous_abs.div_const c).mul <|
        Real.continuousOn_log.comp_continuous (continuous_const.add (continuous_abs.div_const c))
          fun z ↦ (add_pos_of_pos_of_nonneg (Real.exp_pos 1)
            (div_nonneg (abs_nonneg z) hc0.le)).ne'
    exact hcont.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hnn_z : ∀ᵐ x ∂μ, 0 ≤ (|g x| / c) * Real.log (Real.exp 1 + |g x| / c) :=
    Eventually.of_forall fun x ↦ mul_nonneg (div_nonneg (abs_nonneg _) hc0.le)
      (zero_le_one.trans (one_le_log_exp_add_nonneg (div_nonneg (abs_nonneg _) hc0.le)))
  have hlint_eq : ∫⁻ x, ENNReal.ofReal ((|g x| / c) * Real.log (Real.exp 1 + |g x| / c)) ∂μ =
      ∫⁻ x, zygmundYoung (‖g x‖₊ / cNN) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [zygmundYoung_apply]
    have hcoe : ((‖g x‖₊ / cNN : ℝ≥0) : ℝ) = |g x| / c := by
      rw [NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs]; rfl
    rw [hcoe]
  have hz_int : Integrable (fun x ↦ (|g x| / c) * Real.log (Real.exp 1 + |g x| / c)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas_z hnn_z).1
      (hlint_eq ▸ (hlint_le.trans_lt ENNReal.one_lt_top).ne)
  have hz_set_le : ∫ x in s, (|g x| / c) * Real.log (Real.exp 1 + |g x| / c) ∂μ ≤ 1 := by
    refine (setIntegral_le_integral hz_int hnn_z).trans ?_
    refine (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal hz_int hnn_z, hlint_eq, ENNReal.ofReal_one]
    exact hlint_le
  have hfin : IsFiniteMeasure (μ.restrict s) := ⟨by simp [hμs_fin]⟩
  have hconst_int : IntegrableOn (fun _ : α ↦ c * lam) s μ := integrableOn_const hμs_fin.ne
  have hrhs_int := hconst_int.add (hz_int.integrableOn.const_mul (c * (2 / Real.log (1 + y))))
  have hμs_real : μ.real s ≤ δ := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμs).trans_eq (ENNReal.toReal_ofReal hδ.le)
  calc ∫ x in s, |g x| ∂μ
      ≤ ∫ x in s, (c * lam + c * (2 / Real.log (1 + y)) *
          ((|g x| / c) * Real.log (Real.exp 1 + |g x| / c))) ∂μ :=
        integral_mono hg_int.abs.integrableOn hrhs_int hpt
    _ = μ.real s * (c * lam) + c * (2 / Real.log (1 + y)) *
          (∫ x in s, (|g x| / c) * Real.log (Real.exp 1 + |g x| / c) ∂μ) := by
        rw [integral_add hconst_int (hz_int.integrableOn.const_mul _), setIntegral_const,
          smul_eq_mul, integral_const_mul]
    _ ≤ δ * (c * lam) + c * (2 / Real.log (1 + y)) * 1 := by gcongr
    _ = 3 * c * logModulus δ := by
        rw [logModulus_of_pos hδ]; simp only [lam, y]; field_simp [hδ.ne', hlog_pos.ne']; ring

/-! ### 2D Space-Time Modulus of Continuity -/

/-- Interval-integrability bound along a 1D slice from `MemLlogL`: for `[p, q] ⊆ I`,
`∫ ξ in Icc p q, |g ξ| ≤ 3 * llogLNorm g (volume.restrict I) * logModulus (q - p)`. -/
theorem setIntegral_Icc_abs_le_three_mul_llogLNorm_mul_logModulus
    {I : Set ℝ} {g : ℝ → ℝ} (hg : MemLlogL g (volume.restrict I))
    {p q : ℝ} (hpq : p ≤ q) (hsub : Icc p q ⊆ I) :
    ∫ ξ in Icc p q, |g ξ| ≤
      3 * llogLNorm g (volume.restrict I) * logModulus (q - p) := by
  rcases hpq.eq_or_lt with rfl | hlt
  · rw [setIntegral_measure_zero _ (by simp), sub_self, logModulus_zero, mul_zero]
  · have hμ : (volume.restrict I) (Icc p q) ≤ ENNReal.ofReal (q - p) := by
      rw [Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hsub,
        Real.volume_Icc]
    have hbound := setIntegral_abs_le_three_mul_llogLNorm_mul_logModulus hg
      (sub_pos.2 hlt) hμ
    rwa [Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left hsub] at hbound

private lemma temporal_shift_le_of_interval
    {I : Set ℝ} {T Cx Ct : ℝ} {w wx wt : ℝ → ℝ → ℝ}
    (hCx_nn : 0 ≤ Cx) (hCt_nn : 0 ≤ Ct)
    (hwx_ftc : ∀ t ∈ Ioo 0 T, ∀ p ∈ I, ∀ q ∈ I, p ≤ q →
      |w q t - w p t| ≤ ∫ ξ in Icc p q, |wx ξ t|)
    (hwt_ftc : ∀ ξ ∈ I, ∀ t₁ ∈ Ioo 0 T, ∀ t₂ ∈ Ioo 0 T, t₁ ≤ t₂ →
      |w ξ t₂ - w ξ t₁| ≤ ∫ s in Icc t₁ t₂, |wt ξ s|)
    (hwt_meas : AEStronglyMeasurable (Function.uncurry wt)
      ((volume.restrict I).prod (volume.restrict (Ioo 0 T))))
    (hwx_bound : ∀ t ∈ Ioo 0 T,
      MemLlogL (fun ξ ↦ wx ξ t) (volume.restrict I) ∧
        llogLNorm (fun ξ ↦ wx ξ t) (volume.restrict I) ≤ Cx)
    (hwt_bound : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
      MemLlogL (fun ξ ↦ wt ξ s) (volume.restrict I) ∧
        llogLNorm (fun ξ ↦ wt ξ s) (volume.restrict I) ≤ Ct)
    {x t h a b : ℝ} (hh_pos : 0 < h) (hx : x ∈ I) (ht0 : 0 < t) (hth : t + h < T)
    (hab_eq : b - a = h) (hx_ab : x ∈ Icc a b) (hab_sub : Icc a b ⊆ I) :
    |w x (t + h) - w x t| ≤ (6 * Cx + 3 * Ct) * logModulus h := by
  have ht_mem : t ∈ Ioo 0 T := ⟨ht0, by linarith⟩
  have hth_mem : t + h ∈ Ioo 0 T := ⟨by linarith, hth⟩
  have hosc : ∀ s ∈ Ioo 0 T, ∀ y ∈ Icc a b, |w y s - w x s| ≤ 3 * Cx * logModulus h := by
    intro s hs y hy
    rcases le_total x y with hxy | hyx
    · have hsub : Icc x y ⊆ I := (Icc_subset_Icc hx_ab.1 hy.2).trans hab_sub
      have hftc := hwx_ftc s hs x hx y (hab_sub hy) hxy
      have hll := setIntegral_Icc_abs_le_three_mul_llogLNorm_mul_logModulus
        (hwx_bound s hs).1 hxy hsub
      exact (hftc.trans hll).trans <| mul_le_mul
        (mul_le_mul_of_nonneg_left (hwx_bound s hs).2 (by norm_num))
        (monotone_logModulus (by linarith [hx_ab.1, hy.2]))
        (logModulus_nonneg _) (by positivity)
    · have hsub : Icc y x ⊆ I := (Icc_subset_Icc hy.1 hx_ab.2).trans hab_sub
      have hftc := hwx_ftc s hs y (hab_sub hy) x hx hyx
      rw [abs_sub_comm] at hftc
      have hll := setIntegral_Icc_abs_le_three_mul_llogLNorm_mul_logModulus
        (hwx_bound s hs).1 hyx hsub
      exact (hftc.trans hll).trans <| mul_le_mul
        (mul_le_mul_of_nonneg_left (hwx_bound s hs).2 (by norm_num))
        (monotone_logModulus (by linarith [hy.1, hx_ab.2]))
        (logModulus_nonneg _) (by positivity)
  have hpt_y : ∀ y ∈ Icc a b, |w x (t + h) - w x t| ≤
      6 * Cx * logModulus h + ∫ s in Icc t (t + h), |wt y s| := by
    intro y hy
    have h1 : |w x (t + h) - w y (t + h)| ≤ 3 * Cx * logModulus h := by
      rw [abs_sub_comm]; exact hosc (t + h) hth_mem y hy
    have h2 : |w y t - w x t| ≤ 3 * Cx * logModulus h := hosc t ht_mem y hy
    have h3 := hwt_ftc y (hab_sub hy) t ht_mem (t + h) hth_mem (by linarith)
    linarith [abs_sub_le (w x (t + h)) (w y (t + h)) (w x t),
      abs_sub_le (w y (t + h)) (w y t) (w x t)]
  have hofReal_bochner_le : ∀ (g : ℝ → ℝ) (E : Set ℝ),
      ENNReal.ofReal (∫ s in E, |g s|) ≤ ∫⁻ s in E, ENNReal.ofReal |g s| := fun g E ↦ by
    by_cases hint : IntegrableOn (fun s ↦ |g s|) E volume
    · exact (ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ abs_nonneg _)).le
    · simp [integral_undef hint]
  set J : Set ℝ := Icc a b
  set K : Set ℝ := Icc t (t + h)
  have hK_sub : K ⊆ Ioo 0 T := fun s hs ↦ ⟨ht0.trans_le hs.1, hs.2.trans_lt hth⟩
  have hvolJ : volume J = ENNReal.ofReal h := by rw [Real.volume_Icc, hab_eq]
  have hmeas_JK : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal |wt p.1 p.2|)
      ((volume.restrict J).prod (volume.restrict K)) := by
    have h1 := hwt_meas.mono_measure <| Measure.prod_mono (Measure.restrict_mono hab_sub le_rfl)
      (Measure.restrict_mono hK_sub le_rfl)
    exact ENNReal.measurable_ofReal.comp_aemeasurable h1.norm.aemeasurable
  have hinner_bound : ∀ᵐ s ∂(volume.restrict K),
      ∫⁻ y in J, ENNReal.ofReal |wt y s| ≤ ENNReal.ofReal (3 * Ct * logModulus h) := by
    filter_upwards [ae_mono (Measure.restrict_mono hK_sub le_rfl) hwt_bound] with s ⟨hm_s, hn_s⟩
    have hint_I : IntegrableOn (fun ξ ↦ |wt ξ s|) I volume := hm_s.integrable.abs
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_I.mono_set hab_sub)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hll := setIntegral_Icc_abs_le_three_mul_llogLNorm_mul_logModulus
      hm_s (by linarith : a ≤ b) hab_sub
    rw [hab_eq] at hll
    exact hll.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn_s (by norm_num)) (logModulus_nonneg h))
  have hdouble_bound : ∫⁻ y in J, (∫⁻ s in K, ENNReal.ofReal |wt y s|) ≤
      ENNReal.ofReal h * ENNReal.ofReal (3 * Ct * logModulus h) := by
    rw [← lintegral_prod _ hmeas_JK, lintegral_prod_symm _ hmeas_JK]
    calc ∫⁻ s in K, (∫⁻ y in J, ENNReal.ofReal |wt y s|)
        ≤ ∫⁻ _ in K, ENNReal.ofReal (3 * Ct * logModulus h) := lintegral_mono_ae hinner_bound
      _ = ENNReal.ofReal h * ENNReal.ofReal (3 * Ct * logModulus h) := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, mul_comm]
          congr 2; ring
  have hlhs_bound : ENNReal.ofReal h * ENNReal.ofReal |w x (t + h) - w x t| ≤
      ENNReal.ofReal h * ENNReal.ofReal ((6 * Cx + 3 * Ct) * logModulus h) := by
    calc ENNReal.ofReal h * ENNReal.ofReal |w x (t + h) - w x t|
        = ∫⁻ _ in J, ENNReal.ofReal |w x (t + h) - w x t| := by
          rw [lintegral_const, Measure.restrict_apply_univ, hvolJ, mul_comm]
      _ ≤ ∫⁻ y in J, (ENNReal.ofReal (6 * Cx * logModulus h) +
            ∫⁻ s in K, ENNReal.ofReal |wt y s|) := by
          refine setLIntegral_mono' measurableSet_Icc fun y hy ↦ ?_
          refine (ENNReal.ofReal_le_ofReal (hpt_y y hy)).trans (ENNReal.ofReal_add_le.trans ?_)
          gcongr
          exact hofReal_bochner_le _ K
      _ = ENNReal.ofReal h * ENNReal.ofReal (6 * Cx * logModulus h) +
            ∫⁻ y in J, (∫⁻ s in K, ENNReal.ofReal |wt y s|) := by
          rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
            hvolJ, mul_comm]
      _ ≤ ENNReal.ofReal h * ENNReal.ofReal (6 * Cx * logModulus h) +
            ENNReal.ofReal h * ENNReal.ofReal (3 * Ct * logModulus h) := by gcongr
      _ = ENNReal.ofReal h * ENNReal.ofReal ((6 * Cx + 3 * Ct) * logModulus h) := by
          rw [← mul_add, ← ENNReal.ofReal_add
            (mul_nonneg (by positivity) (logModulus_nonneg h))
            (mul_nonneg (by positivity) (logModulus_nonneg h))]
          ring_nf
  have hmul_inv := mul_le_mul_of_nonneg_left (a := (ENNReal.ofReal h)⁻¹) hlhs_bound zero_le
  rw [← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hh_pos).ne' ENNReal.ofReal_ne_top,
    one_mul, one_mul] at hmul_inv
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (logModulus_nonneg h))).1 hmul_inv

/-- **Space-time modulus of continuity** via spatial averaging over an explicit subinterval
`[a, b] ⊆ I` of length `b - a = h` containing `x`: given spatial and temporal FTC bounds against
`wx`, `wt` and uniform slicewise `L log L(I)` bounds summing to `C_mod`, one has
`|w (x + γ) (t + h) - w x t| ≤ 6 * C_mod * (logModulus γ + logModulus h)`. -/
theorem abs_sub_le_six_mul_logModulus_of_interval
    {I : Set ℝ} {T C_mod : ℝ}
    {w wx wt : ℝ → ℝ → ℝ}
    (hwx_ftc : ∀ t ∈ Ioo 0 T, ∀ p ∈ I, ∀ q ∈ I, p ≤ q →
      |w q t - w p t| ≤ ∫ ξ in Icc p q, |wx ξ t|)
    (hwt_ftc : ∀ ξ ∈ I, ∀ t₁ ∈ Ioo 0 T, ∀ t₂ ∈ Ioo 0 T, t₁ ≤ t₂ →
      |w ξ t₂ - w ξ t₁| ≤ ∫ s in Icc t₁ t₂, |wt ξ s|)
    (hwt_meas : AEStronglyMeasurable (Function.uncurry wt)
      ((volume.restrict I).prod (volume.restrict (Ioo 0 T))))
    {Cx Ct : ℝ} (hCx_nn : 0 ≤ Cx) (hCt_nn : 0 ≤ Ct) (hC_sum : Cx + Ct ≤ C_mod)
    (hwx_bound : ∀ t ∈ Ioo 0 T,
      MemLlogL (fun ξ ↦ wx ξ t) (volume.restrict I) ∧
        llogLNorm (fun ξ ↦ wx ξ t) (volume.restrict I) ≤ Cx)
    (hwt_bound : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
      MemLlogL (fun ξ ↦ wt ξ s) (volume.restrict I) ∧
        llogLNorm (fun ξ ↦ wt ξ s) (volume.restrict I) ≤ Ct)
    {x γ t h : ℝ} (hγ : 0 ≤ γ) (hh : 0 ≤ h)
    (hx : x ∈ I) (hxγ : x + γ ∈ I) (hseg_γ : Icc x (x + γ) ⊆ I)
    (ht0 : 0 < t) (hth : t + h < T)
    {a b : ℝ} (hab_eq : b - a = h) (hx_ab : x ∈ Icc a b) (hab_sub : Icc a b ⊆ I) :
    |w (x + γ) (t + h) - w x t| ≤ 6 * C_mod * (logModulus γ + logModulus h) := by
  have hth_mem : t + h ∈ Ioo 0 T := ⟨by linarith, hth⟩
  have hspatial_γ : |w (x + γ) (t + h) - w x (t + h)| ≤ 3 * Cx * logModulus γ := by
    have hftc := hwx_ftc (t + h) hth_mem x hx (x + γ) hxγ (by linarith)
    have hll := setIntegral_Icc_abs_le_three_mul_llogLNorm_mul_logModulus
      (hwx_bound (t + h) hth_mem).1 (by linarith) hseg_γ
    rw [show x + γ - x = γ by ring] at hll
    exact (hftc.trans hll).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hwx_bound (t + h) hth_mem).2 (by norm_num))
      (logModulus_nonneg γ)
  have htemporal_h : |w x (t + h) - w x t| ≤ (6 * Cx + 3 * Ct) * logModulus h := by
    rcases hh.eq_or_lt with rfl | hh_pos
    · simp
    · exact temporal_shift_le_of_interval hCx_nn hCt_nn hwx_ftc hwt_ftc hwt_meas
        hwx_bound hwt_bound hh_pos hx ht0 hth hab_eq hx_ab hab_sub
  have htri := abs_sub_le (w (x + γ) (t + h)) (w x (t + h)) (w x t)
  calc |w (x + γ) (t + h) - w x t|
      ≤ 3 * Cx * logModulus γ + (6 * Cx + 3 * Ct) * logModulus h := by
        linarith [hspatial_γ, htemporal_h]
    _ ≤ 6 * C_mod * logModulus γ + 6 * C_mod * logModulus h :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) (logModulus_nonneg γ))
          (mul_le_mul_of_nonneg_right (by linarith) (logModulus_nonneg h))
    _ = 6 * C_mod * (logModulus γ + logModulus h) := by ring

/-- Specialization of the space-time modulus of continuity to a closed interval `I = Icc A B`
when `0 ≤ h ≤ B - A`. -/
theorem abs_sub_le_six_mul_logModulus_Icc
    {A B T C_mod : ℝ} {w wx wt : ℝ → ℝ → ℝ}
    (hwx_ftc : ∀ t ∈ Ioo 0 T, ∀ p ∈ Icc A B, ∀ q ∈ Icc A B, p ≤ q →
      |w q t - w p t| ≤ ∫ ξ in Icc p q, |wx ξ t|)
    (hwt_ftc : ∀ ξ ∈ Icc A B, ∀ t₁ ∈ Ioo 0 T, ∀ t₂ ∈ Ioo 0 T, t₁ ≤ t₂ →
      |w ξ t₂ - w ξ t₁| ≤ ∫ s in Icc t₁ t₂, |wt ξ s|)
    (hwt_meas : AEStronglyMeasurable (Function.uncurry wt)
      ((volume.restrict (Icc A B)).prod (volume.restrict (Ioo 0 T))))
    {Cx Ct : ℝ} (hCx_nn : 0 ≤ Cx) (hCt_nn : 0 ≤ Ct) (hC_sum : Cx + Ct ≤ C_mod)
    (hwx_bound : ∀ t ∈ Ioo 0 T,
      MemLlogL (fun ξ ↦ wx ξ t) (volume.restrict (Icc A B)) ∧
        llogLNorm (fun ξ ↦ wx ξ t) (volume.restrict (Icc A B)) ≤ Cx)
    (hwt_bound : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
      MemLlogL (fun ξ ↦ wt ξ s) (volume.restrict (Icc A B)) ∧
        llogLNorm (fun ξ ↦ wt ξ s) (volume.restrict (Icc A B)) ≤ Ct)
    {x γ t h : ℝ} (hγ : 0 ≤ γ) (hh : 0 ≤ h) (hh_len : h ≤ B - A)
    (hx : x ∈ Icc A B) (hxγ : x + γ ∈ Icc A B)
    (ht0 : 0 < t) (hth : t + h < T) :
    |w (x + γ) (t + h) - w x t| ≤ 6 * C_mod * (logModulus γ + logModulus h) := by
  set a : ℝ := min x (B - h)
  set b : ℝ := a + h
  have ha_ge : A ≤ a := le_min hx.1 (by linarith)
  have hb_le : b ≤ B := by linarith [min_le_right x (B - h)]
  have hx_ab : x ∈ Icc a b := by
    refine ⟨min_le_left _ _, ?_⟩
    rcases le_total x (B - h) with hle | hge
    · simp only [b, a, min_eq_left hle]; linarith
    · simp only [b, a, min_eq_right hge]; linarith [hx.2]
  exact abs_sub_le_six_mul_logModulus_of_interval hwx_ftc hwt_ftc
    hwt_meas hCx_nn hCt_nn hC_sum hwx_bound hwt_bound hγ hh hx hxγ
    (Icc_subset_Icc hx.1 hxγ.2) ht0 hth (by simp [b]) hx_ab (Icc_subset_Icc ha_ge hb_le)

/-- Specialization of the space-time modulus of continuity to the whole real line `I = univ` (`ℝ`),
valid unconditionally for all `x ∈ ℝ`, `γ ≥ 0`, `h ≥ 0`, and `t ∈ (0, T - h)`. -/
theorem abs_sub_le_six_mul_logModulus_univ
    {T C_mod : ℝ} {w wx wt : ℝ → ℝ → ℝ}
    (hwx_ftc : ∀ t ∈ Ioo 0 T, ∀ p q : ℝ, p ≤ q →
      |w q t - w p t| ≤ ∫ ξ in Icc p q, |wx ξ t|)
    (hwt_ftc : ∀ ξ : ℝ, ∀ t₁ ∈ Ioo 0 T, ∀ t₂ ∈ Ioo 0 T, t₁ ≤ t₂ →
      |w ξ t₂ - w ξ t₁| ≤ ∫ s in Icc t₁ t₂, |wt ξ s|)
    (hwt_meas : AEStronglyMeasurable (Function.uncurry wt)
      (volume.prod (volume.restrict (Ioo 0 T))))
    {Cx Ct : ℝ} (hCx_nn : 0 ≤ Cx) (hCt_nn : 0 ≤ Ct) (hC_sum : Cx + Ct ≤ C_mod)
    (hwx_bound : ∀ t ∈ Ioo 0 T,
      MemLlogL (fun ξ ↦ wx ξ t) volume ∧ llogLNorm (fun ξ ↦ wx ξ t) volume ≤ Cx)
    (hwt_bound : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
      MemLlogL (fun ξ ↦ wt ξ s) volume ∧ llogLNorm (fun ξ ↦ wt ξ s) volume ≤ Ct)
    {x γ t h : ℝ} (hγ : 0 ≤ γ) (hh : 0 ≤ h) (ht0 : 0 < t) (hth : t + h < T) :
    |w (x + γ) (t + h) - w x t| ≤ 6 * C_mod * (logModulus γ + logModulus h) :=
  abs_sub_le_six_mul_logModulus_of_interval (I := univ)
    (fun s hs p _ q _ hpq ↦ hwx_ftc s hs p q hpq)
    (fun ξ _ t₁ ht₁ t₂ ht₂ hle ↦ hwt_ftc ξ t₁ ht₁ t₂ ht₂ hle)
    (by simpa using hwt_meas) hCx_nn hCt_nn hC_sum
    (by simpa using hwx_bound) (by simpa using hwt_bound)
    hγ hh (mem_univ x) (mem_univ (x + γ)) (subset_univ _) ht0 hth
    (a := x) (b := x + h) (by ring) ⟨le_rfl, by linarith⟩ (subset_univ _)

private lemma aestronglyMeasurable_shift_Ico {P : ℝ} {g : ℝ → ℝ}
    (hg_mem : AEStronglyMeasurable g (volume.restrict (Ico (-P) P)))
    {p q d : ℝ} (hsub : (fun ξ ↦ ξ - d) '' Ico p q ⊆ Ico (-P) P)
    (hshift : ∀ ξ, g (ξ - d) = g ξ) :
    AEStronglyMeasurable g (volume.restrict (Ico p q)) := by
  have hmeas_sub := hg_mem.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hqe : QuasiMeasurePreserving (fun ξ : ℝ ↦ ξ - d)
      (volume.restrict (Ico p q)) (volume.restrict ((fun ξ ↦ ξ - d) '' Ico p q)) := by
    have hfm : Measurable (fun ξ : ℝ ↦ ξ - d) := measurable_id.sub_const d
    refine ⟨hfm.aemeasurable, Measure.AbsolutelyContinuous.mk fun E hE hnull ↦ ?_⟩
    rw [Measure.restrict_apply hE] at hnull
    rw [Measure.map_apply hfm hE, Measure.restrict_apply (hfm hE)]
    have hpre : ((fun ξ ↦ ξ - d) ⁻¹' E) ∩ Ico p q =
        (fun ξ : ℝ ↦ ξ + (-d)) ⁻¹' (E ∩ (fun ξ ↦ ξ - d) '' Ico p q) := by
      ext ξ; simp only [mem_inter_iff, mem_preimage, mem_image, sub_eq_add_neg]
      refine ⟨fun ⟨hEξ, hIξ⟩ ↦ ⟨hEξ, ξ, hIξ, rfl⟩, fun ⟨hEξ, η, hIη, heq⟩ ↦ ⟨hEξ, ?_⟩⟩
      have hηξ : η = ξ := add_right_cancel heq
      exact hηξ ▸ hIη
    rw [hpre, measure_preimage_add_right]
    exact hnull
  exact (hmeas_sub.comp_quasiMeasurePreserving hqe).congr (Eventually.of_forall hshift)

private lemma setLIntegral_shift_Ico (F : ℝ → ℝ≥0∞) {p q r s d : ℝ}
    (himg : (fun η ↦ η + d) '' Ico r s = Ico p q) (hshift : ∀ η, F (η + d) = F η) :
    ∫⁻ ξ in Ico p q, F ξ = ∫⁻ η in Ico r s, F η := by
  rw [← himg, ← (measurePreserving_add_right volume d).setLIntegral_comp_emb
    (measurableEmbedding_addRight d) F (Ico r s)]
  exact lintegral_congr hshift

private lemma period_llogL_Icc {P : ℝ} (hP : 0 < P) {g : ℝ → ℝ}
    (hg_per : ∀ ξ, g (ξ + 2 * P) = g ξ)
    (hg_mem : MemLlogL g (volume.restrict (Ico (-P) P))) (a : ℝ) :
    MemLlogL g (volume.restrict (Icc a (a + 2 * P))) ∧
      llogLNorm g (volume.restrict (Icc a (a + 2 * P))) =
        llogLNorm g (volume.restrict (Ico (-P) P)) := by
  have hg_shift : ∀ (m : ℤ) (ξ : ℝ), g (ξ + (m : ℝ) * (2 * P)) = g ξ := fun m ξ ↦ by
    simpa [mul_comm] using Function.Periodic.int_mul hg_per m ξ
  set k : ℤ := ⌊(a + P) / (2 * P)⌋
  have h2P : (0 : ℝ) < 2 * P := by linarith
  have hk_lo : (k : ℝ) * (2 * P) ≤ a + P := (le_div_iff₀ h2P).1 (Int.floor_le _)
  have hk_hi : a + P < ((k : ℝ) + 1) * (2 * P) := (div_lt_iff₀ h2P).1 (Int.lt_floor_add_one _)
  set s₀ : ℝ := a - (k : ℝ) * (2 * P)
  have hs₀_lo : -P ≤ s₀ := by dsimp [s₀]; linarith
  have hs₀_hi : s₀ ≤ P := by dsimp [s₀]; linarith
  set mid : ℝ := P + (k : ℝ) * (2 * P)
  have ha_le_mid : a ≤ mid := by dsimp [mid]; linarith
  have hmid_le : mid ≤ a + 2 * P := by dsimp [mid]; linarith
  set d₁ : ℝ := (k : ℝ) * (2 * P)
  set d₂ : ℝ := ((k : ℝ) + 1) * (2 * P)
  have hmeas_all : AEStronglyMeasurable g (volume.restrict (Icc a (a + 2 * P))) := by
    have hm1 := aestronglyMeasurable_shift_Ico (P := P) hg_mem.aestronglyMeasurable
      (p := a) (q := mid) (d := d₁)
      (by
        rintro _ ⟨ξ, ⟨h1, h2⟩, rfl⟩
        exact ⟨by dsimp [d₁]; linarith, by dsimp [d₁, mid] at *; linarith⟩)
      (fun ξ ↦ by simpa [d₁, sub_add_cancel] using (hg_shift k (ξ - d₁)).symm)
    have hm2 := aestronglyMeasurable_shift_Ico (P := P) hg_mem.aestronglyMeasurable
      (p := mid) (q := a + 2 * P) (d := d₂)
      (by
        rintro _ ⟨ξ, ⟨h1, h2⟩, rfl⟩
        exact ⟨by dsimp [d₂, mid] at *; linarith, by dsimp [d₂] at *; linarith⟩)
      (fun ξ ↦ by
        have := hg_shift (k + 1) (ξ - d₂); push_cast at this
        simpa [d₂, sub_add_cancel] using this.symm)
    have hm_Ico : AEStronglyMeasurable g (volume.restrict (Ico a (a + 2 * P))) := by
      rw [← Ico_union_Ico_eq_Ico ha_le_mid hmid_le]
      exact aestronglyMeasurable_union_iff.2 ⟨hm1, hm2⟩
    rwa [Measure.restrict_congr_set Ico_ae_eq_Icc] at hm_Ico
  have hlint_eq : ∀ F : ℝ → ℝ≥0∞, (∀ ξ, F (ξ + 2 * P) = F ξ) →
      ∫⁻ ξ in Icc a (a + 2 * P), F ξ = ∫⁻ ξ in Ico (-P) P, F ξ := by
    intro F hF_per
    have hF_int : ∀ (m : ℤ) (ξ : ℝ), F (ξ + (m : ℝ) * (2 * P)) = F ξ := fun m ξ ↦ by
      simpa [mul_comm] using Function.Periodic.int_mul hF_per m ξ
    have hlhs : ∫⁻ ξ in Icc a (a + 2 * P), F ξ = ∫⁻ ξ in Ico a (a + 2 * P), F ξ :=
      setLIntegral_congr Ico_ae_eq_Icc.symm
    rw [hlhs, ← Ico_union_Ico_eq_Ico ha_le_mid hmid_le,
      lintegral_union (A := Ico a mid) (B := Ico mid (a + 2 * P)) measurableSet_Ico
        (Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h2.1 h1.2)]
    have hI1 := setLIntegral_shift_Ico F (p := a) (q := mid) (r := s₀) (s := P) (d := d₁)
      (by
        ext ξ; refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨ξ - d₁,
          ⟨by dsimp [s₀, d₁] at *; linarith, by dsimp [mid, d₁] at *; linarith⟩,
          sub_add_cancel ξ d₁⟩⟩
        rintro ⟨η, ⟨h1, h2⟩, rfl⟩
        exact ⟨by dsimp [s₀, d₁] at *; linarith, by dsimp [mid, d₁] at *; linarith⟩)
      (fun η ↦ hF_int k η)
    have hI2 := setLIntegral_shift_Ico F (p := mid) (q := a + 2 * P) (r := -P) (s := s₀) (d := d₂)
      (by
        ext ξ; refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨ξ - d₂,
          ⟨by dsimp [mid, d₂] at *; linarith, by dsimp [s₀, d₂] at *; linarith⟩,
          sub_add_cancel ξ d₂⟩⟩
        rintro ⟨η, ⟨h1, h2⟩, rfl⟩
        exact ⟨by dsimp [mid, d₂] at *; linarith, by dsimp [s₀, d₂] at *; linarith⟩)
      (fun η ↦ by have := hF_int (k + 1) η; push_cast at this; exact this)
    rw [hI1, hI2, add_comm,
      ← lintegral_union (A := Ico (-P) s₀) (B := Ico s₀ P) measurableSet_Ico
        (Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h2.1 h1.2),
      Ico_union_Ico_eq_Ico hs₀_lo hs₀_hi]
  have helux_eq : eLuxemburgNorm zygmundYoung g (volume.restrict (Icc a (a + 2 * P))) =
      eLuxemburgNorm zygmundYoung g (volume.restrict (Ico (-P) P)) := by
    simp only [eLuxemburgNorm_def]
    congr 1; ext c; congr 1; ext _
    rw [hlint_eq (fun ξ ↦ zygmundYoung (‖g ξ‖₊ / c)) (fun ξ ↦ by simp [hg_per ξ])]
  exact ⟨memLlogL_iff.2 (memOrlicz_iff.2 ⟨hmeas_all, helux_eq ▸ hg_mem.eLuxemburgNorm_lt_top⟩),
    by simp only [llogLNorm_def, helux_eq]⟩

/-- Specialization of the space-time modulus of continuity to `2 P`-periodic functions in space
(`P > 0`, `I_P = Ico (-P) P`), valid for all `x ∈ ℝ`, `0 ≤ γ ≤ 2 P`, and `0 ≤ h ≤ 2 P` with
`t ∈ (0, T - h)`. -/
theorem abs_sub_le_six_mul_logModulus_periodic
    {P T C_mod : ℝ} (hP : 0 < P)
    {w wx wt : ℝ → ℝ → ℝ}
    (hwx_per : ∀ ξ t, wx (ξ + 2 * P) t = wx ξ t)
    (hwt_per : ∀ ξ s, wt (ξ + 2 * P) s = wt ξ s)
    (hwx_ftc : ∀ t ∈ Ioo 0 T, ∀ p q : ℝ, p ≤ q →
      |w q t - w p t| ≤ ∫ ξ in Icc p q, |wx ξ t|)
    (hwt_ftc : ∀ ξ : ℝ, ∀ t₁ ∈ Ioo 0 T, ∀ t₂ ∈ Ioo 0 T, t₁ ≤ t₂ →
      |w ξ t₂ - w ξ t₁| ≤ ∫ s in Icc t₁ t₂, |wt ξ s|)
    (hwt_meas : AEStronglyMeasurable (Function.uncurry wt)
      (volume.prod (volume.restrict (Ioo 0 T))))
    {Cx Ct : ℝ} (hCx_nn : 0 ≤ Cx) (hCt_nn : 0 ≤ Ct) (hC_sum : Cx + Ct ≤ C_mod)
    (hwx_bound : ∀ t ∈ Ioo 0 T,
      MemLlogL (fun ξ ↦ wx ξ t) (volume.restrict (Ico (-P) P)) ∧
        llogLNorm (fun ξ ↦ wx ξ t) (volume.restrict (Ico (-P) P)) ≤ Cx)
    (hwt_bound : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
      MemLlogL (fun ξ ↦ wt ξ s) (volume.restrict (Ico (-P) P)) ∧
        llogLNorm (fun ξ ↦ wt ξ s) (volume.restrict (Ico (-P) P)) ≤ Ct)
    {x γ t h : ℝ} (hγ : 0 ≤ γ) (hγ_len : γ ≤ 2 * P)
    (hh : 0 ≤ h) (hh_len : h ≤ 2 * P) (ht0 : 0 < t) (hth : t + h < T) :
    |w (x + γ) (t + h) - w x t| ≤ 6 * C_mod * (logModulus γ + logModulus h) :=
  abs_sub_le_six_mul_logModulus_Icc (A := x) (B := x + 2 * P)
    (fun s hs p _ q _ hpq ↦ hwx_ftc s hs p q hpq)
    (fun ξ _ t₁ ht₁ t₂ ht₂ hle ↦ hwt_ftc ξ t₁ ht₁ t₂ ht₂ hle)
    (hwt_meas.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))
    hCx_nn hCt_nn hC_sum
    (fun s hs ↦ by
      obtain ⟨hm, heq⟩ := period_llogL_Icc hP (fun ξ ↦ hwx_per ξ s) (hwx_bound s hs).1 x
      exact ⟨hm, heq ▸ (hwx_bound s hs).2⟩)
    (by
      filter_upwards [hwt_bound] with s hs
      obtain ⟨hm, heq⟩ := period_llogL_Icc hP (fun ξ ↦ hwt_per ξ s) hs.1 x
      exact ⟨hm, heq ▸ hs.2⟩)
    hγ hh (by linarith) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ ht0 hth

/-! ### Counterexample on Short Non-Periodic Intervals (`h > |I|`) -/

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : Real.log 2 ≥ 1 / 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h
    linarith
  have h2 : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num at *
    linarith
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  exact Real.exp_le_exp.2 h2

/-- **Counterexample on a short non-periodic interval**: on `I = Ioo 0 (1 / 10000)` with `T = 2`,
`w x t = t` (`wx = 0`, `wt = 1`), `C_mod = 1 / 20`, `x = 1 / 20000`, `γ = 0`, `t = 1 / 2`, and
`h = 1`, all unguarded hypotheses of the modulus-of-continuity lemma hold (`|w| ≤ 2` on
`I × (0, T)`, `wx = 0`, `wt = 1`, and
`sup_t llogLNorm (wx · t) + sup_t llogLNorm (wt · t) ≤ C_mod`), yet
`|w (x + γ) (t + h) - w x t| = 1 > 6 * C_mod * (logModulus γ + logModulus h)`. -/
theorem modulus_of_continuity_counterexample_short_interval :
    let I : Set ℝ := Ioo 0 (1 / 10000); let T : ℝ := 2; let C_mod : ℝ := 1 / 20
    let w : ℝ → ℝ → ℝ := fun _ t ↦ t; let wx : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let wt : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    (∀ ξ ∈ I, ∀ s ∈ Ioo 0 T, |w ξ s| ≤ 2) ∧
    (∀ s ∈ Ioo 0 T, ∀ p ∈ I, ∀ q ∈ I, p ≤ q → |w q s - w p s| ≤ ∫ ξ in Icc p q, |wx ξ s|) ∧
    (∀ ξ ∈ I, ∀ t₁ ∈ Ioo 0 T, ∀ t₂ ∈ Ioo 0 T, t₁ ≤ t₂ →
      |w ξ t₂ - w ξ t₁| ≤ ∫ s in Icc t₁ t₂, |wt ξ s|) ∧
    (∀ s ∈ Ioo 0 T, MemLlogL (fun ξ ↦ wx ξ s) (volume.restrict I) ∧
      MemLlogL (fun ξ ↦ wt ξ s) (volume.restrict I) ∧
      llogLNorm (fun ξ ↦ wx ξ s) (volume.restrict I) +
        llogLNorm (fun ξ ↦ wt ξ s) (volume.restrict I) ≤ C_mod) ∧
    ∃ x ∈ I, ∃ t : ℝ, 0 < t ∧ t + 1 < T ∧
      6 * C_mod * (logModulus 0 + logModulus 1) < |w (x + 0) (t + 1) - w x t| := by
  dsimp only
  refine ⟨fun _ _ _ hs ↦ (abs_of_pos hs.1).trans_le hs.2.le,
    fun _ _ _ _ _ _ _ ↦ by simp, ?_, ?_, ?_⟩
  · intro _ _ t₁ _ t₂ _ hle
    rw [abs_of_nonneg (sub_nonneg.2 hle)]
    simp only [abs_one, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hle), le_rfl]
  · intro _ _
    have hvolI : volume (Ioo (0 : ℝ) (1 / 10000)) = ENNReal.ofReal (1 / 10000) := by
      simp [Real.volume_Ioo]
    have hwx_zero := llogLNorm_zero (volume.restrict (Ioo (0 : ℝ) (1 / 10000)))
    have hmem0 := MemLlogL.zero (volume.restrict (Ioo (0 : ℝ) (1 / 10000)))
    set cNN : ℝ≥0 := ⟨1 / 20, by norm_num⟩
    have hc0 : (0 : ℝ≥0) < cNN := by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 20)
    have hdiv_le : ∫⁻ _ in Ioo (0 : ℝ) (1 / 10000), zygmundYoung (‖(1 : ℝ)‖₊ / cNN) ≤ 1 := by
      have hval : (‖(1 : ℝ)‖₊ / cNN : ℝ≥0) = 20 := by
        ext; rw [NNReal.coe_div, nnNorm_one, NNReal.coe_one]
        change (1 : ℝ) / (1 / 20) = 20; norm_num
      have hnn20 : 0 ≤ 20 * Real.log (Real.exp 1 + 20) :=
        mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Real.exp_pos 1]))
      rw [lintegral_const, Measure.restrict_apply_univ, hvolI, hval, zygmundYoung_apply,
        show ((20 : ℝ≥0) : ℝ) = 20 by norm_num, ← ENNReal.ofReal_mul hnn20]
      refine ENNReal.ofReal_le_one.2 ?_
      have h1 := Real.log_le_sub_one_of_pos (add_pos (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 20))
      nlinarith [exp_one_le_four]
    have helux := (eLuxemburgNorm_le_coe_iff isYoungFunction_zygmundYoung
      aestronglyMeasurable_const hc0).2 hdiv_le
    have hmem1 : MemLlogL (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioo 0 (1 / 10000))) :=
      memLlogL_iff.2 (memOrlicz_iff.2
        ⟨aestronglyMeasurable_const, helux.trans_lt ENNReal.coe_lt_top⟩)
    have hnorm1 : llogLNorm (fun _ : ℝ ↦ (1 : ℝ))
        (volume.restrict (Ioo 0 (1 / 10000))) ≤ 1 / 20 := by
      rw [llogLNorm_def]
      have htoReal := ENNReal.toReal_mono ENNReal.coe_ne_top helux
      rwa [ENNReal.coe_toReal] at htoReal
    exact ⟨hmem0, hmem1, by linarith⟩
  · refine ⟨1 / 20000, ⟨by norm_num, by norm_num⟩, 1 / 2, by norm_num, by norm_num, ?_⟩
    rw [logModulus_zero, zero_add, logModulus_of_pos zero_lt_one]
    have hlog2 : 1 / 2 ≤ Real.log (1 + 1 / (1 : ℝ)) := by
      rw [show (1 + 1 / (1 : ℝ)) = 2 by norm_num]
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h; linarith
    have hdiv2 : 1 / Real.log (1 + 1 / (1 : ℝ)) ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
    rw [show |(1 / 2 : ℝ) + 1 - 1 / 2| = 1 by norm_num]; linarith


/-- Periodic space-time modulus of continuity valid for **all** `γ ≥ 0` (without `γ ≤ 2 P`) when
`w` itself is `2 P`-periodic in space and `0 ≤ h ≤ 2 P`. -/
theorem abs_sub_le_six_mul_logModulus_periodic_all_gamma
    {P T C_mod : ℝ} (hP : 0 < P)
    {w wx wt : ℝ → ℝ → ℝ}
    (hw_per : ∀ ξ t, t ∈ Ioo 0 T → w (ξ + 2 * P) t = w ξ t)
    (hwx_per : ∀ ξ t, wx (ξ + 2 * P) t = wx ξ t)
    (hwt_per : ∀ ξ s, wt (ξ + 2 * P) s = wt ξ s)
    (hwx_ftc : ∀ t ∈ Ioo 0 T, ∀ p q : ℝ, p ≤ q →
      |w q t - w p t| ≤ ∫ ξ in Icc p q, |wx ξ t|)
    (hwt_ftc : ∀ ξ : ℝ, ∀ t₁ ∈ Ioo 0 T, ∀ t₂ ∈ Ioo 0 T, t₁ ≤ t₂ →
      |w ξ t₂ - w ξ t₁| ≤ ∫ s in Icc t₁ t₂, |wt ξ s|)
    (hwt_meas : AEStronglyMeasurable (Function.uncurry wt)
      (volume.prod (volume.restrict (Ioo 0 T))))
    {Cx Ct : ℝ} (hCx_nn : 0 ≤ Cx) (hCt_nn : 0 ≤ Ct) (hC_sum : Cx + Ct ≤ C_mod)
    (hwx_bound : ∀ t ∈ Ioo 0 T,
      MemLlogL (fun ξ ↦ wx ξ t) (volume.restrict (Ico (-P) P)) ∧
        llogLNorm (fun ξ ↦ wx ξ t) (volume.restrict (Ico (-P) P)) ≤ Cx)
    (hwt_bound : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
      MemLlogL (fun ξ ↦ wt ξ s) (volume.restrict (Ico (-P) P)) ∧
        llogLNorm (fun ξ ↦ wt ξ s) (volume.restrict (Ico (-P) P)) ≤ Ct)
    {x γ t h : ℝ} (hγ : 0 ≤ γ) (hh : 0 ≤ h) (hh_len : h ≤ 2 * P)
    (ht0 : 0 < t) (hth : t + h < T) :
    |w (x + γ) (t + h) - w x t| ≤ 6 * C_mod * (logModulus γ + logModulus h) := by
  have h2P : 0 < 2 * P := by linarith
  set k : ℤ := ⌊γ / (2 * P)⌋
  have hk_nn : 0 ≤ k := Int.floor_nonneg.2 (div_nonneg hγ h2P.le)
  set γ' : ℝ := γ - (k : ℝ) * (2 * P)
  have hγ'_nn : 0 ≤ γ' := by
    dsimp [γ']; linarith [(le_div_iff₀ h2P).1 (Int.floor_le (γ / (2 * P)))]
  have hγ'_lt : γ' ≤ 2 * P := by
    dsimp [γ']
    have hlt := (div_lt_iff₀ h2P).1 (Int.lt_floor_add_one (γ / (2 * P)))
    linarith
  have hγ'_le_γ : γ' ≤ γ := by
    dsimp [γ']
    have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_nn
    nlinarith
  have hth_mem : t + h ∈ Ioo 0 T := ⟨by linarith, hth⟩
  have hshift : w (x + γ) (t + h) = w (x + γ') (t + h) := by
    have hper_t : Function.Periodic (fun ξ ↦ w ξ (t + h)) (2 * P) :=
      fun ξ ↦ hw_per ξ (t + h) hth_mem
    have heq : x + γ = (x + γ') + (k : ℝ) * (2 * P) := by dsimp [γ']; ring
    rw [heq]
    exact hper_t.int_mul k (x + γ')
  rw [hshift]
  have hbase := abs_sub_le_six_mul_logModulus_periodic (x := x) hP hwx_per hwt_per hwx_ftc hwt_ftc
    hwt_meas hCx_nn hCt_nn hC_sum hwx_bound hwt_bound hγ'_nn hγ'_lt hh hh_len ht0 hth
  have hC_nn : 0 ≤ C_mod := by linarith
  exact hbase.trans (mul_le_mul_of_nonneg_left
    (add_le_add (monotone_logModulus hγ'_le_γ) le_rfl) (by linarith))

end Papers.arxiv_2501_18428
