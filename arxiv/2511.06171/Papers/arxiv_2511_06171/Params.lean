module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Yizhi Huang, Shivam
   Nadimpalli, Rocco A. Servedio, Tianqi Yang, "Halfspaces are hard to test with relative
   error", arXiv:2511.06171, https://arxiv.org/abs/2511.06171. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06171.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Parameter Estimates for `arXiv:2511.06171`

Asymptotic growth and decay estimates for the parameters `deltaParam`, `radiusParam`,
`sampleParam`, `hyperplaneParam`, and `queryParam` defined in `Defs.lean`
(`sections/Boolean-lower-bound.tex:48-66,109,742`).

## Main results

* `tendsto_deltaParam_zero`, `tendsto_sampleParam_atTop`, `tendsto_hyperplaneParam_atTop`,
  `tendsto_deltaParam_mul_sampleParam_zero`: basic parameter limits.
* `eventually_two_pow_sampleParam_lt`: `2^s < n^{0.01}` for large `n`.
* `tendsto_hyperplane_collision_zero`: `C(3s, 2) * (4/5)^t → 0`.
* `tendsto_rademacher_anticonc_zero`: `3s * t * (n^{0.49} + 1) / √(r + 1) → 0`.
* `eventually_easy1_tail_le`: Hoeffding-over-conditioning tail bound for `lemma:easy1`.
-/

public section

namespace Papers.arxiv_2511_06171

open Filter Real
open scoped Topology

/-- `log₂ n → ∞` as `n → ∞`. -/
theorem tendsto_logb_two_atTop :
    Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / Real.log 2) atTop atTop :=
    (Real.tendsto_log_atTop.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
  simpa [Real.logb, Function.comp_def] using hlog.comp tendsto_natCast_atTop_atTop

/-- `log₂ (log₂ n) → ∞` as `n → ∞`. -/
theorem tendsto_logb_logb_two_atTop :
    Tendsto (fun n : ℕ => Real.logb 2 (Real.logb 2 (n : ℝ))) atTop atTop := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / Real.log 2) atTop atTop :=
    (Real.tendsto_log_atTop.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
  simpa [Real.logb, Function.comp_def] using hlog.comp tendsto_logb_two_atTop

/-- `δ = 1 / (log₂ n)^2 → 0` as `n → ∞`. -/
theorem tendsto_deltaParam_zero : Tendsto deltaParam atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ => (Real.logb 2 (n : ℝ)) ^ 2) atTop atTop := by
    have hpow : Tendsto (fun x : ℝ => x ^ (2 : ℕ)) atTop atTop :=
      tendsto_pow_atTop (by norm_num)
    exact hpow.comp tendsto_logb_two_atTop
  have hinv := tendsto_inv_atTop_zero.comp hsq
  refine hinv.congr fun n => ?_
  simp [Function.comp_apply, deltaParam_eq_inv_logb_sq, one_div]

/-- Helper: `log x / x^a → 0` for any `a > 0`. -/
theorem tendsto_log_div_rpow_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.log x / x ^ a) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero

/-- Helper: `x / log₂ x → ∞` as `x → ∞`. -/
theorem tendsto_self_div_logb_two_atTop :
    Tendsto (fun x : ℝ => x / Real.logb 2 x) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using tendsto_log_div_rpow_zero zero_lt_one
  have h2 : Tendsto (fun x : ℝ => (Real.log x / Real.log 2) / x) atTop (𝓝 0) := by
    have := h1.div_const (Real.log 2)
    simpa [div_div, mul_comm, div_zero] using this
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.logb 2 x / x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (Real.logb_pos (by norm_num) hx) (by linarith)
  have hinv := (Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2 hpos))
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
  simp [Real.logb]

/-- Helper: `logb 2 x / x^a → 0` for any `a > 0`. -/
theorem tendsto_logb_two_div_rpow_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.logb 2 x / x ^ a) atTop (𝓝 0) := by
  have := (tendsto_log_div_rpow_zero ha).div_const (Real.log 2)
  simpa [Real.logb, div_div, mul_comm, zero_div] using this

/-- `s = ⌊0.05 log₂ n / log₂ log₂ n⌋ → ∞` as `n → ∞`. -/
theorem tendsto_sampleParam_atTop : Tendsto sampleParam atTop atTop := by
  have hraw : Tendsto (fun n : ℕ =>
      (0.05 : ℝ) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) atTop atTop := by
    have hmul : Tendsto (fun x : ℝ => (0.05 : ℝ) * (x / Real.logb 2 x)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 0.05) tendsto_self_div_logb_two_atTop
    simpa [mul_div_assoc, Function.comp_def] using hmul.comp tendsto_logb_two_atTop
  rw [tendsto_atTop_atTop] at hraw ⊢
  intro b
  obtain ⟨N, hN⟩ := hraw (b + 1 : ℝ)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have hle : (b : ℝ) ≤ (sampleParam n : ℝ) := by
    linarith [sampleParam_lt_add_one n]
  exact_mod_cast hle

/-- `t = ⌊10 log₂ s⌋ → ∞` as `n → ∞`. -/
theorem tendsto_hyperplaneParam_atTop : Tendsto hyperplaneParam atTop atTop := by
  have hraw : Tendsto (fun n : ℕ => (10 : ℝ) * Real.logb 2 (sampleParam n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 10)
      (tendsto_logb_two_atTop.comp tendsto_sampleParam_atTop)
  rw [tendsto_atTop_atTop] at hraw ⊢
  intro b
  obtain ⟨N, hN⟩ := hraw (b + 1 : ℝ)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have hle : (b : ℝ) ≤ (hyperplaneParam n : ℝ) := by
    linarith [hyperplaneParam_lt_add_one n]
  exact_mod_cast hle

/-- `δ * s → 0` as `n → ∞` (`sections/Boolean-lower-bound.tex:56`). -/
theorem tendsto_deltaParam_mul_sampleParam_zero :
    Tendsto (fun n : ℕ => deltaParam n * (sampleParam n : ℝ)) atTop (𝓝 0) := by
  have hbound : Tendsto (fun n : ℕ => (0.05 : ℝ) / (Real.logb 2 (n : ℝ) *
      Real.logb 2 (Real.logb 2 (n : ℝ)))) atTop (𝓝 0) := by
    have hprod : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ) *
        Real.logb 2 (Real.logb 2 (n : ℝ))) atTop atTop :=
      tendsto_logb_two_atTop.atTop_mul_atTop₀ tendsto_logb_logb_two_atTop
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hprod).const_mul (0.05 : ℝ)
  refine squeeze_zero' ?_ ?_ hbound
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact mul_nonneg (deltaParam_pos hn).le (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hlog : 2 ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      rw [this]; exact_mod_cast hn
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
    have hll_pos : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) :=
      Real.logb_pos (by norm_num) (by linarith)
    calc deltaParam n * (sampleParam n : ℝ)
        ≤ deltaParam n * ((0.05 : ℝ) * Real.logb 2 (n : ℝ) /
            Real.logb 2 (Real.logb 2 (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (sampleParam_le_exact hn) (deltaParam_pos (by omega)).le
      _ = (0.05 : ℝ) / (Real.logb 2 (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ))) := by
          rw [deltaParam_eq_inv_logb_sq]; field_simp

/-- `r ≥ (δ * n) / 2` eventually. -/
theorem eventually_radiusParam_ge_half_delta_mul :
    ∀ᶠ n : ℕ in atTop, (deltaParam n * (n : ℝ)) / 2 ≤ (radiusParam n : ℝ) := by
  have hlim : Tendsto (fun n : ℕ => deltaParam n * (n : ℝ)) atTop atTop := by
    have hdiv : Tendsto (fun x : ℝ => (Real.logb 2 x) ^ 2 / x) atTop (𝓝 0) := by
      have hhalf := tendsto_logb_two_div_rpow_zero (a := (0.5 : ℝ)) (by norm_num)
      have hsq : Tendsto (fun x : ℝ =>
          (Real.logb 2 x / x ^ (0.5 : ℝ)) * (Real.logb 2 x / x ^ (0.5 : ℝ))) atTop (𝓝 0) := by
        simpa [zero_mul] using hhalf.mul hhalf
      refine hsq.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_mul_div_comm, ← sq, ← Real.rpow_add hx]
      norm_num
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.logb 2 x) ^ 2 / x := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hx
      positivity
    have hinv := (Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv hpos))
    refine (hinv.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n _
    simp [deltaParam_eq_inv_logb_sq, div_eq_mul_inv, mul_comm]
  filter_upwards [hlim.eventually_ge_atTop 4, eventually_ge_atTop 2] with n h4 hn
  linarith [deltaParam_mul_sub_two_lt_radiusParam hn]

/-- `2 ≤ r` and `10 * r ≤ n` eventually. -/
theorem eventually_radiusParam_bounds :
    ∀ᶠ n : ℕ in atTop, 2 ≤ radiusParam n ∧ 10 * radiusParam n ≤ n := by
  have h1 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ deltaParam n * (n : ℝ) := by
    have hdiv : Tendsto (fun x : ℝ => (Real.logb 2 x) ^ 2 / x) atTop (𝓝 0) := by
      have hhalf := tendsto_logb_two_div_rpow_zero (a := (0.5 : ℝ)) (by norm_num)
      have hsq : Tendsto (fun x : ℝ =>
          (Real.logb 2 x / x ^ (0.5 : ℝ)) * (Real.logb 2 x / x ^ (0.5 : ℝ))) atTop (𝓝 0) := by
        simpa [zero_mul] using hhalf.mul hhalf
      refine hsq.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_mul_div_comm, ← sq, ← Real.rpow_add hx]; norm_num
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.logb 2 x) ^ 2 / x := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hx; positivity
    have hinv := (Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv hpos)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [hinv.eventually_ge_atTop 4, eventually_ge_atTop 2] with n hn _
    simpa [deltaParam_eq_inv_logb_sq, div_eq_mul_inv, mul_comm] using hn
  filter_upwards [h1, eventually_radiusParam_ge_half_delta_mul,
    tendsto_deltaParam_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))]
    with n h4 hhalf hδ
  constructor
  · have : (2 : ℝ) ≤ (radiusParam n : ℝ) := by linarith
    exact_mod_cast this
  · have hle : (10 : ℝ) * (radiusParam n : ℝ) ≤ (n : ℝ) := by
      have h10 := radiusParam_le_deltaParam_mul n
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    exact_mod_cast hle

/-- `2 ≤ sampleParam n` and `1 ≤ hyperplaneParam n` eventually. -/
theorem eventually_sample_and_hyperplane_pos :
    ∀ᶠ n : ℕ in atTop, 2 ≤ sampleParam n ∧ 1 ≤ hyperplaneParam n := by
  filter_upwards [tendsto_sampleParam_atTop.eventually_ge_atTop 2,
    tendsto_hyperplaneParam_atTop.eventually_ge_atTop 1] with n hs ht
  exact ⟨hs, ht⟩

/-- `2^s < n^{0.01}` eventually (so `2^s * n^{0.2} < n^{0.21}`). -/
theorem eventually_two_pow_sampleParam_lt :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (sampleParam n) < (n : ℝ) ^ (0.01 : ℝ) := by
  filter_upwards [tendsto_logb_logb_two_atTop.eventually_gt_atTop (10 : ℝ),
    eventually_ge_atTop 4] with n hll hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  rw [← Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by positivity)
    (Real.rpow_pos_of_pos hn_pos _)]
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_rpow_eq_mul_logb_of_pos hn_pos]
  have hs := sampleParam_le_exact hn
  have hll_pos : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) := by linarith
  have h1 : (0.05 : ℝ) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) <
      0.01 * Real.logb 2 (n : ℝ) := by
    rw [div_lt_iff₀ hll_pos]
    nlinarith
  linarith

/-- `(r / n)^s ≥ n^{-0.1} / 2` eventually (accounting for even-integer rounding of `r`). -/
theorem eventually_effective_delta_pow_s_ge :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-0.1 : ℝ) / 2 ≤ ((radiusParam n : ℝ) / (n : ℝ)) ^ (sampleParam n) := by
  have hratio : Tendsto (fun n : ℕ => (2 : ℝ) * (sampleParam n : ℝ) /
      (deltaParam n * (n : ℝ))) atTop (𝓝 0) := by
    have hlog3 : Tendsto (fun x : ℝ => (Real.logb 2 x) ^ 3 / x) atTop (𝓝 0) := by
      have hthird := tendsto_logb_two_div_rpow_zero (a := (1 / 3 : ℝ)) (by norm_num)
      have hcube : Tendsto (fun x : ℝ =>
          (Real.logb 2 x / x ^ (1 / 3 : ℝ)) * (Real.logb 2 x / x ^ (1 / 3 : ℝ)) *
            (Real.logb 2 x / x ^ (1 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa [zero_mul] using (hthird.mul hthird).mul hthird
      refine hcube.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_mul_div_comm, div_mul_div_comm, ← Real.rpow_add hx, ← Real.rpow_add hx]
      have hpow : (Real.logb 2 x) ^ 3 = Real.logb 2 x * Real.logb 2 x * Real.logb 2 x := by ring
      rw [hpow]; norm_num
    refine squeeze_zero' ?_ ?_ (hlog3.comp tendsto_natCast_atTop_atTop)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have := deltaParam_pos hn
      positivity
    · filter_upwards [eventually_ge_atTop 16] with n hn
      have hlog : 4 ≤ Real.logb 2 (n : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
        have : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
        rw [this]; exact_mod_cast hn
      have hll : 2 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
        have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        rw [this]; exact hlog
      have hs := sampleParam_le_exact (n := n) (by omega)
      have hs_le : (sampleParam n : ℝ) ≤ Real.logb 2 (n : ℝ) / 2 := by
        have h1 : (0.05 : ℝ) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
            0.05 * Real.logb 2 (n : ℝ) / 2 := by gcongr
        linarith
      have hdn_pos : 0 < deltaParam n * (n : ℝ) :=
        mul_pos (deltaParam_pos (by omega)) (by positivity)
      dsimp only [Function.comp_apply]
      rw [div_le_div_iff₀ hdn_pos (by positivity)]
      have hrewrite : deltaParam n * (n : ℝ) = (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 := by
        rw [deltaParam_eq_inv_logb_sq]; ring
      rw [hrewrite]
      have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
      have hmul : (2 : ℝ) * (sampleParam n : ℝ) * (n : ℝ) ≤ Real.logb 2 (n : ℝ) * (n : ℝ) := by
        nlinarith
      calc (2 : ℝ) * (sampleParam n : ℝ) * (n : ℝ)
          ≤ Real.logb 2 (n : ℝ) * (n : ℝ) := hmul
        _ = (Real.logb 2 (n : ℝ)) ^ 3 * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) := by
            field_simp
  filter_upwards [hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_radiusParam_bounds, eventually_ge_atTop 4] with n hrat hrb hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hδ_pos : 0 < deltaParam n := deltaParam_pos (by omega)
  have hdn_pos : 0 < deltaParam n * (n : ℝ) := mul_pos hδ_pos hn_pos
  have hsub : 1 - 2 / (deltaParam n * (n : ℝ)) ≤
    ((radiusParam n : ℝ) / (n : ℝ)) / deltaParam n := by
    have hlt := deltaParam_mul_sub_two_lt_radiusParam (by omega : 2 ≤ n)
    rw [div_div, mul_comm (n : ℝ), le_div_iff₀ hdn_pos]
    have : (1 - 2 / (deltaParam n * (n : ℝ))) * (deltaParam n * (n : ℝ)) =
        deltaParam n * (n : ℝ) - 2 := by field_simp
    rw [this]; linarith
  have hbern : 1 - (sampleParam n : ℝ) * (2 / (deltaParam n * (n : ℝ))) ≤
      (1 - 2 / (deltaParam n * (n : ℝ))) ^ (sampleParam n) := by
    have hle1 : 2 / (deltaParam n * (n : ℝ)) ≤ 1 := by
      have : (0 : ℝ) < (radiusParam n : ℝ) := by
        have := hrb.1; positivity
      have := deltaParam_mul_sub_two_lt_radiusParam (by omega : 2 ≤ n)
      rw [div_le_one hdn_pos]
      have h2 : (2 : ℝ) ≤ (radiusParam n : ℝ) := by exact_mod_cast hrb.1
      have hle := radiusParam_le_deltaParam_mul n
      linarith
    rw [sub_eq_add_neg, sub_eq_add_neg, ← mul_neg]
    exact one_add_mul_le_pow (by linarith) (sampleParam n)
  have hhalf : (1 / 2 : ℝ) ≤
    (((radiusParam n : ℝ) / (n : ℝ)) / deltaParam n) ^ (sampleParam n) := by
    have hnonneg : 0 ≤ 1 - 2 / (deltaParam n * (n : ℝ)) := by
      have h2 : (2 : ℝ) ≤ (radiusParam n : ℝ) := by exact_mod_cast hrb.1
      have hle := radiusParam_le_deltaParam_mul n
      rw [sub_nonneg, div_le_one hdn_pos]; linarith
    have hpow := pow_le_pow_left₀ hnonneg hsub (sampleParam n)
    have hmul : (sampleParam n : ℝ) * (2 / (deltaParam n * (n : ℝ))) =
        2 * (sampleParam n : ℝ) / (deltaParam n * (n : ℝ)) := by ring
    linarith
  rw [div_pow, le_div_iff₀ (pow_pos hδ_pos _)] at hhalf
  have hδs := deltaParam_pow_sampleParam_ge hn
  have : (n : ℝ) ^ (-0.1 : ℝ) * (1 / 2) ≤ (deltaParam n) ^ (sampleParam n) * (1 / 2) := by gcongr
  linarith

/-- `C(3s, 2) * (4/5)^t → 0` as `n → ∞` (`sections/Boolean-lower-bound.tex:566`). -/
theorem tendsto_hyperplane_collision_zero :
    Tendsto (fun n : ℕ => (((3 * sampleParam n).choose 2 : ℕ) : ℝ) *
      (4 / 5 : ℝ) ^ (hyperplaneParam n)) atTop (𝓝 0) := by
  have hbound : Tendsto (fun n : ℕ => (6 : ℝ) / (sampleParam n : ℝ)) atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_sampleParam_atTop)
    simpa [div_eq_mul_inv] using hinv.const_mul (6 : ℝ)
  refine squeeze_zero' ?_ ?_ hbound
  · filter_upwards with n; positivity
  · filter_upwards [tendsto_sampleParam_atTop.eventually_ge_atTop 2] with n hs
    have hs_pos : (0 : ℝ) < (sampleParam n : ℝ) := by positivity
    have hchoose : (((3 * sampleParam n).choose 2 : ℕ) : ℝ) ≤
      (9 / 2 : ℝ) * (sampleParam n : ℝ) ^ 2 := by
      have h2 : (3 * sampleParam n).choose 2 * 2 = 3 * sampleParam n * (3 * sampleParam n - 1) := by
        rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
      have hle : (3 * sampleParam n).choose 2 * 2 ≤ 9 * (sampleParam n) ^ 2 := by
        rw [h2]
        have : 3 * sampleParam n - 1 ≤ 3 * sampleParam n := Nat.sub_le _ _
        calc 3 * sampleParam n * (3 * sampleParam n - 1)
            ≤ 3 * sampleParam n * (3 * sampleParam n) := Nat.mul_le_mul_left _ this
          _ = 9 * (sampleParam n) ^ 2 := by ring
      have hleR : (((3 * sampleParam n).choose 2 : ℕ) : ℝ) * 2 ≤ 9 * (sampleParam n : ℝ) ^ 2 := by
        exact_mod_cast hle
      linarith
    have hpow : (4 / 5 : ℝ) ^ (hyperplaneParam n) ≤ (5 / 4 : ℝ) / (sampleParam n : ℝ) ^ 3 := by
      have hfl : (10 : ℝ) * Real.logb 2 (sampleParam n : ℝ) - 1 < (hyperplaneParam n : ℝ) := by
        linarith [hyperplaneParam_lt_add_one n]
      have h45_lt : (4 / 5 : ℝ) < (2 : ℝ) ^ (-0.3 : ℝ) := by
        rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 10)]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 : ((4 / 5 : ℝ) ^ (10 : ℝ)) = (4 / 5 : ℝ) ^ (10 : ℕ) := Real.rpow_natCast _ 10
        have h2 : (2 : ℝ) ^ ((-0.3 : ℝ) * 10) = (2 : ℝ) ^ (-3 : ℤ) := by
          rw [show (-0.3 : ℝ) * 10 = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
        rw [h1, h2]; norm_num
      have hstep1 : (4 / 5 : ℝ) ^ (hyperplaneParam n) = (4 / 5 : ℝ) ^ (hyperplaneParam n : ℝ) :=
        (Real.rpow_natCast _ _).symm
      have hstep2 : (4 / 5 : ℝ) ^ (hyperplaneParam n : ℝ) ≤
          (4 / 5 : ℝ) ^ ((10 : ℝ) * Real.logb 2 (sampleParam n : ℝ) - 1) := by
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hfl.le
      have hstep3 : (4 / 5 : ℝ) ^ ((10 : ℝ) * Real.logb 2 (sampleParam n : ℝ) - 1) =
          (5 / 4 : ℝ) * (4 / 5 : ℝ) ^ ((10 : ℝ) * Real.logb 2 (sampleParam n : ℝ)) := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
      have hstep4 : (4 / 5 : ℝ) ^ ((10 : ℝ) * Real.logb 2 (sampleParam n : ℝ)) ≤
          ((2 : ℝ) ^ (-0.3 : ℝ)) ^ ((10 : ℝ) * Real.logb 2 (sampleParam n : ℝ)) := by
        have hexp_nn : 0 ≤ (10 : ℝ) * Real.logb 2 (sampleParam n : ℝ) := by
          have hs1 : (1 : ℝ) < (sampleParam n : ℝ) := by
            exact_mod_cast (show 1 < sampleParam n by omega)
          have := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hs1
          positivity
        exact Real.rpow_le_rpow (by norm_num) h45_lt.le hexp_nn
      have hstep5 : ((2 : ℝ) ^ (-0.3 : ℝ)) ^ ((10 : ℝ) * Real.logb 2 (sampleParam n : ℝ)) =
          1 / (sampleParam n : ℝ) ^ 3 := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (-0.3 : ℝ) * ((10 : ℝ) * Real.logb 2 (sampleParam n : ℝ)) =
            (-3 : ℝ) * Real.logb 2 (sampleParam n : ℝ) by ring,
          mul_comm (-3 : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hs_pos,
          show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le,
          Real.rpow_natCast, ← one_div]
      calc (4 / 5 : ℝ) ^ (hyperplaneParam n)
          ≤ (5 / 4 : ℝ) * (1 / (sampleParam n : ℝ) ^ 3) := by
            linarith [hstep1, hstep2, hstep3, hstep4, hstep5]
        _ = (5 / 4 : ℝ) / (sampleParam n : ℝ) ^ 3 := by ring
    calc (((3 * sampleParam n).choose 2 : ℕ) : ℝ) * (4 / 5 : ℝ) ^ (hyperplaneParam n)
        ≤ ((9 / 2 : ℝ) * (sampleParam n : ℝ) ^ 2) * ((5 / 4 : ℝ) / (sampleParam n : ℝ) ^ 3) := by
          gcongr
      _ = (45 / 8 : ℝ) / (sampleParam n : ℝ) := by field_simp; ring
      _ ≤ (6 : ℝ) / (sampleParam n : ℝ) := by gcongr; norm_num

/-- `3s * t * (n^{0.49} + 1) / √(r + 1) → 0` as `n → ∞`
(`sections/Boolean-lower-bound.tex:590-593`). -/
theorem tendsto_rademacher_anticonc_zero :
    Tendsto (fun n : ℕ => (3 * (sampleParam n : ℝ)) * (hyperplaneParam n : ℝ) *
      (((n : ℝ) ^ (0.49 : ℝ) + 1) / Real.sqrt ((radiusParam n : ℝ) + 1))) atTop (𝓝 0) := by
  have hlog4 : Tendsto (fun n : ℕ => (600 : ℝ) * ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) ^ (0.01 : ℝ)))
      atTop (𝓝 0) := by
    have hthird := tendsto_logb_two_div_rpow_zero (a := (0.01 / 3 : ℝ)) (by norm_num)
    have hcube := ((hthird.mul hthird).mul hthird).comp tendsto_natCast_atTop_atTop
    have h600 : Tendsto (fun n : ℕ => (600 : ℝ) * (((Real.logb 2 (n : ℝ) /
        (n : ℝ) ^ (0.01 / 3 : ℝ)) * (Real.logb 2 (n : ℝ) / (n : ℝ) ^ (0.01 / 3 : ℝ))) *
        (Real.logb 2 (n : ℝ) / (n : ℝ) ^ (0.01 / 3 : ℝ)))) atTop (𝓝 0) := by
      simpa [zero_mul, Function.comp_def] using hcube.const_mul (600 : ℝ)
    refine h600.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_mul_div_comm, div_mul_div_comm, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    have hpow : (Real.logb 2 (n : ℝ)) ^ 3 = Real.logb 2 (n : ℝ) * Real.logb 2 (n : ℝ) *
        Real.logb 2 (n : ℝ) := by ring
    rw [hpow]; norm_num
  refine squeeze_zero' ?_ ?_ hlog4
  · filter_upwards with n; positivity
  · filter_upwards [eventually_radiusParam_ge_half_delta_mul,
    tendsto_sampleParam_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 16] with n hhalf hs1 hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog : 4 ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
      have : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      rw [this]; exact_mod_cast hn
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
    have hs_le : (sampleParam n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hll : 2 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hlog_pos]
        have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        rw [this]; exact hlog
      have := sampleParam_le_exact (n := n) (by omega)
      have h1 : (0.05 : ℝ) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
          0.05 * Real.logb 2 (n : ℝ) / 2 := by gcongr
      linarith
    have ht_le : (hyperplaneParam n : ℝ) ≤ 10 * Real.logb 2 (n : ℝ) := by
      have hs_pos : (0 : ℝ) < (sampleParam n : ℝ) := by positivity
      have hfl : (hyperplaneParam n : ℝ) ≤ 10 * Real.logb 2 (sampleParam n : ℝ) :=
        hyperplaneParam_le_exact hs1
      have hlog_s : Real.logb 2 (sampleParam n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        have : (sampleParam n : ℝ) ≤ (n : ℝ) := by
          have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
            rw [one_div, Real.log_inv] at h; linarith
          have hlogb_le : Real.logb 2 (n : ℝ) ≤ 2 * (n : ℝ) := by
            rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
            nlinarith
          have h1 := sampleParam_le_exact (n := n) (by omega)
          have hll : 2 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
            rw [Real.le_logb_iff_rpow_le (by norm_num) hlog_pos]
            have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
            rw [this]; exact hlog
          have h2 : (0.05 : ℝ) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
              0.05 * Real.logb 2 (n : ℝ) / 2 := by gcongr
          linarith
        exact Real.logb_le_logb_of_le (by norm_num) hs_pos this
      linarith
    have hnum : (n : ℝ) ^ (0.49 : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (0.49 : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ (0.49 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      linarith
    have hsqrt : Real.sqrt ((n : ℝ) / (2 * (Real.logb 2 (n : ℝ)) ^ 2)) ≤
        Real.sqrt ((radiusParam n : ℝ) + 1) := by
      apply Real.sqrt_le_sqrt
      have : (deltaParam n * (n : ℝ)) / 2 = (n : ℝ) / (2 * (Real.logb 2 (n : ℝ)) ^ 2) := by
        rw [deltaParam_eq_inv_logb_sq]; ring
      linarith
    have hsqrt_eq : Real.sqrt ((n : ℝ) / (2 * (Real.logb 2 (n : ℝ)) ^ 2)) =
        (n : ℝ) ^ (0.5 : ℝ) / (Real.sqrt 2 * Real.logb 2 (n : ℝ)) := by
      rw [Real.sqrt_div hn_pos.le, Real.sqrt_mul (by norm_num), Real.sqrt_sq hlog_pos.le,
        Real.sqrt_eq_rpow]
      norm_num
    have hsqrt_pos : 0 < (n : ℝ) ^ (0.5 : ℝ) / (Real.sqrt 2 * Real.logb 2 (n : ℝ)) := by positivity
    have hsqrt_bound : Real.sqrt 2 ≤ 2 := by
      have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hfrac : ((n : ℝ) ^ (0.49 : ℝ) + 1) / Real.sqrt ((radiusParam n : ℝ) + 1) ≤
        4 * Real.logb 2 (n : ℝ) / (n : ℝ) ^ (0.01 : ℝ) := by
      calc ((n : ℝ) ^ (0.49 : ℝ) + 1) / Real.sqrt ((radiusParam n : ℝ) + 1)
          ≤ (2 * (n : ℝ) ^ (0.49 : ℝ)) / ((n : ℝ) ^ (0.5 : ℝ) /
              (Real.sqrt 2 * Real.logb 2 (n : ℝ))) := by
            gcongr; rwa [← hsqrt_eq]
        _ = (2 * Real.sqrt 2) * Real.logb 2 (n : ℝ) * ((n : ℝ) ^ (0.49 : ℝ) / (n : ℝ) ^ (0.5 : ℝ))
          := by
            simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
        _ = (2 * Real.sqrt 2) * Real.logb 2 (n : ℝ) / (n : ℝ) ^ (0.01 : ℝ) := by
            rw [← Real.rpow_sub hn_pos, show (0.49 : ℝ) - 0.5 = -0.01 by norm_num,
              Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
        _ ≤ 4 * Real.logb 2 (n : ℝ) / (n : ℝ) ^ (0.01 : ℝ) := by gcongr; linarith
    calc (3 * (sampleParam n : ℝ)) * (hyperplaneParam n : ℝ) *
          (((n : ℝ) ^ (0.49 : ℝ) + 1) / Real.sqrt ((radiusParam n : ℝ) + 1))
        ≤ (3 * Real.logb 2 (n : ℝ)) * (10 * Real.logb 2 (n : ℝ)) *
          (4 * Real.logb 2 (n : ℝ) / (n : ℝ) ^ (0.01 : ℝ)) := by gcongr
      _ = 120 * ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) ^ (0.01 : ℝ)) := by ring
      _ ≤ 600 * ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) ^ (0.01 : ℝ)) := by gcongr; norm_num

/-- `exp (-n^a) * n^c → 0` for any `a > 0` and `c : ℝ`. -/
theorem tendsto_exp_neg_rpow_mul_rpow_zero {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) ^ a) * (n : ℝ) ^ c) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (-x) * x ^ (c / a)) atTop (𝓝 0) := by
    have h := (isLittleO_rpow_exp_atTop (c / a)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  have hcomp := h1.comp (tendsto_rpow_atTop ha |>.comp tendsto_natCast_atTop_atTop)
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  simp only [Function.comp_apply, ← Real.rpow_mul hn_pos.le, mul_div_cancel₀ _ ha.ne']

/-- Hoeffding-over-conditioning tail bound for `lemma:easy1`:
`4 * 2^s * (n + 1)^s * exp(-n^{0.02} / 2) ≤ exp(-2 * n^{0.01})` eventually. -/
theorem eventually_easy1_tail_le :
    ∀ᶠ n : ℕ in atTop,
      4 * (2 : ℝ) ^ (sampleParam n) * ((n : ℝ) + 1) ^ (sampleParam n) *
        Real.exp (-((n : ℝ) ^ (0.02 : ℝ)) / 2) ≤ Real.exp (-2 * (n : ℝ) ^ (0.01 : ℝ)) := by
  have hsmall : Tendsto (fun n : ℕ =>
      (Real.log 4 + (sampleParam n : ℝ) * Real.log (2 * ((n : ℝ) + 1)) +
        2 * (n : ℝ) ^ (0.01 : ℝ)) / ((n : ℝ) ^ (0.02 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log 4 / (n : ℝ) ^ (0.02 : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.02)).comp
          tendsto_natCast_atTop_atTop)).const_mul (Real.log 4)
    have h2 : Tendsto (fun n : ℕ =>
        (sampleParam n : ℝ) * Real.log (2 * ((n : ℝ) + 1)) / (n : ℝ) ^ (0.02 : ℝ))
        atTop (𝓝 0) := by
      have hlog : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (0.02 : ℝ))
          atTop (𝓝 0) := by
        have hhalf := (tendsto_log_div_rpow_zero (a := (0.01 : ℝ)) (by norm_num)).comp
          tendsto_natCast_atTop_atTop
        have hsq : Tendsto (fun n : ℕ =>
            (Real.log (n : ℝ) / (n : ℝ) ^ (0.01 : ℝ)) *
              (Real.log (n : ℝ) / (n : ℝ) ^ (0.01 : ℝ))) atTop (𝓝 0) := by
          simpa [zero_mul, Function.comp_def] using hhalf.mul hhalf
        refine hsq.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [div_mul_div_comm, ← sq, ← Real.rpow_add hn_pos]; norm_num
      refine squeeze_zero' ?_ ?_ (by simpa using hlog.const_mul (4 : ℝ))
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have : (1 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by linarith
        have := Real.log_nonneg this
        positivity
      · filter_upwards [eventually_ge_atTop 16] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hs_le : (sampleParam n : ℝ) ≤ Real.log (n : ℝ) := by
          have h1 := sampleParam_le_exact (n := n) (by omega)
          have hlog2 : 4 ≤ Real.logb 2 (n : ℝ) := by
            rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
            have : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
            rw [this]; exact_mod_cast hn
          have hll : 2 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
            rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
            have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
            rw [this]; exact hlog2
          have h2 : (0.05 : ℝ) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
              0.05 * Real.logb 2 (n : ℝ) / 2 := by gcongr
          have hlogb_le : Real.logb 2 (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
            rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
            have hhalf_le : (1 / 2 : ℝ) ≤ Real.log 2 := by
              have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
              rw [one_div, Real.log_inv] at h; linarith
            have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
            nlinarith
          linarith
        have hlog_2n : Real.log (2 * ((n : ℝ) + 1)) ≤ 4 * Real.log (n : ℝ) := by
          have hle : 2 * ((n : ℝ) + 1) ≤ (n : ℝ) ^ 4 := by
            have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have hsq : 2 * ((n : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by nlinarith
            have hsq2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
            nlinarith [show (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 by ring]
          calc Real.log (2 * ((n : ℝ) + 1)) ≤ Real.log ((n : ℝ) ^ 4) :=
                Real.log_le_log (by positivity) hle
            _ = 4 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
        have hprod : (sampleParam n : ℝ) * Real.log (2 * ((n : ℝ) + 1)) ≤
            4 * (Real.log (n : ℝ)) ^ 2 := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
          have hnn : 0 ≤ Real.log (2 * ((n : ℝ) + 1)) := Real.log_nonneg (by linarith)
          nlinarith
        have : (sampleParam n : ℝ) * Real.log (2 * ((n : ℝ) + 1)) / (n : ℝ) ^ (0.02 : ℝ) ≤
            4 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (0.02 : ℝ) := by gcongr
        simpa [mul_div_assoc] using this
    have h3 : Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ (0.01 : ℝ) / (n : ℝ) ^ (0.02 : ℝ))
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => (2 : ℝ) * ((n : ℝ) ^ (0.01 : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.01)).comp
            tendsto_natCast_atTop_atTop)).const_mul (2 : ℝ)
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [mul_div_assoc, ← Real.rpow_sub hn_pos, show (0.01 : ℝ) - 0.02 = -0.01 by norm_num,
        Real.rpow_neg hn_pos.le]
    have hsum : Tendsto (fun n : ℕ =>
        Real.log 4 / (n : ℝ) ^ (0.02 : ℝ) +
          (sampleParam n : ℝ) * Real.log (2 * ((n : ℝ) + 1)) / (n : ℝ) ^ (0.02 : ℝ) +
          2 * (n : ℝ) ^ (0.01 : ℝ) / (n : ℝ) ^ (0.02 : ℝ)) atTop (𝓝 0) := by
      simpa using (h1.add h2).add h3
    refine hsum.congr' ?_
    filter_upwards with n; ring
  filter_upwards [hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop 1] with n hlt hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrpow_pos : 0 < (n : ℝ) ^ (0.02 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hlog_ineq : Real.log 4 + (sampleParam n : ℝ) * Real.log (2 * ((n : ℝ) + 1)) +
      2 * (n : ℝ) ^ (0.01 : ℝ) ≤ (n : ℝ) ^ (0.02 : ℝ) / 2 := by
    have := (div_lt_iff₀ hrpow_pos).1 hlt
    linarith
  have hpos_lhs : 0 < 4 * (2 : ℝ) ^ (sampleParam n) * ((n : ℝ) + 1) ^ (sampleParam n) := by
    positivity
  rw [← Real.log_le_log_iff (mul_pos hpos_lhs (Real.exp_pos _)) (Real.exp_pos _)]
  rw [Real.log_mul hpos_lhs.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have hlog_prod : (sampleParam n : ℝ) * Real.log 2 + (sampleParam n : ℝ) * Real.log ((n : ℝ) + 1) =
      (sampleParam n : ℝ) * Real.log (2 * ((n : ℝ) + 1)) := by
    rw [Real.log_mul (by norm_num) (by positivity)]; ring
  linarith

/-- `r^2 / n ≥ n^{0.5}` eventually. -/
theorem eventually_radiusParam_sq_div_n_ge :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (0.5 : ℝ) ≤ (radiusParam n : ℝ) ^ 2 / (n : ℝ) := by
  have hlim : Tendsto (fun n : ℕ => (Real.logb 2 (n : ℝ)) ^ 4 / (n : ℝ) ^ (0.5 : ℝ))
      atTop (𝓝 0) := by
    have hq := (tendsto_logb_two_div_rpow_zero (a := (0.125 : ℝ)) (by norm_num)).comp
      tendsto_natCast_atTop_atTop
    have h4 : Tendsto (fun n : ℕ =>
        ((Real.logb 2 (n : ℝ) / (n : ℝ) ^ (0.125 : ℝ)) *
          (Real.logb 2 (n : ℝ) / (n : ℝ) ^ (0.125 : ℝ))) *
        ((Real.logb 2 (n : ℝ) / (n : ℝ) ^ (0.125 : ℝ)) *
          (Real.logb 2 (n : ℝ) / (n : ℝ) ^ (0.125 : ℝ)))) atTop (𝓝 0) := by
      simpa [zero_mul, Function.comp_def] using (hq.mul hq).mul (hq.mul hq)
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    simp only [div_mul_div_comm, ← Real.rpow_add hn_pos]
    congr 1
    · ring
    · norm_num
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    eventually_radiusParam_ge_half_delta_mul, eventually_ge_atTop 2] with n hlt hhalf hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  have h4 : (Real.logb 2 (n : ℝ)) ^ 4 ≤ (n : ℝ) ^ (0.5 : ℝ) / 4 := by
    have := (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).1 hlt
    linarith
  have hsq : (n : ℝ) ^ 2 / (4 * (Real.logb 2 (n : ℝ)) ^ 4) ≤ (radiusParam n : ℝ) ^ 2 := by
    have h1 : (n : ℝ) / (2 * (Real.logb 2 (n : ℝ)) ^ 2) ≤ (radiusParam n : ℝ) := by
      have : (deltaParam n * (n : ℝ)) / 2 = (n : ℝ) / (2 * (Real.logb 2 (n : ℝ)) ^ 2) := by
        rw [deltaParam_eq_inv_logb_sq]; ring
      linarith
    calc (n : ℝ) ^ 2 / (4 * (Real.logb 2 (n : ℝ)) ^ 4)
        = ((n : ℝ) / (2 * (Real.logb 2 (n : ℝ)) ^ 2)) ^ 2 := by ring
      _ ≤ (radiusParam n : ℝ) ^ 2 := by gcongr
  rw [le_div_iff₀ hn_pos]
  have hmul : (n : ℝ) ^ (0.5 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 / (4 * (Real.logb 2 (n : ℝ)) ^ 4) := by
    rw [le_div_iff₀ (by positivity)]
    have hstep : (n : ℝ) ^ (0.5 : ℝ) * (n : ℝ) * (4 * (Real.logb 2 (n : ℝ)) ^ 4) ≤
        (n : ℝ) ^ (0.5 : ℝ) * (n : ℝ) * (n : ℝ) ^ (0.5 : ℝ) := by
      gcongr; linarith
    have hpow : (n : ℝ) ^ (0.5 : ℝ) * (n : ℝ) * (n : ℝ) ^ (0.5 : ℝ) = (n : ℝ) ^ 2 := by
      calc (n : ℝ) ^ (0.5 : ℝ) * (n : ℝ) * (n : ℝ) ^ (0.5 : ℝ)
          = ((n : ℝ) ^ (0.5 : ℝ) * (n : ℝ) ^ (0.5 : ℝ)) * (n : ℝ) := by ring
        _ = (n : ℝ) ^ (0.5 + 0.5 : ℝ) * (n : ℝ) := by rw [← Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ 2 := by norm_num; ring
    linarith
  linarith

end Papers.arxiv_2511_06171
