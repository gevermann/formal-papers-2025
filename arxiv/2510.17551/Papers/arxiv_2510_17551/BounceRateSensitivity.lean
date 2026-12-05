module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.WorkedInstance
public import Papers.arxiv_2510_17551.RobustSaturation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounce-Dive Rate Sensitivity and Finite Critical Rate Reduction

Section 10.2 (`rem:robust-bounce`, `prop:bounce-rate`, `rem:bounce-versus-saturation`,
`cor:critical-rates`, `fig:bounce-rate`) of Benjamin Marsh, *The Algorithmic Geometry of
Decompression Schedules* (`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `constOnGas_tissueCoord_strictMono_rate`, `worked_ean50_switch_inspiredInert`:
  rate-monotonicity reversal on pure on-gassing segments and worked-bounce scope verification
  (`rem:robust-bounce`).
* `bounceInput`, `bounceTerminal`, `bouncePCrit`, `bounceKStar`, `bounceMaxVal`, `bounceKWc`:
  two-level bounce terminal pressure, critical threshold `p_crit`, interior maximizer `k^⋆`,
  maximum value `P_T(k^⋆)`, and interval worst rate `k_wc`.
* `tissueCoord_bounceInput_eq`, `bounceTerminal_strictMonoOn_of_lt_pCrit`,
  `bounceTerminal_strictAntiOn_of_lt_pCrit`, `bounceTerminal_at_kStar_eq`,
  `bounceTerminal_strictAntiOn_of_pCrit_le`, `bounceTerminal_isMaxOn_kWc`,
  `bounceTerminal_eq_kWc_unique`, `bounceTerminal_endpoints_fail_iff`,
  `comp_bounceTerminal_isMaxOn_kWc`: unimodality, interior maximum formula, endpoint-failure
  criterion, and monotone-penalty maximization (`prop:bounce-rate`).
* `bounceHalfTimeStar`, `workedBounceHStar_bounds`, `workedBounceKStar_bounds`,
  `workedBounceRhoStar_bounds`, `workedBounceRates_bounds`: shallow-equilibrium and bottom-
  saturation regimes plus log-symmetric band thresholds (`rem:bounce-versus-saturation`,
  `fig:bounce-rate`).
* `segmentedInput`, `segmentedTerminal`, `tissueCoord_segmentedInput_eq`,
  `exp_comb_zeros_card_le`, `segmentedTerminal_critical_candidates`,
  `multiCompartment_critical_rate_reduction`: segmented telescoping formula, exponential
  Chebyshev-system zero bound, finite critical rate reduction, and multi-compartment rectangular
  maximization (`cor:critical-rates`).

## Source correspondence

* `main.tex`: Section 10, lines 2124–2307 (`rem:robust-bounce`,
  `prop:bounce-rate`, `eq:bounce-terminal`, `eq:bounce-kstar`, `eq:bounce-maximum`,
  `rem:bounce-versus-saturation`, `cor:critical-rates`, `eq:segmented-rate`, `fig:bounce-rate`).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

private lemma brs_tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    tissueCoord k p0 q t =
      Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

private lemma brs_inspiredInert_val {G : Type*} (m : DecompressionModel G) (g : G) (z : ℝ) :
    m.inspiredInert g z = m.inertFrac g * (m.ambientPressure z - m.w) := rfl

private lemma brs_ambientPressure_val {G : Type*} (m : DecompressionModel G) (z : ℝ) :
    m.ambientPressure z = m.pSurf + m.gamma * z := rfl

private lemma brs_inertFrac_val {G : Type*} (m : DecompressionModel G) (g : G) :
    m.inertFrac g = m.fN2 g + m.fHe g := rfl

private lemma brs_hasDerivAt_exp_neg_mul (k t s : ℝ) :
    HasDerivAt (fun x => Real.exp (-k * (t - x))) (k * Real.exp (-k * (t - s))) s := by
  have hd : HasDerivAt (fun x => -k * (t - x)) k s := by
    convert ((hasDerivAt_const s t).sub (hasDerivAt_id' s)).const_mul (-k) using 1; ring
  simpa [mul_comm] using hd.exp

/-! ## Saturation Scope and Pure On-Gassing Reversal (`rem:robust-bounce`) -/

/-- On a pure constant on-gassing segment `q > p0` over duration `t > 0`, tissue pressure
`q + (p0 - q) e^{-kt}` is strictly increasing in the rate constant `k` (`rem:robust-bounce`). -/
theorem constOnGas_tissueCoord_strictMono_rate {p0 q t : ℝ} (hpq : p0 < q) (ht : 0 < t) :
    StrictMono (fun k : ℝ => tissueCoord k p0 (fun _ => q) t) := by
  have hform : ∀ k : ℝ, tissueCoord k p0 (fun _ => q) t = q + (p0 - q) * Real.exp (-k * t) :=
    fun k => by
      simp only [tissueCoord_const]
  intro k₁ k₂ hk
  dsimp only
  rw [hform k₁, hform k₂]
  have hexp : Real.exp (-k₂ * t) < Real.exp (-k₁ * t) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hneg : p0 - q < 0 := sub_neg.mpr hpq
  nlinarith

/-- Concrete worked-bounce verification (`rem:robust-bounce`, lines 2131–2135): at `z = 22.627` m,
EAN50 inspired inert pressure is `1.60` bar, so the slow compartment (`P_2^0 ≈ 1.202036`) is still
on-gassing on entry to EAN50. -/
theorem worked_ean50_switch_inspiredInert (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) :
    (workedModel hSurf hhSurf).inspiredInert .ean50 (22627 / 1000) = 16 / 10 ∧
    (workedModel hSurf hhSurf).pInit 2 <
      (workedModel hSurf hhSurf).inspiredInert .ean50 (22627 / 1000) := by
  have hean : (workedModel hSurf hhSurf).inspiredInert .ean50 (22627 / 1000) = 16 / 10 := by
    rw [brs_inspiredInert_val, brs_inertFrac_val, brs_ambientPressure_val]
    have h1 : (workedModel hSurf hhSurf).fN2 .ean50 = 50 / 100 := rfl
    have h2 : (workedModel hSurf hhSurf).fHe .ean50 = 0 := rfl
    have h3 : (workedModel hSurf hhSurf).pSurf = 1 := rfl
    have h4 : (workedModel hSurf hhSurf).gamma = 1 / 10 := rfl
    have h5 : (workedModel hSurf hhSurf).w = 627 / 10000 := rfl
    rw [h1, h2, h3, h4, h5]; norm_num
  refine ⟨hean, ?_⟩
  rw [hean]
  have hp2 := (worked_pInit_bounds hSurf hhSurf).2.2.2
  rw [abs_lt] at hp2
  linarith

/-! ## Rate Dependence after a Two-Level Bounce (`prop:bounce-rate`) -/

/-- Two-level bounce inspired inert input: `qB` on `[0, tB)` and `qS` on `[tB, ∞)`
(`prop:bounce-rate`). -/
noncomputable def bounceInput (qB qS tB t : ℝ) : ℝ :=
  if t < tB then qB else qS

/-- Definitional formula for `bounceInput`. -/
theorem bounceInput_def (qB qS tB t : ℝ) :
    bounceInput qB qS tB t = if t < tB then qB else qS := by rfl

/-- Closed-form terminal pressure `P_T(k)` after a two-level bounce (`eq:bounce-terminal`). -/
noncomputable def bounceTerminal (qB qS tB tA p0 k : ℝ) : ℝ :=
  qS + (qB - qS) * Real.exp (-k * tA) + (p0 - qB) * Real.exp (-k * (tA + tB))

/-- Definitional formula for `bounceTerminal`. -/
theorem bounceTerminal_def (qB qS tB tA p0 k : ℝ) :
    bounceTerminal qB qS tB tA p0 k =
      qS + (qB - qS) * Real.exp (-k * tA) + (p0 - qB) * Real.exp (-k * (tA + tB)) := by rfl

/-- Critical initial tissue tension threshold `p_crit = (tB qB + tA qS) / (tA + tB)`
(`prop:bounce-rate`). -/
noncomputable def bouncePCrit (qB qS tB tA : ℝ) : ℝ :=
  (tB * qB + tA * qS) / (tA + tB)

/-- Definitional formula for `bouncePCrit`. -/
theorem bouncePCrit_def (qB qS tB tA : ℝ) :
    bouncePCrit qB qS tB tA = (tB * qB + tA * qS) / (tA + tB) := by rfl

/-- Unique interior stationary rate `k^⋆` when `p0 < p_crit` (`eq:bounce-kstar`). -/
noncomputable def bounceKStar (qB qS tB tA p0 : ℝ) : ℝ :=
  (1 / tB) * Real.log (((tA + tB) * (qB - p0)) / (tA * (qB - qS)))

/-- Definitional formula for `bounceKStar`. -/
theorem bounceKStar_def (qB qS tB tA p0 : ℝ) :
    bounceKStar qB qS tB tA p0 =
      (1 / tB) * Real.log (((tA + tB) * (qB - p0)) / (tA * (qB - qS))) := by rfl

/-- Closed-form interior maximum `P_T(k^⋆)` (`eq:bounce-maximum`). -/
noncomputable def bounceMaxVal (qB qS tB tA p0 : ℝ) : ℝ :=
  qS + (tB / (tA + tB)) * (qB - qS) *
    ((tA * (qB - qS)) / ((tA + tB) * (qB - p0))) ^ (tA / tB)

/-- Definitional formula for `bounceMaxVal`. -/
theorem bounceMaxVal_def (qB qS tB tA p0 : ℝ) :
    bounceMaxVal qB qS tB tA p0 =
      qS + (tB / (tA + tB)) * (qB - qS) *
        ((tA * (qB - qS)) / ((tA + tB) * (qB - p0))) ^ (tA / tB) := by rfl

/-- Worst-case rate `k_wc ∈ [kLo, kHi]` maximizing `P_T(k)` (`prop:bounce-rate`). -/
noncomputable def bounceKWc (qB qS tB tA p0 kLo kHi : ℝ) : ℝ :=
  if p0 < bouncePCrit qB qS tB tA then min kHi (max kLo (bounceKStar qB qS tB tA p0)) else kLo

/-- Definitional formula for `bounceKWc`. -/
theorem bounceKWc_def (qB qS tB tA p0 kLo kHi : ℝ) :
    bounceKWc qB qS tB tA p0 kLo kHi =
      if p0 < bouncePCrit qB qS tB tA then min kHi (max kLo (bounceKStar qB qS tB tA p0))
      else kLo := by rfl

/-- Exact variation-of-constants formula for the two-level bounce (`eq:bounce-terminal`). -/
theorem tissueCoord_bounceInput_eq {qB qS tB tA p0 : ℝ} (htB : 0 ≤ tB) (htA : 0 ≤ tA) (k : ℝ) :
    tissueCoord k p0 (bounceInput qB qS tB) (tB + tA) = bounceTerminal qB qS tB tA p0 k := by
  rw [brs_tissueCoord_val, bounceTerminal_def]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have he_cont : Continuous fun s => Real.exp (-k * (tB + tA - s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hint_left : IntervalIntegrable (fun s => Real.exp (-k * (tB + tA - s)) *
      bounceInput qB qS tB s) volume 0 tB := by
    refine (he_cont.continuousOn.mul
      (continuousOn_const : ContinuousOn (fun _ => qB) _)).intervalIntegrable.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ tB := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with s hs_ne hs_mem
    rw [Set.uIoc_of_le htB] at hs_mem
    simp [bounceInput_def, lt_of_le_of_ne hs_mem.2 hs_ne]
  have hint_right : IntervalIntegrable (fun s => Real.exp (-k * (tB + tA - s)) *
      bounceInput qB qS tB s) volume tB (tB + tA) := by
    refine (he_cont.continuousOn.mul
      (continuousOn_const : ContinuousOn (fun _ => qS) _)).intervalIntegrable.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with s hs_mem
    rw [Set.uIoc_of_le (le_add_of_nonneg_right htA)] at hs_mem
    simp [bounceInput_def, not_lt.mpr hs_mem.1.le]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
  have hl_eq : ∫ s in (0 : ℝ)..tB, Real.exp (-k * (tB + tA - s)) * bounceInput qB qS tB s =
      qB * ∫ s in (0 : ℝ)..tB, Real.exp (-k * (tB + tA - s)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ tB := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with s hs_ne hs_mem
    rw [Set.uIoc_of_le htB] at hs_mem
    simp [bounceInput_def, lt_of_le_of_ne hs_mem.2 hs_ne, mul_comm]
  have hr_eq : ∫ s in tB..(tB + tA), Real.exp (-k * (tB + tA - s)) * bounceInput qB qS tB s =
      qS * ∫ s in tB..(tB + tA), Real.exp (-k * (tB + tA - s)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs_mem
    rw [Set.uIoc_of_le (le_add_of_nonneg_right htA)] at hs_mem
    simp [bounceInput_def, not_lt.mpr hs_mem.1.le, mul_comm]
  have hftc : ∀ a b : ℝ, k * ∫ s in a..b, Real.exp (-k * (tB + tA - s)) =
      Real.exp (-k * (tB + tA - b)) - Real.exp (-k * (tB + tA - a)) := fun a b => by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => Real.exp (-k * (tB + tA - x)))
      (fun s _ => brs_hasDerivAt_exp_neg_mul k (tB + tA) s)
      ((he_cont.const_mul k).intervalIntegrable _ _)
  rw [← hsplit, hl_eq, hr_eq]
  rw [mul_add k, ← mul_assoc k qB _, mul_comm k qB, mul_assoc qB k _,
    ← mul_assoc k qS _, mul_comm k qS, mul_assoc qS k _, hftc 0 tB, hftc tB (tB + tA)]
  have h1 : -k * (tB + tA - tB) = -k * tA := by ring
  have h2 : -k * (tB + tA - 0) = -k * (tA + tB) := by ring
  have h3 : -k * (tB + tA - (tB + tA)) = 0 := by ring
  rw [h1, h2, h3, Real.exp_zero, show -k * (tB + tA) = -k * (tA + tB) by ring]; ring

/-- Explicit derivative of `bounceTerminal` with respect to `k` (`prop:bounce-rate` proof). -/
theorem hasDerivAt_bounceTerminal (qB qS tB tA p0 k : ℝ) :
    HasDerivAt (bounceTerminal qB qS tB tA p0)
      (Real.exp (-k * tA) * ((tA + tB) * (qB - p0) * Real.exp (-k * tB) - tA * (qB - qS))) k := by
  have hd1 : HasDerivAt (fun x => Real.exp (-x * tA)) (-tA * Real.exp (-k * tA)) k := by
    have hlin : HasDerivAt (fun x => -x * tA) (-tA) k := by
      convert (hasDerivAt_id' k).neg.mul_const tA using 1; ring
    simpa [mul_comm] using hlin.exp
  have hd2 : HasDerivAt (fun x => Real.exp (-x * (tA + tB)))
      (-(tA + tB) * Real.exp (-k * (tA + tB))) k := by
    have hlin : HasDerivAt (fun x => -x * (tA + tB)) (-(tA + tB)) k := by
      convert (hasDerivAt_id' k).neg.mul_const (tA + tB) using 1; ring
    simpa [mul_comm] using hlin.exp
  have hd := ((hasDerivAt_const k qS).add (hd1.const_mul (qB - qS))).add
    (hd2.const_mul (p0 - qB))
  have hexp : Real.exp (-k * (tA + tB)) = Real.exp (-k * tA) * Real.exp (-k * tB) := by
    rw [← Real.exp_add]; congr 1; ring
  refine hd.congr_deriv ?_
  rw [hexp]; ring

private lemma bouncePCrit_lt_qB {qB qS tB tA : ℝ} (hq : qS < qB) (htB : 0 < tB) (htA : 0 < tA) :
    bouncePCrit qB qS tB tA < qB := by
  rw [bouncePCrit_def, div_lt_iff₀ (add_pos htA htB)]
  nlinarith

private lemma bounce_ratio_gt_one {qB qS tB tA p0 : ℝ} (hq : qS < qB) (htB : 0 < tB) (htA : 0 < tA)
    (hp : p0 < bouncePCrit qB qS tB tA) :
    1 < ((tA + tB) * (qB - p0)) / (tA * (qB - qS)) := by
  have hden : 0 < tA * (qB - qS) := mul_pos htA (sub_pos.mpr hq)
  rw [one_lt_div hden]
  rw [bouncePCrit_def, lt_div_iff₀ (add_pos htA htB)] at hp
  nlinarith

/-- Under `p0 < p_crit`, `k^⋆ > 0` (`eq:bounce-kstar`). -/
theorem bounceKStar_pos {qB qS tB tA p0 : ℝ} (hq : qS < qB) (htB : 0 < tB) (htA : 0 < tA)
    (hp : p0 < bouncePCrit qB qS tB tA) :
    0 < bounceKStar qB qS tB tA p0 := by
  rw [bounceKStar_def]
  exact mul_pos (one_div_pos.mpr htB) (Real.log_pos (bounce_ratio_gt_one hq htB htA hp))

private lemma exp_neg_bounceKStar_tB {qB qS tB tA p0 : ℝ} (hq : qS < qB) (htB : 0 < tB)
    (htA : 0 < tA) (hp : p0 < bouncePCrit qB qS tB tA) :
    Real.exp (-bounceKStar qB qS tB tA p0 * tB) =
      (tA * (qB - qS)) / ((tA + tB) * (qB - p0)) := by
  have hnum_pos : 0 < (tA + tB) * (qB - p0) :=
    mul_pos (add_pos htA htB) (sub_pos.mpr (hp.trans (bouncePCrit_lt_qB hq htB htA)))
  have hden_pos : 0 < tA * (qB - qS) := mul_pos htA (sub_pos.mpr hq)
  have harg : -bounceKStar qB qS tB tA p0 * tB =
      -Real.log (((tA + tB) * (qB - p0)) / (tA * (qB - qS))) := by
    rw [bounceKStar_def]; field_simp [htB.ne']
  rw [harg, Real.exp_neg, Real.exp_log (div_pos hnum_pos hden_pos), inv_div]

private lemma deriv_bounceTerminal_pos_of_lt {qB qS tB tA p0 k : ℝ} (hq : qS < qB) (htB : 0 < tB)
    (htA : 0 < tA) (hp : p0 < bouncePCrit qB qS tB tA) (hk : k < bounceKStar qB qS tB tA p0) :
    0 < Real.exp (-k * tA) * ((tA + tB) * (qB - p0) * Real.exp (-k * tB) - tA * (qB - qS)) := by
  have hqB : 0 < (tA + tB) * (qB - p0) :=
    mul_pos (add_pos htA htB) (sub_pos.mpr (hp.trans (bouncePCrit_lt_qB hq htB htA)))
  have hexp : Real.exp (-bounceKStar qB qS tB tA p0 * tB) < Real.exp (-k * tB) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  rw [exp_neg_bounceKStar_tB hq htB htA hp] at hexp
  have hbr : 0 < (tA + tB) * (qB - p0) * Real.exp (-k * tB) - tA * (qB - qS) := by
    have hlt := mul_lt_mul_of_pos_left hexp hqB
    rw [mul_div_cancel₀ _ hqB.ne'] at hlt
    linarith
  exact mul_pos (Real.exp_pos _) hbr

private lemma deriv_bounceTerminal_neg_of_gt {qB qS tB tA p0 k : ℝ} (hq : qS < qB) (htB : 0 < tB)
    (htA : 0 < tA) (hp : p0 < bouncePCrit qB qS tB tA) (hk : bounceKStar qB qS tB tA p0 < k) :
    Real.exp (-k * tA) * ((tA + tB) * (qB - p0) * Real.exp (-k * tB) - tA * (qB - qS)) < 0 := by
  have hqB : 0 < (tA + tB) * (qB - p0) :=
    mul_pos (add_pos htA htB) (sub_pos.mpr (hp.trans (bouncePCrit_lt_qB hq htB htA)))
  have hexp : Real.exp (-k * tB) < Real.exp (-bounceKStar qB qS tB tA p0 * tB) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  rw [exp_neg_bounceKStar_tB hq htB htA hp] at hexp
  have hbr : (tA + tB) * (qB - p0) * Real.exp (-k * tB) - tA * (qB - qS) < 0 := by
    have hlt := mul_lt_mul_of_pos_left hexp hqB
    rw [mul_div_cancel₀ _ hqB.ne'] at hlt
    linarith
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) hbr

/-- When `p0 < p_crit`, `P_T` is strictly increasing on `[0, k^⋆]` (in fact on `(-∞, k^⋆]`)
(`prop:bounce-rate`). -/
theorem bounceTerminal_strictMonoOn_of_lt_pCrit {qB qS tB tA p0 : ℝ} (hq : qS < qB)
    (htB : 0 < tB) (htA : 0 < tA) (hp : p0 < bouncePCrit qB qS tB tA) :
    StrictMonoOn (bounceTerminal qB qS tB tA p0) (Set.Iic (bounceKStar qB qS tB tA p0)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun k _ => (hasDerivAt_bounceTerminal qB qS tB tA p0 k).continuousAt.continuousWithinAt)
    fun k hk => ?_
  rw [interior_Iic] at hk
  rw [(hasDerivAt_bounceTerminal qB qS tB tA p0 k).deriv]
  exact deriv_bounceTerminal_pos_of_lt hq htB htA hp hk

/-- When `p0 < p_crit`, `P_T` is strictly decreasing on `[k^⋆, ∞)` (`prop:bounce-rate`). -/
theorem bounceTerminal_strictAntiOn_of_lt_pCrit {qB qS tB tA p0 : ℝ} (hq : qS < qB)
    (htB : 0 < tB) (htA : 0 < tA) (hp : p0 < bouncePCrit qB qS tB tA) :
    StrictAntiOn (bounceTerminal qB qS tB tA p0) (Set.Ici (bounceKStar qB qS tB tA p0)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun k _ => (hasDerivAt_bounceTerminal qB qS tB tA p0 k).continuousAt.continuousWithinAt)
    fun k hk => ?_
  rw [interior_Ici] at hk
  rw [(hasDerivAt_bounceTerminal qB qS tB tA p0 k).deriv]
  exact deriv_bounceTerminal_neg_of_gt hq htB htA hp hk

/-- Closed-form maximum value `P_T(k^⋆)` (`eq:bounce-maximum`). -/
theorem bounceTerminal_at_kStar_eq {qB qS tB tA p0 : ℝ} (hq : qS < qB) (htB : 0 < tB)
    (htA : 0 < tA) (hp : p0 < bouncePCrit qB qS tB tA) :
    bounceTerminal qB qS tB tA p0 (bounceKStar qB qS tB tA p0) = bounceMaxVal qB qS tB tA p0 := by
  let r : ℝ := (tA * (qB - qS)) / ((tA + tB) * (qB - p0))
  have hqB : 0 < qB - p0 := sub_pos.mpr (hp.trans (bouncePCrit_lt_qB hq htB htA))
  have hr_pos : 0 < r := div_pos (mul_pos htA (sub_pos.mpr hq)) (mul_pos (add_pos htA htB) hqB)
  have heB : Real.exp (-bounceKStar qB qS tB tA p0 * tB) = r :=
    exp_neg_bounceKStar_tB hq htB htA hp
  have heA : Real.exp (-bounceKStar qB qS tB tA p0 * tA) = r ^ (tA / tB) := by
    have hlog : Real.log r = -bounceKStar qB qS tB tA p0 * tB := by
      rw [← heB, Real.log_exp]
    rw [Real.rpow_def_of_pos hr_pos, hlog]
    congr 1; field_simp [htB.ne']
  have heAB : Real.exp (-bounceKStar qB qS tB tA p0 * (tA + tB)) = r ^ (tA / tB) * r := by
    rw [show -bounceKStar qB qS tB tA p0 * (tA + tB) =
      -bounceKStar qB qS tB tA p0 * tA + (-bounceKStar qB qS tB tA p0 * tB) by ring,
      Real.exp_add, heA, heB]
  rw [bounceTerminal_def, heA, heAB, bounceMaxVal_def]
  change qS + (qB - qS) * r ^ (tA / tB) + (p0 - qB) * (r ^ (tA / tB) * r) =
    qS + tB / (tA + tB) * (qB - qS) * r ^ (tA / tB)
  have hcancel : (p0 - qB) * r = -(tA * (qB - qS)) / (tA + tB) := by
    dsimp [r]; field_simp [(add_pos htA htB).ne', hqB.ne']; ring
  calc qS + (qB - qS) * r ^ (tA / tB) + (p0 - qB) * (r ^ (tA / tB) * r)
      = qS + ((qB - qS) + (p0 - qB) * r) * r ^ (tA / tB) := by ring
    _ = qS + ((qB - qS) - tA * (qB - qS) / (tA + tB)) * r ^ (tA / tB) := by rw [hcancel]; ring
    _ = qS + tB / (tA + tB) * (qB - qS) * r ^ (tA / tB) := by
      have htb : tA + tB ≠ 0 := (add_pos htA htB).ne'
      field_simp [htb]; ring

/-- When `p0 ≥ p_crit`, `P_T` is strictly decreasing on `[0, ∞)` (and `(0, ∞)`)
(`prop:bounce-rate`). -/
theorem bounceTerminal_strictAntiOn_of_pCrit_le {qB qS tB tA p0 : ℝ} (hq : qS < qB)
    (htB : 0 < tB) (htA : 0 < tA) (hp : bouncePCrit qB qS tB tA ≤ p0) :
    StrictAntiOn (bounceTerminal qB qS tB tA p0) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun k _ => (hasDerivAt_bounceTerminal qB qS tB tA p0 k).continuousAt.continuousWithinAt)
    fun k hk => ?_
  simp only [interior_Ici, Set.mem_Ioi] at hk
  rw [(hasDerivAt_bounceTerminal qB qS tB tA p0 k).deriv]
  refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
  rw [bouncePCrit_def, div_le_iff₀ (add_pos htA htB)] at hp
  have hbr0 : (tA + tB) * (qB - p0) - tA * (qB - qS) ≤ 0 := by nlinarith
  rcases le_or_gt p0 qB with hpqB | hqBp
  · have hexp_lt : Real.exp (-k * tB) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hnn : 0 ≤ (tA + tB) * (qB - p0) := mul_nonneg (add_pos htA htB).le (sub_nonneg.mpr hpqB)
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, zero_mul, zero_sub]; exact neg_lt_zero.mpr (mul_pos htA (sub_pos.mpr hq))
    · have h1 : (tA + tB) * (qB - p0) * Real.exp (-k * tB) < (tA + tB) * (qB - p0) := by
        nlinarith
      linarith
  · have h1 : (tA + tB) * (qB - p0) * Real.exp (-k * tB) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (add_pos htA htB) (sub_neg.mpr hqBp))
        (Real.exp_pos _)
    have h2 : 0 < tA * (qB - qS) := mul_pos htA (sub_pos.mpr hq)
    linarith

/-- On any compact interval `[kLo, kHi] ⊆ [0, ∞)`, `k_wc` maximizes `P_T` (`prop:bounce-rate`). -/
theorem bounceTerminal_isMaxOn_kWc {qB qS tB tA p0 kLo kHi : ℝ} (hq : qS < qB) (htB : 0 < tB)
    (htA : 0 < tA) (hkLo : 0 ≤ kLo) (hk : kLo ≤ kHi) :
    bounceKWc qB qS tB tA p0 kLo kHi ∈ Set.Icc kLo kHi ∧
    IsMaxOn (bounceTerminal qB qS tB tA p0) (Set.Icc kLo kHi)
      (bounceKWc qB qS tB tA p0 kLo kHi) := by
  by_cases hp : p0 < bouncePCrit qB qS tB tA
  · rw [bounceKWc_def]
    simp only [hp, ↓reduceIte]
    set kS := bounceKStar qB qS tB tA p0
    have hmono := bounceTerminal_strictMonoOn_of_lt_pCrit hq htB htA hp
    have hanti := bounceTerminal_strictAntiOn_of_lt_pCrit hq htB htA hp
    have hmem : min kHi (max kLo kS) ∈ Set.Icc kLo kHi :=
      ⟨le_min hk (le_max_left _ _), min_le_left _ _⟩
    refine ⟨hmem, fun k hk_mem => ?_⟩
    rcases le_total kS kLo with hSL | hLS
    · have hkwc : min kHi (max kLo kS) = kLo := by
        rw [max_eq_left hSL, min_eq_right hk]
      rw [hkwc]
      exact hanti.antitoneOn (hSL.trans (le_refl kLo)) (hSL.trans hk_mem.1) hk_mem.1
    · rcases le_total kHi kS with hHS | hSH
      · have hkwc : min kHi (max kLo kS) = kHi := by
          rw [max_eq_right hLS, min_eq_left hHS]
        rw [hkwc]
        exact hmono.monotoneOn (hk_mem.2.trans hHS) hHS hk_mem.2
      · have hkwc : min kHi (max kLo kS) = kS := by
          rw [max_eq_right hLS, min_eq_right hSH]
        rw [hkwc]
        rcases le_total k kS with hkS | hSk
        · exact hmono.monotoneOn hkS le_rfl hkS
        · exact hanti.antitoneOn le_rfl hSk hSk
  · push Not at hp
    rw [bounceKWc_def]
    simp only [not_lt.mpr hp, ↓reduceIte]
    refine ⟨⟨le_rfl, hk⟩, fun k hk_mem => ?_⟩
    exact (bounceTerminal_strictAntiOn_of_pCrit_le hq htB htA hp).antitoneOn
      hkLo (hkLo.trans hk_mem.1) hk_mem.1

/-- `k_wc` is the unique maximizer of `P_T` on `[kLo, kHi]` (`prop:bounce-rate`). -/
theorem bounceTerminal_eq_kWc_unique {qB qS tB tA p0 kLo kHi k : ℝ} (hq : qS < qB)
    (htB : 0 < tB) (htA : 0 < tA) (hkLo : 0 ≤ kLo) (hk : kLo ≤ kHi)
    (hk_mem : k ∈ Set.Icc kLo kHi)
    (hk_max : IsMaxOn (bounceTerminal qB qS tB tA p0) (Set.Icc kLo kHi) k) :
    k = bounceKWc qB qS tB tA p0 kLo kHi := by
  by_contra hne
  obtain ⟨hwc_mem, hwc_max⟩ := bounceTerminal_isMaxOn_kWc hq htB htA hkLo hk
  have heq : bounceTerminal qB qS tB tA p0 k =
      bounceTerminal qB qS tB tA p0 (bounceKWc qB qS tB tA p0 kLo kHi) :=
    le_antisymm (hwc_max hk_mem) (hk_max hwc_mem)
  by_cases hp : p0 < bouncePCrit qB qS tB tA
  · rw [bounceKWc_def] at heq hne
    simp only [hp, ↓reduceIte] at heq hne
    set kS := bounceKStar qB qS tB tA p0
    have hmono := bounceTerminal_strictMonoOn_of_lt_pCrit hq htB htA hp
    have hanti := bounceTerminal_strictAntiOn_of_lt_pCrit hq htB htA hp
    rcases le_total kS kLo with hSL | hLS
    · have hkwc : min kHi (max kLo kS) = kLo := by rw [max_eq_left hSL, min_eq_right hk]
      rw [hkwc] at heq hne
      exact (hanti hSL (hSL.trans hk_mem.1)
        (lt_of_le_of_ne hk_mem.1 (Ne.symm hne))).ne heq
    · rcases le_total kHi kS with hHS | hSH
      · have hkwc : min kHi (max kLo kS) = kHi := by rw [max_eq_right hLS, min_eq_left hHS]
        rw [hkwc] at heq hne
        exact (hmono (hk_mem.2.trans hHS) hHS (lt_of_le_of_ne hk_mem.2 hne)).ne heq
      · have hkwc : min kHi (max kLo kS) = kS := by rw [max_eq_right hLS, min_eq_right hSH]
        rw [hkwc] at heq hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hmono hlt.le le_rfl hlt).ne heq
        · exact (hanti le_rfl hgt.le hgt).ne heq
  · push Not at hp
    rw [bounceKWc_def] at heq hne
    simp only [not_lt.mpr hp, ↓reduceIte] at heq hne
    exact ((bounceTerminal_strictAntiOn_of_pCrit_le hq htB htA hp) hkLo (hkLo.trans hk_mem.1)
      (lt_of_le_of_ne hk_mem.1 (Ne.symm hne))).ne heq

/-- Endpoint inspection on `[kLo, kHi]` strictly underestimates the worst terminal pressure
if and only if `p0 < p_crit` and `kLo < k^⋆ < kHi` (`prop:bounce-rate`). -/
theorem bounceTerminal_endpoints_fail_iff {qB qS tB tA p0 kLo kHi : ℝ} (hq : qS < qB)
    (htB : 0 < tB) (htA : 0 < tA) (hkLo : 0 ≤ kLo) (hk : kLo ≤ kHi) :
    max (bounceTerminal qB qS tB tA p0 kLo) (bounceTerminal qB qS tB tA p0 kHi) <
        bounceTerminal qB qS tB tA p0 (bounceKWc qB qS tB tA p0 kLo kHi) ↔
      p0 < bouncePCrit qB qS tB tA ∧
        kLo < bounceKStar qB qS tB tA p0 ∧ bounceKStar qB qS tB tA p0 < kHi := by
  obtain ⟨_, _⟩ := bounceTerminal_isMaxOn_kWc (p0 := p0) hq htB htA hkLo hk
  refine ⟨fun hlt => ?_, fun ⟨hp, hlo, hhi⟩ => ?_⟩
  · have hneq_lo : kLo ≠ bounceKWc qB qS tB tA p0 kLo kHi := fun h =>
      hlt.not_ge (h ▸ le_max_left _ _)
    have hneq_hi : kHi ≠ bounceKWc qB qS tB tA p0 kLo kHi := fun h =>
      hlt.not_ge (h ▸ le_max_right _ _)
    by_cases hp : p0 < bouncePCrit qB qS tB tA
    · refine ⟨hp, ?_, ?_⟩
      · by_contra hle; push Not at hle
        apply hneq_lo
        rw [bounceKWc_def]
        simp only [hp, ↓reduceIte, max_eq_left hle, min_eq_right hk]
      · by_contra hle; push Not at hle
        apply hneq_hi
        have hLS : kLo ≤ bounceKStar qB qS tB tA p0 := by
          by_contra h1; push Not at h1
          apply hneq_lo
          rw [bounceKWc_def]
          simp only [hp, ↓reduceIte, max_eq_left h1.le, min_eq_right hk]
        rw [bounceKWc_def]
        simp only [hp, ↓reduceIte, max_eq_right hLS, min_eq_left hle]
    · exfalso; apply hneq_lo; rw [bounceKWc_def]; simp only [hp, ↓reduceIte]
  · have hkwc : bounceKWc qB qS tB tA p0 kLo kHi = bounceKStar qB qS tB tA p0 := by
      rw [bounceKWc_def]
      simp only [hp, ↓reduceIte, max_eq_right hlo.le, min_eq_right hhi.le]
    rw [hkwc, max_lt_iff]
    exact ⟨bounceTerminal_strictMonoOn_of_lt_pCrit hq htB htA hp hlo.le le_rfl hlo,
      bounceTerminal_strictAntiOn_of_lt_pCrit hq htB htA hp le_rfl hhi.le hhi⟩

/-- Any `k`-independent nondecreasing terminal penalty `ψ` is maximized on `[kLo, kHi]` at
`k_wc`, and uniquely so when `ψ` is strictly increasing on the attained pressure range
(`prop:bounce-rate` final sentence). -/
theorem comp_bounceTerminal_isMaxOn_kWc {qB qS tB tA p0 kLo kHi : ℝ} (hq : qS < qB)
    (htB : 0 < tB) (htA : 0 < tA) (hkLo : 0 ≤ kLo) (hk : kLo ≤ kHi)
    {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ (bounceTerminal qB qS tB tA p0 '' Set.Icc kLo kHi)) :
    IsMaxOn (fun k => ψ (bounceTerminal qB qS tB tA p0 k)) (Set.Icc kLo kHi)
      (bounceKWc qB qS tB tA p0 kLo kHi) ∧
    (StrictMonoOn ψ (bounceTerminal qB qS tB tA p0 '' Set.Icc kLo kHi) →
      ∀ k ∈ Set.Icc kLo kHi,
        IsMaxOn (fun k => ψ (bounceTerminal qB qS tB tA p0 k)) (Set.Icc kLo kHi) k →
        k = bounceKWc qB qS tB tA p0 kLo kHi) := by
  obtain ⟨hwc_mem, hwc_max⟩ := bounceTerminal_isMaxOn_kWc hq htB htA hkLo hk
  refine ⟨fun k hk_mem => hψ ⟨k, hk_mem, rfl⟩ ⟨_, hwc_mem, rfl⟩ (hwc_max hk_mem),
    fun hψ_strict k hk_mem hk_max => ?_⟩
  apply bounceTerminal_eq_kWc_unique hq htB htA hkLo hk hk_mem
  intro k' hk'_mem
  change bounceTerminal qB qS tB tA p0 k' ≤ bounceTerminal qB qS tB tA p0 k
  by_contra hlt
  rw [not_le] at hlt
  have h1 := hψ_strict ⟨k, hk_mem, rfl⟩ ⟨_, hwc_mem, rfl⟩ (hlt.trans_le (hwc_max hk'_mem))
  exact absurd (hk_max hwc_mem) (not_le.mpr h1)

/-! ## Bounce versus Saturation and Log-Symmetric Bands
(`rem:bounce-versus-saturation`, `fig:bounce-rate`) -/

/-- Critical half-time `h^⋆ = tB * log 2 / log (1 + tB / tA)` at shallow equilibrium `p0 = qS`
(`rem:bounce-versus-saturation`). -/
noncomputable def bounceHalfTimeStar (tB tA : ℝ) : ℝ :=
  tB * Real.log 2 / Real.log (1 + tB / tA)

/-- Definitional formula for `bounceHalfTimeStar`. -/
theorem bounceHalfTimeStar_def (tB tA : ℝ) :
    bounceHalfTimeStar tB tA = tB * Real.log 2 / Real.log (1 + tB / tA) := by rfl

/-- In shallow equilibrium `p0 = qS`, `P_T` and `k^⋆` simplify as stated in
`rem:bounce-versus-saturation`, and when `qS < qB`, `Real.log 2 / k^⋆ = h^⋆`. -/
theorem bounceTerminal_shallowEq {qB qS tB tA k : ℝ} (htB : 0 < tB) (htA : 0 < tA) :
    bounceTerminal qB qS tB tA qS k =
      qS + (qB - qS) * Real.exp (-k * tA) * (1 - Real.exp (-k * tB)) ∧
    (qS < qB → bounceKStar qB qS tB tA qS = (1 / tB) * Real.log (1 + tB / tA) ∧
      Real.log 2 / bounceKStar qB qS tB tA qS = bounceHalfTimeStar tB tA) := by
  have h1 : bounceTerminal qB qS tB tA qS k =
      qS + (qB - qS) * Real.exp (-k * tA) * (1 - Real.exp (-k * tB)) := by
    rw [bounceTerminal_def, show -k * (tA + tB) = -k * tA + (-k * tB) by ring, Real.exp_add]
    ring
  refine ⟨h1, fun hq => ?_⟩
  have h2 : bounceKStar qB qS tB tA qS = (1 / tB) * Real.log (1 + tB / tA) := by
    rw [bounceKStar_def]
    congr 2
    have hqs : qB - qS ≠ 0 := sub_ne_zero.mpr hq.ne'
    field_simp [htA.ne', hqs]
  refine ⟨h2, ?_⟩
  rw [h2, bounceHalfTimeStar_def]
  field_simp [htB.ne']

/-- At bottom saturation `p0 = qB`, `P_T(k) = qS + (qB - qS) e^{-k tA}` is strictly decreasing
for `qS < qB`, `0 < tA` (`rem:bounce-versus-saturation`). -/
theorem bounceTerminal_bottomSat (qB qS tB tA : ℝ) :
    (∀ k, bounceTerminal qB qS tB tA qB k = qS + (qB - qS) * Real.exp (-k * tA)) ∧
    (qS < qB → 0 < tA → StrictAnti (bounceTerminal qB qS tB tA qB)) := by
  have hform : ∀ k, bounceTerminal qB qS tB tA qB k = qS + (qB - qS) * Real.exp (-k * tA) :=
    fun k => by rw [bounceTerminal_def]; ring
  refine ⟨hform, fun hq htA k₁ k₂ hk => ?_⟩
  rw [hform k₁, hform k₂]
  have hexp : Real.exp (-k₂ * tA) < Real.exp (-k₁ * tA) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  nlinarith [sub_pos.mpr hq]

private lemma abs_log_one_sub_poly6_le_brs {x : ℝ} (hx : |x| < 1) :
    |Real.log (1 - x) +
        (x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 + x ^ 5 / 5 + x ^ 6 / 6)| ≤
      |x| ^ 7 / (1 - |x|) := by
  have h := Real.abs_log_sub_add_sum_range_le hx 6
  convert h using 2
  norm_num [Finset.sum_range_succ]
  ring

private lemma log_seventeen_div_two_bounds :
    (214006615 / 100000000 : ℝ) < Real.log (17 / 2) ∧
      Real.log (17 / 2) < (214006618 / 100000000 : ℝ) := by
  have hdecomp : Real.log (17 / 2) = 3 * Real.log 2 - Real.log (1 - 1 / 17) := by
    have h17 : (17 / 2 : ℝ) = (2 : ℝ) ^ 3 / (1 - 1 / 17) := by norm_num
    rw [h17, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; ring
  have hpoly := abs_log_one_sub_poly6_le_brs (x := (1 / 17 : ℝ)) (by norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 17), abs_le] at hpoly
  have hlog2_lo := Real.log_two_gt_d9
  have hlog2_hi := Real.log_two_lt_d9
  rw [hdecomp]
  constructor <;> linarith

/-- Numerical verification for the two-level bounce parameters in `rem:bounce-versus-saturation`
and `fig:bounce-rate` (`t_b = 25`, `t_a = 30 / 9`, `h_nom = (5, 20, 80)`). -/
theorem workedBounce_numerical_bands :
    let hStar := bounceHalfTimeStar 25 (30 / 9)
    let kStar := bounceKStar workedQ30 workedQ0 25 (30 / 9) workedQ0
    let hNom : Fin 3 → ℝ := ![5, 20, 80]
    let rhoStar : Fin 3 → ℝ := fun i => max (hStar / hNom i) (hNom i / hStar)
    |hStar - 8097263 / 1000000| < 5 / 10 ^ 6 ∧
    |kStar - 85603 / 1000000| < 5 / 10 ^ 6 ∧
    |rhoStar 0 - 1619453 / 1000000| < 5 / 10 ^ 6 ∧
    |rhoStar 1 - 2469970 / 1000000| < 5 / 10 ^ 6 ∧
    |rhoStar 2 - 9879881 / 1000000| < 5 / 10 ^ 6 ∧
    (∀ i : Fin 3, ∀ rho : ℝ, 1 ≤ rho →
      (hStar ∈ Set.Icc (hNom i / rho) (rho * hNom i) ↔ rhoStar i ≤ rho)) ∧
    (∀ i : Fin 3, ∀ rho : ℝ, 1 ≤ rho →
      (hStar ∈ Set.Ioo (hNom i / rho) (rho * hNom i) ↔ rhoStar i < rho)) := by
  intro hStar kStar hNom rhoStar
  have h172 : (1 + (25 : ℝ) / (30 / 9) : ℝ) = 17 / 2 := by norm_num
  have hlog17 := log_seventeen_div_two_bounds
  have hlog2_lo := Real.log_two_gt_d9
  have hlog2_hi := Real.log_two_lt_d9
  have hlog_pos : 0 < Real.log (17 / 2) := by linarith
  have hH_eq : hStar = 25 * Real.log 2 / Real.log (17 / 2) := by
    dsimp [hStar, bounceHalfTimeStar]; rw [h172]
  have hH_lo : (80972633 / 10000000 : ℝ) < hStar := by
    rw [hH_eq, lt_div_iff₀ hlog_pos]; nlinarith
  have hH_hi : hStar < (80972636 / 10000000 : ℝ) := by
    rw [hH_eq, div_lt_iff₀ hlog_pos]; nlinarith
  have hH_pos : 0 < hStar := by linarith
  have hk_eq : kStar = Real.log (17 / 2) / 25 := by
    dsimp [kStar]
    have hq0_lt : workedQ0 < workedQ30 := by norm_num [workedQ0_def, workedQ30_def]
    rw [((bounceTerminal_shallowEq (qB := workedQ30) (qS := workedQ0) (k := 0)
      (by norm_num : (0 : ℝ) < 25) (by norm_num : (0 : ℝ) < 30 / 9)).2 hq0_lt).1, h172]
    ring
  have hH_bd : |hStar - 8097263 / 1000000| < 5 / 10 ^ 6 := by rw [abs_lt]; constructor <;> linarith
  have hk_bd : |kStar - 85603 / 1000000| < 5 / 10 ^ 6 := by
    rw [hk_eq, abs_lt]; constructor <;> linarith
  have hrho0 : rhoStar 0 = hStar / 5 := by
    have h0 : hNom 0 = 5 := rfl
    dsimp [rhoStar]; rw [h0]
    exact max_eq_left (by rw [div_le_div_iff₀ hH_pos (by norm_num)]; nlinarith)
  have hrho1 : rhoStar 1 = 20 / hStar := by
    have h1 : hNom 1 = 20 := rfl
    dsimp [rhoStar]; rw [h1]
    exact max_eq_right (by rw [div_le_div_iff₀ (by norm_num) hH_pos]; nlinarith)
  have hrho2 : rhoStar 2 = 80 / hStar := by
    have h2 : hNom 2 = 80 := rfl
    dsimp [rhoStar]; rw [h2]
    exact max_eq_right (by rw [div_le_div_iff₀ (by norm_num) hH_pos]; nlinarith)
  have hb0 : |rhoStar 0 - 1619453 / 1000000| < 5 / 10 ^ 6 := by
    rw [hrho0, abs_lt]; constructor <;> linarith
  have hb1 : |rhoStar 1 - 2469970 / 1000000| < 5 / 10 ^ 6 := by
    rw [hrho1, abs_lt]; constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hH_pos]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hH_pos]; nlinarith
  have hb2 : |rhoStar 2 - 9879881 / 1000000| < 5 / 10 ^ 6 := by
    rw [hrho2, abs_lt]; constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hH_pos]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hH_pos]; nlinarith
  have hiff_closed : ∀ i : Fin 3, ∀ rho : ℝ, 1 ≤ rho →
      (hStar ∈ Set.Icc (hNom i / rho) (rho * hNom i) ↔ rhoStar i ≤ rho) := fun i rho hrho => by
    have hi : 0 < hNom i := by fin_cases i <;> norm_num [hNom]
    have hrho_pos : 0 < rho := lt_of_lt_of_le zero_lt_one hrho
    simp only [Set.mem_Icc, rhoStar, max_le_iff]
    constructor
    · intro ⟨hlo, hhi⟩
      exact ⟨(div_le_iff₀ hi).mpr (by linarith), (div_le_iff₀ hH_pos).mpr
        ((div_le_iff₀ hrho_pos).mp hlo |>.trans_eq (mul_comm _ _))⟩
    · intro ⟨h1, h2⟩
      exact ⟨(div_le_iff₀ hrho_pos).mpr (((div_le_iff₀ hH_pos).mp h2).trans_eq (mul_comm _ _)),
        (div_le_iff₀ hi).mp h1⟩
  have hiff_open : ∀ i : Fin 3, ∀ rho : ℝ, 1 ≤ rho →
      (hStar ∈ Set.Ioo (hNom i / rho) (rho * hNom i) ↔ rhoStar i < rho) := fun i rho hrho => by
    have hi : 0 < hNom i := by fin_cases i <;> norm_num [hNom]
    have hrho_pos : 0 < rho := lt_of_lt_of_le zero_lt_one hrho
    simp only [Set.mem_Ioo, rhoStar, max_lt_iff]
    constructor
    · intro ⟨hlo, hhi⟩
      exact ⟨(div_lt_iff₀ hi).mpr (by linarith), (div_lt_iff₀ hH_pos).mpr
        ((div_lt_iff₀ hrho_pos).mp hlo |>.trans_eq (mul_comm _ _))⟩
    · intro ⟨h1, h2⟩
      exact ⟨(div_lt_iff₀ hrho_pos).mpr (((div_lt_iff₀ hH_pos).mp h2).trans_eq (mul_comm _ _)),
        (div_lt_iff₀ hi).mp h1⟩
  exact ⟨hH_bd, hk_bd, hb0, hb1, hb2, hiff_closed, hiff_open⟩

/-! ## Segmented Terminal Loading and Finite Critical Rate Reduction (`cor:critical-rates`) -/

/-- Piecewise-constant segmented input `q_j` on `[t_j, t_{j+1})` (`cor:critical-rates`). -/
noncomputable def segmentedInput {m : ℕ} (t : Fin (m + 1) → ℝ) (q : Fin m → ℝ) (s : ℝ) : ℝ :=
  ∑ j : Fin m, if t j.castSucc ≤ s ∧ s < t j.succ then q j else 0

/-- Definitional formula for `segmentedInput`. -/
theorem segmentedInput_def {m : ℕ} (t : Fin (m + 1) → ℝ) (q : Fin m → ℝ) (s : ℝ) :
    segmentedInput t q s =
      ∑ j : Fin m, if t j.castSucc ≤ s ∧ s < t j.succ then q j else 0 := by rfl

/-- Telescoped closed-form terminal pressure `P_T(k)` for segmented input (`eq:segmented-rate`). -/
noncomputable def segmentedTerminal {m : ℕ} (hm : 0 < m) (t : Fin (m + 1) → ℝ) (q : Fin m → ℝ)
    (p0 k : ℝ) : ℝ :=
  q ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ +
    (∑ j : Fin (m - 1), (q ⟨j.1, by omega⟩ - q ⟨j.1 + 1, by omega⟩) *
      Real.exp (-k * (t (Fin.last m) - t ⟨j.1 + 1, by omega⟩))) +
    (p0 - q ⟨0, hm⟩) * Real.exp (-k * t (Fin.last m))

/-- Definitional formula for `segmentedTerminal`. -/
theorem segmentedTerminal_def {m : ℕ} (hm : 0 < m) (t : Fin (m + 1) → ℝ) (q : Fin m → ℝ)
    (p0 k : ℝ) : segmentedTerminal hm t q p0 k =
      q ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ +
        (∑ j : Fin (m - 1), (q ⟨j.1, by omega⟩ - q ⟨j.1 + 1, by omega⟩) *
          Real.exp (-k * (t (Fin.last m) - t ⟨j.1 + 1, by omega⟩))) +
        (p0 - q ⟨0, hm⟩) * Real.exp (-k * t (Fin.last m)) := by rfl

private lemma segmentedInput_eq_on_Ico {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : StrictMono t)
    (q : Fin m → ℝ) (j : Fin m) {s : ℝ} (hs : s ∈ Set.Ico (t j.castSucc) (t j.succ)) :
    segmentedInput t q s = q j := by
  rw [segmentedInput_def, Finset.sum_eq_single j]
  · simp [hs.1, hs.2]
  · intro j' _ hj'
    rw [ite_eq_right_iff]; intro hs'; exfalso
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj') with hlt | hgt
    · have := ht.monotone (Fin.succ_le_castSucc_iff.mpr hlt); linarith [hs.1, hs'.2]
    · have := ht.monotone (Fin.succ_le_castSucc_iff.mpr hgt); linarith [hs.2, hs'.1]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma segmentedInput_ae_eq_sub {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : StrictMono t)
    (q : Fin m → ℝ) (j : Fin m) :
    segmentedInput t q =ᵐ[volume.restrict (Set.uIoc (t j.castSucc) (t j.succ))] fun _ => q j := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  have hle : t j.castSucc ≤ t j.succ := ht.monotone (Fin.castSucc_le_succ j)
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t j.succ := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with s hs_ne hs_mem
  rw [Set.uIoc_of_le hle] at hs_mem
  exact segmentedInput_eq_on_Ico ht q j ⟨hs_mem.1.le, lt_of_le_of_ne hs_mem.2 hs_ne⟩

/-- Variation-of-constants and telescoping formula `eq:segmented-rate` for segmented loading
(`cor:critical-rates`). -/
theorem tissueCoord_segmentedInput_eq {m : ℕ} (hm : 0 < m) {t : Fin (m + 1) → ℝ}
    (ht : StrictMono t) (ht0 : t 0 = 0) (q : Fin m → ℝ) (p0 k : ℝ) :
    tissueCoord k p0 (segmentedInput t q) (t (Fin.last m)) = segmentedTerminal hm t q p0 k := by
  let T := t (Fin.last m)
  have hT_nonneg : 0 ≤ T := ht0 ▸ (ht.monotone (Fin.zero_le _))
  have hvoc : tissueCoord k p0 (segmentedInput t q) T =
      Real.exp (-k * T) * p0 + ∑ j : Fin m, q j *
        (Real.exp (-k * (T - t j.succ)) - Real.exp (-k * (T - t j.castSucc))) := by
    rw [brs_tissueCoord_val]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    have he_cont : Continuous fun s => Real.exp (-k * (T - s)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    let tNat : ℕ → ℝ := fun r =>
      if hr : r ≤ m then t ⟨r, Nat.lt_succ_of_le hr⟩ else t (Fin.last m)
    have htNat_le : ∀ {r : ℕ} (hr : r ≤ m), tNat r = t ⟨r, Nat.lt_succ_of_le hr⟩ := fun hr => by
      simp only [tNat, hr, ↓reduceDIte]
    have hint_sub : ∀ j < m,
        IntervalIntegrable (fun s => Real.exp (-k * (T - s)) * segmentedInput t q s) volume
          (tNat j) (tNat (j + 1)) := fun j hj => by
      rw [htNat_le hj.le, htNat_le (Nat.succ_le_of_lt hj)]
      let jF : Fin m := ⟨j, hj⟩
      refine (he_cont.continuousOn.mul
        (continuousOn_const : ContinuousOn (fun _ => q jF) _)).intervalIntegrable.congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      exact ((ae_restrict_iff' measurableSet_uIoc).mp
        (segmentedInput_ae_eq_sub ht q jF)).mono fun s hs hmem => by
          dsimp only [Pi.mul_apply]; rw [hs hmem]
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hint_sub
    have h0_eq : tNat 0 = 0 := by
      rw [htNat_le (Nat.zero_le m)]
      simpa using ht0
    have hm_eq : tNat m = T := by
      rw [htNat_le le_rfl]
      rfl
    rw [h0_eq, hm_eq] at hsum
    rw [← hsum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range _ m]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [htNat_le j.2.le, htNat_le (Nat.succ_le_of_lt j.2)]
    have hcongr : ∫ s in (t j.castSucc)..(t j.succ),
        Real.exp (-k * (T - s)) * segmentedInput t q s =
        q j * ∫ s in (t j.castSucc)..(t j.succ), Real.exp (-k * (T - s)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      exact ((ae_restrict_iff' measurableSet_uIoc).mp
        (segmentedInput_ae_eq_sub ht q j)).mono fun s hs hmem => by rw [hs hmem, mul_comm]
    have hftc : k * ∫ s in (t j.castSucc)..(t j.succ), Real.exp (-k * (T - s)) =
        Real.exp (-k * (T - t j.succ)) - Real.exp (-k * (T - t j.castSucc)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => Real.exp (-k * (T - x))) (fun s _ => brs_hasDerivAt_exp_neg_mul k T s)
        ((he_cont.const_mul k).intervalIntegrable _ _)
    change k * ∫ s in (t j.castSucc)..(t j.succ),
        Real.exp (-k * (T - s)) * segmentedInput t q s =
      q j * (Real.exp (-k * (T - t j.succ)) - Real.exp (-k * (T - t j.castSucc)))
    rw [hcongr, ← mul_assoc, mul_comm k (q j), mul_assoc, hftc]
  rw [hvoc, segmentedTerminal_def]
  let E : ℕ → ℝ := fun r =>
    if hr : r ≤ m then Real.exp (-k * (T - t ⟨r, Nat.lt_succ_of_le hr⟩)) else 0
  have hE0 : E 0 = Real.exp (-k * T) := by
    dsimp only [E]
    rw [dite_eq_left (Nat.zero_le m),
      show (⟨0, Nat.lt_succ_of_le (Nat.zero_le m)⟩ : Fin (m + 1)) = 0 from rfl, ht0, sub_zero]
  have hEm : E m = 1 := by
    dsimp only [E]
    rw [dite_eq_left le_rfl,
      show (⟨m, Nat.lt_succ_of_le le_rfl⟩ : Fin (m + 1)) = Fin.last m from rfl]
    change Real.exp (-k * (T - T)) = 1; simp
  let qN : ℕ → ℝ := fun r => if hr : r < m then q ⟨r, hr⟩ else 0
  have hsum1 : ∑ j : Fin m, q j *
      (Real.exp (-k * (T - t j.succ)) - Real.exp (-k * (T - t j.castSucc))) =
      ∑ r ∈ Finset.range m, qN r * (E (r + 1) - E r) := by
    rw [← Fin.sum_univ_eq_sum_range _ m]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [qN, E, j.2, j.2.le, Nat.succ_le_of_lt j.2, ↓reduceDIte]
    rfl
  have hsum2 : ∑ j : Fin (m - 1), (q ⟨j.1, by omega⟩ - q ⟨j.1 + 1, by omega⟩) *
      Real.exp (-k * (T - t ⟨j.1 + 1, by omega⟩)) =
      ∑ r ∈ Finset.range (m - 1), (qN r - qN (r + 1)) * E (r + 1) := by
    rw [← Fin.sum_univ_eq_sum_range _ (m - 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj0 : j.1 < m := by omega
    have hj1 : j.1 + 1 < m := by omega
    simp only [qN, E, hj0, hj1, hj1.le, ↓reduceDIte]
  have htele : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      ∑ j ∈ Finset.range r, qN j * (E (j + 1) - E j) =
        qN (r - 1) * E r + ∑ j ∈ Finset.range (r - 1), (qN j - qN (j + 1)) * E (j + 1) -
          qN 0 * E 0 := by
    intro r hr1 hrm
    induction r, hr1 using Nat.le_induction with
    | base => simp; ring
    | succ s hs ih =>
      have hss : s = (s - 1) + 1 := (Nat.sub_add_cancel hs).symm
      have hsplit_sum : ∑ j ∈ Finset.range s, (qN j - qN (j + 1)) * E (j + 1) =
          (∑ j ∈ Finset.range (s - 1), (qN j - qN (j + 1)) * E (j + 1)) +
            (qN (s - 1) - qN s) * E s := by
        conv_lhs => rw [hss, Finset.sum_range_succ, ← hss]
      rw [Finset.sum_range_succ, ih (by omega), Nat.add_sub_cancel, hsplit_sum]
      ring
  have htele_m := htele m hm le_rfl
  rw [hEm, hE0] at htele_m
  have hq0 : qN 0 = q ⟨0, hm⟩ := by simp only [qN, hm, ↓reduceDIte]
  have hqm : qN (m - 1) = q ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := by
    simp only [qN, Nat.sub_lt hm Nat.zero_lt_one, ↓reduceDIte]
  rw [hsum1, htele_m, hsum2, hq0, hqm]
  ring

/-- Exponential Chebyshev system bound (`cor:critical-rates`): any nonzero linear combination of
`N` exponentials `∑ j, c j * exp (a j * k)` with strictly increasing real exponents `a` has at
most `N - 1` real zeros (`Z.card + 1 ≤ N`). -/
theorem exp_comb_zeros_card_le :
    ∀ (N : ℕ) (a c : Fin N → ℝ), StrictMono a → (∃ j, c j ≠ 0) →
      ∀ Z : Finset ℝ, (∀ x ∈ Z, (∑ j : Fin N, c j * Real.exp (a j * x)) = 0) →
        Z.card + 1 ≤ N
  | 0, _, _, _, ⟨j, _⟩, _, _ => Fin.elim0 j
  | N + 1, a, c, ha, ⟨j₀, hj₀⟩, Z, hZ => by
    classical
    by_cases hc0 : c 0 = 0
    · have hj₀_ne : j₀ ≠ 0 := fun h => hj₀ (h ▸ hc0)
      let j₁ : Fin N := ⟨j₀.1 - 1, by omega⟩
      have hc'_nz : c j₁.succ ≠ 0 := by
        simpa [j₁, Fin.succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj₀_ne))]
          using hj₀
      have hIH := exp_comb_zeros_card_le N (fun j => a j.succ) (fun j => c j.succ)
        (fun i j hij => ha (Fin.succ_lt_succ_iff.mpr hij)) ⟨j₁, hc'_nz⟩ Z fun x hx => by
          have hfx := hZ x hx
          rw [Fin.sum_univ_succ, hc0, zero_mul, zero_add] at hfx
          exact hfx
      omega
    · by_cases htail0 : ∀ j : Fin N, c j.succ = 0
      · have hzero_empty : Z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
          have hfx := hZ x hx
          rw [Fin.sum_univ_succ] at hfx
          simp only [htail0, zero_mul, Finset.sum_const_zero, add_zero] at hfx
          exact mul_ne_zero hc0 (Real.exp_ne_zero _) hfx
        simp [hzero_empty]
      · push Not at htail0
        obtain ⟨j₁, hj₁⟩ := htail0
        let b : Fin N → ℝ := fun j => a j.succ - a 0
        let d : Fin N → ℝ := fun j => c j.succ * b j
        have hb_mono : StrictMono b := fun i j hij =>
          sub_lt_sub_right (ha (Fin.succ_lt_succ_iff.mpr hij)) _
        have hb_pos : ∀ j : Fin N, 0 < b j := fun j => sub_pos.mpr (ha (Fin.succ_pos j))
        have hd_nz : d j₁ ≠ 0 := mul_ne_zero hj₁ (hb_pos j₁).ne'
        let g : ℝ → ℝ := fun x => c 0 + ∑ j : Fin N, c j.succ * Real.exp (b j * x)
        have hg_zero : ∀ x ∈ Z, g x = 0 := fun x hx => by
          have hfx := hZ x hx
          rw [Fin.sum_univ_succ] at hfx
          have hmul : Real.exp (a 0 * x) * g x = 0 := by
            calc Real.exp (a 0 * x) * g x
                = Real.exp (a 0 * x) * c 0 +
                    ∑ j : Fin N, c j.succ * (Real.exp (a 0 * x) * Real.exp (b j * x)) := by
                  simp only [g, mul_add, Finset.mul_sum]; congr 1
                  refine Finset.sum_congr rfl fun j _ => by ring
              _ = c 0 * Real.exp (a 0 * x) + ∑ j : Fin N, c j.succ * Real.exp (a j.succ * x) := by
                  congr 1; · ring
                  · refine Finset.sum_congr rfl fun j _ => ?_
                    rw [← Real.exp_add]; congr 2; dsimp [b]; ring
              _ = 0 := hfx
          exact (mul_eq_zero.mp hmul).resolve_left (Real.exp_ne_zero _)
        have hg_deriv : ∀ x : ℝ, HasDerivAt g (∑ j : Fin N, d j * Real.exp (b j * x)) x :=
          fun x => by
            have hsum : HasDerivAt (fun y => ∑ j : Fin N, c j.succ * Real.exp (b j * y))
                (∑ j : Fin N, d j * Real.exp (b j * x)) x := by
              convert HasDerivAt.fun_sum fun j _ =>
                (((hasDerivAt_id' x).const_mul (b j)).exp.const_mul (c j.succ)) using 1
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp [d]; ring
            convert (hasDerivAt_const x (c 0)).add hsum using 1
            rw [zero_add]
        rcases Nat.eq_zero_or_pos Z.card with hcard0 | hcard_pos
        · omega
        · let xEmb : Fin Z.card ↪o ℝ := Z.orderEmbOfFin rfl
          have hx_mem : ∀ r : Fin Z.card, xEmb r ∈ Z := fun r => Z.orderEmbOfFin_mem rfl r
          have hrolle : ∀ r : Fin (Z.card - 1), ∃ y ∈ Set.Ioo (xEmb ⟨r.1, by omega⟩)
              (xEmb ⟨r.1 + 1, by omega⟩),
              (∑ j : Fin N, d j * Real.exp (b j * y)) = 0 := fun r => by
            have hlt : xEmb ⟨r.1, by omega⟩ < xEmb ⟨r.1 + 1, by omega⟩ :=
              xEmb.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self _))
            exact exists_hasDerivAt_eq_zero hlt
              (fun y _ => (hg_deriv y).continuousAt.continuousWithinAt)
              ((hg_zero _ (hx_mem _)).trans (hg_zero _ (hx_mem _)).symm)
              fun y _ => hg_deriv y
          choose y hy_mem hy_zero using hrolle
          have hy_strict : StrictMono y := fun r₁ r₂ hr => by
            have h1 := (hy_mem r₁).2
            have h2 : xEmb ⟨r₁.1 + 1, by omega⟩ ≤ xEmb ⟨r₂.1, by omega⟩ :=
              xEmb.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hr))
            have h3 := (hy_mem r₂).1
            exact h1.trans_le (h2.trans h3.le)
          let Z' : Finset ℝ := Finset.univ.image y
          have hZ'_card : Z'.card = Z.card - 1 := by
            rw [Finset.card_image_of_injective _ hy_strict.injective, Finset.card_fin]
          have hIH := exp_comb_zeros_card_le N b d hb_mono ⟨j₁, hd_nz⟩ Z' fun w hw => by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
            exact hy_zero r
          omega

private lemma fin_succ_sum_split {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) :
    ∑ r : Fin m, f r = (∑ j : Fin (m - 1), f ⟨j.1 + 1, by omega⟩) + f ⟨0, hm⟩ := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Fin.sum_univ_succ, add_comm]
  rfl

/-- Explicit finite critical candidate set on `[kLo, kHi]` of cardinality at most `m + 1`
(`cor:critical-rates`): if `segmentedTerminal` is nonconstant in `k`, its derivative has at most
`m - 1` real zeros, and every global maximizer on `[kLo, kHi]` lies in a `Finset` of at most
`m + 1` points (endpoints plus interior stationary points). -/
theorem segmentedTerminal_critical_candidates {m : ℕ} (hm : 0 < m) {t : Fin (m + 1) → ℝ}
    (ht : StrictMono t) (ht0 : t 0 = 0) (q : Fin m → ℝ) (p0 kLo kHi : ℝ) (hk : kLo ≤ kHi)
    (hnonconst : ∃ k₁ k₂,
      segmentedTerminal hm t q p0 k₁ ≠ segmentedTerminal hm t q p0 k₂) :
    ∃ S : Finset ℝ, S.card ≤ m + 1 ∧ (↑S : Set ℝ) ⊆ Set.Icc kLo kHi ∧
      ∃ kMax ∈ S, IsMaxOn (segmentedTerminal hm t q p0) (Set.Icc kLo kHi) kMax ∧
      ∀ k ∈ Set.Icc kLo kHi, IsMaxOn (segmentedTerminal hm t q p0) (Set.Icc kLo kHi) k → k ∈ S := by
  classical
  let f := segmentedTerminal hm t q p0
  let T := t (Fin.last m)
  let c : Fin m → ℝ := fun r =>
    if hr : r.1 = 0 then -(p0 - q ⟨0, hm⟩) * T
    else -(q ⟨r.1 - 1, by omega⟩ - q ⟨r.1, r.2⟩) * (T - t ⟨r.1, Nat.lt_succ_of_lt r.2⟩)
  let a : Fin m → ℝ := fun r =>
    if hr : r.1 = 0 then -T
    else -(T - t ⟨r.1, Nat.lt_succ_of_lt r.2⟩)
  have ha_mono : StrictMono a := fun r₁ r₂ hr => by
    dsimp [a]
    by_cases h1 : r₁.1 = 0
    · have h2 : r₂.1 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte, neg_lt_neg_iff]
      have hpos : t 0 < t ⟨r₂.1, Nat.lt_succ_of_lt r₂.2⟩ :=
        ht (Fin.lt_def.mpr (by simp; omega))
      linarith [ht0]
    · have h2 : r₂.1 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte, neg_lt_neg_iff]
      have hlt : t ⟨r₁.1, Nat.lt_succ_of_lt r₁.2⟩ < t ⟨r₂.1, Nat.lt_succ_of_lt r₂.2⟩ :=
        ht (Fin.lt_def.mpr hr)
      linarith
  have hf_deriv : ∀ k : ℝ, HasDerivAt f (∑ r : Fin m, c r * Real.exp (a r * k)) k := fun k => by
    let df0 : HasDerivAt (fun x => (p0 - q ⟨0, hm⟩) * Real.exp (-x * T))
        (c ⟨0, hm⟩ * Real.exp (a ⟨0, hm⟩ * k)) k := by
      have hlin : HasDerivAt (fun x => -x * T) (-T) k := by
        convert (hasDerivAt_id' k).neg.mul_const T using 1; ring
      refine (hlin.exp.const_mul (p0 - q ⟨0, hm⟩)).congr_deriv ?_
      simp only [c, a, ↓reduceDIte]
      rw [show -T * k = -k * T by ring]; ring
    let df_tail : ∀ j : Fin (m - 1),
        HasDerivAt (fun x => (q ⟨j.1, by omega⟩ - q ⟨j.1 + 1, by omega⟩) *
          Real.exp (-x * (T - t ⟨j.1 + 1, by omega⟩)))
          (c ⟨j.1 + 1, by omega⟩ * Real.exp (a ⟨j.1 + 1, by omega⟩ * k)) k := fun j => by
      have hlin : HasDerivAt (fun x => -x * (T - t ⟨j.1 + 1, by omega⟩))
          (-(T - t ⟨j.1 + 1, by omega⟩)) k := by
        convert (hasDerivAt_id' k).neg.mul_const (T - t ⟨j.1 + 1, by omega⟩) using 1; ring
      have hc_eq : c ⟨j.1 + 1, by omega⟩ =
          -(q ⟨j.1, by omega⟩ - q ⟨j.1 + 1, by omega⟩) * (T - t ⟨j.1 + 1, by omega⟩) := by
        simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      have ha_eq : a ⟨j.1 + 1, by omega⟩ = -(T - t ⟨j.1 + 1, by omega⟩) := by
        simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      refine (hlin.exp.const_mul (q ⟨j.1, by omega⟩ - q ⟨j.1 + 1, by omega⟩)).congr_deriv ?_
      rw [hc_eq, ha_eq,
        show -(T - t ⟨j.1 + 1, by omega⟩) * k = -k * (T - t ⟨j.1 + 1, by omega⟩) by ring]
      ring
    have hsum_d := HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin (m - 1)))) =>
      df_tail j
    have htot := ((hasDerivAt_const k (q ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)).add hsum_d).add
      df0
    refine htot.congr_deriv ?_
    rw [zero_add]
    exact (fin_succ_sum_split hm fun r => c r * Real.exp (a r * k)).symm
  have hc_nz : ∃ r : Fin m, c r ≠ 0 := by
    by_contra hc_all; push Not at hc_all
    obtain ⟨k₁, k₂, hne⟩ := hnonconst
    have hd0 : ∀ k, deriv f k = 0 := fun k => by
      rw [(hf_deriv k).deriv]; exact Finset.sum_eq_zero fun r _ => by rw [hc_all r, zero_mul]
    exact hne (is_const_of_deriv_eq_zero (fun k => (hf_deriv k).differentiableAt) hd0 k₁ k₂)
  have hcont : Continuous f :=
    continuous_iff_continuousAt.mpr fun k => (hf_deriv k).continuousAt
  let A : Set ℝ := {k ∈ Set.Ioo kLo kHi | deriv f k = 0}
  have hA_fin : A.Finite := by
    by_contra hinf
    obtain ⟨Z₀, hZ₀_sub, hZ₀_card⟩ := Set.Infinite.exists_subset_card_eq hinf m
    have hle := exp_comb_zeros_card_le m a c ha_mono hc_nz Z₀ fun x hx =>
      (hf_deriv x).deriv ▸ (hZ₀_sub hx).2
    omega
  let Z : Finset ℝ := hA_fin.toFinset
  have hZ_card : Z.card + 1 ≤ m := exp_comb_zeros_card_le m a c ha_mono hc_nz Z fun x hx =>
    (hf_deriv x).deriv ▸ ((hA_fin.mem_toFinset.mp hx).2)
  let S : Finset ℝ := insert kLo (insert kHi Z)
  have hS_card : S.card ≤ m + 1 := by
    have h1 : S.card ≤ (insert kHi Z).card + 1 := Finset.card_insert_le _ _
    have h2 : (insert kHi Z).card ≤ Z.card + 1 := Finset.card_insert_le _ _
    omega
  have hS_sub : (↑S : Set ℝ) ⊆ Set.Icc kLo kHi := fun k hk_mem => by
    simp only [S, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hk_mem
    rcases hk_mem with rfl | rfl | hk_Z
    · exact ⟨le_rfl, hk⟩
    · exact ⟨hk, le_rfl⟩
    · exact Set.Ioo_subset_Icc_self (hA_fin.mem_toFinset.mp hk_Z).1
  have hmem_S : ∀ k ∈ Set.Icc kLo kHi, IsMaxOn f (Set.Icc kLo kHi) k → k ∈ S := by
    intro k hk_mem hk_max
    by_cases hk1 : k = kLo
    · subst hk1; exact Finset.mem_insert_self _ _
    · by_cases hk2 : k = kHi
      · subst hk2; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hk_ioo : k ∈ Set.Ioo kLo kHi :=
          ⟨lt_of_le_of_ne hk_mem.1 (Ne.symm hk1), lt_of_le_of_ne hk_mem.2 hk2⟩
        have hloc : IsLocalMax f k :=
          hk_max.isLocalMax (Icc_mem_nhds hk_ioo.1 hk_ioo.2)
        have hd0 : deriv f k = 0 := hloc.deriv_eq_zero
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (hA_fin.mem_toFinset.mpr ⟨hk_ioo, hd0⟩))
  obtain ⟨kMax, hkMax_mem, hkMax_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨kLo, left_mem_Icc.mpr hk⟩ hcont.continuousOn
  exact ⟨S, hS_card, hS_sub, kMax, hmem_S kMax hkMax_mem hkMax_max, hkMax_max, hmem_S⟩

/-- Rectangular multi-compartment critical rate reduction (`cor:critical-rates`, second paragraph):
when compartments have independent rate intervals `[kLo i, kHi i]` and `Ψ` is componentwise
nondecreasing, selecting for each compartment `i` a maximizing rate from its finite critical
candidate set `S i` maximizes `Ψ` over the entire product box `∏ i, [kLo i, kHi i]`. -/
theorem multiCompartment_critical_rate_reduction {n : ℕ} {P : Fin n → ℝ → ℝ}
    {kLo kHi : Fin n → ℝ} (S : Fin n → Finset ℝ) (kMax : Fin n → ℝ)
    (hS_sub : ∀ i, (↑(S i) : Set ℝ) ⊆ Set.Icc (kLo i) (kHi i))
    (hkMax_S : ∀ i, kMax i ∈ S i)
    (hkMax_isMax : ∀ i, IsMaxOn (P i) (Set.Icc (kLo i) (kHi i)) (kMax i))
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ∀ u v : Fin n → ℝ, (∀ i, u i ≤ v i) → ψ u ≤ ψ v) :
    kMax ∈ Set.pi Set.univ (fun i => Set.Icc (kLo i) (kHi i)) ∧
    IsMaxOn (fun k => ψ (fun i => P i (k i)))
      (Set.pi Set.univ (fun i => Set.Icc (kLo i) (kHi i))) kMax := by
  refine ⟨fun i _ => hS_sub i (hkMax_S i), fun k hk => hψ _ _ fun i => ?_⟩
  exact hkMax_isMax i (hk i (Set.mem_univ i))

end Papers.arxiv_2510_17551


