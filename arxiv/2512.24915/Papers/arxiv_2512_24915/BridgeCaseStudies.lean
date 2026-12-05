module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxiang Wang, "Existence, uniqueness, and
   approximability of solutions to the classical Melan equation in suspension bridges",
   arXiv:2512.24915, https://arxiv.org/abs/2512.24915. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24915.CableDerivation
public import Papers.arxiv_2512_24915.SinusoidalUpperSol

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Suspension-Bridge Applicability Monotonicity, Case Studies, and First-Iterate Bounds

This module establishes under standard Lean axioms the structural bridge lower- and upper-solution
criteria, practical sag-span uniqueness implication, strict monotonicity properties of the
hyperbolic bridge applicability threshold with respect to `c` and `L`, genuine-carrier
counterexamples for omitted live-load sign hypotheses on `example62Bridge`, and closed-form
first-iterate deflection, curvature, midpoint-maximum, and ratio analyses for the `L = 100` m
shortened Waal River bridge (`example62Bridge`) and the `L = 460` m Wollmann bridge
(`example63Bridge`).

## Main declarations

* `Papers.arxiv_2512_24915.isClassicalMelanSol_iff_isMelanNormalizedSol`,
  `Papers.arxiv_2512_24915.SuspensionBridge.isUpperSol_deckSin`,
  `Papers.arxiv_2512_24915.SuspensionBridge.isLowerSol_zero_of_nonneg`,
  `Papers.arxiv_2512_24915.remark_6_1_practical_sag_uniqueness`: bridge lower/upper solutions
  and practical sag-span (`n ∈ [1/14, 1/5]`) contraction-uniqueness guarantee.
* `Papers.arxiv_2512_24915.strictAntiOn_bridgeSigmaRHS_paramC`,
  `Papers.arxiv_2512_24915.strictAntiOn_bridgeSigmaRHS_span`,
  `Papers.arxiv_2512_24915.strictMono_bridgeSigmaLHS_paramC`: strict monotonicity of the
  hyperbolic threshold with respect to `c` and `L`.
* `Papers.arxiv_2512_24915.example62Bridge_neg_load_counterexample`,
  `Papers.arxiv_2512_24915.example62Bridge_zero_load_sol_zero`: genuine-carrier witnesses on
  `example62Bridge` for necessity of `0 ≤ p` a.e. and `¬ (p =ᵐ 0)`.
* `Papers.arxiv_2512_24915.example62LowerOne`, `Papers.arxiv_2512_24915.example62UpperOne`,
  `Papers.arxiv_2512_24915.example62_first_iterates_le_mid`,
  `Papers.arxiv_2512_24915.example62_first_iterates_strict_order`: closed-form formulas,
  midpoint maximum at `x = 50`, and strict ordering on `(0, 100)`.
* `Papers.arxiv_2512_24915.example63Bridge_load_20_le`,
  `Papers.arxiv_2512_24915.example63LowerOne`, `Papers.arxiv_2512_24915.example63UpperOne`,
  `Papers.arxiv_2512_24915.remark_6_4_example63_first_iterates`,
  `Papers.arxiv_2512_24915.example63_upper_lower_ratio_bounds`,
  `Papers.arxiv_2512_24915.example63_midpoint_values_discrepancy`: `20` kN/m admissibility,
  first-iterate ordering/midpoint maximum on `example63Bridge`, and ratio bounds `(2.91, 2.92)`.

## Source correspondence

* Jinxiang Wang, *Existence, uniqueness, and approximability of solutions to the classical Melan
  equation in suspension bridges*, `arXiv:2512.24915v1`, Section 6: Remark 6.1, monotonicity
  analysis of `(6.12)` following Remark 6.2, Example 6.2 first iterates `(6.19)`–`(6.21)`, and
  Example 6.3 / Remark 6.4 `(6.24)`–`(6.31)`.

## Formalization Notes

* In Section 6, Theorem 6.1 states that under `(6.5)` the bridge boundary value problem `(1.4),
  (1.2)` admits lower solution `α ≡ 0` and converges to a unique *positive* solution, omitting the
  standing hypotheses `0 ≤ p` a.e. and `p ≢ 0` carried by Theorems 5.1–5.2: on `example62Bridge`,
  `p ≡ -1` satisfies `(6.5)` and `(6.12)` while `α ≡ 0` is not a lower solution
  (`example62Bridge_neg_load_counterexample`), and `p ≡ 0` satisfies `0 ≤ p` and `(6.5)` while
  `w ≡ 0` is a non-positive solution in the order sector (`example62Bridge_zero_load_sol_zero`).
* In Section 6, Example 6.3 equations `(6.30)`–`(6.31)` report `β₁(230) = 0.22435` alongside
  `α₁(230) = 0.223607249946` (a ratio of `≈ 1.00333`). Exact evaluation of `(5.5)` for the stated
  parameters `(6.24)` and `p₀ = 20 / EI` gives `β₁(x) = (1 + (36 / 59) π) α₁(x)` with
  `2.91 < 1 + (36 / 59) π < 2.92` for all `x ∈ (0, 460)` (`example63_upper_lower_ratio_bounds`,
  `example63_midpoint_values_discrepancy`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_24915

/-! ### Bridge Normalization, Lower/Upper Solutions, and Practical Sag-Span Uniqueness -/

section BridgeUpperLowerAndSag

/-- Equivalence between `IsClassicalMelanSol B p w` and `IsMelanNormalizedSol` with
flexural-rigidity normalized load `x ↦ p x / B.EI`. -/
theorem isClassicalMelanSol_iff_isMelanNormalizedSol (B : SuspensionBridge) (p w : ℝ → ℝ) :
    IsClassicalMelanSol B p w ↔
      IsMelanNormalizedSol B.paramA B.paramB B.paramC B.L (fun x ↦ p x / B.EI) w :=
  (isClassicalMelanSol_iff_normalized_within B p w).trans isMelanNormalizedSol_iff.symm

/-- Whenever `p(x) ≤ B.liveLoadBound x` almost everywhere on `(0, B.L)`, the sinusoidal deck
profile `sinUpperSol B.deckAmplitude B.L` is a strong upper solution for the normalized bridge
equation. -/
theorem SuspensionBridge.isUpperSol_deckSin (B : SuspensionBridge) {p : ℝ → ℝ}
    (hp : ∀ᵐ x ∂volume.restrict (Ioo 0 B.L), p x ≤ B.liveLoadBound x) :
    IsUpperSol B.paramA B.paramB B.paramC B.L (fun x ↦ p x / B.EI)
      (sinUpperSol B.deckAmplitude B.L) := by
  refine isUpperSol_sinUpperSol B.hL ?_
  filter_upwards [hp] with x hx
  exact ((B.div_EI_le_iff_le_liveLoadBound p x).mpr hx).trans_eq (by ring)

/-- Whenever `0 ≤ p(x)` almost everywhere on `(0, B.L)`, the zero function `0` is a strong lower
solution for the normalized bridge equation. -/
theorem SuspensionBridge.isLowerSol_zero_of_nonneg (B : SuspensionBridge) {p : ℝ → ℝ}
    (hp : ∀ᵐ x ∂volume.restrict (Ioo 0 B.L), 0 ≤ p x) :
    IsLowerSol B.paramA B.paramB B.paramC B.L (fun x ↦ p x / B.EI) 0 := by
  refine isLowerSol_zero ?_
  filter_upwards [hp] with x hx
  exact div_nonneg hx B.hEI.le

/-- Compatibility of `B.paramM` with the sinusoidal parameter expression. -/
theorem SuspensionBridge.paramM_eq_sinusoidal (B : SuspensionBridge) :
    B.paramM = B.paramA + 2 * B.paramB * B.deckAmplitude * (B.L / Real.pi) := by
  rw [B.paramM_def]; ring

/-- Compatibility of `B.paramN` with the sinusoidal parameter expression. -/
theorem SuspensionBridge.paramN_eq_sinusoidal (B : SuspensionBridge) :
    B.paramN = B.paramC + B.paramB * B.deckAmplitude * (Real.pi ^ 2 / B.L ^ 2) := by
  rw [B.paramN_def]; ring

/-- For any suspension bridge whose sag-span ratio lies in the practical engineering design range
`[1 / 14, 1 / 5]`, one has `1 / 15.32 ≤ B.n`, so the hyperbolic maximum-principle condition
automatically implies the sinusoidal contraction-uniqueness inequality. -/
theorem remark_6_1_practical_sag_uniqueness (B : SuspensionBridge)
    (hn : B.n ∈ Icc (1 / 14 : ℝ) (1 / 5)) :
    1 / 15.32 ≤ B.n ∧
      (B.paramN ≤ 4 * B.paramM / B.L ^ 3 * melanSigma (√B.paramM * B.L) →
        B.deckAmplitude * (B.L ^ 3 / 4) *
          (2 * B.paramB / Real.pi + B.paramB * Real.pi ^ 2 / 4) ≤ 1) := by
  have hn_ge : 1 / 15.32 ≤ B.n := by linarith [hn.1]
  exact ⟨hn_ge, B.uniqueness_cond_of_sigma_cond hn_ge⟩

end BridgeUpperLowerAndSag

/-! ### Monotonicity of the Hyperbolic Applicability Threshold in `c` and `L` -/

section ThresholdMonotonicity

/-- Strict increase of the bridge threshold left-hand side `c ↦ c (1 + π² / (800 n))` for
`0 < n`. -/
theorem strictMono_bridgeSigmaLHS_paramC {n : ℝ} (hn : 0 < n) :
    StrictMono (fun c ↦ c * (1 + Real.pi ^ 2 / (800 * n))) := by
  have hfac : 0 < 1 + Real.pi ^ 2 / (800 * n) := by
    have hpi : 0 < Real.pi := Real.pi_pos; positivity
  exact fun _ _ hlt ↦ mul_lt_mul_of_pos_right hlt hfac

/-- Strict decrease of the hyperbolic bridge threshold right-hand side with respect to the
nonlocal cable-restoring parameter `c` on `[0, ∞)` (`0 < a`, `0 < L`, `0 < n`). -/
theorem strictAntiOn_bridgeSigmaRHS_paramC {a L n : ℝ} (ha : 0 < a) (hL : 0 < L) (hn : 0 < n) :
    StrictAntiOn
      (fun c ↦ 4 / L ^ 5 *
        (√(a + c * L ^ 3 / (400 * n * Real.pi)) * L) ^ 2 *
        melanSigma (√(a + c * L ^ 3 / (400 * n * Real.pi)) * L))
      (Ici 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc₁0 : 0 ≤ c₁ := hc₁
  have hc₂0 : 0 ≤ c₂ := hc₂
  set z₁ := √(a + c₁ * L ^ 3 / (400 * n * Real.pi)) * L
  set z₂ := √(a + c₂ * L ^ 3 / (400 * n * Real.pi)) * L
  have hm₁ : 0 < a + c₁ * L ^ 3 / (400 * n * Real.pi) := by positivity
  have hm₂ : 0 < a + c₂ * L ^ 3 / (400 * n * Real.pi) := by positivity
  have hz₁ : 0 < z₁ := mul_pos (Real.sqrt_pos.mpr hm₁) hL
  have hz₂ : 0 < z₂ := mul_pos (Real.sqrt_pos.mpr hm₂) hL
  have hm_lt : a + c₁ * L ^ 3 / (400 * n * Real.pi) < a + c₂ * L ^ 3 / (400 * n * Real.pi) := by
    have hden : 0 < 400 * n * Real.pi := by positivity
    linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt (pow_pos hL 3)) hden]
  have hz_lt : z₁ < z₂ := mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt hm₁.le hm_lt) hL
  have hanti := strictAntiOn_sq_mul_melanSigma hz₁ hz₂ hz_lt
  have hfac : 0 < 4 / L ^ 5 := by positivity
  simpa only [mul_assoc] using mul_lt_mul_of_pos_left hanti hfac

/-- Strict decrease of the hyperbolic bridge threshold right-hand side with respect to the main
span `L` on `(0, ∞)` (`0 < a`, `0 ≤ c`, `0 < n`). -/
theorem strictAntiOn_bridgeSigmaRHS_span {a c n : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hn : 0 < n) :
    StrictAntiOn
      (fun L ↦ 4 / L ^ 5 *
        (√(a + c * L ^ 3 / (400 * n * Real.pi)) * L) ^ 2 *
        melanSigma (√(a + c * L ^ 3 / (400 * n * Real.pi)) * L))
      (Ioi 0) := by
  intro L₁ hL₁ L₂ hL₂ hlt
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL₁0 : 0 < L₁ := hL₁
  have hL₂0 : 0 < L₂ := hL₂
  set z₁ := √(a + c * L₁ ^ 3 / (400 * n * Real.pi)) * L₁
  set z₂ := √(a + c * L₂ ^ 3 / (400 * n * Real.pi)) * L₂
  have hm₁ : 0 < a + c * L₁ ^ 3 / (400 * n * Real.pi) := by positivity
  have hm₂ : 0 < a + c * L₂ ^ 3 / (400 * n * Real.pi) := by positivity
  have hz₁ : 0 < z₁ := mul_pos (Real.sqrt_pos.mpr hm₁) hL₁0
  have hz₂ : 0 < z₂ := mul_pos (Real.sqrt_pos.mpr hm₂) hL₂0
  have hm_le : a + c * L₁ ^ 3 / (400 * n * Real.pi) ≤ a + c * L₂ ^ 3 / (400 * n * Real.pi) := by
    have hpow : L₁ ^ 3 ≤ L₂ ^ 3 := pow_le_pow_left₀ hL₁0.le hlt.le 3
    have hden : 0 ≤ 400 * n * Real.pi := by positivity
    linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc) hden]
  have hz_lt : z₁ < z₂ := by
    calc
      z₁ ≤ √(a + c * L₂ ^ 3 / (400 * n * Real.pi)) * L₁ :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hm_le) hL₁0.le
      _ < z₂ := mul_lt_mul_of_pos_left hlt (Real.sqrt_pos.mpr hm₂)
  have hanti : z₂ ^ 2 * melanSigma z₂ < z₁ ^ 2 * melanSigma z₁ :=
    strictAntiOn_sq_mul_melanSigma hz₁ hz₂ hz_lt
  have hdiv_lt : 4 / L₂ ^ 5 < 4 / L₁ ^ 5 :=
    div_lt_div_of_pos_left (by norm_num) (pow_pos hL₁0 5) (pow_lt_pow_left₀ hlt hL₁0.le (by decide))
  have hsig_pos : 0 < z₂ ^ 2 * melanSigma z₂ := mul_pos (sq_pos_of_pos hz₂) (melanSigma_pos hz₂)
  have hfac₁ : 0 < 4 / L₁ ^ 5 := by positivity
  simpa only [mul_assoc] using
    (mul_lt_mul_of_pos_right hdiv_lt hsig_pos).trans (mul_lt_mul_of_pos_left hanti hfac₁)

end ThresholdMonotonicity

/-! ### Genuine-Carrier Counterexamples for Omitted Load Hypotheses on `example62Bridge` -/

section LoadCounterexamples

private lemma ae_restrict_Ioo_neBot {L : ℝ} (hL : 0 < L) :
    (ae (volume.restrict (Ioo 0 L))).NeBot := by
  refine ae_neBot.mpr fun h0 ↦ ?_
  have huniv := congrArg (· univ) h0
  simp only [Measure.restrict_apply_univ, Real.volume_Ioo, FunLike.coe_zero, Pi.zero_apply,
    ENNReal.ofReal_eq_zero, sub_nonpos] at huniv
  linarith

private lemma bridge_eqOn_zero_of_nonpos_load (B : SuspensionBridge)
    (hsigma : B.paramN ≤ 4 * B.paramM / B.L ^ 3 * melanSigma (√B.paramM * B.L))
    {p w : ℝ → ℝ} (hp_np : ∀ᵐ x ∂volume.restrict (Ioo 0 B.L), p x ≤ 0)
    (hw_cl : IsClassicalMelanSol B p w)
    (hw_sec : InOrderSector B.L 0 (sinUpperSol B.deckAmplitude B.L) w) :
    EqOn w 0 (Icc 0 B.L) := by
  let β := sinUpperSol B.deckAmplitude B.L
  obtain ⟨hw_c2, hw_ord⟩ := inOrderSector_iff.mp hw_sec
  obtain ⟨hw_dk, hw_ae⟩ :=
    isMelanNormalizedSol_iff.mp ((isClassicalMelanSol_iff_isMelanNormalizedSol B p w).mp hw_cl)
  set M_w := B.paramA + B.paramB * ∫ t in 0..B.L, w t
  have hIw_nn : 0 ≤ ∫ t in 0..B.L, w t :=
    intervalIntegral.integral_nonneg B.hL.le fun t ht ↦ (hw_ord t ht).1
  have hMw_pos : 0 < M_w := by linarith [B.paramA_pos, mul_nonneg B.paramB_pos.le hIw_nn]
  have hIw_le : ∫ t in 0..B.L, w t ≤ ∫ t in 0..B.L, β t :=
    intervalIntegral.integral_mono_on B.hL.le
      (hw_c2.continuousOn.intervalIntegrable_of_Icc B.hL.le)
      ((contDiff_sinUpperSol B.deckAmplitude B.L (k := 1)).continuous.intervalIntegrable 0 B.L)
      fun t ht ↦ (hw_ord t ht).2.1
  have hMw_le : M_w ≤ B.paramM := by
    have hmul := mul_le_mul_of_nonneg_left hIw_le B.paramB_pos.le
    have hM_eq : B.paramA + B.paramB * (∫ t in 0..B.L, β t) = B.paramM := by
      rw [sinusoidal_paramM_eq B.hL, ← B.paramM_eq_sinusoidal]
    linarith
  have hz_w : √M_w * B.L ∈ Ioi 0 := mul_pos (Real.sqrt_pos.mpr hMw_pos) B.hL
  have hz_M : √B.paramM * B.L ∈ Ioi 0 := mul_pos (Real.sqrt_pos.mpr B.paramM_pos) B.hL
  have hz_le : √M_w * B.L ≤ √B.paramM * B.L :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hMw_le) B.hL.le
  have hsig_ge : 4 * B.paramM / B.L ^ 3 * melanSigma (√B.paramM * B.L) ≤
      4 * M_w / B.L ^ 3 * melanSigma (√M_w * B.L) := by
    rw [four_mul_div_cube_melanSigma B.paramM_pos.le B.hL.ne',
      four_mul_div_cube_melanSigma hMw_pos.le B.hL.ne']
    exact mul_le_mul_of_nonneg_left (antitoneOn_sq_mul_melanSigma hz_w hz_M hz_le)
      (div_nonneg (by norm_num) (pow_nonneg B.hL.le 5))
  have hC_le_N : B.paramC ≤ B.paramN := by
    rw [B.paramN_def]
    have hB := B.paramB_pos
    have hD := B.deckAmplitude_pos
    have hL := B.hL
    linarith [show 0 ≤ B.paramB * B.deckAmplitude * Real.pi ^ 2 / B.L ^ 2 by positivity]
  have hop_np : ∀ᵐ x ∂volume.restrict (Ioo 0 B.L), opG M_w B.paramC B.L w x ≤ 0 := by
    filter_upwards [hw_ae, hp_np] with x hx hpx
    rw [opG_apply, hx]
    exact div_nonpos_of_nonpos_of_nonneg hpx B.hEI.le
  intro x hx
  exact le_antisymm
    ((opG_maximum_principle_nonpos hMw_pos B.hL B.paramC_pos.le
      ((hC_le_N.trans hsigma).trans hsig_ge) hw_dk hop_np hx).1)
    ((hw_ord x hx).1)

/-- On `example62Bridge`, the constant negative load `p ≡ -1` satisfies the live-load upper bound,
the sag-span bound, and the hyperbolic applicability bound, yet `0` fails to be a lower solution
for the normalized bridge problem and no classical Melan solution exists in the sector
`[0, sinUpperSol deckAmplitude L]`. -/
theorem example62Bridge_neg_load_counterexample :
    (∀ x ∈ Icc 0 example62Bridge.L, (-1 : ℝ) ≤ example62Bridge.liveLoadBound x) ∧
      1 / 15.32 ≤ example62Bridge.n ∧
      example62Bridge.paramN ≤
        4 * example62Bridge.paramM / example62Bridge.L ^ 3 *
          melanSigma (√example62Bridge.paramM * example62Bridge.L) ∧
      ¬ IsLowerSol example62Bridge.paramA example62Bridge.paramB example62Bridge.paramC
          example62Bridge.L (fun _ ↦ (-1 : ℝ) / example62Bridge.EI) 0 ∧
      ¬ ∃ w, IsClassicalMelanSol example62Bridge (fun _ ↦ -1) w ∧
          InOrderSector example62Bridge.L 0
            (sinUpperSol example62Bridge.deckAmplitude example62Bridge.L) w := by
  have hnot_low : ¬ IsLowerSol example62Bridge.paramA example62Bridge.paramB
      example62Bridge.paramC example62Bridge.L (fun _ ↦ (-1 : ℝ) / example62Bridge.EI) 0 := by
    intro hlow
    have hne := ae_restrict_Ioo_neBot example62Bridge.hL
    obtain ⟨x, hx⟩ := @Filter.Eventually.exists _ _ _ hne (isLowerSol_iff.mp hlow).2
    have hd4 : iteratedDerivWithin 4 (0 : ℝ → ℝ) (Icc 0 example62Bridge.L) x = 0 := by simp
    have hd2 : iteratedDerivWithin 2 (0 : ℝ → ℝ) (Icc 0 example62Bridge.L) x = 0 := by simp
    have hint : (∫ t in 0..example62Bridge.L, (0 : ℝ → ℝ) t) = 0 := intervalIntegral.integral_zero
    rw [hd4, hd2, hint] at hx
    have hneg : (-1 : ℝ) / example62Bridge.EI < 0 :=
      div_neg_of_neg_of_pos (by norm_num) example62Bridge.hEI
    linarith
  refine ⟨fun x hx ↦ by linarith [example62Bridge_load_200_le x hx], example62Bridge_sag_ge,
    example62Bridge_satisfies_sigma_cond, hnot_low, ?_⟩
  rintro ⟨w, hw_cl, hw_sec⟩
  have heq0 := bridge_eqOn_zero_of_nonpos_load example62Bridge
    example62Bridge_satisfies_sigma_cond (Filter.Eventually.of_forall fun _ ↦ by norm_num)
    hw_cl hw_sec
  have hw0 : IsMelanNormalizedSol example62Bridge.paramA example62Bridge.paramB
      example62Bridge.paramC example62Bridge.L (fun _ ↦ (-1 : ℝ) / example62Bridge.EI) 0 :=
    ((isClassicalMelanSol_iff_isMelanNormalizedSol example62Bridge (fun _ ↦ -1) w).mp hw_cl).congr
      example62Bridge.hL heq0
  exact hnot_low (IsLowerSol.of_isMelanNormalizedSol hw0)

/-- On `example62Bridge`, the zero load `p ≡ 0` satisfies `0 ≤ p ≤ liveLoadBound`, `w = 0` is the
unique classical Melan solution in the order sector `[0, sinUpperSol deckAmplitude L]`, and hence
no strictly positive classical Melan solution exists in the sector. -/
theorem example62Bridge_zero_load_sol_zero :
    (∀ x ∈ Icc 0 example62Bridge.L, 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ example62Bridge.liveLoadBound x) ∧
      IsClassicalMelanSol example62Bridge (fun _ ↦ 0) 0 ∧
      InOrderSector example62Bridge.L 0
        (sinUpperSol example62Bridge.deckAmplitude example62Bridge.L) 0 ∧
      (∀ v, IsClassicalMelanSol example62Bridge (fun _ ↦ 0) v →
        InOrderSector example62Bridge.L 0
          (sinUpperSol example62Bridge.deckAmplitude example62Bridge.L) v →
        EqOn v 0 (Icc 0 example62Bridge.L)) ∧
      ¬ ∃ w, IsClassicalMelanSol example62Bridge (fun _ ↦ 0) w ∧
          InOrderSector example62Bridge.L 0
            (sinUpperSol example62Bridge.deckAmplitude example62Bridge.L) w ∧
          ∀ x ∈ Ioo 0 example62Bridge.L, 0 < w x := by
  have huniq : ∀ v, IsClassicalMelanSol example62Bridge (fun _ ↦ 0) v →
      InOrderSector example62Bridge.L 0
        (sinUpperSol example62Bridge.deckAmplitude example62Bridge.L) v →
      EqOn v 0 (Icc 0 example62Bridge.L) := fun v hv_cl hv_sec ↦
    bridge_eqOn_zero_of_nonpos_load example62Bridge example62Bridge_satisfies_sigma_cond
      (Filter.Eventually.of_forall fun _ ↦ le_rfl) hv_cl hv_sec
  refine ⟨fun x hx ↦ ⟨le_rfl, by linarith [example62Bridge_load_200_le x hx]⟩, ?_, ?_, huniq, ?_⟩
  · rw [isClassicalMelanSol_iff_isMelanNormalizedSol]
    refine isMelanNormalizedSol_iff.mpr ⟨InDomainDK.zero example62Bridge.L, ?_⟩
    exact Filter.Eventually.of_forall fun x ↦ by simp
  · refine inOrderSector_left contDiffOn_const fun x hx ↦ ?_
    have hord :=
      sinUpperSol_order_zero example62Bridge.deckAmplitude_pos.le example62Bridge.hL x hx
    exact ⟨hord.2.1, hord.2.2.1⟩
  · rintro ⟨w, hw_cl, hw_sec, hw_pos⟩
    have h50 : (50 : ℝ) ∈ Ioo 0 example62Bridge.L := by simp [example62Bridge_L]; norm_num
    have hw50 : w 50 = 0 := huniq w hw_cl hw_sec (Ioo_subset_Icc_self h50)
    linarith [hw_pos 50 h50]

end LoadCounterexamples

/-! ### Uniform Constant-Load First Iterates on Bridges and Case Studies -/

section BridgeFirstIterates

/-- General constant-load first-iterate properties for any `B : SuspensionBridge` under a positive
uniform load `P₀ > 0` (`p₀ = P₀ / B.EI`), without requiring the hyperbolic threshold inequality:
closed-form expressions, midpoint maximization at `B.L / 2`, exact proportionality, and strict
interior ordering `0 < α₁ < β₁` and `β₁'' < α₁'' < 0` on `(0, B.L)`. -/
theorem SuspensionBridge.constLoad_first_iterates (B : SuspensionBridge) {P₀ : ℝ} (hP₀ : 0 < P₀) :
    let p₀ := P₀ / B.EI
    let α₁ := melanLowerSeq B.paramA B.paramB B.paramC B.paramM B.paramN B.L (fun _ ↦ p₀) 0 1
    let β₁ := melanUpperSeq B.paramA B.paramB B.paramC B.paramM B.paramN B.L (fun _ ↦ p₀)
      (sinUpperSol B.deckAmplitude B.L) 1
    (∀ x ∈ Icc 0 B.L, α₁ x ≤ α₁ (B.L / 2) ∧ β₁ x ≤ β₁ (B.L / 2)) ∧
      (∀ x ∈ Ioo 0 B.L, 0 < α₁ x ∧ α₁ x < β₁ x ∧
        iteratedDerivWithin 2 β₁ (Icc 0 B.L) x < iteratedDerivWithin 2 α₁ (Icc 0 B.L) x ∧
        iteratedDerivWithin 2 α₁ (Icc 0 B.L) x < 0) := by
  intro p₀ α₁ β₁
  have hp₀ : 0 < p₀ := div_pos hP₀ B.hEI
  have hM := B.paramM_pos
  have hN0 := B.paramN_pos.le
  have hL := B.hL
  have hM_eq := B.paramM_eq_sinusoidal
  have hN_eq := B.paramN_eq_sinusoidal
  set r := (p₀ + 2 * B.paramB * B.deckAmplitude ^ 2 * Real.pi / B.L) / p₀
  have hr_gt : 1 < r := by
    have hadd : 0 < 2 * B.paramB * B.deckAmplitude ^ 2 * Real.pi / B.L := by
      have := B.paramB_pos; have := B.deckAmplitude_pos; have := Real.pi_pos; positivity
    dsimp only [r]
    rw [add_div, div_self hp₀.ne']
    linarith [div_pos hadd hp₀]
  have hβ_eq : β₁ = fun z ↦ r * α₁ z :=
    funext (melanUpperSeq_one_sinUpperSol_const_eq_mul hL hp₀.ne' hM_eq hN_eq)
  have hα_eq : α₁ = lessStiffAnalyticSol B.paramM B.paramN B.L (fun _ ↦ p₀) := by
    ext z
    dsimp only [α₁]
    rw [melanLowerSeq_succ, melanLowerSeq_zero, melanIterOp_apply]
    congr 1; ext t
    have hd0 : iteratedDerivWithin 2 (0 : ℝ → ℝ) (Icc 0 B.L) t = 0 := by simp
    have hi0 : (∫ s in 0..B.L, (0 : ℝ → ℝ) s) = 0 := intervalIntegral.integral_zero
    rw [melanShiftedF_apply, melanRhsF_apply, hd0, hi0]; ring
  refine ⟨fun x hx ↦ ⟨melanLowerSeq_one_const_le_mid hM hN0 hL hp₀.le hx,
      melanUpperSeq_one_sinUpperSol_const_le_mid B.paramB_pos.le hM hN0 hL hp₀.le hM_eq hN_eq hx⟩,
    fun x hx ↦ ?_⟩
  obtain ⟨hα_pos, hα_d2_neg⟩ :=
    (remark_3_2_const_load_pos_without_sigma_cond hM hL hN0 hp₀).2.2 x hx
  rw [← hα_eq] at hα_pos hα_d2_neg
  have hd2_β : iteratedDerivWithin 2 β₁ (Icc 0 B.L) x =
      r * iteratedDerivWithin 2 α₁ (Icc 0 B.L) x := by
    rw [hβ_eq, iteratedDerivWithin_const_mul_Icc]
  have hβ_gt : α₁ x < β₁ x := by rw [hβ_eq]; dsimp only; nlinarith
  exact ⟨hα_pos, hβ_gt, by rw [hd2_β]; nlinarith, hα_d2_neg⟩

/-- First lower iterate `α₁` on `example62Bridge` under uniform load `200` kN/m. -/
def example62LowerOne : ℝ → ℝ :=
  melanLowerSeq example62Bridge.paramA example62Bridge.paramB example62Bridge.paramC
    example62Bridge.paramM example62Bridge.paramN example62Bridge.L
    (fun _ ↦ 200 / example62Bridge.EI) 0 1

/-- Definitional unfolding of `example62LowerOne`. -/
theorem example62LowerOne_def :
    example62LowerOne =
      melanLowerSeq example62Bridge.paramA example62Bridge.paramB example62Bridge.paramC
        example62Bridge.paramM example62Bridge.paramN example62Bridge.L
        (fun _ ↦ 200 / example62Bridge.EI) 0 1 := by rfl

/-- First upper iterate `β₁` on `example62Bridge` under uniform load `200` kN/m. -/
def example62UpperOne : ℝ → ℝ :=
  melanUpperSeq example62Bridge.paramA example62Bridge.paramB example62Bridge.paramC
    example62Bridge.paramM example62Bridge.paramN example62Bridge.L
    (fun _ ↦ 200 / example62Bridge.EI)
    (sinUpperSol example62Bridge.deckAmplitude example62Bridge.L) 1

/-- Definitional unfolding of `example62UpperOne`. -/
theorem example62UpperOne_def :
    example62UpperOne =
      melanUpperSeq example62Bridge.paramA example62Bridge.paramB example62Bridge.paramC
        example62Bridge.paramM example62Bridge.paramN example62Bridge.L
        (fun _ ↦ 200 / example62Bridge.EI)
        (sinUpperSol example62Bridge.deckAmplitude example62Bridge.L) 1 := by rfl

/-- Closed-form representation of `example62LowerOne` on `[0, 100]`. -/
theorem example62LowerOne_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 100) :
    example62LowerOne x =
      (200 / example62Bridge.EI /
          (1 + example62Bridge.paramN * melanZeta example62Bridge.paramM 100)) *
        ((100 * x - x ^ 2) / (2 * example62Bridge.paramM) -
          melanTheta example62Bridge.paramM 100 x /
            (example62Bridge.paramM ^ 2 * Real.sinh (√example62Bridge.paramM * 100))) := by
  have hxL : x ∈ Icc 0 example62Bridge.L := by simpa only [example62Bridge_L] using hx
  rw [example62LowerOne_def, melanLowerSeq_one_const example62Bridge.paramM_pos
    example62Bridge.paramN_pos.le example62Bridge.hL _ hxL, example62Bridge_L]

/-- Closed-form representation of `example62UpperOne` on `[0, 100]`. -/
theorem example62UpperOne_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 100) :
    example62UpperOne x =
      ((200 / example62Bridge.EI +
            2 * example62Bridge.paramB * example62Bridge.deckAmplitude ^ 2 * Real.pi / 100) /
          (1 + example62Bridge.paramN * melanZeta example62Bridge.paramM 100)) *
        ((100 * x - x ^ 2) / (2 * example62Bridge.paramM) -
          melanTheta example62Bridge.paramM 100 x /
            (example62Bridge.paramM ^ 2 * Real.sinh (√example62Bridge.paramM * 100))) := by
  have hxL : x ∈ Icc 0 example62Bridge.L := by simpa only [example62Bridge_L] using hx
  rw [example62UpperOne_def, melanUpperSeq_one_sinUpperSol_const example62Bridge.paramM_pos
    example62Bridge.paramN_pos.le example62Bridge.hL example62Bridge.paramM_eq_sinusoidal
    example62Bridge.paramN_eq_sinusoidal _ hxL, example62Bridge_L]

/-- Mid-span maximization of `example62LowerOne` and `example62UpperOne` at `x = 50` on
`[0, 100]`. -/
theorem example62_first_iterates_le_mid {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 100) :
    example62LowerOne x ≤ example62LowerOne 50 ∧ example62UpperOne x ≤ example62UpperOne 50 := by
  have hxL : x ∈ Icc 0 example62Bridge.L := by simpa only [example62Bridge_L] using hx
  have hmid := (example62Bridge.constLoad_first_iterates (by norm_num : (0 : ℝ) < 200)).1 x hxL
  rw [← example62LowerOne_def, ← example62UpperOne_def, example62Bridge_L] at hmid
  simpa only [show (100 : ℝ) / 2 = 50 by norm_num] using hmid

/-- Strict interior ordering `0 < example62LowerOne x < example62UpperOne x` on `(0, 100)`. -/
theorem example62_first_iterates_strict_order {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 100) :
    0 < example62LowerOne x ∧ example62LowerOne x < example62UpperOne x := by
  have hxL : x ∈ Ioo 0 example62Bridge.L := by simpa only [example62Bridge_L] using hx
  have h := (example62Bridge.constLoad_first_iterates (by norm_num : (0 : ℝ) < 200)).2 x hxL
  rw [← example62LowerOne_def, ← example62UpperOne_def] at h
  exact ⟨h.1, h.2.1⟩

/-! ### Longer-Span Wollmann Bridge (`example63Bridge`) First Iterates and Ratio Bounds -/

/-- A uniformly distributed freight-train load of `20` kN/m satisfies
`20 ≤ example63Bridge.liveLoadBound x` everywhere on `[0, 460]`. -/
theorem example63Bridge_load_20_le :
    ∀ x ∈ Icc 0 example63Bridge.L, 20 ≤ example63Bridge.liveLoadBound x := by
  intro x hx
  rw [SuspensionBridge.liveLoadBound_def]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hsin_nn : 0 ≤ Real.sin (Real.pi / example63Bridge.L * x) := by
    simpa only [sinUpperSol_apply, one_mul] using
      sinUpperSol_nonneg zero_le_one example63Bridge.hL hx
  have hcoeff_nn :
      0 ≤ Real.pi ^ 4 / (100 * example63Bridge.L ^ 3) * example63Bridge.EI +
          example63Bridge.H * Real.pi ^ 2 / (100 * example63Bridge.L) +
          example63Bridge.n * Real.pi / 625 *
            (example63Bridge.Ec * example63Bridge.Ac / example63Bridge.Lc) := by
    have := example63Bridge.hL; have := example63Bridge.hEI; have := example63Bridge.hH
    have := example63Bridge.hn; have := example63Bridge.hEc; have := example63Bridge.hAc
    have := example63Bridge.hLc; positivity
  have hconst_gt :
      20 < 32 * example63Bridge.n ^ 2 / (25 * Real.pi) *
        (example63Bridge.Ec * example63Bridge.Ac / example63Bridge.Lc) := by
    have hrew :
        32 * example63Bridge.n ^ 2 / (25 * Real.pi) *
            (example63Bridge.Ec * example63Bridge.Ac / example63Bridge.Lc) =
          (32 * (1 / 10 : ℝ) ^ 2 * (36000000 * 1 / 472) / 25) / Real.pi := by
      simp only [example63Bridge_n, example63Bridge_Ec, example63Bridge_Ac, example63Bridge_Lc]
      ring
    rw [hrew, lt_div_iff₀ hpi_pos]
    linarith
  linarith [mul_nonneg hcoeff_nn hsin_nn]

/-- Lower- and upper-solution verification for `0` and `sinUpperSol deckAmplitude L` on
`example63Bridge` under uniform load `20` kN/m. -/
theorem example63Bridge_load20_lower_upper :
    IsLowerSol example63Bridge.paramA example63Bridge.paramB example63Bridge.paramC
        example63Bridge.L (fun _ ↦ 20 / example63Bridge.EI) 0 ∧
      IsUpperSol example63Bridge.paramA example63Bridge.paramB example63Bridge.paramC
        example63Bridge.L (fun _ ↦ 20 / example63Bridge.EI)
        (sinUpperSol example63Bridge.deckAmplitude example63Bridge.L) := by
  refine ⟨example63Bridge.isLowerSol_zero_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ by norm_num),
    example63Bridge.isUpperSol_deckSin ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact example63Bridge_load_20_le x (Ioo_subset_Icc_self hx)

/-- First lower iterate `α₁` on `example63Bridge` under uniform load `20` kN/m. -/
def example63LowerOne : ℝ → ℝ :=
  melanLowerSeq example63Bridge.paramA example63Bridge.paramB example63Bridge.paramC
    example63Bridge.paramM example63Bridge.paramN example63Bridge.L
    (fun _ ↦ 20 / example63Bridge.EI) 0 1

/-- Definitional unfolding of `example63LowerOne`. -/
theorem example63LowerOne_def :
    example63LowerOne =
      melanLowerSeq example63Bridge.paramA example63Bridge.paramB example63Bridge.paramC
        example63Bridge.paramM example63Bridge.paramN example63Bridge.L
        (fun _ ↦ 20 / example63Bridge.EI) 0 1 := by rfl

/-- First upper iterate `β₁` on `example63Bridge` under uniform load `20` kN/m. -/
def example63UpperOne : ℝ → ℝ :=
  melanUpperSeq example63Bridge.paramA example63Bridge.paramB example63Bridge.paramC
    example63Bridge.paramM example63Bridge.paramN example63Bridge.L
    (fun _ ↦ 20 / example63Bridge.EI)
    (sinUpperSol example63Bridge.deckAmplitude example63Bridge.L) 1

/-- Definitional unfolding of `example63UpperOne`. -/
theorem example63UpperOne_def :
    example63UpperOne =
      melanUpperSeq example63Bridge.paramA example63Bridge.paramB example63Bridge.paramC
        example63Bridge.paramM example63Bridge.paramN example63Bridge.L
        (fun _ ↦ 20 / example63Bridge.EI)
        (sinUpperSol example63Bridge.deckAmplitude example63Bridge.L) 1 := by rfl

/-- Closed-form representation of `example63LowerOne` on `[0, 460]`. -/
theorem example63LowerOne_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 460) :
    example63LowerOne x =
      (20 / example63Bridge.EI /
          (1 + example63Bridge.paramN * melanZeta example63Bridge.paramM 460)) *
        ((460 * x - x ^ 2) / (2 * example63Bridge.paramM) -
          melanTheta example63Bridge.paramM 460 x /
            (example63Bridge.paramM ^ 2 * Real.sinh (√example63Bridge.paramM * 460))) := by
  have hxL : x ∈ Icc 0 example63Bridge.L := by simpa only [example63Bridge_L] using hx
  rw [example63LowerOne_def, melanLowerSeq_one_const example63Bridge.paramM_pos
    example63Bridge.paramN_pos.le example63Bridge.hL _ hxL, example63Bridge_L]

/-- Closed-form representation of `example63UpperOne` on `[0, 460]`. -/
theorem example63UpperOne_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 460) :
    example63UpperOne x =
      ((20 / example63Bridge.EI +
            2 * example63Bridge.paramB * example63Bridge.deckAmplitude ^ 2 * Real.pi / 460) /
          (1 + example63Bridge.paramN * melanZeta example63Bridge.paramM 460)) *
        ((460 * x - x ^ 2) / (2 * example63Bridge.paramM) -
          melanTheta example63Bridge.paramM 460 x /
            (example63Bridge.paramM ^ 2 * Real.sinh (√example63Bridge.paramM * 460))) := by
  have hxL : x ∈ Icc 0 example63Bridge.L := by simpa only [example63Bridge_L] using hx
  rw [example63UpperOne_def, melanUpperSeq_one_sinUpperSol_const example63Bridge.paramM_pos
    example63Bridge.paramN_pos.le example63Bridge.hL example63Bridge.paramM_eq_sinusoidal
    example63Bridge.paramN_eq_sinusoidal _ hxL, example63Bridge_L]

/-- Unconditional first-iterate ordering and mid-span maximization on `example63Bridge` despite
violation of the global hyperbolic maximum-principle condition: strict interior positivity and
concavity ordering on `(0, 460)` and midpoint attainment at `x = 230` on `[0, 460]`. -/
theorem remark_6_4_example63_first_iterates :
    (∀ x ∈ Ioo (0 : ℝ) 460,
      0 < example63LowerOne x ∧ example63LowerOne x < example63UpperOne x ∧
        iteratedDerivWithin 2 example63UpperOne (Icc 0 460) x <
          iteratedDerivWithin 2 example63LowerOne (Icc 0 460) x ∧
        iteratedDerivWithin 2 example63LowerOne (Icc 0 460) x < 0) ∧
    (∀ x ∈ Icc (0 : ℝ) 460,
      example63LowerOne x ≤ example63LowerOne 230 ∧
        example63UpperOne x ≤ example63UpperOne 230) := by
  have h := example63Bridge.constLoad_first_iterates (by norm_num : (0 : ℝ) < 20)
  dsimp only at h
  rw [← example63LowerOne_def, ← example63UpperOne_def, example63Bridge_L] at h
  exact ⟨h.2, fun x hx ↦ by simpa only [show (460 : ℝ) / 2 = 230 by norm_num] using h.1 x hx⟩

/-- Exact scaling identity `example63UpperOne x = (1 + (36 / 59) π) * example63LowerOne x`. -/
theorem example63_upper_lower_ratio_eq (x : ℝ) :
    example63UpperOne x = (1 + 36 / 59 * Real.pi) * example63LowerOne x := by
  have hp₀ : (20 : ℝ) / example63Bridge.EI ≠ 0 :=
    (div_pos (by norm_num) example63Bridge.hEI).ne'
  rw [example63UpperOne_def, example63LowerOne_def,
    melanUpperSeq_one_sinUpperSol_const_eq_mul example63Bridge.hL hp₀
      example63Bridge.paramM_eq_sinusoidal example63Bridge.paramN_eq_sinusoidal x]
  congr 1
  rw [SuspensionBridge.paramB_def, SuspensionBridge.deckAmplitude_def]
  simp only [example63Bridge_L, example63Bridge_EI, example63Bridge_H, example63Bridge_q,
    example63Bridge_Ec, example63Bridge_Ac, example63Bridge_Lc]
  ring

/-- Sharp two-sided bounds `2.91 α₁(x) < β₁(x) < 2.92 α₁(x)` for all `x ∈ (0, 460)` on
`example63Bridge`. -/
theorem example63_upper_lower_ratio_bounds {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 460) :
    291 / 100 * example63LowerOne x < example63UpperOne x ∧
      example63UpperOne x < 292 / 100 * example63LowerOne x := by
  have hα_pos : 0 < example63LowerOne x := (remark_6_4_example63_first_iterates.1 x hx).1
  have hr_gt : 291 / 100 < 1 + 36 / 59 * Real.pi := by linarith [Real.pi_gt_d6]
  have hr_lt : 1 + 36 / 59 * Real.pi < 292 / 100 := by linarith [Real.pi_lt_d6]
  rw [example63_upper_lower_ratio_eq x]
  exact ⟨mul_lt_mul_of_pos_right hr_gt hα_pos, mul_lt_mul_of_pos_right hr_lt hα_pos⟩

/-- Rounding-robust midpoint bounds on `example63Bridge` showing `0.22 < α₁(230) < 0.225`,
`0.64 < β₁(230) < 0.66`, and `0.41 < |β₁(230) - 0.22435|` (so the discrepancy with `0.22435`
exceeds `0.41` m and is not a decimal-rounding artifact). -/
theorem example63_midpoint_values_discrepancy :
    0.22 < example63LowerOne 230 ∧ example63LowerOne 230 < 0.225 ∧
      0.64 < example63UpperOne 230 ∧ example63UpperOne 230 < 0.66 ∧
      0.41 < |example63UpperOne 230 - 0.22435| := by
  set M := example63Bridge.paramM
  set N := example63Bridge.paramN
  have hM_pos : 0 < M := example63Bridge.paramM_pos
  have hN_pos : 0 < N := example63Bridge.paramN_pos
  have hpi_lo : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hinv_lo : 1 / 3.141593 < 1 / Real.pi := one_div_lt_one_div_of_lt hpi_pos hpi_hi
  have hinv_hi : 1 / Real.pi < 1 / 3.141592 := one_div_lt_one_div_of_lt (by norm_num) hpi_lo
  have hM_eq : M = 97750 / 57000000 +
      2 * (97750 * (8 * (1 / 10) / 460) / 97750 * 36000000 / (57000000 * 472)) *
        (460 / 100) * 460 * (1 / Real.pi) := by
    dsimp only [M]
    rw [example63Bridge.paramM_eq_sinusoidal, SuspensionBridge.paramA_def,
      SuspensionBridge.paramB_def, SuspensionBridge.deckAmplitude_def]
    simp only [example63Bridge_L, example63Bridge_EI, example63Bridge_H, example63Bridge_q,
      example63Bridge_Ec, example63Bridge_Ac, example63Bridge_Lc]
    ring
  have hM_lo : 0.0048497 < M := by rw [hM_eq]; linarith
  have hM_hi : M < 0.0048498 := by rw [hM_eq]; linarith
  have hpi_sq_lo : 3.141592 ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi_sq_hi : Real.pi ^ 2 < 3.141593 ^ 2 := by nlinarith
  have hN_eq : N = (97750 * (8 * (1 / 10) / 460) / 97750) ^ 2 * 36000000 / (57000000 * 472) +
      (97750 * (8 * (1 / 10) / 460) / 97750 * 36000000 / (57000000 * 472)) *
        (460 / 100) / 460 ^ 2 * Real.pi ^ 2 := by
    dsimp only [N]
    rw [example63Bridge.paramN_eq_sinusoidal, SuspensionBridge.paramC_def,
      SuspensionBridge.paramB_def, SuspensionBridge.deckAmplitude_def]
    simp only [example63Bridge_L, example63Bridge_EI, example63Bridge_H, example63Bridge_q,
      example63Bridge_Ec, example63Bridge_Ac, example63Bridge_Lc]
    ring
  have hN_lo : 4.5464e-9 < N := by rw [hN_eq]; linarith
  have hN_hi : N < 4.5465e-9 := by rw [hN_eq]; linarith
  set μ := √M
  have hμ : 0 < μ := Real.sqrt_pos.mpr hM_pos
  have hμ_sq : μ ^ 2 = M := Real.sq_sqrt hM_pos.le
  have hsh : 0 < Real.sinh (μ * 460) := Real.sinh_pos_iff.mpr (by positivity)
  have hdenZ : 0 < 12 * M ^ 2 * μ * Real.sinh (μ * 460) := by positivity
  have hZ_hi : melanZeta M 460 < 460 ^ 3 / (12 * M) := by
    have hxi := melanXi_pos hM_pos (by norm_num : (0 : ℝ) < 460)
    rw [melanXi_def] at hxi
    have hnum : (μ * 460) ^ 3 * Real.sinh (μ * 460) + 24 * (Real.cosh (μ * 460) - 1) -
        12 * (μ * 460) * Real.sinh (μ * 460) < (μ * 460) ^ 3 * Real.sinh (μ * 460) := by linarith
    have hlt := div_lt_div_of_pos_right hnum hdenZ
    rw [← melanZeta_def M 460] at hlt
    refine hlt.trans_eq ?_
    have hpow : (μ * 460) ^ 3 = μ ^ 2 * μ * 460 ^ 3 := by ring
    rw [hpow, hμ_sq]
    field_simp [hM_pos.ne', hμ.ne', hsh.ne']
  have hZ_lo : (460 ^ 3 * M - 12 * 460) / (12 * M ^ 2) ≤ melanZeta M 460 := by
    have hch := Real.one_le_cosh (μ * 460)
    have hnum : ((μ * 460) ^ 3 - 12 * (μ * 460)) * Real.sinh (μ * 460) ≤
        (μ * 460) ^ 3 * Real.sinh (μ * 460) + 24 * (Real.cosh (μ * 460) - 1) -
          12 * (μ * 460) * Real.sinh (μ * 460) := by linarith
    have hle := div_le_div_of_nonneg_right hnum hdenZ.le
    rw [← melanZeta_def M 460] at hle
    refine le_trans ?_ hle
    refine le_of_eq ?_
    have hpow : (μ * 460) ^ 3 - 12 * (μ * 460) = μ * (460 ^ 3 * μ ^ 2 - 12 * 460) := by ring
    rw [hpow, hμ_sq]
    field_simp [hM_pos.ne', hμ.ne', hsh.ne']
  have hden_hi : 1 + N * melanZeta M 460 < 1 + 4.5465e-9 * (460 ^ 3 / (12 * 0.0048497)) := by
    have hZ1 : melanZeta M 460 < 460 ^ 3 / (12 * 0.0048497) :=
      hZ_hi.trans (div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith))
    nlinarith [melanZeta_pos hM_pos (by norm_num : (0 : ℝ) < 460)]
  have hden_lo : 1 + 4.5464e-9 * ((460 ^ 3 * 0.0048497 - 12 * 460) / (12 * 0.0048498 ^ 2)) <
      1 + N * melanZeta M 460 := by
    have hZ2 : (460 ^ 3 * 0.0048497 - 12 * 460) / (12 * 0.0048498 ^ 2) < melanZeta M 460 := by
      refine lt_of_lt_of_le ?_ hZ_lo
      exact div_lt_div₀ (by linarith) (by nlinarith) (by linarith) (by positivity)
    nlinarith
  have hθ_nn : 0 ≤ melanTheta M 460 230 / (M ^ 2 * Real.sinh (μ * 460)) :=
    div_nonneg (melanTheta_nonneg (by norm_num : (230 : ℝ) ∈ Icc 0 460)) (by positivity)
  have hθ_ub : melanTheta M 460 230 / (M ^ 2 * Real.sinh (μ * 460)) ≤ 1 / M ^ 2 := by
    have hsh230 : 0 ≤ Real.sinh (μ * 230) := Real.sinh_nonneg_iff.mpr (by positivity)
    have hθ_le : melanTheta M 460 230 ≤ Real.sinh (μ * 460) := by
      rw [melanTheta_def]
      change Real.sinh (μ * 460) - Real.sinh (μ * (460 - 230)) - Real.sinh (μ * 230) ≤ _
      rw [show (460 : ℝ) - 230 = 230 by norm_num]
      linarith
    calc melanTheta M 460 230 / (M ^ 2 * Real.sinh (μ * 460))
        ≤ Real.sinh (μ * 460) / (M ^ 2 * Real.sinh (μ * 460)) :=
          div_le_div_of_nonneg_right hθ_le (by positivity)
      _ = 1 / M ^ 2 := by field_simp [hM_pos.ne', hsh.ne']
  have hF_hi : (460 * 230 - 230 ^ 2) / (2 * M) -
      melanTheta M 460 230 / (M ^ 2 * Real.sinh (μ * 460)) < 230 ^ 2 / (2 * 0.0048497) := by
    have h1 : (460 * 230 - 230 ^ 2 : ℝ) / (2 * M) < 230 ^ 2 / (2 * 0.0048497) := by
      rw [show (460 : ℝ) * 230 - 230 ^ 2 = 230 ^ 2 by norm_num]
      exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hF_lo : 230 ^ 2 / (2 * 0.0048498) - 1 / 0.0048497 ^ 2 <
      (460 * 230 - 230 ^ 2) / (2 * M) -
        melanTheta M 460 230 / (M ^ 2 * Real.sinh (μ * 460)) := by
    have h1 : 230 ^ 2 / (2 * 0.0048498) < (460 * 230 - 230 ^ 2 : ℝ) / (2 * M) := by
      rw [show (460 : ℝ) * 230 - 230 ^ 2 = 230 ^ 2 by norm_num]
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    have h2 : 1 / M ^ 2 < 1 / 0.0048497 ^ 2 :=
      one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
    linarith
  have hα_eq := example63LowerOne_eq (by norm_num : (230 : ℝ) ∈ Icc 0 460)
  rw [example63Bridge_EI] at hα_eq
  change example63LowerOne 230 =
    (20 / 57000000 / (1 + N * melanZeta M 460)) *
      ((460 * 230 - 230 ^ 2) / (2 * M) -
        melanTheta M 460 230 / (M ^ 2 * Real.sinh (μ * 460))) at hα_eq
  have hden_pos : 0 < 1 + N * melanZeta M 460 := by linarith [hden_lo]
  have hα_lo : 0.22 < example63LowerOne 230 := by
    rw [hα_eq]
    have hq_lo : 20 / 57000000 / (1 + 4.5465e-9 * (460 ^ 3 / (12 * 0.0048497))) <
        20 / 57000000 / (1 + N * melanZeta M 460) :=
      div_lt_div_of_pos_left (by norm_num) hden_pos hden_hi
    have hmul := mul_lt_mul'' hq_lo hF_lo (by norm_num) (by norm_num)
    linarith [show (0.22 : ℝ) <
      (20 / 57000000 / (1 + 4.5465e-9 * (460 ^ 3 / (12 * 0.0048497)))) *
        (230 ^ 2 / (2 * 0.0048498) - 1 / 0.0048497 ^ 2) by norm_num]
  have hα_hi : example63LowerOne 230 < 0.225 := by
    rw [hα_eq]
    have hq_hi : 20 / 57000000 / (1 + N * melanZeta M 460) <
        20 / 57000000 /
          (1 + 4.5464e-9 * ((460 ^ 3 * 0.0048497 - 12 * 460) / (12 * 0.0048498 ^ 2))) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hden_lo
    have hF_pos : 0 ≤ (460 * 230 - 230 ^ 2) / (2 * M) -
        melanTheta M 460 230 / (M ^ 2 * Real.sinh (μ * 460)) := by linarith
    have hmul := mul_lt_mul'' hq_hi hF_hi (by positivity) hF_pos
    linarith [show (20 / 57000000 /
        (1 + 4.5464e-9 * ((460 ^ 3 * 0.0048497 - 12 * 460) / (12 * 0.0048498 ^ 2)))) *
      (230 ^ 2 / (2 * 0.0048497)) < (0.225 : ℝ) by norm_num]
  obtain ⟨hr_lo, hr_hi⟩ := example63_upper_lower_ratio_bounds (x := 230) (by norm_num)
  have hβ_lo : 0.64 < example63UpperOne 230 := by linarith
  have hβ_hi : example63UpperOne 230 < 0.66 := by linarith
  refine ⟨hα_lo, hα_hi, hβ_lo, hβ_hi, ?_⟩
  rw [abs_of_pos (by linarith)]
  linarith

end BridgeFirstIterates

end Papers.arxiv_2512_24915

end
