module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binqiang Xie, Yueyang Feng, Ying Zhang,
   "The stability of current vortex sheets with transverse magnetic field", arXiv:2504.18303,
   https://arxiv.org/abs/2504.18303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18303.FrontSymbol
public import Papers.arxiv_2504_18303.WeightedSobolev

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Supersonic Stability Roots, Simplicity, and Global Multiplier Bounds

This module formalizes Section 5 and the pointwise symbol/resolvent multiplier estimates of
Section 6 of Binqiang Xie, Yueyang Feng, and Ying Zhang,
*"The stability of current vortex sheets with transverse magnetic field"*, `arXiv:2504.18303v1`,
under standard Lean axioms.

## Main declarations

- **Supersonic root speeds and quartic factorization**:
  `rootSpeedX1`, `rootSpeedX2`, `rootSpeedX1_pos`, `rootSpeedX1_sq`, `rootSpeedX2_pos`,
  `rootSpeedX2_sq`, `rootSpeedX1_lt_sub`, `add_lt_rootSpeedX2`,
  `frontSymbol_mul_conjFactor_eq_quartic`, `frontSymbol_mul_conjFactor`,
  `frontSymbol_ne_zero_at_rootSpeedX2`, `frontSymbol_eq_zero_iff`.
- **Root simplicity and instability converse**:
  `frontSymbolFactorPlus`, `frontSymbolFactorMinus`, `exists_simple_factor_pos`,
  `exists_simple_factor_neg`, `tildeMuPlus`, `tildeMuMinus`, `deriv_tildeMu_prod_add_one`,
  `deriv_tildeMu_prod_add_one_ne_zero`, `exists_unstable_mode_of_machNumberB_lt_sqrt_two`.
- **Global frequency-cone and resolvent multiplier bounds**:
  `exists_frontSymbol_upper_bound_Xi`, `exists_frontSymbol_upper_bound_freqWeightSq`,
  `exists_frontSymbol_lower_bound_Xi`, `exists_frontSymbol_kreiss_bound_Xi`,
  `exists_muMinus_resolvent_bound`, `exists_muPlus_resolvent_bound`.

## Source correspondence

All references are to `main.tex` (`arXiv:2504.18303v1`):
- Section 5 (`(5.1)`–`(5.20)`, Lemma 5.1, root simplicity, and sub-critical instability):
  `rootSpeedX1`, `rootSpeedX2`, `frontSymbol_eq_zero_iff`, `exists_simple_factor_pos`,
  `exists_simple_factor_neg`, `deriv_tildeMu_prod_add_one_ne_zero`,
  `exists_unstable_mode_of_machNumberB_lt_sqrt_two`.
- Section 6 pointwise symbol and resolvent multiplier estimates (`(6.1)`–`(6.2)`, `(7.3)`–`(7.4)`,
  and lines 1329–1336):
  `exists_frontSymbol_upper_bound_Xi`, `exists_frontSymbol_upper_bound_freqWeightSq`,
  `exists_frontSymbol_lower_bound_Xi`, `exists_frontSymbol_kreiss_bound_Xi`,
  `exists_muMinus_resolvent_bound`, `exists_muPlus_resolvent_bound`.

## Formalization Notes

None beyond the sonic threshold note in `Papers/arxiv_2504_18303/FrontSymbol.lean`.
-/

public section

noncomputable section

open Complex Filter Set Topology

namespace Papers.arxiv_2504_18303

/-- Quartic speed discriminant $\sqrt{\bar{C}_B^4 + 4 \bar{C}_B^2 (\dot{v}_1^+)^2}$. -/
def speedDiscr (cfg : RectilinearConfig) : ℝ :=
  Real.sqrt (cfg.magnetoAcousticSpeed ^ 4 + 4 * cfg.magnetoAcousticSpeed ^ 2 * cfg.v₁Pos ^ 2)

private lemma speedDiscr_pos (cfg : RectilinearConfig) : 0 < speedDiscr cfg := by
  unfold speedDiscr
  exact Real.sqrt_pos.mpr (by positivity [cfg.magnetoAcousticSpeed_pos])

private lemma speedDiscr_sq (cfg : RectilinearConfig) :
    speedDiscr cfg ^ 2 =
      cfg.magnetoAcousticSpeed ^ 4 + 4 * cfg.magnetoAcousticSpeed ^ 2 * cfg.v₁Pos ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Genuine supersonic front-symbol root speed
$X_1 = \sqrt{(\dot{v}_1^+)^2 + \bar{C}_B^2 - \sqrt{\bar{C}_B^4 + 4 \bar{C}_B^2 (\dot{v}_1^+)^2}}$.
-/
def rootSpeedX1 (cfg : RectilinearConfig) : ℝ :=
  Real.sqrt (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2 -
    Real.sqrt (cfg.magnetoAcousticSpeed ^ 4 + 4 * cfg.magnetoAcousticSpeed ^ 2 * cfg.v₁Pos ^ 2))

lemma rootSpeedX1_def (cfg : RectilinearConfig) :
    rootSpeedX1 cfg =
      Real.sqrt (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2 -
        Real.sqrt (cfg.magnetoAcousticSpeed ^ 4 +
          4 * cfg.magnetoAcousticSpeed ^ 2 * cfg.v₁Pos ^ 2)) := by
  unfold rootSpeedX1; rfl

/-- Spurious branch-squaring speed
$X_2 = \sqrt{(\dot{v}_1^+)^2 + \bar{C}_B^2 + \sqrt{\bar{C}_B^4 + 4 \bar{C}_B^2 (\dot{v}_1^+)^2}}$.
-/
def rootSpeedX2 (cfg : RectilinearConfig) : ℝ :=
  Real.sqrt (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2 +
    Real.sqrt (cfg.magnetoAcousticSpeed ^ 4 + 4 * cfg.magnetoAcousticSpeed ^ 2 * cfg.v₁Pos ^ 2))

lemma rootSpeedX2_def (cfg : RectilinearConfig) :
    rootSpeedX2 cfg =
      Real.sqrt (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2 +
        Real.sqrt (cfg.magnetoAcousticSpeed ^ 4 +
          4 * cfg.magnetoAcousticSpeed ^ 2 * cfg.v₁Pos ^ 2)) := by
  unfold rootSpeedX2; rfl

private lemma v₁Pos_gt_sqrt_two_mul {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    Real.sqrt 2 * cfg.magnetoAcousticSpeed < cfg.v₁Pos := by
  rwa [RectilinearConfig.machNumberB_def, lt_div_iff₀ cfg.magnetoAcousticSpeed_pos] at hmach

private lemma two_mul_sq_lt_v₁Pos_sq {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    2 * cfg.magnetoAcousticSpeed ^ 2 < cfg.v₁Pos ^ 2 := by
  have hv := v₁Pos_gt_sqrt_two_mul hmach
  have hsq : (Real.sqrt 2 * cfg.magnetoAcousticSpeed) ^ 2 < cfg.v₁Pos ^ 2 :=
    pow_lt_pow_left₀ hv (by positivity [cfg.magnetoAcousticSpeed_pos]) two_ne_zero
  rwa [mul_pow, Real.sq_sqrt zero_le_two] at hsq

private lemma speedDiscr_lt_sum_sq {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    speedDiscr cfg < cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2 := by
  have hv2 := two_mul_sq_lt_v₁Pos_sq hmach
  have hv_pos : 0 < cfg.v₁Pos :=
    lt_trans (by positivity [cfg.magnetoAcousticSpeed_pos]) (v₁Pos_gt_sqrt_two_mul hmach)
  have hdiff : 0 < (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2) ^ 2 - speedDiscr cfg ^ 2 := by
    rw [speedDiscr_sq]
    have hEq : (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2) ^ 2 -
        (cfg.magnetoAcousticSpeed ^ 4 + 4 * cfg.magnetoAcousticSpeed ^ 2 * cfg.v₁Pos ^ 2) =
        cfg.v₁Pos ^ 2 * (cfg.v₁Pos ^ 2 - 2 * cfg.magnetoAcousticSpeed ^ 2) := by ring
    rw [hEq]; exact mul_pos (sq_pos_of_pos hv_pos) (sub_pos.mpr hv2)
  have hsq_lt : speedDiscr cfg ^ 2 < (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2) ^ 2 :=
    sub_pos.mp hdiff
  rw [← Real.sqrt_sq (speedDiscr_pos cfg).le,
    ← Real.sqrt_sq (show 0 ≤ cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2 by positivity)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt

/-- Strict positivity `0 < rootSpeedX1 cfg` in the supersonic regime `√2 < M_B`. -/
theorem rootSpeedX1_pos {cfg : RectilinearConfig} (hmach : Real.sqrt 2 < cfg.machNumberB) :
    0 < rootSpeedX1 cfg := by
  rw [rootSpeedX1_def]
  exact Real.sqrt_pos.mpr (sub_pos.mpr (speedDiscr_lt_sum_sq hmach))

theorem rootSpeedX1_sq {cfg : RectilinearConfig} (hmach : Real.sqrt 2 < cfg.machNumberB) :
    rootSpeedX1 cfg ^ 2 =
      cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2 - speedDiscr cfg := by
  rw [rootSpeedX1_def]
  exact Real.sq_sqrt (sub_nonneg.mpr (speedDiscr_lt_sum_sq hmach).le)

theorem rootSpeedX2_sq (cfg : RectilinearConfig) :
    rootSpeedX2 cfg ^ 2 =
      cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2 + speedDiscr cfg := by
  rw [rootSpeedX2_def]; exact Real.sq_sqrt (by positivity [speedDiscr_pos cfg])

theorem rootSpeedX2_pos (cfg : RectilinearConfig) : 0 < rootSpeedX2 cfg := by
  rw [rootSpeedX2_def]
  exact Real.sqrt_pos.mpr (by positivity [cfg.magnetoAcousticSpeed_pos, speedDiscr_pos cfg])

private lemma two_mul_lt_speedDiscr (cfg : RectilinearConfig) :
    2 * cfg.magnetoAcousticSpeed * |cfg.v₁Pos| < speedDiscr cfg := by
  have hC4 : 0 < cfg.magnetoAcousticSpeed ^ 4 := pow_pos cfg.magnetoAcousticSpeed_pos 4
  have hlt : (2 * cfg.magnetoAcousticSpeed * |cfg.v₁Pos|) ^ 2 < speedDiscr cfg ^ 2 := by
    rw [speedDiscr_sq, mul_pow, mul_pow, sq_abs]; linarith
  rw [← Real.sqrt_sq (show 0 ≤ 2 * cfg.magnetoAcousticSpeed * |cfg.v₁Pos| by
      positivity [cfg.magnetoAcousticSpeed_pos]),
    ← Real.sqrt_sq (speedDiscr_pos cfg).le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt

/-- Sub-characteristic bound `rootSpeedX1 cfg < v₁⁺ - C̄_B` when `√2 < M_B`. -/
theorem rootSpeedX1_lt_sub {cfg : RectilinearConfig} (hmach : Real.sqrt 2 < cfg.machNumberB) :
    rootSpeedX1 cfg < cfg.v₁Pos - cfg.magnetoAcousticSpeed := by
  have hC := cfg.magnetoAcousticSpeed_pos
  have hv2 := two_mul_sq_lt_v₁Pos_sq hmach
  have hv_pos : 0 < cfg.v₁Pos := lt_trans (by positivity) (v₁Pos_gt_sqrt_two_mul hmach)
  have hv_gt_C : cfg.magnetoAcousticSpeed < cfg.v₁Pos := by nlinarith
  have hΔ := two_mul_lt_speedDiscr cfg
  rw [abs_of_pos hv_pos] at hΔ
  have hsq : rootSpeedX1 cfg ^ 2 < (cfg.v₁Pos - cfg.magnetoAcousticSpeed) ^ 2 := by
    rw [rootSpeedX1_sq hmach]; nlinarith
  rw [← Real.sqrt_sq (rootSpeedX1_pos hmach).le, ← Real.sqrt_sq (sub_pos.mpr hv_gt_C).le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- Super-characteristic bound `v₁⁺ + C̄_B < rootSpeedX2 cfg` when `0 ≤ v₁⁺`. -/
theorem add_lt_rootSpeedX2 {cfg : RectilinearConfig} (hv : 0 ≤ cfg.v₁Pos) :
    cfg.v₁Pos + cfg.magnetoAcousticSpeed < rootSpeedX2 cfg := by
  have hC := cfg.magnetoAcousticSpeed_pos
  have hΔ := two_mul_lt_speedDiscr cfg
  rw [abs_of_nonneg hv] at hΔ
  have hsq : (cfg.v₁Pos + cfg.magnetoAcousticSpeed) ^ 2 < rootSpeedX2 cfg ^ 2 := by
    rw [rootSpeedX2_sq]; nlinarith
  rw [← Real.sqrt_sq (show 0 ≤ cfg.v₁Pos + cfg.magnetoAcousticSpeed by linarith),
    ← Real.sqrt_sq (rootSpeedX2_pos cfg).le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- Unconditional quartic identity for `frontSymbol * (muPlus * muMinus + η ^ 2)`. -/
theorem frontSymbol_mul_conjFactor_eq_quartic (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) :
    frontSymbol cfg τ η * (muPlus cfg τ η * muMinus cfg τ η + (η : ℂ) ^ 2) =
      (τ ^ 4 + 2 * ((cfg.v₁Pos : ℂ) ^ 2 + (cfg.magnetoAcousticSpeed : ℂ) ^ 2) *
          (η : ℂ) ^ 2 * τ ^ 2 +
        ((cfg.v₁Pos : ℂ) ^ 4 -
          2 * (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (cfg.v₁Pos : ℂ) ^ 2) * (η : ℂ) ^ 4) /
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 := by
  have hC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne'
  have hI4 : (I : ℂ) ^ 4 = 1 := by
    calc (I : ℂ) ^ 4 = (I ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  calc frontSymbol cfg τ η * (muPlus cfg τ η * muMinus cfg τ η + (η : ℂ) ^ 2)
      = (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
          (muPlus cfg τ η ^ 2 * muMinus cfg τ η ^ 2 - (η : ℂ) ^ 4) := by
        rw [frontSymbol_def]; ring
    _ = _ := by
        rw [muPlus_sq, muMinus_sq, cfg.v₁Neg_eq_neg, Complex.ofReal_neg]
        field_simp [hC]
        ring_nf
        simp only [Complex.I_sq, hI4]
        ring

/-- Factored quartic identity for `frontSymbol * (muPlus * muMinus + η ^ 2)` when `√2 < M_B`. -/
theorem frontSymbol_mul_conjFactor (cfg : RectilinearConfig)
    (hmach : Real.sqrt 2 < cfg.machNumberB) (τ : ℂ) (η : ℝ) :
    frontSymbol cfg τ η * (muPlus cfg τ η * muMinus cfg τ η + (η : ℂ) ^ 2) =
      ((τ - I * (rootSpeedX1 cfg : ℂ) * (η : ℂ)) *
        (τ + I * (rootSpeedX1 cfg : ℂ) * (η : ℂ)) *
        (τ ^ 2 + ((rootSpeedX2 cfg * η : ℝ) : ℂ) ^ 2)) /
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 := by
  rw [frontSymbol_mul_conjFactor_eq_quartic]
  congr 1
  have hsum_r : rootSpeedX1 cfg ^ 2 + rootSpeedX2 cfg ^ 2 =
      2 * (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2) := by
    rw [rootSpeedX1_sq hmach, rootSpeedX2_sq]; ring
  have hprod_r : rootSpeedX1 cfg ^ 2 * rootSpeedX2 cfg ^ 2 =
      cfg.v₁Pos ^ 4 - 2 * cfg.magnetoAcousticSpeed ^ 2 * cfg.v₁Pos ^ 2 := by
    rw [rootSpeedX1_sq hmach, rootSpeedX2_sq]
    have hsq : (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2 - speedDiscr cfg) *
        (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2 + speedDiscr cfg) =
        (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2) ^ 2 - speedDiscr cfg ^ 2 := by ring
    rw [hsq, speedDiscr_sq]; ring
  have hsum : (rootSpeedX1 cfg : ℂ) ^ 2 + (rootSpeedX2 cfg : ℂ) ^ 2 =
      2 * ((cfg.v₁Pos : ℂ) ^ 2 + (cfg.magnetoAcousticSpeed : ℂ) ^ 2) := by exact_mod_cast hsum_r
  have hprod : (rootSpeedX1 cfg : ℂ) ^ 2 * (rootSpeedX2 cfg : ℂ) ^ 2 =
      (cfg.v₁Pos : ℂ) ^ 4 - 2 * (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (cfg.v₁Pos : ℂ) ^ 2 := by
    exact_mod_cast hprod_r
  push_cast
  calc τ ^ 4 + 2 * ((cfg.v₁Pos : ℂ) ^ 2 + (cfg.magnetoAcousticSpeed : ℂ) ^ 2) * (η : ℂ) ^ 2 *
          τ ^ 2 + ((cfg.v₁Pos : ℂ) ^ 4 -
            2 * (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (cfg.v₁Pos : ℂ) ^ 2) * (η : ℂ) ^ 4
      = τ ^ 4 + ((rootSpeedX1 cfg : ℂ) ^ 2 + (rootSpeedX2 cfg : ℂ) ^ 2) * (η : ℂ) ^ 2 * τ ^ 2 +
          ((rootSpeedX1 cfg : ℂ) ^ 2 * (rootSpeedX2 cfg : ℂ) ^ 2) * (η : ℂ) ^ 4 := by
        rw [hsum, hprod]
    _ = (τ ^ 2 - I ^ 2 * (rootSpeedX1 cfg : ℂ) ^ 2 * (η : ℂ) ^ 2) *
          (τ ^ 2 + ((rootSpeedX2 cfg : ℂ) * (η : ℂ)) ^ 2) := by
        rw [Complex.I_sq]; ring
    _ = (τ - I * (rootSpeedX1 cfg : ℂ) * (η : ℂ)) *
          (τ + I * (rootSpeedX1 cfg : ℂ) * (η : ℂ)) *
          (τ ^ 2 + ((rootSpeedX2 cfg : ℂ) * (η : ℂ)) ^ 2) := by ring

/-- Nonvanishing of `frontSymbol` at the spurious branches `± i X₂ η` for `η ≠ 0`
when `√2 < M_B`. -/
theorem frontSymbol_ne_zero_at_rootSpeedX2 {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) {η : ℝ} (hη : η ≠ 0) :
    frontSymbol cfg (I * (rootSpeedX2 cfg : ℂ) * (η : ℂ)) η ≠ 0 ∧
      frontSymbol cfg (-I * (rootSpeedX2 cfg : ℂ) * (η : ℂ)) η ≠ 0 := by
  have hC := cfg.magnetoAcousticSpeed_pos
  have hv_pos : 0 < cfg.v₁Pos := lt_trans (by positivity) (v₁Pos_gt_sqrt_two_mul hmach)
  have hX2 := add_lt_rootSpeedX2 hv_pos.le
  have hpos_case : ∀ {y : ℝ}, 0 < y →
      frontSymbol cfg (I * (rootSpeedX2 cfg : ℂ) * (y : ℂ)) y ≠ 0 ∧
        frontSymbol cfg (-I * (rootSpeedX2 cfg : ℂ) * (y : ℂ)) y ≠ 0 := by
    intro y hy
    have hCy : 0 < cfg.magnetoAcousticSpeed * y := mul_pos hC hy
    constructor
    · have hτ : I * (rootSpeedX2 cfg : ℂ) * (y : ℂ) = I * ((rootSpeedX2 cfg * y : ℝ) : ℂ) := by
        push_cast; ring
      have hP : -cfg.v₁Pos / cfg.magnetoAcousticSpeed + 1 <
          (rootSpeedX2 cfg * y) / (cfg.magnetoAcousticSpeed * y) := by
        rw [lt_div_iff₀ hCy]
        have hEq : (-cfg.v₁Pos / cfg.magnetoAcousticSpeed + 1) * (cfg.magnetoAcousticSpeed * y) =
            (cfg.magnetoAcousticSpeed - cfg.v₁Pos) * y := by field_simp [hC.ne']; ring
        rw [hEq]; nlinarith
      have hM : -cfg.v₁Neg / cfg.magnetoAcousticSpeed + 1 <
          (rootSpeedX2 cfg * y) / (cfg.magnetoAcousticSpeed * y) := by
        rw [cfg.v₁Neg_eq_neg, lt_div_iff₀ hCy]
        have hEq : (-(-cfg.v₁Pos) / cfg.magnetoAcousticSpeed + 1) *
            (cfg.magnetoAcousticSpeed * y) = (cfg.v₁Pos + cfg.magnetoAcousticSpeed) * y := by
          field_simp [hC.ne']
        rw [hEq]; nlinarith
      intro h0
      rw [frontSymbol_def, mul_eq_zero,
        or_iff_right (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hC.ne')), hτ,
        muPlus_imag_hyperbolic_pos cfg hy hP, muMinus_imag_hyperbolic_pos cfg hy hM] at h0
      set r1 := Real.sqrt ((rootSpeedX2 cfg * y + cfg.v₁Pos * y) ^ 2 /
        cfg.magnetoAcousticSpeed ^ 2 - y ^ 2)
      set r2 := Real.sqrt ((rootSpeedX2 cfg * y + cfg.v₁Neg * y) ^ 2 /
        cfg.magnetoAcousticSpeed ^ 2 - y ^ 2)
      have hre : (I * (r1 : ℂ) * (I * (r2 : ℂ)) - (y : ℂ) ^ 2).re = -(r1 * r2 + y ^ 2) := by
        have hI : I * (r1 : ℂ) * (I * (r2 : ℂ)) - (y : ℂ) ^ 2 =
            -(((r1 * r2 + y ^ 2 : ℝ) : ℂ)) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [hI, Complex.neg_re, Complex.ofReal_re]
      have hr_nn : 0 ≤ r1 * r2 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hre0 := congrArg Complex.re h0
      rw [Complex.zero_re, hre] at hre0
      nlinarith [sq_pos_of_pos hy]
    · have hτ : -I * (rootSpeedX2 cfg : ℂ) * (y : ℂ) = I * ((-rootSpeedX2 cfg * y : ℝ) : ℂ) := by
        push_cast; ring
      have hP : (-rootSpeedX2 cfg * y) / (cfg.magnetoAcousticSpeed * y) <
          -cfg.v₁Pos / cfg.magnetoAcousticSpeed - 1 := by
        rw [div_lt_iff₀ hCy]
        have hEq : (-cfg.v₁Pos / cfg.magnetoAcousticSpeed - 1) * (cfg.magnetoAcousticSpeed * y) =
            -(cfg.magnetoAcousticSpeed + cfg.v₁Pos) * y := by field_simp [hC.ne']; ring
        rw [hEq]; nlinarith
      have hM : (-rootSpeedX2 cfg * y) / (cfg.magnetoAcousticSpeed * y) <
          -cfg.v₁Neg / cfg.magnetoAcousticSpeed - 1 := by
        rw [cfg.v₁Neg_eq_neg, div_lt_iff₀ hCy]
        have hEq : (-(-cfg.v₁Pos) / cfg.magnetoAcousticSpeed - 1) *
            (cfg.magnetoAcousticSpeed * y) = (cfg.v₁Pos - cfg.magnetoAcousticSpeed) * y := by
          field_simp [hC.ne']
        rw [hEq]; nlinarith
      intro h0
      rw [frontSymbol_def, mul_eq_zero,
        or_iff_right (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hC.ne')), hτ,
        muPlus_imag_hyperbolic_neg cfg hy hP, muMinus_imag_hyperbolic_neg cfg hy hM] at h0
      set r1 := Real.sqrt ((-rootSpeedX2 cfg * y + cfg.v₁Pos * y) ^ 2 /
        cfg.magnetoAcousticSpeed ^ 2 - y ^ 2)
      set r2 := Real.sqrt ((-rootSpeedX2 cfg * y + cfg.v₁Neg * y) ^ 2 /
        cfg.magnetoAcousticSpeed ^ 2 - y ^ 2)
      have hre : (-I * (r1 : ℂ) * (-I * (r2 : ℂ)) - (y : ℂ) ^ 2).re = -(r1 * r2 + y ^ 2) := by
        have hI : -I * (r1 : ℂ) * (-I * (r2 : ℂ)) - (y : ℂ) ^ 2 =
            -(((r1 * r2 + y ^ 2 : ℝ) : ℂ)) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [hI, Complex.neg_re, Complex.ofReal_re]
      have hr_nn : 0 ≤ r1 * r2 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hre0 := congrArg Complex.re h0
      rw [Complex.zero_re, hre] at hre0
      nlinarith [sq_pos_of_pos hy]
  rcases lt_or_gt_of_ne hη with hneg | hpos
  · obtain ⟨h1, h2⟩ := hpos_case (neg_pos.mpr hneg)
    refine ⟨?_, ?_⟩
    · rw [← frontSymbol_neg_eta,
        show I * (rootSpeedX2 cfg : ℂ) * (η : ℂ) =
          -I * (rootSpeedX2 cfg : ℂ) * ((-η : ℝ) : ℂ) by push_cast; ring]
      exact h2
    · rw [← frontSymbol_neg_eta,
        show -I * (rootSpeedX2 cfg : ℂ) * (η : ℂ) =
          I * (rootSpeedX2 cfg : ℂ) * ((-η : ℝ) : ℂ) by push_cast; ring]
      exact h1
  · exact hpos_case hpos

private lemma conjFactor_ne_zero_at_rootSpeedX1 {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) {η : ℝ} (hη : η ≠ 0) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    muPlus cfg (I * (ε : ℂ) * (rootSpeedX1 cfg : ℂ) * (η : ℂ)) η *
        muMinus cfg (I * (ε : ℂ) * (rootSpeedX1 cfg : ℂ) * (η : ℂ)) η + (η : ℂ) ^ 2 ≠ 0 := by
  have hC := cfg.magnetoAcousticSpeed_pos
  have hX1_pos := rootSpeedX1_pos hmach
  have hX1_lt := rootSpeedX1_lt_sub hmach
  have hε_abs : |ε * rootSpeedX1 cfg| < cfg.v₁Pos - cfg.magnetoAcousticSpeed := by
    rcases hε with rfl | rfl <;> simp [abs_of_pos hX1_pos, hX1_lt]
  have hpos_case : ∀ {y : ℝ}, 0 < y → ∀ δs : ℝ,
      |δs| < cfg.v₁Pos - cfg.magnetoAcousticSpeed →
      muPlus cfg (I * (δs : ℂ) * (y : ℂ)) y * muMinus cfg (I * (δs : ℂ) * (y : ℂ)) y +
        (y : ℂ) ^ 2 ≠ 0 := by
    intro y hy δs hδs
    obtain ⟨hδL, hδR⟩ := abs_lt.mp hδs
    have hCy : 0 < cfg.magnetoAcousticSpeed * y := mul_pos hC hy
    have hτ : I * (δs : ℂ) * (y : ℂ) = I * ((δs * y : ℝ) : ℂ) := by push_cast; ring
    have hP : -cfg.v₁Pos / cfg.magnetoAcousticSpeed + 1 <
        (δs * y) / (cfg.magnetoAcousticSpeed * y) := by
      rw [lt_div_iff₀ hCy]
      have hEq : (-cfg.v₁Pos / cfg.magnetoAcousticSpeed + 1) * (cfg.magnetoAcousticSpeed * y) =
          (cfg.magnetoAcousticSpeed - cfg.v₁Pos) * y := by field_simp [hC.ne']; ring
      rw [hEq]; nlinarith
    have hM : (δs * y) / (cfg.magnetoAcousticSpeed * y) <
        -cfg.v₁Neg / cfg.magnetoAcousticSpeed - 1 := by
      rw [cfg.v₁Neg_eq_neg, div_lt_iff₀ hCy]
      have hEq : (-(-cfg.v₁Pos) / cfg.magnetoAcousticSpeed - 1) * (cfg.magnetoAcousticSpeed * y) =
          (cfg.v₁Pos - cfg.magnetoAcousticSpeed) * y := by field_simp [hC.ne']
      rw [hEq]; nlinarith
    rw [hτ, muPlus_imag_hyperbolic_pos cfg hy hP, muMinus_imag_hyperbolic_neg cfg hy hM]
    set r1 := Real.sqrt ((δs * y + cfg.v₁Pos * y) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - y ^ 2)
    set r2 := Real.sqrt ((δs * y + cfg.v₁Neg * y) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - y ^ 2)
    intro h0
    have hI : I * (r1 : ℂ) * (-I * (r2 : ℂ)) + (y : ℂ) ^ 2 = ((r1 * r2 + y ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; simp only [Complex.I_sq]; ring
    rw [hI] at h0
    have hr0 : r1 * r2 + y ^ 2 = 0 := Complex.ofReal_eq_zero.mp h0
    have hr1_nn : 0 ≤ r1 := Real.sqrt_nonneg _
    have hr2_nn : 0 ≤ r2 := Real.sqrt_nonneg _
    nlinarith [mul_nonneg hr1_nn hr2_nn, sq_pos_of_pos hy]
  rcases lt_or_gt_of_ne hη with hneg | hpos
  · have h := hpos_case (neg_pos.mpr hneg) (-(ε * rootSpeedX1 cfg)) (by simpa using hε_abs)
    rw [show I * ((-(ε * rootSpeedX1 cfg) : ℝ) : ℂ) * ((-η : ℝ) : ℂ) =
      I * (ε : ℂ) * (rootSpeedX1 cfg : ℂ) * (η : ℂ) by push_cast; ring] at h
    rw [← muPlus_neg_eta, ← muMinus_neg_eta, neg_neg, mul_comm (muMinus _ _ _)] at h
    simpa [Complex.ofReal_neg] using h
  · simpa [mul_assoc] using hpos_case hpos (ε * rootSpeedX1 cfg) hε_abs

/-- Exact characterization of the root locus of `frontSymbol` on `Xi` when `√2 < M_B`:
`frontSymbol cfg τ η = 0 ↔ τ = I * X₁ * η ∨ τ = -I * X₁ * η`. -/
theorem frontSymbol_eq_zero_iff {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) {τ : ℂ} {η : ℝ} (hXi : (τ, η) ∈ Xi) :
    frontSymbol cfg τ η = 0 ↔
      τ = I * (rootSpeedX1 cfg : ℂ) * (η : ℂ) ∨ τ = -I * (rootSpeedX1 cfg : ℂ) * (η : ℂ) := by
  have hC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne'
  constructor
  · intro h0
    have hq := frontSymbol_mul_conjFactor cfg hmach τ η
    rw [h0, zero_mul, eq_comm, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hC)] at hq
    rcases mul_eq_zero.mp hq with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (by linear_combination h2)
    · exfalso
      have h3' : (τ - I * (rootSpeedX2 cfg : ℂ) * (η : ℂ)) *
          (τ + I * (rootSpeedX2 cfg : ℂ) * (η : ℂ)) = 0 := by
        push_cast at h3
        calc (τ - I * (rootSpeedX2 cfg : ℂ) * (η : ℂ)) *
              (τ + I * (rootSpeedX2 cfg : ℂ) * (η : ℂ))
            = τ ^ 2 - I ^ 2 * ((rootSpeedX2 cfg : ℂ) * (η : ℂ)) ^ 2 := by ring
          _ = τ ^ 2 + ((rootSpeedX2 cfg : ℂ) * (η : ℂ)) ^ 2 := by rw [Complex.I_sq]; ring
          _ = 0 := h3
      rcases eq_or_ne η 0 with rfl | hη
      · simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero, ← sq, sq_eq_zero_iff] at h3'
        exact (mem_Xi.mp hXi).2 (Prod.ext h3' rfl)
      · obtain ⟨hne1, hne2⟩ := frontSymbol_ne_zero_at_rootSpeedX2 hmach hη
        rcases mul_eq_zero.mp h3' with hA | hB
        · exact hne1 (sub_eq_zero.mp hA ▸ h0)
        · exact hne2 ((show τ = -I * (rootSpeedX2 cfg : ℂ) * (η : ℂ) by linear_combination hB) ▸ h0)
  · intro hroot
    rcases eq_or_ne η 0 with rfl | hη
    · rcases hroot with h1 | h2
      · simp only [Complex.ofReal_zero, mul_zero] at h1
        exact False.elim ((mem_Xi.mp hXi).2 (Prod.ext h1 rfl))
      · simp only [Complex.ofReal_zero, mul_zero] at h2
        exact False.elim ((mem_Xi.mp hXi).2 (Prod.ext h2 rfl))
    · rcases hroot with rfl | rfl
      · have hq := frontSymbol_mul_conjFactor cfg hmach (I * (rootSpeedX1 cfg : ℂ) * (η : ℂ)) η
        rw [sub_self, zero_mul, zero_mul, zero_div] at hq
        have hne := conjFactor_ne_zero_at_rootSpeedX1 hmach hη 1 (Or.inl rfl)
        simp only [Complex.ofReal_one, mul_one] at hne
        exact (mul_eq_zero.mp hq).resolve_right hne
      · have hq := frontSymbol_mul_conjFactor cfg hmach (-I * (rootSpeedX1 cfg : ℂ) * (η : ℂ)) η
        rw [show -I * (rootSpeedX1 cfg : ℂ) * (η : ℂ) + I * (rootSpeedX1 cfg : ℂ) * (η : ℂ) = 0
          by ring, mul_zero, zero_mul, zero_div] at hq
        have hne := conjFactor_ne_zero_at_rootSpeedX1 hmach hη (-1) (Or.inr rfl)
        simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one] at hne
        exact (mul_eq_zero.mp hq).resolve_right hne

/-- Nonvanishing continuous quotient factor `l⁺(τ, η)` near `(+i X₁ η₀, η₀)` on `Xi`. -/
def frontSymbolFactorPlus (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) : ℂ :=
  ((τ + I * (rootSpeedX1 cfg : ℂ) * (η : ℂ)) * (τ ^ 2 + ((rootSpeedX2 cfg * η : ℝ) : ℂ) ^ 2)) /
    ((cfg.magnetoAcousticSpeed : ℂ) ^ 4 * (muPlus cfg τ η * muMinus cfg τ η + (η : ℂ) ^ 2))

/-- Nonvanishing continuous quotient factor `l⁻(τ, η)` near `(-i X₁ η₀, η₀)` on `Xi`. -/
def frontSymbolFactorMinus (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) : ℂ :=
  ((τ - I * (rootSpeedX1 cfg : ℂ) * (η : ℂ)) * (τ ^ 2 + ((rootSpeedX2 cfg * η : ℝ) : ℂ) ^ 2)) /
    ((cfg.magnetoAcousticSpeed : ℂ) ^ 4 * (muPlus cfg τ η * muMinus cfg τ η + (η : ℂ) ^ 2))

/-- Simplicity of the positive supersonic root `(+i X₁ η₀, η₀)` (`η₀ ≠ 0`) via local continuous
factorization `muPlus * muMinus - η^2 = (τ - i X₁ η) * l⁺(τ, η)` on `Xi`. -/
theorem exists_simple_factor_pos {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) {η₀ : ℝ} (hη₀ : η₀ ≠ 0) :
    ∃ U : Set (ℂ × ℝ), IsOpen U ∧
      (I * (rootSpeedX1 cfg : ℂ) * (η₀ : ℂ), η₀) ∈ U ∩ Xi ∧
      ContinuousOn (fun p : ℂ × ℝ ↦ frontSymbolFactorPlus cfg p.1 p.2) (U ∩ Xi) ∧
      frontSymbolFactorPlus cfg (I * (rootSpeedX1 cfg : ℂ) * (η₀ : ℂ)) η₀ ≠ 0 ∧
      ∀ p ∈ U ∩ Xi,
        muPlus cfg p.1 p.2 * muMinus cfg p.1 p.2 - (p.2 : ℂ) ^ 2 =
          (p.1 - I * (rootSpeedX1 cfg : ℂ) * (p.2 : ℂ)) * frontSymbolFactorPlus cfg p.1 p.2 := by
  have hC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne'
  let den : ℂ × ℝ → ℂ := fun p ↦ muPlus cfg p.1 p.2 * muMinus cfg p.1 p.2 + (p.2 : ℂ) ^ 2
  have hden_cont : ContinuousOn den Xi :=
    ((continuousOn_muPlus cfg).mul (continuousOn_muMinus cfg)).add
      ((Complex.continuous_ofReal.comp continuous_snd).pow 2).continuousOn
  have hopen_sub : IsOpen ((Xi.domRestrict den) ⁻¹' {0}ᶜ) :=
    isOpen_compl_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hden_cont)
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hopen_sub
  have hmem_inter : ∀ p, p ∈ U ∩ Xi ↔ p ∈ Xi ∧ den p ≠ 0 := by
    intro p
    constructor
    · rintro ⟨hpU, hpXi⟩
      have hmem : (⟨p, hpXi⟩ : Xi) ∈ Subtype.val ⁻¹' U := hpU
      rw [hU_eq] at hmem
      exact ⟨hpXi, hmem⟩
    · rintro ⟨hpXi, hne⟩
      have hmem : (⟨p, hpXi⟩ : Xi) ∈ (Xi.domRestrict den) ⁻¹' {0}ᶜ := hne
      rw [← hU_eq] at hmem
      exact ⟨hmem, hpXi⟩
  set p₀ : ℂ × ℝ := (I * (rootSpeedX1 cfg : ℂ) * (η₀ : ℂ), η₀)
  have hp₀_Xi : p₀ ∈ Xi := by
    rw [mem_Xi]
    refine ⟨?_, fun h ↦ hη₀ (Prod.mk.inj h).2⟩
    have hEq : I * (rootSpeedX1 cfg : ℂ) * (η₀ : ℂ) =
        I * ((rootSpeedX1 cfg * η₀ : ℝ) : ℂ) := by push_cast; ring
    simp [p₀, hEq]
  have hp₀_den : den p₀ ≠ 0 := by
    simpa [den, p₀] using conjFactor_ne_zero_at_rootSpeedX1 hmach hη₀ 1 (Or.inl rfl)
  refine ⟨U, hU_open, (hmem_inter p₀).mpr ⟨hp₀_Xi, hp₀_den⟩, ?_, ?_, ?_⟩
  · have hnum_cont : Continuous (fun p : ℂ × ℝ ↦
        (p.1 + I * (rootSpeedX1 cfg : ℂ) * (p.2 : ℂ)) *
          (p.1 ^ 2 + ((rootSpeedX2 cfg * p.2 : ℝ) : ℂ) ^ 2)) := by fun_prop
    have hd_cont : ContinuousOn (fun p : ℂ × ℝ ↦ (cfg.magnetoAcousticSpeed : ℂ) ^ 4 * den p)
        (U ∩ Xi) := continuousOn_const.mul (hden_cont.mono inter_subset_right)
    refine (hnum_cont.continuousOn.div hd_cont ?_).congr fun p _ ↦ by
      unfold frontSymbolFactorPlus; rfl
    intro p hp
    exact mul_ne_zero (pow_ne_zero 4 hC) ((hmem_inter p).mp hp).2
  · unfold frontSymbolFactorPlus
    refine div_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero (pow_ne_zero 4 hC) hp₀_den)
    · rw [show I * (rootSpeedX1 cfg : ℂ) * (η₀ : ℂ) + I * (rootSpeedX1 cfg : ℂ) * (η₀ : ℂ) =
        2 * I * (rootSpeedX1 cfg : ℂ) * (η₀ : ℂ) by ring]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (rootSpeedX1_pos hmach).ne'))
        (Complex.ofReal_ne_zero.mpr hη₀)
    · have hsq_diff : (I * (rootSpeedX1 cfg : ℂ) * (η₀ : ℂ)) ^ 2 +
          ((rootSpeedX2 cfg * η₀ : ℝ) : ℂ) ^ 2 =
          (((rootSpeedX2 cfg ^ 2 - rootSpeedX1 cfg ^ 2) * η₀ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; simp only [Complex.I_sq]; ring
      rw [hsq_diff, Complex.ofReal_ne_zero]
      have hXdiff : 0 < rootSpeedX2 cfg ^ 2 - rootSpeedX1 cfg ^ 2 := by
        rw [rootSpeedX2_sq, rootSpeedX1_sq hmach]; linarith [speedDiscr_pos cfg]
      exact mul_ne_zero hXdiff.ne' (pow_ne_zero 2 hη₀)
  · intro p hp
    have hp_den : den p ≠ 0 := ((hmem_inter p).mp hp).2
    have hq := frontSymbol_mul_conjFactor cfg hmach p.1 p.2
    rw [frontSymbol_def] at hq
    unfold frontSymbolFactorPlus
    have hd4 : (cfg.magnetoAcousticSpeed : ℂ) ^ 4 * den p ≠ 0 :=
      mul_ne_zero (pow_ne_zero 4 hC) hp_den
    dsimp only [den] at hp_den hd4 ⊢
    rw [mul_div_assoc', eq_div_iff hd4]
    calc (muPlus cfg p.1 p.2 * muMinus cfg p.1 p.2 - (p.2 : ℂ) ^ 2) *
          ((cfg.magnetoAcousticSpeed : ℂ) ^ 4 *
            (muPlus cfg p.1 p.2 * muMinus cfg p.1 p.2 + (p.2 : ℂ) ^ 2))
        = (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
            ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
              (muPlus cfg p.1 p.2 * muMinus cfg p.1 p.2 - (p.2 : ℂ) ^ 2) *
              (muPlus cfg p.1 p.2 * muMinus cfg p.1 p.2 + (p.2 : ℂ) ^ 2)) := by ring
      _ = (p.1 - I * (rootSpeedX1 cfg : ℂ) * (p.2 : ℂ)) *
            ((p.1 + I * (rootSpeedX1 cfg : ℂ) * (p.2 : ℂ)) *
              (p.1 ^ 2 + ((rootSpeedX2 cfg * p.2 : ℝ) : ℂ) ^ 2)) := by
          rw [hq]; field_simp [hC]

/-- Simplicity of the negative supersonic root `(-i X₁ η₀, η₀)` (`η₀ ≠ 0`) via local continuous
factorization `muPlus * muMinus - η^2 = (τ + i X₁ η) * l⁻(τ, η)` on `Xi`. -/
theorem exists_simple_factor_neg {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) {η₀ : ℝ} (hη₀ : η₀ ≠ 0) :
    ∃ U : Set (ℂ × ℝ), IsOpen U ∧
      (-I * (rootSpeedX1 cfg : ℂ) * (η₀ : ℂ), η₀) ∈ U ∩ Xi ∧
      ContinuousOn (fun p : ℂ × ℝ ↦ frontSymbolFactorMinus cfg p.1 p.2) (U ∩ Xi) ∧
      frontSymbolFactorMinus cfg (-I * (rootSpeedX1 cfg : ℂ) * (η₀ : ℂ)) η₀ ≠ 0 ∧
      ∀ p ∈ U ∩ Xi,
        muPlus cfg p.1 p.2 * muMinus cfg p.1 p.2 - (p.2 : ℂ) ^ 2 =
          (p.1 + I * (rootSpeedX1 cfg : ℂ) * (p.2 : ℂ)) * frontSymbolFactorMinus cfg p.1 p.2 := by
  obtain ⟨Uplus, hU_open, hp_mem, hcont, hne, hfac⟩ :=
    exists_simple_factor_pos hmach (neg_ne_zero.mpr hη₀)
  let refl : ℂ × ℝ → ℂ × ℝ := fun p ↦ (p.1, -p.2)
  have hrefl_cont : Continuous refl := continuous_fst.prodMk continuous_snd.neg
  have hfactor_eq : ∀ τ η, frontSymbolFactorMinus cfg τ η = frontSymbolFactorPlus cfg τ (-η) := by
    intro τ η
    unfold frontSymbolFactorMinus frontSymbolFactorPlus
    rw [muPlus_neg_eta, muMinus_neg_eta, mul_comm (muMinus cfg τ η)]
    simp only [Complex.ofReal_neg, mul_neg]
    congr 2 <;> ring
  refine ⟨refl ⁻¹' Uplus, hU_open.preimage hrefl_cont, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simpa [refl, show -I * (rootSpeedX1 cfg : ℂ) * (η₀ : ℂ) =
        I * (rootSpeedX1 cfg : ℂ) * ((-η₀ : ℝ) : ℂ) by push_cast; ring] using hp_mem.1
    · rw [mem_Xi]
      refine ⟨?_, fun h ↦ hη₀ (Prod.mk.inj h).2⟩
      rw [show -I * (rootSpeedX1 cfg : ℂ) * (η₀ : ℂ) =
        I * ((-rootSpeedX1 cfg * η₀ : ℝ) : ℂ) by push_cast; ring]
      simp
  · have hmaps : MapsTo refl (refl ⁻¹' Uplus ∩ Xi) (Uplus ∩ Xi) := by
      rintro ⟨τ, η⟩ ⟨hpU, hpXi⟩
      refine ⟨hpU, ?_⟩
      rw [mem_Xi] at hpXi ⊢
      exact ⟨hpXi.1, fun h ↦ hpXi.2 (Prod.ext (Prod.mk.inj h).1 (neg_eq_zero.mp (Prod.mk.inj h).2))⟩
    exact ((hcont.comp hrefl_cont.continuousOn hmaps).congr fun p _ ↦ hfactor_eq p.1 p.2)
  · rw [hfactor_eq]
    simpa [show -I * (rootSpeedX1 cfg : ℂ) * (η₀ : ℂ) =
      I * (rootSpeedX1 cfg : ℂ) * ((-η₀ : ℝ) : ℂ) by push_cast; ring] using hne
  · rintro ⟨τ, η⟩ ⟨hpU, hpXi⟩
    have hrefl_Xi : refl (τ, η) ∈ Uplus ∩ Xi := by
      refine ⟨hpU, ?_⟩
      rw [mem_Xi] at hpXi ⊢
      exact ⟨hpXi.1, fun h ↦ hpXi.2 (Prod.ext (Prod.mk.inj h).1 (neg_eq_zero.mp (Prod.mk.inj h).2))⟩
    have hf := hfac (refl (τ, η)) hrefl_Xi
    dsimp only [refl] at hf
    rw [muPlus_neg_eta, muMinus_neg_eta, mul_comm (muMinus cfg τ η), Complex.ofReal_neg,
      even_two.neg_pow] at hf
    rw [hf, hfactor_eq]; ring

/-- Reduced 1D upper root $\tilde{\mu}^+(X) = \mu^+(i X, 1) / i$ along $\tau = i X \eta$. -/
def tildeMuPlus (cfg : RectilinearConfig) (X : ℝ) : ℂ :=
  muPlus cfg (I * (X : ℂ)) 1 / I

/-- Reduced 1D lower root $\tilde{\mu}^-(X) = \mu^-(i X, 1) / i$ along $\tau = i X \eta$. -/
def tildeMuMinus (cfg : RectilinearConfig) (X : ℝ) : ℂ :=
  muMinus cfg (I * (X : ℂ)) 1 / I

/-- Exact 1D reduced derivative formula at `X = rootSpeedX1 cfg` when `√2 < M_B`. -/
theorem deriv_tildeMu_prod_add_one {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    deriv (fun X : ℝ ↦ tildeMuPlus cfg X * tildeMuMinus cfg X + 1) (rootSpeedX1 cfg) =
      2 * (rootSpeedX1 cfg : ℂ) *
        (((rootSpeedX1 cfg ^ 2 - cfg.v₁Pos ^ 2 - cfg.magnetoAcousticSpeed ^ 2 : ℝ) : ℂ)) /
        (tildeMuPlus cfg (rootSpeedX1 cfg) * tildeMuMinus cfg (rootSpeedX1 cfg) *
          (cfg.magnetoAcousticSpeed : ℂ) ^ 4) := by
  have hC := cfg.magnetoAcousticSpeed_pos
  have hCC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  set X₁ := rootSpeedX1 cfg
  have hX1_pos : 0 < X₁ := rootSpeedX1_pos hmach
  have hX1_lt : X₁ < cfg.v₁Pos - cfg.magnetoAcousticSpeed := rootSpeedX1_lt_sub hmach
  let S : Set ℝ := {X | |X| < cfg.v₁Pos - cfg.magnetoAcousticSpeed}
  have hS_open : IsOpen S := isOpen_lt continuous_abs continuous_const
  have hX1_mem : X₁ ∈ S := by simp [S, abs_of_pos hX1_pos, hX1_lt]
  let fP : ℝ → ℝ := fun X ↦ Real.sqrt ((X + cfg.v₁Pos) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - 1)
  let fM : ℝ → ℝ := fun X ↦ -Real.sqrt ((X - cfg.v₁Pos) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - 1)
  have heqP : ∀ X ∈ S, tildeMuPlus cfg X = (fP X : ℂ) := by
    intro X hX
    have hX' : |X| < cfg.v₁Pos - cfg.magnetoAcousticSpeed := hX
    obtain ⟨hL, _⟩ := abs_lt.mp hX'
    have hP : -cfg.v₁Pos / cfg.magnetoAcousticSpeed + 1 < X / (cfg.magnetoAcousticSpeed * 1) := by
      rw [mul_one, lt_div_iff₀ hC]
      have hEq : (-cfg.v₁Pos / cfg.magnetoAcousticSpeed + 1) * cfg.magnetoAcousticSpeed =
          cfg.magnetoAcousticSpeed - cfg.v₁Pos := by field_simp [hC.ne']; ring
      linarith
    unfold tildeMuPlus
    rw [muPlus_imag_hyperbolic_pos cfg zero_lt_one hP]
    simp [fP, mul_div_cancel_left₀ _ I_ne_zero]
  have heqM : ∀ X ∈ S, tildeMuMinus cfg X = (fM X : ℂ) := by
    intro X hX
    have hX' : |X| < cfg.v₁Pos - cfg.magnetoAcousticSpeed := hX
    obtain ⟨_, hR⟩ := abs_lt.mp hX'
    have hM : X / (cfg.magnetoAcousticSpeed * 1) < -cfg.v₁Neg / cfg.magnetoAcousticSpeed - 1 := by
      rw [cfg.v₁Neg_eq_neg, mul_one, div_lt_iff₀ hC]
      have hEq : (-(-cfg.v₁Pos) / cfg.magnetoAcousticSpeed - 1) * cfg.magnetoAcousticSpeed =
          cfg.v₁Pos - cfg.magnetoAcousticSpeed := by field_simp [hC.ne']
      linarith
    unfold tildeMuMinus
    rw [muMinus_imag_hyperbolic_neg cfg zero_lt_one hM, cfg.v₁Neg_eq_neg]
    simp only [mul_one, fM, Complex.ofReal_neg, sub_eq_add_neg, one_pow]
    calc -I * (Real.sqrt ((X + -cfg.v₁Pos) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - 1) : ℂ) / I
        = -(I * (Real.sqrt ((X + -cfg.v₁Pos) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - 1) : ℂ) / I) := by
          ring
      _ = -(Real.sqrt ((X + -cfg.v₁Pos) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - 1) : ℂ) := by
          rw [mul_div_cancel_left₀ _ I_ne_zero]
  have hradP : 0 < (X₁ + cfg.v₁Pos) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - 1 := by
    rw [sub_pos, one_lt_div (sq_pos_of_pos hC)]
    exact pow_lt_pow_left₀ (by linarith) hC.le two_ne_zero
  have hradM : 0 < (X₁ - cfg.v₁Pos) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - 1 := by
    rw [sub_pos, one_lt_div (sq_pos_of_pos hC)]
    have hlt : cfg.magnetoAcousticSpeed < cfg.v₁Pos - X₁ := by linarith
    have hsq := pow_lt_pow_left₀ hlt hC.le two_ne_zero
    linarith [show (cfg.v₁Pos - X₁) ^ 2 = (X₁ - cfg.v₁Pos) ^ 2 by ring]
  have hfP_pos : 0 < fP X₁ := Real.sqrt_pos.mpr hradP
  have hfM_neg : fM X₁ < 0 := neg_neg_of_pos (Real.sqrt_pos.mpr hradM)
  have hd_inP : HasDerivAt (fun X : ℝ ↦ (X + cfg.v₁Pos) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - 1)
      (2 * (X₁ + cfg.v₁Pos) / cfg.magnetoAcousticSpeed ^ 2) X₁ := by
    have h := (((hasDerivAt_id X₁).add_const cfg.v₁Pos).pow 2 |>.div_const
      (cfg.magnetoAcousticSpeed ^ 2)).sub_const 1
    simpa [mul_one] using h
  have hd_inM : HasDerivAt (fun X : ℝ ↦ (X - cfg.v₁Pos) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - 1)
      (2 * (X₁ - cfg.v₁Pos) / cfg.magnetoAcousticSpeed ^ 2) X₁ := by
    have h := (((hasDerivAt_id X₁).sub_const cfg.v₁Pos).pow 2 |>.div_const
      (cfg.magnetoAcousticSpeed ^ 2)).sub_const 1
    simpa [mul_one] using h
  have hdfP : HasDerivAt fP ((X₁ + cfg.v₁Pos) / (fP X₁ * cfg.magnetoAcousticSpeed ^ 2)) X₁ := by
    have h := hd_inP.sqrt hradP.ne'
    convert h using 1; dsimp only [fP]; field_simp [hC.ne', hfP_pos.ne']
  have hdfM : HasDerivAt fM ((X₁ - cfg.v₁Pos) / (fM X₁ * cfg.magnetoAcousticSpeed ^ 2)) X₁ := by
    have h := (hd_inM.sqrt hradM.ne').neg
    convert h using 1; dsimp only [fM]; field_simp [hC.ne', (Real.sqrt_pos.mpr hradM).ne']
  have hd_prod : HasDerivAt (fun X : ℝ ↦ fP X * fM X + 1)
      (((X₁ + cfg.v₁Pos) / (fP X₁ * cfg.magnetoAcousticSpeed ^ 2)) * fM X₁ +
        fP X₁ * ((X₁ - cfg.v₁Pos) / (fM X₁ * cfg.magnetoAcousticSpeed ^ 2))) X₁ :=
    (hdfP.mul hdfM).add_const 1
  have hd_C : HasDerivAt (fun X : ℝ ↦ ((fP X * fM X + 1 : ℝ) : ℂ))
      ((((X₁ + cfg.v₁Pos) / (fP X₁ * cfg.magnetoAcousticSpeed ^ 2)) * fM X₁ +
        fP X₁ * ((X₁ - cfg.v₁Pos) / (fM X₁ * cfg.magnetoAcousticSpeed ^ 2)) : ℝ) : ℂ) X₁ :=
    hd_prod.ofReal_comp
  have hev : (fun X : ℝ ↦ tildeMuPlus cfg X * tildeMuMinus cfg X + 1) =ᶠ[𝓝 X₁]
      fun X ↦ ((fP X * fM X + 1 : ℝ) : ℂ) := by
    filter_upwards [hS_open.mem_nhds hX1_mem] with X hX
    rw [heqP X hX, heqM X hX]; push_cast; rfl
  rw [(hd_C.congr_of_eventuallyEq hev).deriv, heqP X₁ hX1_mem, heqM X₁ hX1_mem]
  have hsqP : fP X₁ ^ 2 = (X₁ + cfg.v₁Pos) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - 1 :=
    Real.sq_sqrt hradP.le
  have hsqM : fM X₁ ^ 2 = (X₁ - cfg.v₁Pos) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - 1 := by
    dsimp only [fM]; rw [neg_sq, Real.sq_sqrt hradM.le]
  have hreal : ((X₁ + cfg.v₁Pos) / (fP X₁ * cfg.magnetoAcousticSpeed ^ 2)) * fM X₁ +
      fP X₁ * ((X₁ - cfg.v₁Pos) / (fM X₁ * cfg.magnetoAcousticSpeed ^ 2)) =
      2 * X₁ * (X₁ ^ 2 - cfg.v₁Pos ^ 2 - cfg.magnetoAcousticSpeed ^ 2) /
        (fP X₁ * fM X₁ * cfg.magnetoAcousticSpeed ^ 4) := by
    have hfM_ne : fM X₁ ≠ 0 := hfM_neg.ne
    have hnum : (X₁ + cfg.v₁Pos) * fM X₁ ^ 2 + (X₁ - cfg.v₁Pos) * fP X₁ ^ 2 =
        2 * X₁ * (X₁ ^ 2 - cfg.v₁Pos ^ 2 - cfg.magnetoAcousticSpeed ^ 2) /
          cfg.magnetoAcousticSpeed ^ 2 := by
      rw [hsqP, hsqM]; field_simp [hC.ne']; ring
    calc ((X₁ + cfg.v₁Pos) / (fP X₁ * cfg.magnetoAcousticSpeed ^ 2)) * fM X₁ +
          fP X₁ * ((X₁ - cfg.v₁Pos) / (fM X₁ * cfg.magnetoAcousticSpeed ^ 2))
        = ((X₁ + cfg.v₁Pos) * fM X₁ ^ 2 + (X₁ - cfg.v₁Pos) * fP X₁ ^ 2) /
            (fP X₁ * fM X₁ * cfg.magnetoAcousticSpeed ^ 2) := by
          field_simp [hfP_pos.ne', hfM_ne, hC.ne']
      _ = 2 * X₁ * (X₁ ^ 2 - cfg.v₁Pos ^ 2 - cfg.magnetoAcousticSpeed ^ 2) /
            (fP X₁ * fM X₁ * cfg.magnetoAcousticSpeed ^ 4) := by
          rw [hnum]; field_simp [hfP_pos.ne', hfM_ne, hC.ne']
  rw [hreal]; push_cast; rfl

/-- Nonvanishing of the reduced 1D derivative at `rootSpeedX1 cfg` when `√2 < M_B`. -/
theorem deriv_tildeMu_prod_add_one_ne_zero {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    deriv (fun X : ℝ ↦ tildeMuPlus cfg X * tildeMuMinus cfg X + 1) (rootSpeedX1 cfg) ≠ 0 := by
  rw [deriv_tildeMu_prod_add_one hmach]
  have hC := cfg.magnetoAcousticSpeed_pos
  have hXi : (I * (rootSpeedX1 cfg : ℂ) * ((1 : ℝ) : ℂ), (1 : ℝ)) ∈ Xi := by
    rw [mem_Xi]
    refine ⟨?_, fun h ↦ one_ne_zero (Prod.mk.inj h).2⟩
    simp
  have hf0 : frontSymbol cfg (I * (rootSpeedX1 cfg : ℂ)) 1 = 0 := by
    simpa using (frontSymbol_eq_zero_iff hmach hXi).mpr (Or.inl rfl)
  rw [frontSymbol_def, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hC.ne')), sub_eq_zero] at hf0
  have hprod : tildeMuPlus cfg (rootSpeedX1 cfg) * tildeMuMinus cfg (rootSpeedX1 cfg) = -1 := by
    unfold tildeMuPlus tildeMuMinus
    calc (muPlus cfg (I * (rootSpeedX1 cfg : ℂ)) 1 / I) *
          (muMinus cfg (I * (rootSpeedX1 cfg : ℂ)) 1 / I)
        = (muPlus cfg (I * (rootSpeedX1 cfg : ℂ)) 1 *
            muMinus cfg (I * (rootSpeedX1 cfg : ℂ)) 1) / I ^ 2 := by ring
      _ = -1 := by rw [hf0, Complex.I_sq]; norm_num
  have hdiff_neg : rootSpeedX1 cfg ^ 2 - cfg.v₁Pos ^ 2 - cfg.magnetoAcousticSpeed ^ 2 < 0 := by
    rw [rootSpeedX1_sq hmach]; linarith [speedDiscr_pos cfg]
  refine div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr (rootSpeedX1_pos hmach).ne'))
    (Complex.ofReal_ne_zero.mpr hdiff_neg.ne)) ?_
  rw [hprod]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hC.ne'))

/-- Instability converse for sub-critical Mach numbers `0 < M_B < √2`: there exists a strictly
positive growth rate `α > 0` such that `frontSymbol cfg (α η) η = 0` with `(α η, η) ∈ Xi` and
`0 < ((α η : ℂ)).re` for every `η > 0`. -/
theorem exists_unstable_mode_of_machNumberB_lt_sqrt_two {cfg : RectilinearConfig}
    (hpos : 0 < cfg.machNumberB) (hlt : cfg.machNumberB < Real.sqrt 2) :
    ∃ α > (0 : ℝ), ∀ η > (0 : ℝ),
      (((α * η : ℝ) : ℂ), η) ∈ Xi ∧ 0 < ((α * η : ℝ) : ℂ).re ∧
        frontSymbol cfg ((α * η : ℝ) : ℂ) η = 0 := by
  have hC := cfg.magnetoAcousticSpeed_pos
  have hv_pos : 0 < cfg.v₁Pos := by
    rw [RectilinearConfig.machNumberB_def, div_pos_iff_of_pos_right hC] at hpos; exact hpos
  have hv_lt : cfg.v₁Pos < Real.sqrt 2 * cfg.magnetoAcousticSpeed := by
    rwa [RectilinearConfig.machNumberB_def, div_lt_iff₀ hC] at hlt
  have hv2_lt : cfg.v₁Pos ^ 2 < 2 * cfg.magnetoAcousticSpeed ^ 2 := by
    have hsq := pow_lt_pow_left₀ hv_lt hv_pos.le two_ne_zero
    rwa [mul_pow, Real.sq_sqrt zero_le_two] at hsq
  have hΔ_gt : cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2 < speedDiscr cfg := by
    have hdiff : (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2) ^ 2 < speedDiscr cfg ^ 2 := by
      rw [speedDiscr_sq]
      have hEq : cfg.magnetoAcousticSpeed ^ 4 + 4 * cfg.magnetoAcousticSpeed ^ 2 * cfg.v₁Pos ^ 2 -
          (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2) ^ 2 =
          cfg.v₁Pos ^ 2 * (2 * cfg.magnetoAcousticSpeed ^ 2 - cfg.v₁Pos ^ 2) := by ring
      linarith [mul_pos (sq_pos_of_pos hv_pos) (sub_pos.mpr hv2_lt)]
    rw [← Real.sqrt_sq (show 0 ≤ cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2 by positivity),
      ← Real.sqrt_sq (speedDiscr_pos cfg).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdiff
  set α := Real.sqrt (speedDiscr cfg - (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (sub_pos.mpr hΔ_gt)
  have hα_sq : α ^ 2 = speedDiscr cfg - (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2) :=
    Real.sq_sqrt (sub_nonneg.mpr hΔ_gt.le)
  refine ⟨α, hα_pos, fun η hη ↦ ?_⟩
  set τ : ℂ := ((α * η : ℝ) : ℂ)
  have hτ_re : 0 < τ.re := by simp [τ, mul_pos hα_pos hη]
  have hXi : (τ, η) ∈ Xi := by
    rw [mem_Xi]; exact ⟨hτ_re.le, fun h ↦ hη.ne' (Prod.mk.inj h).2⟩
  refine ⟨hXi, hτ_re, ?_⟩
  have hconj : muMinus cfg τ η = starRingEnd ℂ (muPlus cfg τ η) := by
    obtain ⟨w, hw, huniq⟩ := existsUnique_muMinus_root cfg η hτ_re
    have h1 : muMinus cfg τ η = w := huniq _ ⟨muMinus_sq cfg τ η, re_muMinus_pos cfg η hτ_re⟩
    have h2 : starRingEnd ℂ (muPlus cfg τ η) = w := by
      apply huniq
      refine ⟨?_, by simpa using re_muPlus_pos cfg η hτ_re⟩
      rw [← map_pow, muPlus_sq, cfg.v₁Neg_eq_neg]
      simp [τ]
    exact h1.trans h2.symm
  have hconj_ne : muPlus cfg τ η * muMinus cfg τ η + (η : ℂ) ^ 2 ≠ 0 := by
    rw [hconj, Complex.mul_conj]
    have hsum : ((Complex.normSq (muPlus cfg τ η) : ℂ) + (η : ℂ) ^ 2) =
        ((Complex.normSq (muPlus cfg τ η) + η ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hsum, Complex.ofReal_ne_zero]
    linarith [Complex.normSq_nonneg (muPlus cfg τ η), sq_pos_of_pos hη]
  have hq := frontSymbol_mul_conjFactor_eq_quartic cfg τ η
  have hquartic0 : α ^ 4 + 2 * (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2) * α ^ 2 +
      (cfg.v₁Pos ^ 4 - 2 * cfg.magnetoAcousticSpeed ^ 2 * cfg.v₁Pos ^ 2) = 0 := by
    calc α ^ 4 + 2 * (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2) * α ^ 2 +
          (cfg.v₁Pos ^ 4 - 2 * cfg.magnetoAcousticSpeed ^ 2 * cfg.v₁Pos ^ 2)
        = (α ^ 2 + cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2) ^ 2 - speedDiscr cfg ^ 2 := by
          rw [speedDiscr_sq]; ring
      _ = 0 := by rw [hα_sq]; ring
  have hnum0 : τ ^ 4 + 2 * ((cfg.v₁Pos : ℂ) ^ 2 + (cfg.magnetoAcousticSpeed : ℂ) ^ 2) *
      (η : ℂ) ^ 2 * τ ^ 2 + ((cfg.v₁Pos : ℂ) ^ 4 -
        2 * (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (cfg.v₁Pos : ℂ) ^ 2) * (η : ℂ) ^ 4 = 0 := by
    have hfactor : τ ^ 4 + 2 * ((cfg.v₁Pos : ℂ) ^ 2 + (cfg.magnetoAcousticSpeed : ℂ) ^ 2) *
        (η : ℂ) ^ 2 * τ ^ 2 + ((cfg.v₁Pos : ℂ) ^ 4 -
          2 * (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (cfg.v₁Pos : ℂ) ^ 2) * (η : ℂ) ^ 4 =
        (((α ^ 4 + 2 * (cfg.v₁Pos ^ 2 + cfg.magnetoAcousticSpeed ^ 2) * α ^ 2 +
          (cfg.v₁Pos ^ 4 - 2 * cfg.magnetoAcousticSpeed ^ 2 * cfg.v₁Pos ^ 2)) * η ^ 4 : ℝ) :
          ℂ) := by
      dsimp only [τ]; push_cast; ring
    rw [hfactor, hquartic0, zero_mul, Complex.ofReal_zero]
  rw [hnum0, zero_div] at hq
  exact (mul_eq_zero.mp hq).resolve_right hconj_ne

private lemma xiRadius_coords_eq {τ : ℂ} {η : ℝ} (hXi : (τ, η) ∈ Xi) :
    τ = (xiRadius τ η : ℂ) * (xiProj τ η).1 ∧ η = xiRadius τ η * (xiProj τ η).2 := by
  obtain ⟨hτ_eq, hη_eq⟩ := Prod.mk.inj (eq_xiRadius_smul_xiProj hXi)
  rw [Complex.real_smul] at hτ_eq
  exact ⟨hτ_eq, hη_eq⟩

private lemma frontSymbol_norm_eq_xiRadius_sq (cfg : RectilinearConfig)
    {τ : ℂ} {η : ℝ} (hXi : (τ, η) ∈ Xi) :
    ‖frontSymbol cfg τ η‖ =
      xiRadius τ η ^ 2 * ‖frontSymbol cfg (xiProj τ η).1 (xiProj τ η).2‖ := by
  have hr := xiRadius_pos_of_mem_Xi hXi
  obtain ⟨hτ_eq, hη_eq⟩ := xiRadius_coords_eq hXi
  have hsf : frontSymbol cfg τ η =
      ((xiRadius τ η : ℂ) ^ 2) * frontSymbol cfg (xiProj τ η).1 (xiProj τ η).2 := by
    conv_lhs => rw [hτ_eq]; arg 3; rw [hη_eq]
    exact frontSymbol_smul cfg hr.le _ _
  rw [hsf, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- Global upper bound `‖frontSymbol cfg τ η‖ ≤ C₂ * (‖τ‖ ^ 2 + η ^ 2)` on `Xi`. -/
theorem exists_frontSymbol_upper_bound_Xi (cfg : RectilinearConfig) :
    ∃ C₂ > (0 : ℝ), ∀ τ : ℂ, ∀ η : ℝ, (τ, η) ∈ Xi →
      ‖frontSymbol cfg τ η‖ ≤ C₂ * (‖τ‖ ^ 2 + η ^ 2) := by
  have hf : ContinuousOn (fun p : ℂ × ℝ ↦ ‖frontSymbol cfg p.1 p.2‖) Xi1 :=
    continuous_norm.comp_continuousOn ((continuousOn_frontSymbol cfg).mono Xi1_subset_Xi)
  obtain ⟨p₀, _, hmax⟩ := isCompact_Xi1.exists_isMaxOn Xi1_nonempty hf
  refine ⟨max ‖frontSymbol cfg p₀.1 p₀.2‖ 1, lt_max_of_lt_right zero_lt_one, fun τ η hXi ↦ ?_⟩
  rw [frontSymbol_norm_eq_xiRadius_sq cfg hXi, ← sq_xiRadius, mul_comm (xiRadius τ η ^ 2)]
  exact mul_le_mul_of_nonneg_right (le_max_of_le_left (hmax (xiProj_mem_Xi1 hXi))) (sq_nonneg _)

/-- Pointwise symbol upper bound in terms of `freqWeightSq γ ξ` on `{τ = γ + i ξ 0, η = ξ 1}`
for `1 ≤ γ`. -/
theorem exists_frontSymbol_upper_bound_freqWeightSq (cfg : RectilinearConfig) :
    ∃ C₂ > (0 : ℝ), ∀ {γ : ℝ}, 1 ≤ γ → ∀ ξ : EuclideanSpace ℝ (Fin 2),
      ‖frontSymbol cfg ((γ : ℂ) + I * (ξ 0 : ℂ)) (ξ 1)‖ ≤ C₂ * freqWeightSq γ ξ := by
  obtain ⟨C₂, hC₂, hbound⟩ := exists_frontSymbol_upper_bound_Xi cfg
  refine ⟨C₂, hC₂, fun {γ} hγ ξ ↦ ?_⟩
  have hre : ((γ : ℂ) + I * (ξ 0 : ℂ)).re = γ := by simp
  have hXi : ((γ : ℂ) + I * (ξ 0 : ℂ), ξ 1) ∈ Xi := by
    rw [mem_Xi, hre]
    refine ⟨by linarith, fun h ↦ ?_⟩
    have h0 := congrArg Complex.re (Prod.mk.inj h).1
    rw [hre, Complex.zero_re] at h0; linarith
  have hnorm : ‖(γ : ℂ) + I * (ξ 0 : ℂ)‖ ^ 2 + ξ 1 ^ 2 = freqWeightSq γ ξ :=
    (freqWeightSq_eq_complex_norm_sq_add_sq γ ξ).symm
  simpa only [hnorm] using hbound _ (ξ 1) hXi

/-- Global homogeneous degree-`2` lower bound on `‖frontSymbol cfg τ η‖` over `Xi` in the
supersonic regime `√2 < M_B`, isolating the simple zeros `τ = ± i X₁ η`. -/
theorem exists_frontSymbol_lower_bound_Xi {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    ∃ C₁ > (0 : ℝ), ∀ τ : ℂ, ∀ η : ℝ, (τ, η) ∈ Xi →
      C₁ * ‖τ - I * (rootSpeedX1 cfg : ℂ) * (η : ℂ)‖ *
          ‖τ + I * (rootSpeedX1 cfg : ℂ) * (η : ℂ)‖ ≤
        ‖frontSymbol cfg τ η‖ := by
  set X₁ := rootSpeedX1 cfg
  set X₂ := rootSpeedX2 cfg
  have hC := cfg.magnetoAcousticSpeed_pos
  have hX1_pos : 0 < X₁ := rootSpeedX1_pos hmach
  have hX2_pos : 0 < X₂ := rootSpeedX2_pos cfg
  have hX1_lt_X2 : X₁ < X₂ := by
    have hsq : X₁ ^ 2 < X₂ ^ 2 := by
      dsimp only [X₁, X₂]; rw [rootSpeedX1_sq hmach, rootSpeedX2_sq]; linarith [speedDiscr_pos cfg]
    rw [← Real.sqrt_sq hX1_pos.le, ← Real.sqrt_sq hX2_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  set M := (X₁ + X₂) / 2
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hcf_cont : ContinuousOn
      (fun q : ℂ × ℝ ↦ ‖muPlus cfg q.1 q.2 * muMinus cfg q.1 q.2 + (q.2 : ℂ) ^ 2‖) Xi1 :=
    continuous_norm.comp_continuousOn
      ((((continuousOn_muPlus cfg).mul (continuousOn_muMinus cfg)).add
        ((Complex.continuous_ofReal.comp continuous_snd).pow 2).continuousOn).mono Xi1_subset_Xi)
  obtain ⟨qD, _, hmaxD⟩ := isCompact_Xi1.exists_isMaxOn Xi1_nonempty hcf_cont
  set D := max ‖muPlus cfg qD.1 qD.2 * muMinus cfg qD.1 qD.2 + (qD.2 : ℂ) ^ 2‖ 1
  have hD_pos : 0 < D := lt_max_of_lt_right zero_lt_one
  let K₁ : Set (ℂ × ℝ) := {q | q ∈ Xi1 ∧ |q.1.im| ≤ M * |q.2|}
  have hK1_closed : IsClosed K₁ :=
    isClosed_Xi1.inter (isClosed_le
      (continuous_abs.comp (Complex.continuous_im.comp (continuous_fst (X := ℂ) (Y := ℝ))))
      (continuous_const.mul (continuous_abs.comp (continuous_snd (X := ℂ) (Y := ℝ)))))
  have hK1_compact : IsCompact K₁ := isCompact_Xi1.of_isClosed_subset hK1_closed fun _ h ↦ h.1
  have hK1_ne : K₁.Nonempty := ⟨(0, 1), by simp [K₁, hM_pos.le]⟩
  let g₁ : ℂ × ℝ → ℝ :=
    fun q ↦ ‖q.1 ^ 2 + ((X₂ * q.2 : ℝ) : ℂ) ^ 2‖ / cfg.magnetoAcousticSpeed ^ 2
  have hg1_cont : Continuous g₁ := by unfold g₁; fun_prop
  obtain ⟨q₁, hq₁, hmin₁⟩ := hK1_compact.exists_isMinOn hK1_ne hg1_cont.continuousOn
  have hg1_pos : 0 < g₁ q₁ := by
    dsimp only [g₁]
    refine div_pos (norm_pos_iff.mpr ?_) (sq_pos_of_pos hC)
    intro h0
    have hfac : (q₁.1 - I * (X₂ : ℂ) * (q₁.2 : ℂ)) * (q₁.1 + I * (X₂ : ℂ) * (q₁.2 : ℂ)) = 0 := by
      push_cast at h0
      calc (q₁.1 - I * (X₂ : ℂ) * (q₁.2 : ℂ)) * (q₁.1 + I * (X₂ : ℂ) * (q₁.2 : ℂ))
          = q₁.1 ^ 2 - I ^ 2 * ((X₂ : ℂ) * (q₁.2 : ℂ)) ^ 2 := by ring
        _ = 0 := by rw [Complex.I_sq]; linear_combination h0
    rcases eq_or_ne q₁.2 0 with hq12 | hq12
    · simp only [hq12, Complex.ofReal_zero, mul_zero, sub_zero, add_zero, ← sq,
        sq_eq_zero_iff] at hfac
      exact (mem_Xi.mp (Xi1_subset_Xi hq₁.1)).2 (Prod.ext hfac hq12)
    · have him_eq : |q₁.1.im| = X₂ * |q₁.2| := by
        rcases mul_eq_zero.mp hfac with hA | hB
        · have hq11 : q₁.1 = I * ((X₂ * q₁.2 : ℝ) : ℂ) := by
            push_cast; linear_combination hA
          rw [hq11]; simp [abs_mul, abs_of_pos hX2_pos]
        · have hq11 : q₁.1 = -I * ((X₂ * q₁.2 : ℝ) : ℂ) := by
            push_cast; linear_combination hB
          rw [hq11]; simp [abs_mul, abs_of_pos hX2_pos]
      have hgt : M * |q₁.2| < X₂ * |q₁.2| :=
        mul_lt_mul_of_pos_right (by dsimp only [M]; linarith) (abs_pos.mpr hq12)
      linarith [hq₁.2]
  let K₂ : Set (ℂ × ℝ) := {q | q ∈ Xi1 ∧ M * |q.2| ≤ |q.1.im|}
  have hK2_closed : IsClosed K₂ :=
    isClosed_Xi1.inter (isClosed_le
      (continuous_const.mul (continuous_abs.comp (continuous_snd (X := ℂ) (Y := ℝ))))
      (continuous_abs.comp (Complex.continuous_im.comp (continuous_fst (X := ℂ) (Y := ℝ)))))
  have hK2_compact : IsCompact K₂ := isCompact_Xi1.of_isClosed_subset hK2_closed fun _ h ↦ h.1
  have hK2_ne : K₂.Nonempty := ⟨(I, 0), by simp [K₂]⟩
  have hg2_cont : ContinuousOn (fun q : ℂ × ℝ ↦ ‖frontSymbol cfg q.1 q.2‖) K₂ :=
    continuous_norm.comp_continuousOn
      ((continuousOn_frontSymbol cfg).mono fun _ h ↦ Xi1_subset_Xi h.1)
  obtain ⟨q₂, hq₂, hmin₂⟩ := hK2_compact.exists_isMinOn hK2_ne hg2_cont
  have hg2_pos : 0 < ‖frontSymbol cfg q₂.1 q₂.2‖ := by
    rw [norm_pos_iff]
    intro h0
    have hroots := (frontSymbol_eq_zero_iff hmach (Xi1_subset_Xi hq₂.1)).mp h0
    rcases eq_or_ne q₂.2 0 with hq22 | hq22
    · rcases hroots with hA | hB
      · simp only [hq22, Complex.ofReal_zero, mul_zero] at hA
        exact (mem_Xi.mp (Xi1_subset_Xi hq₂.1)).2 (Prod.ext hA hq22)
      · simp only [hq22, Complex.ofReal_zero, mul_zero] at hB
        exact (mem_Xi.mp (Xi1_subset_Xi hq₂.1)).2 (Prod.ext hB hq22)
    · have him_eq : |q₂.1.im| = X₁ * |q₂.2| := by
        rcases hroots with hA | hB
        · have hq21 : q₂.1 = I * ((X₁ * q₂.2 : ℝ) : ℂ) := by
            push_cast; linear_combination hA
          rw [hq21]; simp [abs_mul, abs_of_pos hX1_pos]
        · have hq21 : q₂.1 = -I * ((X₁ * q₂.2 : ℝ) : ℂ) := by
            push_cast; linear_combination hB
          rw [hq21]; simp [abs_mul, abs_of_pos hX1_pos]
      have hlt : X₁ * |q₂.2| < M * |q₂.2| :=
        mul_lt_mul_of_pos_right (by dsimp only [M]; linarith) (abs_pos.mpr hq22)
      linarith [hq₂.2]
  set C₁ := min (g₁ q₁ / D) (‖frontSymbol cfg q₂.1 q₂.2‖ / (1 + X₁) ^ 2)
  have hC₁_pos : 0 < C₁ := lt_min (div_pos hg1_pos hD_pos)
    (div_pos hg2_pos (sq_pos_of_pos (by linarith)))
  have hXi1_bound : ∀ q ∈ Xi1,
      C₁ * ‖q.1 - I * (X₁ : ℂ) * (q.2 : ℂ)‖ * ‖q.1 + I * (X₁ : ℂ) * (q.2 : ℂ)‖ ≤
        ‖frontSymbol cfg q.1 q.2‖ := by
    intro q hq
    rcases le_total |q.1.im| (M * |q.2|) with hle | hge
    · have hqK1 : q ∈ K₁ := ⟨hq, hle⟩
      have hmin_q : g₁ q₁ ≤ g₁ q := hmin₁ hqK1
      have hD_q : ‖muPlus cfg q.1 q.2 * muMinus cfg q.1 q.2 + (q.2 : ℂ) ^ 2‖ ≤ D :=
        le_max_of_le_left (hmaxD hq)
      have hfac := congrArg norm (frontSymbol_mul_conjFactor cfg hmach q.1 q.2)
      rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hC.le] at hfac
      have hfac_prod :
          g₁ q * (‖q.1 - I * (X₁ : ℂ) * (q.2 : ℂ)‖ * ‖q.1 + I * (X₁ : ℂ) * (q.2 : ℂ)‖) =
            ‖frontSymbol cfg q.1 q.2‖ *
              ‖muPlus cfg q.1 q.2 * muMinus cfg q.1 q.2 + (q.2 : ℂ) ^ 2‖ := by
        dsimp only [g₁, X₁, X₂]
        rw [hfac, div_mul_eq_mul_div, mul_comm ‖q.1 ^ 2 + _‖]
      have h1 : g₁ q₁ * (‖q.1 - I * (X₁ : ℂ) * (q.2 : ℂ)‖ *
          ‖q.1 + I * (X₁ : ℂ) * (q.2 : ℂ)‖) ≤ ‖frontSymbol cfg q.1 q.2‖ * D := by
        calc g₁ q₁ * (‖q.1 - I * (X₁ : ℂ) * (q.2 : ℂ)‖ * ‖q.1 + I * (X₁ : ℂ) * (q.2 : ℂ)‖)
            ≤ g₁ q * (‖q.1 - I * (X₁ : ℂ) * (q.2 : ℂ)‖ * ‖q.1 + I * (X₁ : ℂ) * (q.2 : ℂ)‖) :=
              mul_le_mul_of_nonneg_right hmin_q (by positivity)
          _ = ‖frontSymbol cfg q.1 q.2‖ *
                ‖muPlus cfg q.1 q.2 * muMinus cfg q.1 q.2 + (q.2 : ℂ) ^ 2‖ := hfac_prod
          _ ≤ ‖frontSymbol cfg q.1 q.2‖ * D :=
              mul_le_mul_of_nonneg_left hD_q (norm_nonneg _)
      calc C₁ * ‖q.1 - I * (X₁ : ℂ) * (q.2 : ℂ)‖ * ‖q.1 + I * (X₁ : ℂ) * (q.2 : ℂ)‖
          ≤ (g₁ q₁ / D) * (‖q.1 - I * (X₁ : ℂ) * (q.2 : ℂ)‖ *
              ‖q.1 + I * (X₁ : ℂ) * (q.2 : ℂ)‖) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ ‖frontSymbol cfg q.1 q.2‖ := by rw [div_mul_eq_mul_div, div_le_iff₀ hD_pos]; exact h1
    · have hqK2 : q ∈ K₂ := ⟨hq, hge⟩
      have hmin_q : ‖frontSymbol cfg q₂.1 q₂.2‖ ≤ ‖frontSymbol cfg q.1 q.2‖ := hmin₂ hqK2
      have hq_norm := (mem_Xi1.mp hq).1
      have hq1_le : ‖q.1‖ ≤ 1 := by nlinarith [norm_nonneg q.1, sq_nonneg q.2]
      have hq2_le : |q.2| ≤ 1 := by
        have hsq : |q.2| ^ 2 ≤ 1 := by rw [sq_abs]; linarith [sq_nonneg ‖q.1‖]
        nlinarith [abs_nonneg q.2]
      have hterm : ‖I * (X₁ : ℂ) * (q.2 : ℂ)‖ = X₁ * |q.2| := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hX1_pos.le, Real.norm_eq_abs]
      have hf_minus : ‖q.1 - I * (X₁ : ℂ) * (q.2 : ℂ)‖ ≤ 1 + X₁ := by
        calc ‖q.1 - I * (X₁ : ℂ) * (q.2 : ℂ)‖
            ≤ ‖q.1‖ + ‖I * (X₁ : ℂ) * (q.2 : ℂ)‖ := norm_sub_le _ _
          _ = ‖q.1‖ + X₁ * |q.2| := by rw [hterm]
          _ ≤ 1 + X₁ := by nlinarith
      have hf_plus : ‖q.1 + I * (X₁ : ℂ) * (q.2 : ℂ)‖ ≤ 1 + X₁ := by
        calc ‖q.1 + I * (X₁ : ℂ) * (q.2 : ℂ)‖
            ≤ ‖q.1‖ + ‖I * (X₁ : ℂ) * (q.2 : ℂ)‖ := norm_add_le _ _
          _ = ‖q.1‖ + X₁ * |q.2| := by rw [hterm]
          _ ≤ 1 + X₁ := by nlinarith
      have hprod_le : ‖q.1 - I * (X₁ : ℂ) * (q.2 : ℂ)‖ *
          ‖q.1 + I * (X₁ : ℂ) * (q.2 : ℂ)‖ ≤ (1 + X₁) ^ 2 := by
        rw [sq]; exact mul_le_mul hf_minus hf_plus (norm_nonneg _) (by linarith)
      calc C₁ * ‖q.1 - I * (X₁ : ℂ) * (q.2 : ℂ)‖ * ‖q.1 + I * (X₁ : ℂ) * (q.2 : ℂ)‖
          ≤ (‖frontSymbol cfg q₂.1 q₂.2‖ / (1 + X₁) ^ 2) * (1 + X₁) ^ 2 := by
            rw [mul_assoc]
            exact mul_le_mul (min_le_right _ _) hprod_le (by positivity) (by positivity)
        _ = ‖frontSymbol cfg q₂.1 q₂.2‖ := div_mul_cancel₀ _ (pow_ne_zero 2 (by linarith))
        _ ≤ ‖frontSymbol cfg q.1 q.2‖ := hmin_q
  refine ⟨C₁, hC₁_pos, fun τ η hXi ↦ ?_⟩
  have hr := xiRadius_pos_of_mem_Xi hXi
  obtain ⟨hτ_eq, hη_eq⟩ := xiRadius_coords_eq hXi
  set r := xiRadius τ η
  set q := xiProj τ η
  have hm1 : ‖τ - I * (X₁ : ℂ) * (η : ℂ)‖ = r * ‖q.1 - I * (X₁ : ℂ) * (q.2 : ℂ)‖ := by
    rw [hτ_eq, hη_eq, Complex.ofReal_mul,
      show (r : ℂ) * q.1 - I * (X₁ : ℂ) * ((r : ℂ) * (q.2 : ℂ)) =
        (r : ℂ) * (q.1 - I * (X₁ : ℂ) * (q.2 : ℂ)) by ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hm2 : ‖τ + I * (X₁ : ℂ) * (η : ℂ)‖ = r * ‖q.1 + I * (X₁ : ℂ) * (q.2 : ℂ)‖ := by
    rw [hτ_eq, hη_eq, Complex.ofReal_mul,
      show (r : ℂ) * q.1 + I * (X₁ : ℂ) * ((r : ℂ) * (q.2 : ℂ)) =
        (r : ℂ) * (q.1 + I * (X₁ : ℂ) * (q.2 : ℂ)) by ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  rw [hm1, hm2, frontSymbol_norm_eq_xiRadius_sq cfg hXi]
  calc C₁ * (r * ‖q.1 - I * (X₁ : ℂ) * (q.2 : ℂ)‖) * (r * ‖q.1 + I * (X₁ : ℂ) * (q.2 : ℂ)‖)
      = r ^ 2 * (C₁ * ‖q.1 - I * (X₁ : ℂ) * (q.2 : ℂ)‖ *
          ‖q.1 + I * (X₁ : ℂ) * (q.2 : ℂ)‖) := by ring
    _ ≤ r ^ 2 * ‖frontSymbol cfg q.1 q.2‖ :=
        mul_le_mul_of_nonneg_left (hXi1_bound q (xiProj_mem_Xi1 hXi)) (sq_nonneg r)

/-- Global Kreiss–Lopatinskii lower bound `c * τ.re * √(‖τ‖ ^ 2 + η ^ 2) ≤ ‖frontSymbol cfg τ η‖`
on `Xi` in the supersonic regime `√2 < M_B`. -/
theorem exists_frontSymbol_kreiss_bound_Xi {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    ∃ c > (0 : ℝ), ∀ τ : ℂ, ∀ η : ℝ, (τ, η) ∈ Xi →
      c * τ.re * Real.sqrt (‖τ‖ ^ 2 + η ^ 2) ≤ ‖frontSymbol cfg τ η‖ := by
  obtain ⟨C₁, hC₁, hlow⟩ := exists_frontSymbol_lower_bound_Xi hmach
  set X₁ := rootSpeedX1 cfg
  have hX1_pos : 0 < X₁ := rootSpeedX1_pos hmach
  set κ := min 1 X₁
  have hκ_pos : 0 < κ := lt_min zero_lt_one hX1_pos
  refine ⟨C₁ * κ, mul_pos hC₁ hκ_pos, fun τ η hXi ↦ ?_⟩
  have hre_nn : 0 ≤ τ.re := (mem_Xi.mp hXi).1
  have hprod_ge : κ * τ.re * Real.sqrt (‖τ‖ ^ 2 + η ^ 2) ≤
      ‖τ - I * (X₁ : ℂ) * (η : ℂ)‖ * ‖τ + I * (X₁ : ℂ) * (η : ℂ)‖ := by
    have hm_sq : ‖τ - I * (X₁ : ℂ) * (η : ℂ)‖ ^ 2 = τ.re ^ 2 + (τ.im - X₁ * η) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (τ - I * (X₁ : ℂ) * (η : ℂ)).re = τ.re := by
        rw [show I * (X₁ : ℂ) * (η : ℂ) = I * ((X₁ * η : ℝ) : ℂ) by push_cast; ring]; simp
      have him : (τ - I * (X₁ : ℂ) * (η : ℂ)).im = τ.im - X₁ * η := by
        rw [show I * (X₁ : ℂ) * (η : ℂ) = I * ((X₁ * η : ℝ) : ℂ) by push_cast; ring]; simp
      rw [hre, him]; ring
    have hp_sq : ‖τ + I * (X₁ : ℂ) * (η : ℂ)‖ ^ 2 = τ.re ^ 2 + (τ.im + X₁ * η) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (τ + I * (X₁ : ℂ) * (η : ℂ)).re = τ.re := by
        rw [show I * (X₁ : ℂ) * (η : ℂ) = I * ((X₁ * η : ℝ) : ℂ) by push_cast; ring]; simp
      have him : (τ + I * (X₁ : ℂ) * (η : ℂ)).im = τ.im + X₁ * η := by
        rw [show I * (X₁ : ℂ) * (η : ℂ) = I * ((X₁ * η : ℝ) : ℂ) by push_cast; ring]; simp
      rw [hre, him]; ring
    have hτ_sq : ‖τ‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hκ1 : κ ^ 2 ≤ 1 := by
      have hle : κ ≤ 1 := min_le_left _ _
      nlinarith [hκ_pos]
    have hκX : κ ^ 2 ≤ X₁ ^ 2 := pow_le_pow_left₀ hκ_pos.le (min_le_right _ _) 2
    have hsq_ge : (κ * τ.re * Real.sqrt (‖τ‖ ^ 2 + η ^ 2)) ^ 2 ≤
        (‖τ - I * (X₁ : ℂ) * (η : ℂ)‖ * ‖τ + I * (X₁ : ℂ) * (η : ℂ)‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, hm_sq, hp_sq, hτ_sq]
      have hstep1 : κ ^ 2 * τ.re ^ 2 * (τ.re ^ 2 + τ.im ^ 2 + η ^ 2) ≤
          τ.re ^ 2 * (τ.re ^ 2 + τ.im ^ 2 + (X₁ * η) ^ 2) := by
        have hinner : κ ^ 2 * (τ.re ^ 2 + τ.im ^ 2 + η ^ 2) ≤
            τ.re ^ 2 + τ.im ^ 2 + (X₁ * η) ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg τ.re, sq_nonneg τ.im, sq_nonneg η]
        calc κ ^ 2 * τ.re ^ 2 * (τ.re ^ 2 + τ.im ^ 2 + η ^ 2)
            = τ.re ^ 2 * (κ ^ 2 * (τ.re ^ 2 + τ.im ^ 2 + η ^ 2)) := by ring
          _ ≤ τ.re ^ 2 * (τ.re ^ 2 + τ.im ^ 2 + (X₁ * η) ^ 2) :=
              mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
      rcases le_total 0 (τ.im * (X₁ * η)) with hby | hby
      · have hfac2 : τ.re ^ 2 + τ.im ^ 2 + (X₁ * η) ^ 2 ≤ τ.re ^ 2 + (τ.im + X₁ * η) ^ 2 := by
          nlinarith
        have hfac1 : τ.re ^ 2 ≤ τ.re ^ 2 + (τ.im - X₁ * η) ^ 2 := by
          linarith [sq_nonneg (τ.im - X₁ * η)]
        exact hstep1.trans (mul_le_mul hfac1 hfac2 (by positivity) (by positivity))
      · have hfac1 : τ.re ^ 2 + τ.im ^ 2 + (X₁ * η) ^ 2 ≤ τ.re ^ 2 + (τ.im - X₁ * η) ^ 2 := by
          nlinarith
        have hfac2 : τ.re ^ 2 ≤ τ.re ^ 2 + (τ.im + X₁ * η) ^ 2 := by
          linarith [sq_nonneg (τ.im + X₁ * η)]
        calc κ ^ 2 * τ.re ^ 2 * (τ.re ^ 2 + τ.im ^ 2 + η ^ 2)
            ≤ (τ.re ^ 2 + τ.im ^ 2 + (X₁ * η) ^ 2) * τ.re ^ 2 := by linarith [hstep1]
          _ ≤ (τ.re ^ 2 + (τ.im - X₁ * η) ^ 2) * (τ.re ^ 2 + (τ.im + X₁ * η) ^ 2) :=
              mul_le_mul hfac1 hfac2 (sq_nonneg _) (by positivity)
    have hlhs : 0 ≤ κ * τ.re * Real.sqrt (‖τ‖ ^ 2 + η ^ 2) := by positivity
    rw [← Real.sqrt_sq hlhs,
      ← Real.sqrt_sq (show 0 ≤ ‖τ - I * (X₁ : ℂ) * (η : ℂ)‖ *
        ‖τ + I * (X₁ : ℂ) * (η : ℂ)‖ by positivity)]
    exact Real.sqrt_le_sqrt hsq_ge
  calc C₁ * κ * τ.re * Real.sqrt (‖τ‖ ^ 2 + η ^ 2)
      = C₁ * (κ * τ.re * Real.sqrt (‖τ‖ ^ 2 + η ^ 2)) := by ring
    _ ≤ C₁ * (‖τ - I * (X₁ : ℂ) * (η : ℂ)‖ * ‖τ + I * (X₁ : ℂ) * (η : ℂ)‖) :=
        mul_le_mul_of_nonneg_left hprod_ge hC₁.le
    _ = C₁ * ‖τ - I * (X₁ : ℂ) * (η : ℂ)‖ * ‖τ + I * (X₁ : ℂ) * (η : ℂ)‖ := by ring
    _ ≤ ‖frontSymbol cfg τ η‖ := hlow τ η hXi

private lemma norm_fst_eq_xiRadius {τ : ℂ} {η : ℝ} (hXi : (τ, η) ∈ Xi) :
    ‖τ‖ = xiRadius τ η * ‖(xiProj τ η).1‖ := by
  have hr := xiRadius_pos_of_mem_Xi hXi
  obtain ⟨hτ_eq, _⟩ := xiRadius_coords_eq hXi
  conv_lhs => rw [hτ_eq]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]

private lemma norm_mu_add_eq_xiRadius (cfg : RectilinearConfig)
    {τ : ℂ} {η : ℝ} (hXi : (τ, η) ∈ Xi) :
    ‖muPlus cfg τ η + muMinus cfg τ η‖ =
      xiRadius τ η * ‖muPlus cfg (xiProj τ η).1 (xiProj τ η).2 +
        muMinus cfg (xiProj τ η).1 (xiProj τ η).2‖ := by
  have hr := xiRadius_pos_of_mem_Xi hXi
  obtain ⟨hτ_eq, hη_eq⟩ := xiRadius_coords_eq hXi
  have hP : muPlus cfg τ η =
      (xiRadius τ η : ℂ) * muPlus cfg (xiProj τ η).1 (xiProj τ η).2 := by
    conv_lhs => rw [hτ_eq]; arg 3; rw [hη_eq]
    exact muPlus_smul cfg hr.le _ _
  have hM : muMinus cfg τ η =
      (xiRadius τ η : ℂ) * muMinus cfg (xiProj τ η).1 (xiProj τ η).2 := by
    conv_lhs => rw [hτ_eq]; arg 3; rw [hη_eq]
    exact muMinus_smul cfg hr.le _ _
  rw [hP, hM, ← mul_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]

private lemma norm_muMinus_eq_xiRadius (cfg : RectilinearConfig)
    {τ : ℂ} {η : ℝ} (hXi : (τ, η) ∈ Xi) :
    ‖muMinus cfg τ η‖ = xiRadius τ η * ‖muMinus cfg (xiProj τ η).1 (xiProj τ η).2‖ := by
  have hr := xiRadius_pos_of_mem_Xi hXi
  obtain ⟨hτ_eq, hη_eq⟩ := xiRadius_coords_eq hXi
  have hM : muMinus cfg τ η =
      (xiRadius τ η : ℂ) * muMinus cfg (xiProj τ η).1 (xiProj τ η).2 := by
    conv_lhs => rw [hτ_eq]; arg 3; rw [hη_eq]
    exact muMinus_smul cfg hr.le _ _
  rw [hM, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]

private lemma exists_norm_muPlus_add_muMinus_lower_bound {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    ∃ c > (0 : ℝ), ∀ τ : ℂ, ∀ η : ℝ, (τ, η) ∈ Xi →
      c * ‖τ‖ ≤ ‖muPlus cfg τ η + muMinus cfg τ η‖ := by
  have hC := cfg.magnetoAcousticSpeed_pos
  have hv_pos : 0 < cfg.v₁Pos := lt_trans (by positivity) (v₁Pos_gt_sqrt_two_mul hmach)
  have hdiff_cont : ContinuousOn
      (fun q : ℂ × ℝ ↦ ‖muPlus cfg q.1 q.2 - muMinus cfg q.1 q.2‖) Xi1 :=
    continuous_norm.comp_continuousOn
      (((continuousOn_muPlus cfg).sub (continuousOn_muMinus cfg)).mono Xi1_subset_Xi)
  obtain ⟨qM, _, hmaxM⟩ := isCompact_Xi1.exists_isMaxOn Xi1_nonempty hdiff_cont
  set M := max ‖muPlus cfg qM.1 qM.2 - muMinus cfg qM.1 qM.2‖ 1
  have hM_pos : 0 < M := lt_max_of_lt_right zero_lt_one
  let J₂ : Set (ℂ × ℝ) := {q | q ∈ Xi1 ∧ (1 / 2 : ℝ) ≤ ‖q.1‖}
  have hJ2_closed : IsClosed J₂ :=
    isClosed_Xi1.inter (isClosed_le continuous_const
      (continuous_norm.comp (continuous_fst (X := ℂ) (Y := ℝ))))
  have hJ2_compact : IsCompact J₂ := isCompact_Xi1.of_isClosed_subset hJ2_closed fun _ h ↦ h.1
  have hJ2_ne : J₂.Nonempty := ⟨(1, 0), by simp [J₂]; norm_num⟩
  have hsum_cont : ContinuousOn
      (fun q : ℂ × ℝ ↦ ‖muPlus cfg q.1 q.2 + muMinus cfg q.1 q.2‖) J₂ :=
    continuous_norm.comp_continuousOn
      (((continuousOn_muPlus cfg).add (continuousOn_muMinus cfg)).mono
        fun _ h ↦ Xi1_subset_Xi h.1)
  obtain ⟨q₀, hq₀, hmin₀⟩ := hJ2_compact.exists_isMinOn hJ2_ne hsum_cont
  have hsum_pos : 0 < ‖muPlus cfg q₀.1 q₀.2 + muMinus cfg q₀.1 q₀.2‖ := by
    rw [norm_pos_iff]
    intro h0
    have hsq0 : muPlus cfg q₀.1 q₀.2 ^ 2 - muMinus cfg q₀.1 q₀.2 ^ 2 = 0 := by
      rw [sq_sub_sq, h0, zero_mul]
    rw [muPlus_sq_sub_muMinus_sq] at hsq0
    have hnum0 := (div_eq_zero_iff.mp hsq0).resolve_right
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hC.ne'))
    have hq01_ne : q₀.1 ≠ 0 := by
      intro hz; have := hq₀.2; rw [hz, norm_zero] at this; norm_num at this
    rcases eq_or_ne q₀.2 0 with hq02 | hq02
    · rw [hq02, muPlus_eta_zero cfg (mem_Xi1.mp hq₀.1).2,
        muMinus_eta_zero cfg (mem_Xi1.mp hq₀.1).2, ← two_mul] at h0
      exact mul_ne_zero two_ne_zero (div_ne_zero hq01_ne (Complex.ofReal_ne_zero.mpr hC.ne')) h0
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0)
        I_ne_zero) (Complex.ofReal_ne_zero.mpr hv_pos.ne')) hq01_ne)
        (Complex.ofReal_ne_zero.mpr hq02) hnum0
  set c := min (2 * cfg.v₁Pos / (cfg.magnetoAcousticSpeed ^ 2 * M))
    ‖muPlus cfg q₀.1 q₀.2 + muMinus cfg q₀.1 q₀.2‖
  have hc_pos : 0 < c := lt_min (div_pos (by positivity) (by positivity)) hsum_pos
  have hXi1 : ∀ q ∈ Xi1, c * ‖q.1‖ ≤ ‖muPlus cfg q.1 q.2 + muMinus cfg q.1 q.2‖ := by
    intro q hq
    rcases le_total ‖q.1‖ (1 / 2 : ℝ) with hle | hge
    · have hq2_sq : (3 / 4 : ℝ) ≤ |q.2| ^ 2 := by
        rw [sq_abs]; have := (mem_Xi1.mp hq).1; nlinarith [norm_nonneg q.1]
      have hq2_ge : (1 / 2 : ℝ) ≤ |q.2| := by nlinarith [abs_nonneg q.2]
      have hM_q : ‖muPlus cfg q.1 q.2 - muMinus cfg q.1 q.2‖ ≤ M :=
        le_max_of_le_left (hmaxM hq)
      have hprod_eq := congrArg norm (muPlus_sq_sub_muMinus_sq cfg q.1 q.2)
      rw [sq_sub_sq, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
        Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hC.le, mul_one] at hprod_eq
      have hineq : 2 * cfg.v₁Pos * ‖q.1‖ / cfg.magnetoAcousticSpeed ^ 2 ≤
          ‖muPlus cfg q.1 q.2 + muMinus cfg q.1 q.2‖ * M := by
        calc 2 * cfg.v₁Pos * ‖q.1‖ / cfg.magnetoAcousticSpeed ^ 2
            ≤ 4 * cfg.v₁Pos * ‖q.1‖ * |q.2| / cfg.magnetoAcousticSpeed ^ 2 := by
              refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
              nlinarith [mul_nonneg hv_pos.le (norm_nonneg q.1)]
          _ = ‖muPlus cfg q.1 q.2 + muMinus cfg q.1 q.2‖ *
                ‖muPlus cfg q.1 q.2 - muMinus cfg q.1 q.2‖ := hprod_eq.symm
          _ ≤ ‖muPlus cfg q.1 q.2 + muMinus cfg q.1 q.2‖ * M :=
              mul_le_mul_of_nonneg_left hM_q (norm_nonneg _)
      calc c * ‖q.1‖
          ≤ (2 * cfg.v₁Pos / (cfg.magnetoAcousticSpeed ^ 2 * M)) * ‖q.1‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
        _ ≤ ‖muPlus cfg q.1 q.2 + muMinus cfg q.1 q.2‖ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (sq_pos_of_pos hC) hM_pos)]
            rw [div_le_iff₀ (sq_pos_of_pos hC)] at hineq
            linarith
    · have hqJ2 : q ∈ J₂ := ⟨hq, hge⟩
      have hq1_le : ‖q.1‖ ≤ 1 := by
        have := (mem_Xi1.mp hq).1; nlinarith [norm_nonneg q.1, sq_nonneg q.2]
      calc c * ‖q.1‖
          ≤ ‖muPlus cfg q₀.1 q₀.2 + muMinus cfg q₀.1 q₀.2‖ * 1 :=
            mul_le_mul (min_le_right _ _) hq1_le (norm_nonneg _) hsum_pos.le
        _ ≤ ‖muPlus cfg q.1 q.2 + muMinus cfg q.1 q.2‖ := by rw [mul_one]; exact hmin₀ hqJ2
  refine ⟨c, hc_pos, fun τ η hXi ↦ ?_⟩
  rw [norm_fst_eq_xiRadius hXi, norm_mu_add_eq_xiRadius cfg hXi, ← mul_assoc,
    mul_comm c (xiRadius τ η), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hXi1 _ (xiProj_mem_Xi1 hXi)) (xiRadius_pos_of_mem_Xi hXi).le

/-- Global resolvent multiplier bound for `muMinus / (muPlus + muMinus)` on `Xi` (`τ ≠ 0`) when
`√2 < M_B`. -/
theorem exists_muMinus_resolvent_bound {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    ∃ C₃ > (0 : ℝ), ∀ τ : ℂ, ∀ η : ℝ, (τ, η) ∈ Xi → τ ≠ 0 →
      ‖muMinus cfg τ η / (muPlus cfg τ η + muMinus cfg τ η)‖ ≤
        C₃ * Real.sqrt (‖τ‖ ^ 2 + η ^ 2) / ‖τ‖ := by
  obtain ⟨c, hc_pos, hlow⟩ := exists_norm_muPlus_add_muMinus_lower_bound hmach
  have hcont : ContinuousOn (fun q : ℂ × ℝ ↦ ‖muMinus cfg q.1 q.2‖) Xi1 :=
    continuous_norm.comp_continuousOn ((continuousOn_muMinus cfg).mono Xi1_subset_Xi)
  obtain ⟨q₁, _, hmax⟩ := isCompact_Xi1.exists_isMaxOn Xi1_nonempty hcont
  set M := max ‖muMinus cfg q₁.1 q₁.2‖ 1
  have hM_pos : 0 < M := lt_max_of_lt_right zero_lt_one
  refine ⟨M / c, div_pos hM_pos hc_pos, fun τ η hXi hτ ↦ ?_⟩
  have hup : ‖muMinus cfg τ η‖ ≤ M * Real.sqrt (‖τ‖ ^ 2 + η ^ 2) := by
    rw [norm_muMinus_eq_xiRadius cfg hXi, ← xiRadius_def, mul_comm M]
    exact mul_le_mul_of_nonneg_left (le_max_of_le_left (hmax (xiProj_mem_Xi1 hXi)))
      (xiRadius_pos_of_mem_Xi hXi).le
  have hτ_pos : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
  have hden_ge : c * ‖τ‖ ≤ ‖muPlus cfg τ η + muMinus cfg τ η‖ := hlow τ η hXi
  have hden_pos : 0 < ‖muPlus cfg τ η + muMinus cfg τ η‖ :=
    lt_of_lt_of_le (mul_pos hc_pos hτ_pos) hden_ge
  rw [norm_div, div_le_div_iff₀ hden_pos hτ_pos]
  calc ‖muMinus cfg τ η‖ * ‖τ‖
      ≤ (M * Real.sqrt (‖τ‖ ^ 2 + η ^ 2)) * ‖τ‖ := mul_le_mul_of_nonneg_right hup hτ_pos.le
    _ = (M / c * Real.sqrt (‖τ‖ ^ 2 + η ^ 2)) * (c * ‖τ‖) := by field_simp [hc_pos.ne']
    _ ≤ (M / c * Real.sqrt (‖τ‖ ^ 2 + η ^ 2)) * ‖muPlus cfg τ η + muMinus cfg τ η‖ :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)

/-- Global resolvent multiplier bound for `muPlus / (muPlus + muMinus)` on `Xi` (`τ ≠ 0`) when
`√2 < M_B`. -/
theorem exists_muPlus_resolvent_bound {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    ∃ C₃ > (0 : ℝ), ∀ τ : ℂ, ∀ η : ℝ, (τ, η) ∈ Xi → τ ≠ 0 →
      ‖muPlus cfg τ η / (muPlus cfg τ η + muMinus cfg τ η)‖ ≤
        C₃ * Real.sqrt (‖τ‖ ^ 2 + η ^ 2) / ‖τ‖ := by
  obtain ⟨C₃, hC₃, hbound⟩ := exists_muMinus_resolvent_bound hmach
  refine ⟨C₃, hC₃, fun τ η hXi hτ ↦ ?_⟩
  have hXi_neg : (τ, -η) ∈ Xi := by
    rw [mem_Xi] at hXi ⊢
    exact ⟨hXi.1, fun h ↦ hXi.2 (Prod.ext (Prod.mk.inj h).1 (neg_eq_zero.mp (Prod.mk.inj h).2))⟩
  have h := hbound τ (-η) hXi_neg hτ
  rwa [muMinus_neg_eta, muPlus_neg_eta, add_comm (muMinus cfg τ η), even_two.neg_pow] at h

end Papers.arxiv_2504_18303
