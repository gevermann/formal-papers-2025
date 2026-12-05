module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Stadler, Gonzalo G. De Diego, "A note
   on generating Voronoi cells with a given size distribution", arXiv:2508.06630,
   https://arxiv.org/abs/2508.06630v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06630.Defs
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gamma.PDF

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Scaled Gamma Voronoi Cell-Area Densities and Scale-Weighted Mixtures

This module formalizes the probability density functions, scaling laws, expectation formulas,
target power-law distributions, area-fraction simplex mixtures, and Section 3 parameter properties
from Georg Stadler and Gonzalo G. De Diego, *"A note on generating Voronoi cells with a given size
distribution"*, `arXiv:2508.06630v1`, under standard Lean axioms, built directly on Mathlib's
`ProbabilityTheory.gammaPDFReal`, `ProbabilityTheory.gammaMeasure`, `Convexity.StdSimplex`, and
`TauCeti.Probability`.

## Main declarations

* Unit Gamma normalization, first moment, mode bound, empirical mean (`361 / 357`), and unit-mean
  equivalence (`expectation_gammaPDFReal_Ioi_eq_one_iff`).
* Rescaling laws, pushforward measure identity, measurability, continuity, integrability,
  normalization, and expectation for `scaledVoronoiGammaPDF`.
* Pointwise laws, strict antitonicity, logarithmic form, and sign characterization of `log C`
  (`log_const_pos_iff`, `log_const_nonneg_iff`) for `targetPowerLaw`.
* Positivity, continuity, integrability, cell-count integral, total area moment, and normalized
  PDF for `voronoiMixtureDensity` and `normalizedVoronoiMixturePDF`.
* Positivity and monotonicity properties of the Section 3 parameter vectors.

## Formalization Notes

1. Section 1 of `arXiv:2508.06630v1` writes $\mathcal{E}[f] = 1$ (and $\mathcal{E}[f_s] = s$)
   alongside the rounded empirical fit values $a = 3.61$ and $b = 3.57$. For general $a, b > 0$,
   the exact first moments are $a / b$ and $(a / b) s$, which equal $1$ and $s$ if and only if
   $a = b$; at $a = 3.61$ and $b = 3.57$, the mean is $361 / 357 \neq 1$.
2. Section 2 assumes $C > 0$ and $m > 0$ in $f^{\mathrm{tar}}(y) = C y^{-m}$ and writes
   $A := \log(C) > 0$. For $C > 0$, $\log C > 0$ holds if and only if $C > 1$ (and $\log C \ge 0$
   if and only if $C \ge 1$), witnessed negatively at $C = 1 / 2$ and $m = 7 / 4$.
-/

public section

namespace Papers.arxiv_2508_06630

/-! ### Section 1: Unit Gamma Model (`ProbabilityTheory.gammaPDFReal`,
  Eq. `\label{eq:distribution}`) -/

/-- For `a > 0` and `b > 0`, `ProbabilityTheory.gammaPDFReal a b` integrates to `1` on `(0, ∞)`. -/
theorem integral_gammaPDFReal_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y in Set.Ioi 0, ProbabilityTheory.gammaPDFReal a b y = 1 := by
  have hcongr : Set.EqOn (ProbabilityTheory.gammaPDFReal a b)
      (fun y ↦ b ^ a / Real.Gamma a * (y ^ (a - 1) * Real.exp (-(b * y)))) (Set.Ioi 0) :=
    fun y hy ↦ by rw [TauCeti.Probability.gammaPDFReal_of_nonneg hy.le, mul_assoc]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb, one_div,
    Real.inv_rpow hb.le]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos hb a).ne']

/-- For `a > 0` and `b > 0`, `ProbabilityTheory.gammaPDFReal a b` integrates to `1` on `ℝ`. -/
theorem integral_gammaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y, ProbabilityTheory.gammaPDFReal a b y = 1 := by
  have hcompl : ∫ y in (Set.Ici (0 : ℝ))ᶜ, ProbabilityTheory.gammaPDFReal a b y = 0 := by
    rw [Set.compl_Ici]
    have hzero : Set.EqOn (ProbabilityTheory.gammaPDFReal a b) 0 (Set.Iio 0) :=
      fun y hy ↦ by simp [ProbabilityTheory.gammaPDFReal, not_le.mpr hy]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iio hzero]
    simp
  rw [← MeasureTheory.integral_add_compl measurableSet_Ici
      (TauCeti.Probability.integrable_gammaPDFReal ha hb), hcompl, add_zero,
    MeasureTheory.integral_Ici_eq_integral_Ioi, integral_gammaPDFReal_Ioi ha hb]

/-- For `a > 0` and `b > 0`, `y ↦ y * gammaPDFReal a b y` is integrable on `(0, ∞)`. -/
theorem integrableOn_mul_gammaPDFReal_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MeasureTheory.IntegrableOn (fun y ↦ y * ProbabilityTheory.gammaPDFReal a b y) (Set.Ioi 0) := by
  have hid : MeasureTheory.Integrable (fun y : ℝ ↦ y) (ProbabilityTheory.gammaMeasure a b) := by
    simpa using TauCeti.Probability.integrable_pow_gammaMeasure ha hb 1
  rw [TauCeti.Probability.integrable_gammaMeasure_iff ha hb] at hid
  simpa only [smul_eq_mul, mul_comm] using hid.integrableOn

/-- Exact expectation `∫ y in (0, ∞), y * gammaPDFReal a b y = a / b` for `a > 0`, `b > 0`. -/
theorem expectation_gammaPDFReal_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y in Set.Ioi 0, y * ProbabilityTheory.gammaPDFReal a b y = a / b := by
  have hmean := TauCeti.Probability.integral_id_gammaMeasure ha hb
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hb (fun y ↦ y)] at hmean
  have hcongr : Set.EqOn (fun y ↦ y * ProbabilityTheory.gammaPDFReal a b y)
      (fun y ↦ (b ^ a / Real.Gamma a * y ^ (a - 1) * Real.exp (-(b * y))) • y) (Set.Ioi 0) :=
    fun y hy ↦ by dsimp only; rw [TauCeti.Probability.gammaPDFReal_of_nonneg hy.le, smul_eq_mul,
      mul_comm]
  rwa [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr]

/-- `gammaPDFReal a b` has unit expectation on `(0, ∞)` if and only if `a = b`. -/
theorem expectation_gammaPDFReal_Ioi_eq_one_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ y in Set.Ioi 0, y * ProbabilityTheory.gammaPDFReal a b y = 1) ↔ a = b := by
  rw [expectation_gammaPDFReal_Ioi ha hb, div_eq_one_iff_eq hb.ne']

/-- When `a = b > 0`, `gammaPDFReal a a` has exact mean `1` on `(0, ∞)`. -/
theorem expectation_gammaPDFReal_Ioi_self {a : ℝ} (ha : 0 < a) :
    ∫ y in Set.Ioi 0, y * ProbabilityTheory.gammaPDFReal a a y = 1 :=
  (expectation_gammaPDFReal_Ioi_eq_one_iff ha ha).mpr rfl

/-- Mode `(a - 1) / b` of `gammaPDFReal a b` for `a > 1`, `b > 0`, and `y > 0`. -/
theorem gammaPDFReal_le_at_mode {a b y : ℝ} (ha : 1 < a) (hb : 0 < b) (hy : 0 < y) :
    ProbabilityTheory.gammaPDFReal a b y ≤
      ProbabilityTheory.gammaPDFReal a b ((a - 1) / b) := by
  have ha1 : 0 < a - 1 := by linarith
  have hmode : 0 < (a - 1) / b := div_pos ha1 hb
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hy.le,
    TauCeti.Probability.gammaPDFReal_of_nonneg hmode.le, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpos1 : 0 < y ^ (a - 1) := Real.rpow_pos_of_pos hy (a - 1)
  have hpos2 : 0 < ((a - 1) / b) ^ (a - 1) := Real.rpow_pos_of_pos hmode (a - 1)
  refine (Real.log_le_log_iff (by positivity) (by positivity)).mp ?_
  rw [Real.log_mul hpos1.ne' (Real.exp_pos _).ne', Real.log_mul hpos2.ne' (Real.exp_pos _).ne',
    Real.log_rpow hy, Real.log_rpow hmode, Real.log_exp, Real.log_exp,
    mul_div_cancel₀ (a - 1) hb.ne']
  have hlog_le : Real.log (b * y / (a - 1)) ≤ b * y / (a - 1) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (mul_pos hb hy) ha1)
  have hlog_eq : Real.log (b * y / (a - 1)) = Real.log y - Real.log ((a - 1) / b) := by
    rw [show b * y / (a - 1) = y / ((a - 1) / b) by field_simp [hb.ne', ha1.ne'],
      Real.log_div hy.ne' hmode.ne']
  rw [hlog_eq] at hlog_le
  have hmul := mul_le_mul_of_nonneg_left hlog_le ha1.le
  have hrhs : (a - 1) * (b * y / (a - 1) - 1) = b * y - (a - 1) := by field_simp [ha1.ne']
  linarith

/-- `typicalShapeA` is strictly positive. -/
theorem typicalShapeA_pos : 0 < typicalShapeA := by
  rw [typicalShapeA_def]; norm_num

/-- `typicalRateB` is strictly positive. -/
theorem typicalRateB_pos : 0 < typicalRateB := by
  rw [typicalRateB_def]; norm_num

/-- At `a = 3.61`, `b = 3.57`, the exact mean of `gammaPDFReal` is `361 / 357`. -/
theorem expectation_gammaPDFReal_typical :
    ∫ y in Set.Ioi 0, y * ProbabilityTheory.gammaPDFReal typicalShapeA typicalRateB y =
      361 / 357 := by
  rw [expectation_gammaPDFReal_Ioi typicalShapeA_pos typicalRateB_pos,
    typicalShapeA_def, typicalRateB_def]
  norm_num

/-- At `a = 3.61`, `b = 3.57`, the mean of `gammaPDFReal` is not `1`. -/
theorem expectation_gammaPDFReal_typical_ne_one :
    ∫ y in Set.Ioi 0, y * ProbabilityTheory.gammaPDFReal typicalShapeA typicalRateB y ≠ 1 := by
  rw [expectation_gammaPDFReal_typical]; norm_num

/-! ### Section 2: `s`-Scaled Gamma Model (`scaledVoronoiGammaPDF`,
  Eq. `\label{eq:s-distribution}`) -/

/-- For `s > 0` and `y > 0`, `scaledVoronoiGammaPDF` evaluates to the scaled Gamma formula. -/
theorem scaledVoronoiGammaPDF_of_pos {a b s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    scaledVoronoiGammaPDF a b s y =
      b ^ a / (s * Real.Gamma a) * (y / s) ^ (a - 1) * Real.exp (-(b * y / s)) := by
  rw [scaledVoronoiGammaPDF_def, ite_eq_left hs,
    TauCeti.Probability.gammaPDFReal_of_nonneg (div_nonneg hy.le hs.le),
    show -(b * (y / s)) = -(b * y / s) by ring]
  ring

/-- For nonpositive scale `s ≤ 0`, `scaledVoronoiGammaPDF` vanishes everywhere. -/
theorem scaledVoronoiGammaPDF_of_nonpos_scale {a b s : ℝ} (hs : s ≤ 0) (y : ℝ) :
    scaledVoronoiGammaPDF a b s y = 0 := by
  rw [scaledVoronoiGammaPDF_def, ite_eq_right (not_lt.mpr hs)]

/-- For strictly negative area `y < 0`, `scaledVoronoiGammaPDF` vanishes. -/
theorem scaledVoronoiGammaPDF_of_neg {a b s y : ℝ} (hy : y < 0) :
    scaledVoronoiGammaPDF a b s y = 0 := by
  rw [scaledVoronoiGammaPDF_def]
  split_ifs with hs
  · simp [ProbabilityTheory.gammaPDFReal, not_le.mpr (div_neg_of_neg_of_pos hy hs)]
  · rfl

/-- Rescaling identity `scaledVoronoiGammaPDF a b s y = s⁻¹ * gammaPDFReal a b (y / s)`. -/
theorem scaledVoronoiGammaPDF_eq_inv_mul_gammaPDFReal {a b s y : ℝ} (hs : 0 < s) :
    scaledVoronoiGammaPDF a b s y = s⁻¹ * ProbabilityTheory.gammaPDFReal a b (y / s) := by
  rw [scaledVoronoiGammaPDF_def, ite_eq_left hs]

/-- Parameter-shift identity `scaledVoronoiGammaPDF a b s y = gammaPDFReal a (b / s) y`. -/
theorem scaledVoronoiGammaPDF_eq_gammaPDFReal_div {a b s y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    scaledVoronoiGammaPDF a b s y = ProbabilityTheory.gammaPDFReal a (b / s) y := by
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · rw [scaledVoronoiGammaPDF_of_neg hy_neg]
    simp [ProbabilityTheory.gammaPDFReal, not_le.mpr hy_neg]
  · rw [scaledVoronoiGammaPDF_eq_inv_mul_gammaPDFReal hs, zero_div,
      TauCeti.Probability.gammaPDFReal_of_nonneg le_rfl,
      TauCeti.Probability.gammaPDFReal_of_nonneg le_rfl]
    by_cases ha1 : a = 1
    · subst ha1; simp [div_eq_mul_inv, mul_comm]
    · simp [Real.zero_rpow (sub_ne_zero.mpr ha1)]
  · rw [scaledVoronoiGammaPDF_of_pos hs hy_pos,
      TauCeti.Probability.gammaPDFReal_of_nonneg hy_pos.le,
      Real.div_rpow hb.le hs.le, Real.div_rpow hy_pos.le hs.le]
    have hs_pow : s * s ^ (a - 1) = s ^ a := by
      calc s * s ^ (a - 1) = s ^ (1 : ℝ) * s ^ (a - 1) := by rw [Real.rpow_one]
        _ = s ^ (1 + (a - 1)) := (Real.rpow_add hs 1 (a - 1)).symm
        _ = s ^ a := by ring_nf
    rw [show -(b * y / s) = -(b / s * y) by ring]
    have hGamma : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hspow_ne : s ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hs (a - 1)).ne'
    have hs_a_ne : s ^ a ≠ 0 := (Real.rpow_pos_of_pos hs a).ne'
    calc b ^ a / (s * Real.Gamma a) * (y ^ (a - 1) / s ^ (a - 1)) * Real.exp (-(b / s * y))
        = b ^ a * y ^ (a - 1) / ((s * s ^ (a - 1)) * Real.Gamma a) *
            Real.exp (-(b / s * y)) := by field_simp [hGamma, hs.ne', hspow_ne]
      _ = b ^ a / s ^ a / Real.Gamma a * y ^ (a - 1) * Real.exp (-(b / s * y)) := by
          rw [hs_pow]; field_simp [hGamma, hs_a_ne]

/-- Density measure for `scaledVoronoiGammaPDF a b s` equals `(gammaMeasure a b).map (s * ·)`. -/
theorem withDensity_scaledVoronoiGammaPDF_eq_gammaMeasure_map {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    MeasureTheory.volume.withDensity
        (fun y ↦ ENNReal.ofReal (scaledVoronoiGammaPDF a b s y)) =
      (ProbabilityTheory.gammaMeasure a b).map (s * ·) := by
  have hfun : (fun y ↦ ENNReal.ofReal (scaledVoronoiGammaPDF a b s y)) =
      fun y ↦ ENNReal.ofReal (ProbabilityTheory.gammaPDFReal a (b / s) y) :=
    funext fun y ↦ by rw [scaledVoronoiGammaPDF_eq_gammaPDFReal_div ha hb hs]
  rw [hfun, ← TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    TauCeti.Probability.gammaMeasure_map_const_mul hs]

/-- At unit scale `s = 1`, `scaledVoronoiGammaPDF` equals `ProbabilityTheory.gammaPDFReal`. -/
@[simp, grind =]
theorem scaledVoronoiGammaPDF_one (a b y : ℝ) :
    scaledVoronoiGammaPDF a b 1 y = ProbabilityTheory.gammaPDFReal a b y := by
  rw [scaledVoronoiGammaPDF_eq_inv_mul_gammaPDFReal zero_lt_one, inv_one, one_mul, div_one]

/-- For `a, b, s, y > 0`, `scaledVoronoiGammaPDF a b s y` is strictly positive. -/
theorem scaledVoronoiGammaPDF_pos {a b s y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hy : 0 < y) :
    0 < scaledVoronoiGammaPDF a b s y := by
  rw [scaledVoronoiGammaPDF_eq_gammaPDFReal_div ha hb hs]
  exact ProbabilityTheory.gammaPDFReal_pos ha (div_pos hb hs) hy

/-- For `a, b > 0`, `scaledVoronoiGammaPDF a b s y` is nonnegative for all `s, y : ℝ`. -/
theorem scaledVoronoiGammaPDF_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s y : ℝ) :
    0 ≤ scaledVoronoiGammaPDF a b s y := by
  by_cases hs : 0 < s
  · rw [scaledVoronoiGammaPDF_eq_gammaPDFReal_div ha hb hs]
    exact ProbabilityTheory.gammaPDFReal_nonneg ha (div_pos hb hs) y
  · rw [scaledVoronoiGammaPDF_of_nonpos_scale (le_of_not_gt hs)]

/-- `scaledVoronoiGammaPDF a b s` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_scaledVoronoiGammaPDF (a b s : ℝ) :
    Measurable (scaledVoronoiGammaPDF a b s) := by
  by_cases hs : 0 < s
  · rw [show scaledVoronoiGammaPDF a b s = fun y ↦ s⁻¹ * ProbabilityTheory.gammaPDFReal a b (y / s)
      from funext fun _ ↦ scaledVoronoiGammaPDF_eq_inv_mul_gammaPDFReal hs]
    exact ((ProbabilityTheory.measurable_gammaPDFReal a b).comp
      (measurable_id'.div_const s)).const_mul s⁻¹
  · rw [show scaledVoronoiGammaPDF a b s = 0 from
      funext fun y ↦ scaledVoronoiGammaPDF_of_nonpos_scale (le_of_not_gt hs) y]
    exact measurable_const

/-- `scaledVoronoiGammaPDF a b s` is continuous on `(0, ∞)`. -/
theorem continuousOn_scaledVoronoiGammaPDF_Ioi (a b s : ℝ) :
    ContinuousOn (scaledVoronoiGammaPDF a b s) (Set.Ioi 0) := by
  by_cases hs : 0 < s
  · refine ContinuousOn.congr (f := fun y ↦ s⁻¹ * ProbabilityTheory.gammaPDFReal a b (y / s)) ?_
      (fun y _ ↦ scaledVoronoiGammaPDF_eq_inv_mul_gammaPDFReal hs)
    exact continuousOn_const.mul ((TauCeti.Probability.continuousOn_gammaPDFReal a b).comp
      (continuousOn_id.div_const s) (fun y (hy : 0 < y) ↦ div_pos hy hs))
  · exact ContinuousOn.congr (f := fun _ ↦ (0 : ℝ)) continuousOn_const
      (fun y _ ↦ scaledVoronoiGammaPDF_of_nonpos_scale (le_of_not_gt hs) y)

/-- For `a, b, s > 0`, `scaledVoronoiGammaPDF a b s` is Bochner integrable on `ℝ`. -/
theorem integrable_scaledVoronoiGammaPDF {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    MeasureTheory.Integrable (scaledVoronoiGammaPDF a b s) := by
  rw [show scaledVoronoiGammaPDF a b s = ProbabilityTheory.gammaPDFReal a (b / s) from
    funext fun _ ↦ scaledVoronoiGammaPDF_eq_gammaPDFReal_div ha hb hs]
  exact TauCeti.Probability.integrable_gammaPDFReal ha (div_pos hb hs)

/-- For `a, b, s > 0`, `scaledVoronoiGammaPDF a b s` is integrable on `(0, ∞)`. -/
theorem integrableOn_scaledVoronoiGammaPDF_Ioi {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    MeasureTheory.IntegrableOn (scaledVoronoiGammaPDF a b s) (Set.Ioi 0) :=
  (integrable_scaledVoronoiGammaPDF ha hb hs).integrableOn

/-- For `a, b, s > 0`, `scaledVoronoiGammaPDF a b s` integrates to `1` on `(0, ∞)`. -/
theorem integral_scaledVoronoiGammaPDF_Ioi {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    ∫ y in Set.Ioi 0, scaledVoronoiGammaPDF a b s y = 1 := by
  rw [show scaledVoronoiGammaPDF a b s = ProbabilityTheory.gammaPDFReal a (b / s) from
    funext fun _ ↦ scaledVoronoiGammaPDF_eq_gammaPDFReal_div ha hb hs]
  exact integral_gammaPDFReal_Ioi ha (div_pos hb hs)

/-- For `a, b, s > 0`, `scaledVoronoiGammaPDF a b s` integrates to `1` on `ℝ`. -/
theorem integral_scaledVoronoiGammaPDF {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    ∫ y, scaledVoronoiGammaPDF a b s y = 1 := by
  rw [show scaledVoronoiGammaPDF a b s = ProbabilityTheory.gammaPDFReal a (b / s) from
    funext fun _ ↦ scaledVoronoiGammaPDF_eq_gammaPDFReal_div ha hb hs]
  exact integral_gammaPDFReal ha (div_pos hb hs)

/-- For `a, b, s > 0`, `y ↦ y * scaledVoronoiGammaPDF a b s y` is integrable on `(0, ∞)`. -/
theorem integrableOn_mul_scaledVoronoiGammaPDF_Ioi {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    MeasureTheory.IntegrableOn (fun y ↦ y * scaledVoronoiGammaPDF a b s y) (Set.Ioi 0) := by
  rw [show (fun y ↦ y * scaledVoronoiGammaPDF a b s y) =
      fun y ↦ y * ProbabilityTheory.gammaPDFReal a (b / s) y from
    funext fun y ↦ by rw [scaledVoronoiGammaPDF_eq_gammaPDFReal_div ha hb hs]]
  exact integrableOn_mul_gammaPDFReal_Ioi ha (div_pos hb hs)

/-- Exact expectation `∫ y in (0, ∞), y * scaledVoronoiGammaPDF a b s y = (a / b) * s`. -/
theorem expectation_scaledVoronoiGammaPDF {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    ∫ y in Set.Ioi 0, y * scaledVoronoiGammaPDF a b s y = (a / b) * s := by
  rw [show (fun y ↦ y * scaledVoronoiGammaPDF a b s y) =
      fun y ↦ y * ProbabilityTheory.gammaPDFReal a (b / s) y from
    funext fun y ↦ by rw [scaledVoronoiGammaPDF_eq_gammaPDFReal_div ha hb hs],
    expectation_gammaPDFReal_Ioi ha (div_pos hb hs)]
  field_simp [hb.ne', hs.ne']

/-- `scaledVoronoiGammaPDF a b s` has expectation `s` on `(0, ∞)` if and only if `a = b`. -/
theorem expectation_scaledVoronoiGammaPDF_eq_scale_iff {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    (∫ y in Set.Ioi 0, y * scaledVoronoiGammaPDF a b s y = s) ↔ a = b := by
  rw [expectation_scaledVoronoiGammaPDF ha hb hs]
  constructor
  · intro h; exact (div_eq_one_iff_eq hb.ne').mp (mul_right_cancel₀ hs.ne' (by linarith))
  · rintro rfl; rw [div_self ha.ne', one_mul]

/-- When `a = b > 0`, `scaledVoronoiGammaPDF a a s` has exact mean `s` on `(0, ∞)`. -/
theorem expectation_scaledVoronoiGammaPDF_self {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫ y in Set.Ioi 0, y * scaledVoronoiGammaPDF a a s y = s :=
  (expectation_scaledVoronoiGammaPDF_eq_scale_iff ha ha hs).mpr rfl

/-- At `a = 3.61`, `b = 3.57`, the mean of `scaledVoronoiGammaPDF` is not `s`. -/
theorem expectation_scaledVoronoiGammaPDF_typical_ne_scale {s : ℝ} (hs : 0 < s) :
    ∫ y in Set.Ioi 0, y * scaledVoronoiGammaPDF typicalShapeA typicalRateB s y ≠ s := by
  rw [ne_eq, expectation_scaledVoronoiGammaPDF_eq_scale_iff typicalShapeA_pos typicalRateB_pos hs,
    typicalShapeA_def, typicalRateB_def]
  norm_num

/-! ### Section 3: Target Power-Law (`targetPowerLaw`, Eqs. `\label{eq:f^tar}`) -/

/-- For positive area `y > 0`, `targetPowerLaw C m y = C * y ^ (-m)`. -/
@[simp, grind =]
theorem targetPowerLaw_of_pos {C m y : ℝ} (hy : 0 < y) :
    targetPowerLaw C m y = C * y ^ (-m) := by
  rw [targetPowerLaw_def, ite_eq_left hy]

/-- For nonpositive area `y ≤ 0`, `targetPowerLaw C m y = 0`. -/
@[simp, grind =]
theorem targetPowerLaw_of_nonpos {C m y : ℝ} (hy : y ≤ 0) :
    targetPowerLaw C m y = 0 := by
  rw [targetPowerLaw_def, ite_eq_right (not_lt.mpr hy)]

/-- For `C > 0` and `y > 0`, `targetPowerLaw C m y` is strictly positive. -/
theorem targetPowerLaw_pos {C y : ℝ} (hC : 0 < C) (hy : 0 < y) (m : ℝ) :
    0 < targetPowerLaw C m y := by
  rw [targetPowerLaw_of_pos hy]; positivity

/-- For `C > 0` and `m > 0`, `targetPowerLaw C m` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_targetPowerLaw {C m : ℝ} (hC : 0 < C) (hm : 0 < m) :
    StrictAntiOn (targetPowerLaw C m) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [targetPowerLaw_of_pos hy₁, targetPowerLaw_of_pos hy₂]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hy₁ hlt (neg_lt_zero.mpr hm)) hC

/-- Logarithmic form `log (targetPowerLaw C m y) = log C - m * log y` for `C, y > 0`. -/
theorem log_targetPowerLaw {C m y : ℝ} (hC : 0 < C) (hy : 0 < y) :
    Real.log (targetPowerLaw C m y) = Real.log C - m * Real.log y := by
  rw [targetPowerLaw_of_pos hy, Real.log_mul hC.ne' (Real.rpow_pos_of_pos hy (-m)).ne',
    Real.log_rpow hy]
  ring

/-- For `C > 0`, `0 < Real.log C` holds if and only if `1 < C`. -/
theorem log_const_pos_iff {C : ℝ} (hC : 0 < C) :
    0 < Real.log C ↔ 1 < C :=
  Real.log_pos_iff hC.le

/-- For `C > 0`, `0 ≤ Real.log C` holds if and only if `1 ≤ C`. -/
theorem log_const_nonneg_iff {C : ℝ} (hC : 0 < C) :
    0 ≤ Real.log C ↔ 1 ≤ C :=
  Real.log_nonneg_iff hC

/-- Witness with `C = 1 / 2 > 0` and `m = 7 / 4 > 0` where `¬ (0 < log C)`. -/
theorem counterexample_targetPowerLaw_log_const_not_pos :
    (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 7 / 4 ∧ ¬ (0 < Real.log (1 / 2 : ℝ)) ∧
      ∀ y > 0, Real.log (targetPowerLaw (1 / 2) (7 / 4) y) =
        Real.log (1 / 2) - (7 / 4) * Real.log y := by
  refine ⟨by norm_num, by norm_num, ?_, fun y hy ↦ log_targetPowerLaw (by norm_num) hy⟩
  rw [log_const_pos_iff (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num

/-! ### Section 4: Scale-Weighted Mixture and Normalized PDF (Eq. `\label{eq:f_alpha}`) -/

/-- Every `α : Convexity.StdSimplex ℝ (Fin K)` has at least one strictly positive weight. -/
theorem stdSimplex_exists_pos_weight {K : ℕ} (α : Convexity.StdSimplex ℝ (Fin K)) :
    ∃ i, 0 < α.weights i := by
  by_contra h
  push Not at h
  have hsum : ∑ i, α.weights i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ le_antisymm (h i) (α.weights_nonneg i)
  linarith [α.total_of_fintype]

/-- `voronoiMixtureDensity a b s α y` is nonnegative for `a, b > 0` and `s i > 0`. -/
theorem voronoiMixtureDensity_nonneg {K : ℕ} {a b : ℝ} {s : Fin K → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i)
    (α : Convexity.StdSimplex ℝ (Fin K)) (y : ℝ) :
    0 ≤ voronoiMixtureDensity a b s α y := by
  rw [voronoiMixtureDensity_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (div_nonneg (α.weights_nonneg i) (hs i).le) (scaledVoronoiGammaPDF_nonneg ha hb _ y)

/-- `voronoiMixtureDensity a b s α y` is strictly positive for `a, b, y > 0` and `s i > 0`. -/
theorem voronoiMixtureDensity_pos {K : ℕ} {a b : ℝ} {s : Fin K → ℝ} {y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i)
    (α : Convexity.StdSimplex ℝ (Fin K)) (hy : 0 < y) :
    0 < voronoiMixtureDensity a b s α y := by
  obtain ⟨i₀, hi₀⟩ := stdSimplex_exists_pos_weight α
  rw [voronoiMixtureDensity_def]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (div_nonneg (α.weights_nonneg i) (hs i).le)
    (scaledVoronoiGammaPDF_nonneg ha hb _ y))
    ⟨i₀, Finset.mem_univ i₀,
      mul_pos (div_pos hi₀ (hs i₀)) (scaledVoronoiGammaPDF_pos ha hb (hs i₀) hy)⟩

/-- `α ↦ voronoiMixtureDensity a b s α y` is continuous on `Convexity.StdSimplex ℝ (Fin K)`. -/
@[fun_prop]
theorem continuous_voronoiMixtureDensity_left {K : ℕ} (a b : ℝ) (s : Fin K → ℝ) (y : ℝ) :
    Continuous (fun α : Convexity.StdSimplex ℝ (Fin K) ↦ voronoiMixtureDensity a b s α y) := by
  simp_rw [voronoiMixtureDensity_def]
  exact continuous_finsetSum _ fun i _ ↦
    ((Convexity.StdSimplex.continuous_weights_apply ℝ i).div_const (s i)).mul continuous_const

/-- `voronoiMixtureDensity a b s α` is continuous on `(0, ∞)`. -/
theorem continuousOn_voronoiMixtureDensity_Ioi {K : ℕ} (a b : ℝ) (s : Fin K → ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) :
    ContinuousOn (voronoiMixtureDensity a b s α) (Set.Ioi 0) :=
  ContinuousOn.congr (f := fun y ↦ ∑ i : Fin K,
      (α.weights i / s i) * scaledVoronoiGammaPDF a b (s i) y)
    (continuousOn_finsetSum _ fun i _ ↦
      continuousOn_const.mul (continuousOn_scaledVoronoiGammaPDF_Ioi a b (s i)))
    (fun y _ ↦ voronoiMixtureDensity_def a b s α y)

/-- `voronoiMixtureDensity a b s α` is integrable on `(0, ∞)` when `a, b > 0` and `s i > 0`. -/
theorem integrableOn_voronoiMixtureDensity_Ioi {K : ℕ} {a b : ℝ} {s : Fin K → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i) (α : Convexity.StdSimplex ℝ (Fin K)) :
    MeasureTheory.IntegrableOn (voronoiMixtureDensity a b s α) (Set.Ioi 0) := by
  rw [show voronoiMixtureDensity a b s α =
      fun y ↦ ∑ i : Fin K, (α.weights i / s i) * scaledVoronoiGammaPDF a b (s i) y from
    funext fun y ↦ voronoiMixtureDensity_def a b s α y]
  exact MeasureTheory.integrable_finsetSum _ fun i _ ↦
    (integrableOn_scaledVoronoiGammaPDF_Ioi ha hb (hs i)).const_mul (α.weights i / s i)

/-- The integral of `voronoiMixtureDensity a b s α` on `(0, ∞)` is `∑ i, α.weights i / s i`. -/
theorem integral_voronoiMixtureDensity_Ioi {K : ℕ} {a b : ℝ} {s : Fin K → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i) (α : Convexity.StdSimplex ℝ (Fin K)) :
    ∫ y in Set.Ioi 0, voronoiMixtureDensity a b s α y = ∑ i, α.weights i / s i := by
  simp_rw [voronoiMixtureDensity_def]
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
    (integrableOn_scaledVoronoiGammaPDF_Ioi ha hb (hs i)).const_mul (α.weights i / s i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, integral_scaledVoronoiGammaPDF_Ioi ha hb (hs i), mul_one]

private theorem mul_voronoiMixtureDensity_eq {K : ℕ} (a b : ℝ) (s : Fin K → ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) :
    (fun y ↦ y * voronoiMixtureDensity a b s α y) =
      fun y ↦ ∑ i : Fin K, (α.weights i / s i) * (y * scaledVoronoiGammaPDF a b (s i) y) := by
  ext y
  simp only [voronoiMixtureDensity_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- First-moment integrability of `voronoiMixtureDensity` on `(0, ∞)`. -/
theorem integrableOn_mul_voronoiMixtureDensity_Ioi {K : ℕ} {a b : ℝ} {s : Fin K → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i) (α : Convexity.StdSimplex ℝ (Fin K)) :
    MeasureTheory.IntegrableOn (fun y ↦ y * voronoiMixtureDensity a b s α y) (Set.Ioi 0) := by
  rw [mul_voronoiMixtureDensity_eq]
  exact MeasureTheory.integrable_finsetSum _ fun i _ ↦
    (integrableOn_mul_scaledVoronoiGammaPDF_Ioi ha hb (hs i)).const_mul (α.weights i / s i)

/-- Total area moment `∫ y in (0, ∞), y * voronoiMixtureDensity a b s α y = a / b`. -/
theorem integral_mul_voronoiMixtureDensity_Ioi {K : ℕ} {a b : ℝ} {s : Fin K → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i) (α : Convexity.StdSimplex ℝ (Fin K)) :
    ∫ y in Set.Ioi 0, y * voronoiMixtureDensity a b s α y = a / b := by
  rw [mul_voronoiMixtureDensity_eq, MeasureTheory.integral_finsetSum _ fun i _ ↦
    (integrableOn_mul_scaledVoronoiGammaPDF_Ioi ha hb (hs i)).const_mul (α.weights i / s i)]
  have hterm : ∀ i : Fin K,
      ∫ y in Set.Ioi 0, (α.weights i / s i) * (y * scaledVoronoiGammaPDF a b (s i) y) =
        α.weights i * (a / b) := fun i ↦ by
    rw [MeasureTheory.integral_const_mul, expectation_scaledVoronoiGammaPDF ha hb (hs i)]
    field_simp [(hs i).ne']
  simp_rw [hterm, ← Finset.sum_mul, α.total_of_fintype, one_mul]

/-- When `a = b > 0`, the total area moment of `voronoiMixtureDensity a a s α` on `(0, ∞)`
is `1`. -/
theorem integral_mul_voronoiMixtureDensity_self_Ioi {K : ℕ} {a : ℝ} {s : Fin K → ℝ}
    (ha : 0 < a) (hs : ∀ i, 0 < s i) (α : Convexity.StdSimplex ℝ (Fin K)) :
    ∫ y in Set.Ioi 0, y * voronoiMixtureDensity a a s α y = 1 := by
  rw [integral_mul_voronoiMixtureDensity_Ioi ha ha hs α, div_self ha.ne']

/-- Total cell-count density `∑ i, α.weights i / s i` is strictly positive. -/
theorem sum_div_scales_pos {K : ℕ} {s : Fin K → ℝ} (hs : ∀ i, 0 < s i)
    (α : Convexity.StdSimplex ℝ (Fin K)) :
    0 < ∑ i : Fin K, α.weights i / s i := by
  obtain ⟨i₀, hi₀⟩ := stdSimplex_exists_pos_weight α
  exact Finset.sum_pos' (fun i _ ↦ div_nonneg (α.weights_nonneg i) (hs i).le)
    ⟨i₀, Finset.mem_univ i₀, div_pos hi₀ (hs i₀)⟩

/-- `normalizedVoronoiMixturePDF a b s α` is nonnegative everywhere. -/
theorem normalizedVoronoiMixturePDF_nonneg {K : ℕ} {a b : ℝ} {s : Fin K → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i)
    (α : Convexity.StdSimplex ℝ (Fin K)) (y : ℝ) :
    0 ≤ normalizedVoronoiMixturePDF a b s α y := by
  rw [normalizedVoronoiMixturePDF_def]
  exact div_nonneg (voronoiMixtureDensity_nonneg ha hb hs α y) (sum_div_scales_pos hs α).le

/-- `normalizedVoronoiMixturePDF a b s α` integrates to `1` over `(0, ∞)`. -/
theorem integral_normalizedVoronoiMixturePDF_Ioi {K : ℕ} {a b : ℝ} {s : Fin K → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i) (α : Convexity.StdSimplex ℝ (Fin K)) :
    ∫ y in Set.Ioi 0, normalizedVoronoiMixturePDF a b s α y = 1 := by
  rw [show normalizedVoronoiMixturePDF a b s α =
      fun y ↦ voronoiMixtureDensity a b s α y / ∑ i : Fin K, α.weights i / s i from
    funext fun y ↦ normalizedVoronoiMixturePDF_def a b s α y, MeasureTheory.integral_div,
    integral_voronoiMixtureDensity_Ioi ha hb hs α]
  exact div_self (sum_div_scales_pos hs α).ne'

/-! ### Section 5: Concrete Section 3 Parameter Properties -/

/-- Every entry of `example1Scales` is strictly positive. -/
theorem example1Scales_pos (i : Fin 4) : 0 < example1Scales i := by
  rw [example1Scales_def]; fin_cases i <;> norm_num

/-- Every entry of `example1Targets` is strictly positive. -/
theorem example1Targets_pos (l : Fin 9) : 0 < example1Targets l := by
  rw [example1Targets_def]; fin_cases l <;> norm_num

/-- Every entry of `example2Scales` is strictly positive. -/
theorem example2Scales_pos (i : Fin 5) : 0 < example2Scales i := by
  rw [example2Scales_def]; fin_cases i <;> norm_num

/-- Every entry of `example2Targets` is strictly positive. -/
theorem example2Targets_pos (l : Fin 11) : 0 < example2Targets l := by
  rw [example2Targets_def]; fin_cases l <;> norm_num

/-- `example1Scales` is strictly decreasing. -/
theorem strictAnti_example1Scales : StrictAnti example1Scales := by
  intro i j hij; rw [example1Scales_def]
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- `example1Targets` is strictly increasing. -/
theorem strictMono_example1Targets : StrictMono example1Targets := by
  intro i j hij; rw [example1Targets_def]
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- `example2Scales` is strictly decreasing. -/
theorem strictAnti_example2Scales : StrictAnti example2Scales := by
  intro i j hij; rw [example2Scales_def]
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- `example2Targets` is strictly increasing. -/
theorem strictMono_example2Targets : StrictMono example2Targets := by
  intro i j hij; rw [example2Targets_def]
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- The first four entries of `example2Scales` coincide with `example1Scales`. -/
@[simp, grind =]
theorem example2Scales_castSucc (i : Fin 4) :
    example2Scales i.castSucc = example1Scales i := by
  rw [example2Scales_def, example1Scales_def]; fin_cases i <;> rfl

end Papers.arxiv_2508_06630
