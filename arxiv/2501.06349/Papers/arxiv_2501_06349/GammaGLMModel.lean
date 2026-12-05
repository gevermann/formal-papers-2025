module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Gagnon,
   "Simple proof of robustness for Bayesian heavy-tailed linear regression models",
   arXiv:2501.06349, https://arxiv.org/abs/2501.06349.
   Original paper copyright (c) 2025 Philippe Gagnon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gamma

import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Heavy-Tailed Gamma GLM Error Density and Asymptotics

Formalization of the heavy-tailed gamma generalized linear model (GLM) error density
$f_{\nu,c}$, its normalization, its tail-ratio limits, and its scale-family unimodality from
Philippe Gagnon, *Simple proof of robustness for Bayesian heavy-tailed linear regression models*
(`Simple_proof_robustness_linear_regression.tex`).

## Main declarations

- **Heavy-tailed gamma GLM density (`eq:proposed`)**:
  `ProbabilityTheory.gammaGLMZr`, `ProbabilityTheory.gammaGLMZl`,
  `ProbabilityTheory.gammaGLMMid`, `ProbabilityTheory.gammaGLMMid_eq_gammaPDFReal`,
  `ProbabilityTheory.gammaGLMLambdaR`, `ProbabilityTheory.gammaGLMLambdaL`,
  `ProbabilityTheory.gammaGLMRight`, `ProbabilityTheory.gammaGLMLeft`,
  `ProbabilityTheory.gammaGLMPDF`, `ProbabilityTheory.gammaGLMPDF_pos`,
  `ProbabilityTheory.gammaGLMPDF_nonneg`, `ProbabilityTheory.measurable_gammaGLMPDF`,
  `ProbabilityTheory.continuousOn_gammaGLMPDF`, `ProbabilityTheory.integrable_gammaGLMPDF`,
  `ProbabilityTheory.integral_gammaGLMPDF_eq_one`.
- **Tail-ratio limits (`prop:limit_PDFGLM`)**:
  `ProbabilityTheory.tendsto_gammaGLMPDF_ratio_atTop`,
  `ProbabilityTheory.tendsto_gammaGLMPDF_ratio_nhdsGT`.
- **Unimodality and uniform upper bound (`lemma:1GLM`)**:
  `ProbabilityTheory.strictMonoOn_gammaGLMPDF_scale`,
  `ProbabilityTheory.strictMonoOn_gammaGLMPDF_scale_Ioc`,
  `ProbabilityTheory.strictAntiOn_gammaGLMPDF_scale`,
  `ProbabilityTheory.strictAntiOn_gammaGLMPDF_scale_Ici`,
  `ProbabilityTheory.gammaGLMPDF_scale_at_self`,
  `ProbabilityTheory.gammaGLMPDF_scale_le`.

## Source correspondence

- Appendix C.1, equation `\label{eq:proposed}`:
  `ProbabilityTheory.gammaGLMZr`, `ProbabilityTheory.gammaGLMZl`,
  `ProbabilityTheory.gammaGLMMid`, `ProbabilityTheory.gammaGLMLambdaR`,
  `ProbabilityTheory.gammaGLMLambdaL`, `ProbabilityTheory.gammaGLMRight`,
  `ProbabilityTheory.gammaGLMLeft`, `ProbabilityTheory.gammaGLMPDF`,
  `ProbabilityTheory.integral_gammaGLMPDF_eq_one`.
- Appendix C.2, Proposition 6 (`\label{prop:limit_PDFGLM}`):
  `ProbabilityTheory.tendsto_gammaGLMPDF_ratio_atTop`,
  `ProbabilityTheory.tendsto_gammaGLMPDF_ratio_nhdsGT`.
- Appendix C.3, Lemma 4 (`\label{lemma:1GLM}`):
  `ProbabilityTheory.strictMonoOn_gammaGLMPDF_scale`,
  `ProbabilityTheory.strictAntiOn_gammaGLMPDF_scale`,
  `ProbabilityTheory.gammaGLMPDF_scale_at_self`,
  `ProbabilityTheory.gammaGLMPDF_scale_le`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2501_06349

/-! ### Definitions of the heavy-tailed gamma GLM error density -/

/-- Upper splice threshold `z_r = 1 + c / √ν` of the heavy-tailed gamma GLM error density. -/
def gammaGLMZr (ν c : ℝ) : ℝ :=
  1 + c / Real.sqrt ν

/-- Lower splice threshold `z_l` of the heavy-tailed gamma GLM error density: `0` when `ν ≤ 1`,
and `max 0 (1 - c / √ν)` when `ν > 1`. -/
def gammaGLMZl (ν c : ℝ) : ℝ :=
  if ν ≤ 1 then 0 else max 0 (1 - c / Real.sqrt ν)

/-- Central gamma density piece `f_{mid}(z) = exp(-ν z) * z ^ (ν - 1) * ν ^ ν / Γ(ν)` of the
heavy-tailed gamma GLM error density. -/
def gammaGLMMid (ν z : ℝ) : ℝ :=
  Real.exp (-ν * z) * z ^ (ν - 1) * ν ^ ν / Real.Gamma ν

/-- Right log-Pareto tail exponent `λ_r` matching the integral mass of the gamma distribution of
shape `ν` and rate `ν` on `(z_r, ∞)`. -/
def gammaGLMLambdaR (ν c : ℝ) : ℝ :=
  1 + gammaGLMMid ν (gammaGLMZr ν c) * Real.log (gammaGLMZr ν c) * gammaGLMZr ν c /
    (gammaMeasure ν ν).real (Set.Ioi (gammaGLMZr ν c))

/-- Left log-Pareto tail exponent `λ_l` matching the integral mass of the gamma distribution of
shape `ν` and rate `ν` on `(0, z_l)`. -/
def gammaGLMLambdaL (ν c : ℝ) : ℝ :=
  1 + gammaGLMMid ν (gammaGLMZl ν c) * Real.log (1 / gammaGLMZl ν c) * gammaGLMZl ν c /
    (gammaMeasure ν ν).real (Set.Iio (gammaGLMZl ν c))

/-- Right log-Pareto tail `f_{right}(z)` of the heavy-tailed gamma GLM error density. -/
def gammaGLMRight (ν c z : ℝ) : ℝ :=
  gammaGLMMid ν (gammaGLMZr ν c) * (gammaGLMZr ν c / z) *
    (Real.log (gammaGLMZr ν c) / Real.log z) ^ gammaGLMLambdaR ν c

/-- Left log-Pareto tail `f_{left}(z)` of the heavy-tailed gamma GLM error density. -/
def gammaGLMLeft (ν c z : ℝ) : ℝ :=
  gammaGLMMid ν (gammaGLMZl ν c) * (gammaGLMZl ν c / z) *
    (Real.log (1 / gammaGLMZl ν c) / Real.log (1 / z)) ^ gammaGLMLambdaL ν c

/-- Heavy-tailed gamma GLM error density `f_{ν,c}` supported on `(0, ∞)`. -/
def gammaGLMPDF (ν c z : ℝ) : ℝ :=
  if z ≤ 0 then 0
  else if z < gammaGLMZl ν c then gammaGLMLeft ν c z
  else if z ≤ gammaGLMZr ν c then gammaGLMMid ν z
  else gammaGLMRight ν c z

/-! ### Defining equations and branch evaluation lemmas -/

/-- Unfolding identity for `ProbabilityTheory.gammaGLMZr`. -/
theorem gammaGLMZr_def (ν c : ℝ) : gammaGLMZr ν c = 1 + c / Real.sqrt ν := rfl

/-- Unfolding identity for `ProbabilityTheory.gammaGLMZl`. -/
theorem gammaGLMZl_def (ν c : ℝ) :
    gammaGLMZl ν c = if ν ≤ 1 then 0 else max 0 (1 - c / Real.sqrt ν) := rfl

/-- Unfolding identity for `ProbabilityTheory.gammaGLMMid`. -/
theorem gammaGLMMid_def (ν z : ℝ) :
    gammaGLMMid ν z = Real.exp (-ν * z) * z ^ (ν - 1) * ν ^ ν / Real.Gamma ν := rfl

/-- For `0 < z`, `ProbabilityTheory.gammaGLMMid ν z` coincides with Mathlib's
`gammaPDFReal ν ν z`. -/
theorem gammaGLMMid_eq_gammaPDFReal {ν z : ℝ} (hz : 0 < z) :
    gammaGLMMid ν z = gammaPDFReal ν ν z := by
  rw [gammaGLMMid_def, gammaPDFReal, ite_eq_left hz.le, neg_mul]
  ring

/-- Unfolding identity for `ProbabilityTheory.gammaGLMLambdaR`. -/
theorem gammaGLMLambdaR_def (ν c : ℝ) :
    gammaGLMLambdaR ν c =
      1 + gammaGLMMid ν (gammaGLMZr ν c) * Real.log (gammaGLMZr ν c) * gammaGLMZr ν c /
        (gammaMeasure ν ν).real (Set.Ioi (gammaGLMZr ν c)) := rfl

/-- Unfolding identity for `ProbabilityTheory.gammaGLMLambdaL`. -/
theorem gammaGLMLambdaL_def (ν c : ℝ) :
    gammaGLMLambdaL ν c =
      1 + gammaGLMMid ν (gammaGLMZl ν c) * Real.log (1 / gammaGLMZl ν c) * gammaGLMZl ν c /
        (gammaMeasure ν ν).real (Set.Iio (gammaGLMZl ν c)) := rfl

/-- Unfolding identity for `ProbabilityTheory.gammaGLMRight`. -/
theorem gammaGLMRight_def (ν c z : ℝ) :
    gammaGLMRight ν c z =
      gammaGLMMid ν (gammaGLMZr ν c) * (gammaGLMZr ν c / z) *
        (Real.log (gammaGLMZr ν c) / Real.log z) ^ gammaGLMLambdaR ν c := rfl

/-- Unfolding identity for `ProbabilityTheory.gammaGLMLeft`. -/
theorem gammaGLMLeft_def (ν c z : ℝ) :
    gammaGLMLeft ν c z =
      gammaGLMMid ν (gammaGLMZl ν c) * (gammaGLMZl ν c / z) *
        (Real.log (1 / gammaGLMZl ν c) / Real.log (1 / z)) ^ gammaGLMLambdaL ν c := rfl

/-- Unfolding identity for `ProbabilityTheory.gammaGLMPDF`. -/
theorem gammaGLMPDF_def (ν c z : ℝ) :
    gammaGLMPDF ν c z =
      if z ≤ 0 then 0
      else if z < gammaGLMZl ν c then gammaGLMLeft ν c z
      else if z ≤ gammaGLMZr ν c then gammaGLMMid ν z
      else gammaGLMRight ν c z := rfl

/-- On the nonpositive half-line `z ≤ 0`, `ProbabilityTheory.gammaGLMPDF` vanishes. -/
@[simp]
theorem gammaGLMPDF_of_nonpos {ν c z : ℝ} (hz : z ≤ 0) : gammaGLMPDF ν c z = 0 := by
  rw [gammaGLMPDF_def, ite_eq_left hz]

/-- On `0 < z < z_l`, `ProbabilityTheory.gammaGLMPDF` evaluates to `gammaGLMLeft`. -/
@[simp]
theorem gammaGLMPDF_of_lt_zl {ν c z : ℝ} (hz0 : 0 < z) (hzl : z < gammaGLMZl ν c) :
    gammaGLMPDF ν c z = gammaGLMLeft ν c z := by
  rw [gammaGLMPDF_def, ite_eq_right (not_le.mpr hz0), ite_eq_left hzl]

/-- On `0 < z` with `z_l ≤ z ≤ z_r`, `ProbabilityTheory.gammaGLMPDF` evaluates to
`gammaGLMMid`. -/
@[simp]
theorem gammaGLMPDF_of_mem_Icc {ν c z : ℝ} (hz0 : 0 < z) (hzl : gammaGLMZl ν c ≤ z)
    (hzr : z ≤ gammaGLMZr ν c) : gammaGLMPDF ν c z = gammaGLMMid ν z := by
  rw [gammaGLMPDF_def, ite_eq_right (not_le.mpr hz0), ite_eq_right (not_lt.mpr hzl),
    ite_eq_left hzr]

/-- On `0 < z` with `z_l ≤ z` and `z_r < z`, `ProbabilityTheory.gammaGLMPDF` evaluates to
`gammaGLMRight`. -/
@[simp]
theorem gammaGLMPDF_of_zr_lt {ν c z : ℝ} (hz0 : 0 < z) (hzl : gammaGLMZl ν c ≤ z)
    (hzr : gammaGLMZr ν c < z) : gammaGLMPDF ν c z = gammaGLMRight ν c z := by
  rw [gammaGLMPDF_def, ite_eq_right (not_le.mpr hz0), ite_eq_right (not_lt.mpr hzl),
    ite_eq_right (not_le.mpr hzr)]

/-! ### Parameter bounds and tail-exponent properties -/

/-- The lower splice threshold is always nonnegative. -/
theorem gammaGLMZl_nonneg (ν c : ℝ) : 0 ≤ gammaGLMZl ν c := by
  rw [gammaGLMZl_def]
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

/-- For `c ≥ 0`, the lower splice threshold is at most `1`. -/
theorem gammaGLMZl_le_one {ν c : ℝ} (hc : 0 ≤ c) : gammaGLMZl ν c ≤ 1 := by
  rw [gammaGLMZl_def]
  split_ifs
  · exact zero_le_one
  · exact max_le zero_le_one (sub_le_self _ (div_nonneg hc (Real.sqrt_nonneg _)))

/-- For `c ≥ 0`, the upper splice threshold is at least `1`. -/
theorem one_le_gammaGLMZr {ν c : ℝ} (hc : 0 ≤ c) : 1 ≤ gammaGLMZr ν c := by
  rw [gammaGLMZr_def]
  exact le_add_of_nonneg_right (div_nonneg hc (Real.sqrt_nonneg _))

/-- On `z_r < z` with `c ≥ 0`, `ProbabilityTheory.gammaGLMPDF` evaluates to `gammaGLMRight`. -/
theorem gammaGLMPDF_of_zr_lt_of_nonneg {ν c z : ℝ} (hc : 0 ≤ c) (hzr : gammaGLMZr ν c < z) :
    gammaGLMPDF ν c z = gammaGLMRight ν c z := by
  have hz1 : 1 < z := lt_of_le_of_lt (one_le_gammaGLMZr hc) hzr
  exact gammaGLMPDF_of_zr_lt (zero_lt_one.trans hz1) ((gammaGLMZl_le_one hc).trans hz1.le) hzr

/-- For `ν > 0` and `c > 0`, the upper splice threshold satisfies `1 < z_r`. -/
theorem one_lt_gammaGLMZr {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) : 1 < gammaGLMZr ν c := by
  rw [gammaGLMZr_def]
  exact lt_add_of_pos_right 1 (div_pos hc (Real.sqrt_pos.mpr hν))

/-- For `ν > 0` and `z > 0`, the central density piece `gammaGLMMid ν z` is strictly positive. -/
theorem gammaGLMMid_pos {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z) : 0 < gammaGLMMid ν z := by
  rw [gammaGLMMid_def]
  exact div_pos
    (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hz _)) (Real.rpow_pos_of_pos hν _))
    (Real.Gamma_pos_of_pos hν)

/-- For `ν > 0`, the upper tail probability `(gammaMeasure ν ν).real (Set.Ioi (gammaGLMZr ν c))`
is strictly positive. -/
theorem measureReal_Ioi_gammaGLMZr_pos {ν c : ℝ} (hν : 0 < ν) :
    0 < (gammaMeasure ν ν).real (Set.Ioi (gammaGLMZr ν c)) := by
  rw [TauCeti.Probability.measureReal_Ioi_gammaMeasure hν hν]
  exact sub_pos.mpr (TauCeti.regularizedGamma_lt_one ν _)

/-- For `ν > 0` and `c > 0`, the right tail exponent satisfies `1 < λ_r`. -/
theorem one_lt_gammaGLMLambdaR {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) : 1 < gammaGLMLambdaR ν c := by
  have hzr : 1 < gammaGLMZr ν c := one_lt_gammaGLMZr hν hc
  have hmid : 0 < gammaGLMMid ν (gammaGLMZr ν c) := gammaGLMMid_pos hν (zero_lt_one.trans hzr)
  have hlog : 0 < Real.log (gammaGLMZr ν c) := Real.log_pos hzr
  have htail : 0 < (gammaMeasure ν ν).real (Set.Ioi (gammaGLMZr ν c)) :=
    measureReal_Ioi_gammaGLMZr_pos hν
  rw [gammaGLMLambdaR_def]
  exact lt_add_of_pos_right 1
    (div_pos (mul_pos (mul_pos hmid hlog) (zero_lt_one.trans hzr)) htail)

/-- For `ν > 1` and `c < √ν`, the lower splice threshold satisfies `0 < z_l`. -/
theorem gammaGLMZl_pos {ν c : ℝ} (hν : 1 < ν) (hc : c < Real.sqrt ν) : 0 < gammaGLMZl ν c := by
  have hsqrt : 0 < Real.sqrt ν := Real.sqrt_pos.mpr (zero_lt_one.trans hν)
  rw [gammaGLMZl_def, ite_eq_right (not_le.mpr hν)]
  exact lt_max_of_lt_right (sub_pos.mpr ((div_lt_one hsqrt).mpr hc))

/-- For `c > 0`, the lower splice threshold satisfies `z_l < 1`. -/
theorem gammaGLMZl_lt_one {ν c : ℝ} (hc : 0 < c) : gammaGLMZl ν c < 1 := by
  rw [gammaGLMZl_def]
  split_ifs with hν
  · exact zero_lt_one
  · have hsqrt : 0 < Real.sqrt ν := Real.sqrt_pos.mpr (zero_lt_one.trans (not_le.mp hν))
    exact max_lt zero_lt_one (sub_lt_self 1 (div_pos hc hsqrt))

/-- When `1 < ν` and `c ≤ √ν`, `gammaGLMZl ν c = 1 - c / √ν`. -/
theorem gammaGLMZl_eq_one_sub {ν c : ℝ} (hν : 1 < ν) (hc : c ≤ Real.sqrt ν) :
    gammaGLMZl ν c = 1 - c / Real.sqrt ν := by
  have hsqrt : 0 < Real.sqrt ν := Real.sqrt_pos.mpr (zero_lt_one.trans hν)
  rw [gammaGLMZl_def, ite_eq_right (not_le.mpr hν),
    max_eq_right (sub_nonneg.mpr ((div_le_one hsqrt).mpr hc))]

/-- For `ν > 1` and `c < √ν`, the lower tail probability `(gammaMeasure ν ν).real (Set.Iio z_l)` is
strictly positive. -/
theorem measureReal_Iio_gammaGLMZl_pos {ν c : ℝ} (hν : 1 < ν) (hc : c < Real.sqrt ν) :
    0 < (gammaMeasure ν ν).real (Set.Iio (gammaGLMZl ν c)) := by
  have hν0 : 0 < ν := zero_lt_one.trans hν
  have hzl : 0 < gammaGLMZl ν c := gammaGLMZl_pos hν hc
  rw [measureReal_congr Iio_ae_eq_Iic, TauCeti.Probability.measureReal_Iic_gammaMeasure hν0 hν0]
  exact TauCeti.regularizedGamma_pos hν0 (mul_pos hν0 hzl)

/-- Alternative sign form of the left tail exponent:
`λ_l = 1 - f_{mid}(z_l) * log(z_l) * z_l / P(Z_ν < z_l)`. -/
theorem gammaGLMLambdaL_eq_sub (ν c : ℝ) :
    gammaGLMLambdaL ν c =
      1 - gammaGLMMid ν (gammaGLMZl ν c) * Real.log (gammaGLMZl ν c) * gammaGLMZl ν c /
        (gammaMeasure ν ν).real (Set.Iio (gammaGLMZl ν c)) := by
  rw [gammaGLMLambdaL_def, one_div, Real.log_inv]
  ring

/-- For `ν > 1` and `0 < c < √ν`, the left tail exponent satisfies `1 < λ_l`. -/
theorem one_lt_gammaGLMLambdaL {ν c : ℝ} (hν : 1 < ν) (hc0 : 0 < c) (hc : c < Real.sqrt ν) :
    1 < gammaGLMLambdaL ν c := by
  have hν0 : 0 < ν := zero_lt_one.trans hν
  have hzl_pos : 0 < gammaGLMZl ν c := gammaGLMZl_pos hν hc
  have hzl_lt : gammaGLMZl ν c < 1 := gammaGLMZl_lt_one hc0
  have hmid : 0 < gammaGLMMid ν (gammaGLMZl ν c) := gammaGLMMid_pos hν0 hzl_pos
  have hlog : 0 < Real.log (1 / gammaGLMZl ν c) := Real.log_pos ((one_lt_div hzl_pos).mpr hzl_lt)
  have htail : 0 < (gammaMeasure ν ν).real (Set.Iio (gammaGLMZl ν c)) :=
    measureReal_Iio_gammaGLMZl_pos hν hc
  rw [gammaGLMLambdaL_def]
  exact lt_add_of_pos_right 1 (div_pos (mul_pos (mul_pos hmid hlog) hzl_pos) htail)

private lemma params_of_gammaGLMZl_pos {ν c : ℝ} (hzl_pos : 0 < gammaGLMZl ν c) :
    1 < ν ∧ c < Real.sqrt ν := by
  have hnot : ¬ ν ≤ 1 := by
    intro hle
    rw [gammaGLMZl_def, ite_eq_left hle] at hzl_pos
    exact lt_irrefl 0 hzl_pos
  have hν1 : 1 < ν := not_le.mp hnot
  have hsqrt : 0 < Real.sqrt ν := Real.sqrt_pos.mpr (zero_lt_one.trans hν1)
  rw [gammaGLMZl_def, ite_eq_right hnot] at hzl_pos
  have hsub : 0 < 1 - c / Real.sqrt ν := by
    by_contra hle
    rw [max_eq_left (not_lt.mp hle)] at hzl_pos
    exact lt_irrefl 0 hzl_pos
  exact ⟨hν1, (div_lt_one hsqrt).mp (sub_pos.mp hsub)⟩

/-! ### Positivity, measurability, continuity, and normalization -/

/-- For `ν > 0`, `c > 0`, and `z > 0`, `ProbabilityTheory.gammaGLMPDF ν c z` is strictly
positive. -/
theorem gammaGLMPDF_pos {ν c z : ℝ} (hν : 0 < ν) (hc : 0 < c) (hz : 0 < z) :
    0 < gammaGLMPDF ν c z := by
  by_cases hzl : z < gammaGLMZl ν c
  · obtain ⟨hν1, hcsqrt⟩ := params_of_gammaGLMZl_pos (hz.trans hzl)
    have hzl_pos : 0 < gammaGLMZl ν c := gammaGLMZl_pos hν1 hcsqrt
    have hzl_lt : gammaGLMZl ν c < 1 := gammaGLMZl_lt_one hc
    have hz1 : z < 1 := hzl.trans hzl_lt
    have hlog_zl : 0 < Real.log (1 / gammaGLMZl ν c) :=
      Real.log_pos ((one_lt_div hzl_pos).mpr hzl_lt)
    have hlog_z : 0 < Real.log (1 / z) := Real.log_pos ((one_lt_div hz).mpr hz1)
    rw [gammaGLMPDF_of_lt_zl hz hzl, gammaGLMLeft_def]
    exact mul_pos (mul_pos (gammaGLMMid_pos hν hzl_pos) (div_pos hzl_pos hz))
      (Real.rpow_pos_of_pos (div_pos hlog_zl hlog_z) _)
  · have hzl_le : gammaGLMZl ν c ≤ z := not_lt.mp hzl
    by_cases hzr : z ≤ gammaGLMZr ν c
    · rw [gammaGLMPDF_of_mem_Icc hz hzl_le hzr]
      exact gammaGLMMid_pos hν hz
    · have hzr_lt : gammaGLMZr ν c < z := not_le.mp hzr
      have hzr_gt1 : 1 < gammaGLMZr ν c := one_lt_gammaGLMZr hν hc
      have hlog_zr : 0 < Real.log (gammaGLMZr ν c) := Real.log_pos hzr_gt1
      have hlog_z : 0 < Real.log z := Real.log_pos (hzr_gt1.trans hzr_lt)
      rw [gammaGLMPDF_of_zr_lt hz hzl_le hzr_lt, gammaGLMRight_def]
      exact mul_pos
        (mul_pos (gammaGLMMid_pos hν (zero_lt_one.trans hzr_gt1))
          (div_pos (zero_lt_one.trans hzr_gt1) hz))
        (Real.rpow_pos_of_pos (div_pos hlog_zr hlog_z) _)

/-- For `ν > 0` and `c > 0`, `ProbabilityTheory.gammaGLMPDF ν c z` is nonnegative everywhere. -/
theorem gammaGLMPDF_nonneg {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) (z : ℝ) :
    0 ≤ gammaGLMPDF ν c z := by
  rcases le_or_gt z 0 with hz | hz
  · rw [gammaGLMPDF_of_nonpos hz]
  · exact (gammaGLMPDF_pos hν hc hz).le

/-- `ProbabilityTheory.gammaGLMPDF ν c` is measurable for all `ν, c : ℝ`. -/
@[fun_prop]
theorem measurable_gammaGLMPDF (ν c : ℝ) : Measurable (gammaGLMPDF ν c) := by
  have hmid : Measurable (gammaGLMMid ν) := by
    simp only [funext (gammaGLMMid_def ν)]
    fun_prop
  have hleft : Measurable (gammaGLMLeft ν c) := by
    simp only [funext (gammaGLMLeft_def ν c)]
    fun_prop
  have hright : Measurable (gammaGLMRight ν c) := by
    simp only [funext (gammaGLMRight_def ν c)]
    fun_prop
  simp only [funext (gammaGLMPDF_def ν c)]
  exact Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iio hleft
      (Measurable.ite measurableSet_Iic hmid hright))

private lemma continuousAt_gammaGLMMid {ν z : ℝ} (hz : 0 < z) :
    ContinuousAt (gammaGLMMid ν) z := by
  have hfun : gammaGLMMid ν = fun t : ℝ ↦ Real.exp (-ν * t) * t ^ (ν - 1) * ν ^ ν / Real.Gamma ν :=
    funext (gammaGLMMid_def ν)
  rw [hfun]
  exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
    (continuousAt_id.rpow_const (Or.inl hz.ne'))).mul continuousAt_const).div_const _

private lemma continuousAt_gammaGLMRight {ν c z : ℝ} (hν : 0 < ν) (hc : 0 < c) (hz : 1 < z) :
    ContinuousAt (gammaGLMRight ν c) z := by
  have hzr : 1 < gammaGLMZr ν c := one_lt_gammaGLMZr hν hc
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hlogzr : 0 < Real.log (gammaGLMZr ν c) := Real.log_pos hzr
  have hfun : gammaGLMRight ν c = fun t : ℝ ↦ gammaGLMMid ν (gammaGLMZr ν c) *
      (gammaGLMZr ν c / t) * (Real.log (gammaGLMZr ν c) / Real.log t) ^ gammaGLMLambdaR ν c :=
    funext (gammaGLMRight_def ν c)
  rw [hfun]
  refine (continuousAt_const.mul (continuousAt_const.div continuousAt_id
    (zero_lt_one.trans hz).ne')).mul ?_
  refine ContinuousAt.rpow_const
    (continuousAt_const.div (Real.continuousAt_log (zero_lt_one.trans hz).ne') hlogz.ne') ?_
  exact Or.inl (div_pos hlogzr hlogz).ne'

private lemma continuousAt_gammaGLMLeft {ν c z : ℝ} (hν : 1 < ν) (hc0 : 0 < c)
    (hc : c < Real.sqrt ν) (hz0 : 0 < z) (hz1 : z < 1) :
    ContinuousAt (gammaGLMLeft ν c) z := by
  have hzl_pos : 0 < gammaGLMZl ν c := gammaGLMZl_pos hν hc
  have hzl_lt : gammaGLMZl ν c < 1 := gammaGLMZl_lt_one hc0
  have hlog_zl : 0 < Real.log (1 / gammaGLMZl ν c) :=
    Real.log_pos ((one_lt_div hzl_pos).mpr hzl_lt)
  have hlog_z : 0 < Real.log (1 / z) := Real.log_pos ((one_lt_div hz0).mpr hz1)
  have hfun : gammaGLMLeft ν c = fun t : ℝ ↦ gammaGLMMid ν (gammaGLMZl ν c) *
      (gammaGLMZl ν c / t) *
        (Real.log (1 / gammaGLMZl ν c) / Real.log (1 / t)) ^ gammaGLMLambdaL ν c :=
    funext (gammaGLMLeft_def ν c)
  rw [hfun]
  refine (continuousAt_const.mul (continuousAt_const.div continuousAt_id hz0.ne')).mul ?_
  refine ContinuousAt.rpow_const (continuousAt_const.div ?_ hlog_z.ne') ?_
  · exact (Real.continuousAt_log (one_div_pos.mpr hz0).ne').comp
      (continuousAt_const.div continuousAt_id hz0.ne')
  · exact Or.inl (div_pos hlog_zl hlog_z).ne'

private lemma gammaGLMRight_at_zr {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    gammaGLMRight ν c (gammaGLMZr ν c) = gammaGLMMid ν (gammaGLMZr ν c) := by
  have hzr : 1 < gammaGLMZr ν c := one_lt_gammaGLMZr hν hc
  have hzr0 : gammaGLMZr ν c ≠ 0 := (zero_lt_one.trans hzr).ne'
  have hlog : Real.log (gammaGLMZr ν c) ≠ 0 := (Real.log_pos hzr).ne'
  rw [gammaGLMRight_def, div_self hzr0, div_self hlog, Real.one_rpow, mul_one, mul_one]

private lemma gammaGLMLeft_at_zl {ν c : ℝ} (hν : 1 < ν) (hc0 : 0 < c) (hc : c < Real.sqrt ν) :
    gammaGLMLeft ν c (gammaGLMZl ν c) = gammaGLMMid ν (gammaGLMZl ν c) := by
  have hzl_pos : 0 < gammaGLMZl ν c := gammaGLMZl_pos hν hc
  have hzl_lt : gammaGLMZl ν c < 1 := gammaGLMZl_lt_one hc0
  have hlog : Real.log (1 / gammaGLMZl ν c) ≠ 0 :=
    (Real.log_pos ((one_lt_div hzl_pos).mpr hzl_lt)).ne'
  rw [gammaGLMLeft_def, div_self hzl_pos.ne', div_self hlog, Real.one_rpow, mul_one, mul_one]

private lemma continuousAt_ite_of_eq {p : ℝ → Prop} [DecidablePred p] {g h : ℝ → ℝ} {a : ℝ}
    (hg : ContinuousAt g a) (hh : ContinuousAt h a) (heq : g a = h a) :
    ContinuousAt (fun x ↦ if p x then g x else h x) a := by
  have hval : (if p a then g a else h a) = h a := by split_ifs <;> simp [heq]
  rw [ContinuousAt, hval, Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hg₁⟩ := Metric.tendsto_nhds_nhds.mp hg.tendsto ε hε
  obtain ⟨δ₂, hδ₂, hh₂⟩ := Metric.tendsto_nhds_nhds.mp hh.tendsto ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
  split_ifs
  · simpa [heq] using hg₁ (lt_of_lt_of_le hx (min_le_left _ _))
  · exact hh₂ (lt_of_lt_of_le hx (min_le_right _ _))

/-- For `ν > 0` and `c > 0`, `ProbabilityTheory.gammaGLMPDF ν c` is continuous on `(0, ∞)`. -/
theorem continuousOn_gammaGLMPDF {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    ContinuousOn (gammaGLMPDF ν c) (Set.Ioi 0) := by
  intro z (hz0 : 0 < z)
  refine ContinuousAt.continuousWithinAt ?_
  have hzr : 1 < gammaGLMZr ν c := one_lt_gammaGLMZr hν hc
  by_cases hzl : z < gammaGLMZl ν c
  · obtain ⟨hν1, hcsqrt⟩ := params_of_gammaGLMZl_pos (hz0.trans hzl)
    have heq : gammaGLMPDF ν c =ᶠ[𝓝 z] gammaGLMLeft ν c := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hz0, hzl⟩] with t ht
      exact gammaGLMPDF_of_lt_zl ht.1 ht.2
    exact (continuousAt_gammaGLMLeft hν1 hc hcsqrt hz0
      (hzl.trans (gammaGLMZl_lt_one hc))).congr_of_eventuallyEq heq
  · have hzl_le : gammaGLMZl ν c ≤ z := not_lt.mp hzl
    rcases eq_or_lt_of_le hzl_le with rfl | hzl_lt
    · obtain ⟨hν1, hcsqrt⟩ := params_of_gammaGLMZl_pos hz0
      have heq : gammaGLMPDF ν c =ᶠ[𝓝 (gammaGLMZl ν c)]
          fun t ↦ if t < gammaGLMZl ν c then gammaGLMLeft ν c t else gammaGLMMid ν t := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hz0, (gammaGLMZl_lt_one hc).trans hzr⟩] with t ht
        by_cases htzl : t < gammaGLMZl ν c
        · rw [gammaGLMPDF_of_lt_zl ht.1 htzl, ite_eq_left htzl]
        · rw [gammaGLMPDF_of_mem_Icc ht.1 (not_lt.mp htzl) ht.2.le, ite_eq_right htzl]
      exact (continuousAt_ite_of_eq
        (continuousAt_gammaGLMLeft hν1 hc hcsqrt hz0 (gammaGLMZl_lt_one hc))
        (continuousAt_gammaGLMMid hz0)
        (gammaGLMLeft_at_zl hν1 hc hcsqrt)).congr_of_eventuallyEq heq
    · by_cases hzr_lt : z < gammaGLMZr ν c
      · have heq : gammaGLMPDF ν c =ᶠ[𝓝 z] gammaGLMMid ν := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hzl_lt, hzr_lt⟩] with t ht
          exact gammaGLMPDF_of_mem_Icc ((gammaGLMZl_nonneg ν c).trans_lt ht.1) ht.1.le ht.2.le
        exact (continuousAt_gammaGLMMid hz0).congr_of_eventuallyEq heq
      · rcases eq_or_lt_of_le (not_lt.mp hzr_lt) with rfl | hzr_gt
        · have heq : gammaGLMPDF ν c =ᶠ[𝓝 (gammaGLMZr ν c)]
              fun t ↦ if t ≤ gammaGLMZr ν c then gammaGLMMid ν t else gammaGLMRight ν c t := by
            have hzmem : gammaGLMZr ν c ∈ Set.Ioi (gammaGLMZl ν c) := hzl_lt
            filter_upwards [isOpen_Ioi.mem_nhds hzmem] with t (ht : gammaGLMZl ν c < t)
            have ht0 : 0 < t := (gammaGLMZl_nonneg ν c).trans_lt ht
            by_cases htzr : t ≤ gammaGLMZr ν c
            · rw [gammaGLMPDF_of_mem_Icc ht0 ht.le htzr, ite_eq_left htzr]
            · rw [gammaGLMPDF_of_zr_lt ht0 ht.le (not_le.mp htzr), ite_eq_right htzr]
          exact (continuousAt_ite_of_eq (continuousAt_gammaGLMMid hz0)
            (continuousAt_gammaGLMRight hν hc hzr)
            (gammaGLMRight_at_zr hν hc).symm).congr_of_eventuallyEq heq
        · have heq : gammaGLMPDF ν c =ᶠ[𝓝 z] gammaGLMRight ν c := by
            filter_upwards [isOpen_Ioi.mem_nhds hzr_gt] with t ht
            exact gammaGLMPDF_of_zr_lt_of_nonneg hc.le ht
          exact (continuousAt_gammaGLMRight hν hc (hzr.trans hzr_gt)).congr_of_eventuallyEq heq

/-! ### Integrability and normalization of `gammaGLMPDF` -/

private lemma integrableOn_inv_mul_log_rpow_Ioi {a lam : ℝ} (ha : 1 < a) (hlam : 1 < lam) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ * (Real.log t) ^ (-lam)) (Set.Ioi a) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hlog : 0 < Real.log a := Real.log_pos ha
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-lam)) (Set.Ioi (Real.log a)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hlog
  rw [← integrableOn_comp_log_Ioi (fun u : ℝ ↦ u ^ (-lam)) ha0] at hint
  simpa only [smul_eq_mul] using hint

private lemma integral_inv_mul_log_rpow_Ioi {a lam : ℝ} (ha : 1 < a) (hlam : 1 < lam) :
    ∫ t in Set.Ioi a, t⁻¹ * (Real.log t) ^ (-lam) = (Real.log a) ^ (1 - lam) / (lam - 1) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hlog : 0 < Real.log a := Real.log_pos ha
  have h1 : ∫ t in Set.Ioi a, t⁻¹ * (Real.log t) ^ (-lam) =
      ∫ u in Set.Ioi (Real.log a), u ^ (-lam) := by
    simpa only [smul_eq_mul] using integral_comp_log_Ioi (fun u : ℝ ↦ u ^ (-lam)) ha0
  have hexp : -lam + 1 = 1 - lam := by ring
  rw [h1, integral_Ioi_rpow_of_lt (by linarith) hlog, hexp, neg_div, ← div_neg, neg_sub]

private lemma gammaGLMRight_eq_const_mul {ν c z : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (hz : gammaGLMZr ν c < z) :
    gammaGLMRight ν c z =
      (gammaGLMMid ν (gammaGLMZr ν c) * gammaGLMZr ν c *
        (Real.log (gammaGLMZr ν c)) ^ gammaGLMLambdaR ν c) *
      (z⁻¹ * (Real.log z) ^ (-gammaGLMLambdaR ν c)) := by
  have hzr : 1 < gammaGLMZr ν c := one_lt_gammaGLMZr hν hc
  have hlog_zr : 0 < Real.log (gammaGLMZr ν c) := Real.log_pos hzr
  have hlog_z : 0 < Real.log z := Real.log_pos (hzr.trans hz)
  rw [gammaGLMRight_def, Real.div_rpow hlog_zr.le hlog_z.le, Real.rpow_neg hlog_z.le]
  ring

private lemma integrableOn_gammaGLMRight_Ioi {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    IntegrableOn (gammaGLMRight ν c) (Set.Ioi (gammaGLMZr ν c)) := by
  have hzr : 1 < gammaGLMZr ν c := one_lt_gammaGLMZr hν hc
  have hlam : 1 < gammaGLMLambdaR ν c := one_lt_gammaGLMLambdaR hν hc
  have hbase := (integrableOn_inv_mul_log_rpow_Ioi hzr hlam).const_mul
    (gammaGLMMid ν (gammaGLMZr ν c) * gammaGLMZr ν c *
      (Real.log (gammaGLMZr ν c)) ^ gammaGLMLambdaR ν c)
  exact IntegrableOn.congr_fun hbase
    (fun z hz ↦ (gammaGLMRight_eq_const_mul hν hc hz).symm) measurableSet_Ioi

private lemma integral_gammaGLMRight_Ioi {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    ∫ z in Set.Ioi (gammaGLMZr ν c), gammaGLMRight ν c z =
      (gammaMeasure ν ν).real (Set.Ioi (gammaGLMZr ν c)) := by
  have hzr : 1 < gammaGLMZr ν c := one_lt_gammaGLMZr hν hc
  have hzr0 : 0 < gammaGLMZr ν c := zero_lt_one.trans hzr
  have hlam : 1 < gammaGLMLambdaR ν c := one_lt_gammaGLMLambdaR hν hc
  have hlog : 0 < Real.log (gammaGLMZr ν c) := Real.log_pos hzr
  have hmid : 0 < gammaGLMMid ν (gammaGLMZr ν c) := gammaGLMMid_pos hν hzr0
  have htail : 0 < (gammaMeasure ν ν).real (Set.Ioi (gammaGLMZr ν c)) :=
    measureReal_Ioi_gammaGLMZr_pos hν
  rw [setIntegral_congr_fun measurableSet_Ioi (fun z hz ↦ gammaGLMRight_eq_const_mul hν hc hz),
    integral_const_mul, integral_inv_mul_log_rpow_Ioi hzr hlam]
  have hpow : (Real.log (gammaGLMZr ν c)) ^ gammaGLMLambdaR ν c *
      (Real.log (gammaGLMZr ν c)) ^ (1 - gammaGLMLambdaR ν c) = Real.log (gammaGLMZr ν c) := by
    rw [← Real.rpow_add hlog, add_sub_cancel, Real.rpow_one]
  have hsub : gammaGLMLambdaR ν c - 1 =
      gammaGLMMid ν (gammaGLMZr ν c) * Real.log (gammaGLMZr ν c) * gammaGLMZr ν c /
        (gammaMeasure ν ν).real (Set.Ioi (gammaGLMZr ν c)) := by
    rw [gammaGLMLambdaR_def, add_sub_cancel_left]
  calc
    gammaGLMMid ν (gammaGLMZr ν c) * gammaGLMZr ν c *
        (Real.log (gammaGLMZr ν c)) ^ gammaGLMLambdaR ν c *
        ((Real.log (gammaGLMZr ν c)) ^ (1 - gammaGLMLambdaR ν c) / (gammaGLMLambdaR ν c - 1)) =
      gammaGLMMid ν (gammaGLMZr ν c) * gammaGLMZr ν c *
        ((Real.log (gammaGLMZr ν c)) ^ gammaGLMLambdaR ν c *
          (Real.log (gammaGLMZr ν c)) ^ (1 - gammaGLMLambdaR ν c)) / (gammaGLMLambdaR ν c - 1) := by
        ring
    _ = gammaGLMMid ν (gammaGLMZr ν c) * gammaGLMZr ν c * Real.log (gammaGLMZr ν c) /
          (gammaGLMLambdaR ν c - 1) := by rw [hpow]
    _ = (gammaMeasure ν ν).real (Set.Ioi (gammaGLMZr ν c)) := by
        rw [hsub]
        field_simp [hmid.ne', hzr0.ne', hlog.ne', htail.ne']

private lemma image_inv_Ioi {a : ℝ} (ha : 0 < a) :
    (fun t : ℝ ↦ t⁻¹) '' Set.Ioi a⁻¹ = Set.Ioo 0 a := by
  ext z
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht0 : 0 < t := (inv_pos.mpr ha).trans ht
    exact ⟨inv_pos.mpr ht0, (inv_lt_comm₀ ha ht0).mp ht⟩
  · intro ⟨hz0, hza⟩
    exact ⟨z⁻¹, (inv_lt_inv₀ ha hz0).mpr hza, inv_inv z⟩

private lemma gammaGLMLeft_eq_const_mul {ν c z : ℝ} (hν : 1 < ν) (hc0 : 0 < c)
    (hc : c < Real.sqrt ν) (hz0 : 0 < z) (hzl : z < gammaGLMZl ν c) :
    gammaGLMLeft ν c z =
      (gammaGLMMid ν (gammaGLMZl ν c) * gammaGLMZl ν c *
        (Real.log (1 / gammaGLMZl ν c)) ^ gammaGLMLambdaL ν c) *
      (z⁻¹ * (Real.log (1 / z)) ^ (-gammaGLMLambdaL ν c)) := by
  have hzl_pos : 0 < gammaGLMZl ν c := gammaGLMZl_pos hν hc
  have hzl_lt : gammaGLMZl ν c < 1 := gammaGLMZl_lt_one hc0
  have hz1 : z < 1 := hzl.trans hzl_lt
  have hlog_zl : 0 < Real.log (1 / gammaGLMZl ν c) := Real.log_pos ((one_lt_div hzl_pos).mpr hzl_lt)
  have hlog_z : 0 < Real.log (1 / z) := Real.log_pos ((one_lt_div hz0).mpr hz1)
  rw [gammaGLMLeft_def, Real.div_rpow hlog_zl.le hlog_z.le, Real.rpow_neg hlog_z.le]
  ring

private lemma integrableOn_inv_mul_log_one_div_Ioo {a lam : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hlam : 1 < lam) :
    IntegrableOn (fun z : ℝ ↦ z⁻¹ * (Real.log (1 / z)) ^ (-lam)) (Set.Ioo 0 a) := by
  have ha_inv : 1 < a⁻¹ := one_lt_inv₀ ha0 |>.mpr ha1
  rw [← image_inv_Ioi ha0, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t (ht : a⁻¹ < t) ↦ (hasDerivAt_inv ((inv_pos.mpr ha0).trans ht).ne').hasDerivWithinAt)
    inv_injective.injOn]
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ |-(t ^ 2)⁻¹| • ((t⁻¹)⁻¹ * (Real.log (1 / t⁻¹)) ^ (-lam)))
      (fun t : ℝ ↦ t⁻¹ * (Real.log t) ^ (-lam)) (Set.Ioi a⁻¹) := by
    intro t (ht : a⁻¹ < t)
    have ht0 : 0 < t := (inv_pos.mpr ha0).trans ht
    dsimp only
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht0)), inv_inv, one_div,
      inv_inv]
    field_simp [ht0.ne']
  exact IntegrableOn.congr_fun (integrableOn_inv_mul_log_rpow_Ioi ha_inv hlam)
    hcongr.symm measurableSet_Ioi

private lemma integral_inv_mul_log_one_div_Ioo {a lam : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hlam : 1 < lam) :
    ∫ z in Set.Ioo 0 a, z⁻¹ * (Real.log (1 / z)) ^ (-lam) =
      (Real.log (1 / a)) ^ (1 - lam) / (lam - 1) := by
  have ha_inv : 1 < a⁻¹ := one_lt_inv₀ ha0 |>.mpr ha1
  rw [← image_inv_Ioi ha0, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t (ht : a⁻¹ < t) ↦ (hasDerivAt_inv ((inv_pos.mpr ha0).trans ht).ne').hasDerivWithinAt)
    inv_injective.injOn]
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ |-(t ^ 2)⁻¹| • ((t⁻¹)⁻¹ * (Real.log (1 / t⁻¹)) ^ (-lam)))
      (fun t : ℝ ↦ t⁻¹ * (Real.log t) ^ (-lam)) (Set.Ioi a⁻¹) := by
    intro t (ht : a⁻¹ < t)
    have ht0 : 0 < t := (inv_pos.mpr ha0).trans ht
    dsimp only
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht0)), inv_inv, one_div,
      inv_inv]
    field_simp [ht0.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_inv_mul_log_rpow_Ioi ha_inv hlam, one_div]

private lemma integrableOn_gammaGLMLeft_Ioo {ν c : ℝ} (hν : 1 < ν) (hc0 : 0 < c)
    (hc : c < Real.sqrt ν) :
    IntegrableOn (gammaGLMLeft ν c) (Set.Ioo 0 (gammaGLMZl ν c)) := by
  have hzl_pos : 0 < gammaGLMZl ν c := gammaGLMZl_pos hν hc
  have hzl_lt : gammaGLMZl ν c < 1 := gammaGLMZl_lt_one hc0
  have hlam : 1 < gammaGLMLambdaL ν c := one_lt_gammaGLMLambdaL hν hc0 hc
  have hbase := (integrableOn_inv_mul_log_one_div_Ioo hzl_pos hzl_lt hlam).const_mul
    (gammaGLMMid ν (gammaGLMZl ν c) * gammaGLMZl ν c *
      (Real.log (1 / gammaGLMZl ν c)) ^ gammaGLMLambdaL ν c)
  exact IntegrableOn.congr_fun hbase
    (fun z hz ↦ (gammaGLMLeft_eq_const_mul hν hc0 hc hz.1 hz.2).symm) measurableSet_Ioo

private lemma integral_gammaGLMLeft_Ioo {ν c : ℝ} (hν : 1 < ν) (hc0 : 0 < c)
    (hc : c < Real.sqrt ν) :
    ∫ z in Set.Ioo 0 (gammaGLMZl ν c), gammaGLMLeft ν c z =
      (gammaMeasure ν ν).real (Set.Iio (gammaGLMZl ν c)) := by
  have hν0 : 0 < ν := zero_lt_one.trans hν
  have hzl_pos : 0 < gammaGLMZl ν c := gammaGLMZl_pos hν hc
  have hzl_lt : gammaGLMZl ν c < 1 := gammaGLMZl_lt_one hc0
  have hlam : 1 < gammaGLMLambdaL ν c := one_lt_gammaGLMLambdaL hν hc0 hc
  have hlog : 0 < Real.log (1 / gammaGLMZl ν c) := Real.log_pos ((one_lt_div hzl_pos).mpr hzl_lt)
  have hmid : 0 < gammaGLMMid ν (gammaGLMZl ν c) := gammaGLMMid_pos hν0 hzl_pos
  have htail : 0 < (gammaMeasure ν ν).real (Set.Iio (gammaGLMZl ν c)) :=
    measureReal_Iio_gammaGLMZl_pos hν hc
  rw [setIntegral_congr_fun measurableSet_Ioo
      (fun z hz ↦ gammaGLMLeft_eq_const_mul hν hc0 hc hz.1 hz.2),
    integral_const_mul, integral_inv_mul_log_one_div_Ioo hzl_pos hzl_lt hlam]
  have hpow : (Real.log (1 / gammaGLMZl ν c)) ^ gammaGLMLambdaL ν c *
      (Real.log (1 / gammaGLMZl ν c)) ^ (1 - gammaGLMLambdaL ν c) =
      Real.log (1 / gammaGLMZl ν c) := by
    rw [← Real.rpow_add hlog, add_sub_cancel, Real.rpow_one]
  have hsub : gammaGLMLambdaL ν c - 1 =
      gammaGLMMid ν (gammaGLMZl ν c) * Real.log (1 / gammaGLMZl ν c) * gammaGLMZl ν c /
        (gammaMeasure ν ν).real (Set.Iio (gammaGLMZl ν c)) := by
    rw [gammaGLMLambdaL_def, add_sub_cancel_left]
  calc
    gammaGLMMid ν (gammaGLMZl ν c) * gammaGLMZl ν c *
        (Real.log (1 / gammaGLMZl ν c)) ^ gammaGLMLambdaL ν c *
        ((Real.log (1 / gammaGLMZl ν c)) ^ (1 - gammaGLMLambdaL ν c) /
          (gammaGLMLambdaL ν c - 1)) =
      gammaGLMMid ν (gammaGLMZl ν c) * gammaGLMZl ν c *
        ((Real.log (1 / gammaGLMZl ν c)) ^ gammaGLMLambdaL ν c *
          (Real.log (1 / gammaGLMZl ν c)) ^ (1 - gammaGLMLambdaL ν c)) /
        (gammaGLMLambdaL ν c - 1) := by ring
    _ = gammaGLMMid ν (gammaGLMZl ν c) * gammaGLMZl ν c * Real.log (1 / gammaGLMZl ν c) /
          (gammaGLMLambdaL ν c - 1) := by rw [hpow]
    _ = (gammaMeasure ν ν).real (Set.Iio (gammaGLMZl ν c)) := by
        rw [hsub]
        field_simp [hmid.ne', hzl_pos.ne', hlog.ne', htail.ne']

private lemma integrableOn_gammaGLMMid_Ioi {ν : ℝ} (hν : 0 < ν) :
    IntegrableOn (gammaGLMMid ν) (Set.Ioi 0) := by
  have hprob : IsProbabilityMeasure (gammaMeasure ν ν) := isProbabilityMeasure_gammaMeasure hν hν
  have hint : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gammaMeasure ν ν) := integrable_const 1
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hν hν] at hint
  refine IntegrableOn.congr_fun hint (fun z _ ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul, mul_one, gammaGLMMid_def, neg_mul]
  ring

private lemma integral_gammaGLMMid_eq_measureReal {ν : ℝ} (hν : 0 < ν) {s : Set ℝ}
    (hs : MeasurableSet s) (hs_sub : s ⊆ Set.Ioi 0) :
    ∫ z in s, gammaGLMMid ν z = (gammaMeasure ν ν).real s := by
  have hprob : IsProbabilityMeasure (gammaMeasure ν ν) := isProbabilityMeasure_gammaMeasure hν hν
  have h1 : (gammaMeasure ν ν).real s =
      ∫ z, s.indicator (fun _ ↦ (1 : ℝ)) z ∂gammaMeasure ν ν :=
    (integral_indicator_one hs).symm
  rw [h1, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hν hν]
  have hcongr : Set.EqOn
      (fun z : ℝ ↦
        (ν ^ ν / Real.Gamma ν * z ^ (ν - 1) * Real.exp (-(ν * z))) •
          s.indicator (fun _ ↦ (1 : ℝ)) z)
      (s.indicator (gammaGLMMid ν)) (Set.Ioi 0) := by
    intro z _
    dsimp only
    by_cases hz : z ∈ s
    · simp only [Set.indicator_of_mem hz, smul_eq_mul, mul_one, gammaGLMMid_def, neg_mul]
      ring
    · simp [Set.indicator_of_notMem hz]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator hs,
    Set.inter_eq_right.mpr hs_sub]

/-- For `ν > 0` and `c > 0`, `ProbabilityTheory.gammaGLMPDF ν c` is Lebesgue integrable on `ℝ`. -/
theorem integrable_gammaGLMPDF {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    Integrable (gammaGLMPDF ν c) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, ?_⟩
  · exact IntegrableOn.congr_fun integrableOn_zero
      (fun z (hz : z ≤ 0) ↦ (gammaGLMPDF_of_nonpos hz).symm) measurableSet_Iic
  · have hzr : 1 < gammaGLMZr ν c := one_lt_gammaGLMZr hν hc
    have hzr0 : 0 ≤ gammaGLMZr ν c := (zero_lt_one.trans hzr).le
    rw [← Set.Ioc_union_Ioi_eq_Ioi hzr0, integrableOn_union]
    refine ⟨?_, ?_⟩
    · by_cases hzl : gammaGLMZl ν c = 0
      · exact IntegrableOn.congr_fun
          ((integrableOn_gammaGLMMid_Ioi hν).mono_set Set.Ioc_subset_Ioi_self)
          (fun z hz ↦ (gammaGLMPDF_of_mem_Icc hz.1 (hzl ▸ hz.1.le) hz.2).symm) measurableSet_Ioc
      · have hzl_pos : 0 < gammaGLMZl ν c :=
          lt_of_le_of_ne (gammaGLMZl_nonneg ν c) (Ne.symm hzl)
        obtain ⟨hν1, hcsqrt⟩ := params_of_gammaGLMZl_pos hzl_pos
        have hpart : Set.Ioo 0 (gammaGLMZl ν c) ∪ Set.Icc (gammaGLMZl ν c) (gammaGLMZr ν c) =
            Set.Ioc 0 (gammaGLMZr ν c) := by
          ext z
          simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Icc, Set.mem_Ioc]
          constructor
          · rintro (⟨hz0, h1⟩ | ⟨h1, h2⟩)
            · exact ⟨hz0, h1.le.trans ((gammaGLMZl_le_one hc.le).trans hzr.le)⟩
            · exact ⟨hzl_pos.trans_le h1, h2⟩
          · intro ⟨hz0, h2⟩
            by_cases h1 : z < gammaGLMZl ν c
            · exact Or.inl ⟨hz0, h1⟩
            · exact Or.inr ⟨not_lt.mp h1, h2⟩
        rw [← hpart, integrableOn_union]
        refine ⟨?_, ?_⟩
        · exact IntegrableOn.congr_fun (integrableOn_gammaGLMLeft_Ioo hν1 hc hcsqrt)
            (fun z hz ↦ (gammaGLMPDF_of_lt_zl hz.1 hz.2).symm) measurableSet_Ioo
        · exact IntegrableOn.congr_fun ((integrableOn_gammaGLMMid_Ioi hν).mono_set
            (fun z hz ↦ hzl_pos.trans_le hz.1))
            (fun z hz ↦ (gammaGLMPDF_of_mem_Icc (hzl_pos.trans_le hz.1) hz.1 hz.2).symm)
            measurableSet_Icc
    · exact IntegrableOn.congr_fun (integrableOn_gammaGLMRight_Ioi hν hc)
        (fun z hz ↦ (gammaGLMPDF_of_zr_lt_of_nonneg hc.le hz).symm) measurableSet_Ioi

/-- For `ν > 0` and `c > 0`, the heavy-tailed gamma GLM error density `gammaGLMPDF ν c`
integrates to `1` over `ℝ`. -/
theorem integral_gammaGLMPDF_eq_one {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    ∫ z : ℝ, gammaGLMPDF ν c z = 1 := by
  have hprob : IsProbabilityMeasure (gammaMeasure ν ν) := isProbabilityMeasure_gammaMeasure hν hν
  have hint : Integrable (gammaGLMPDF ν c) := integrable_gammaGLMPDF hν hc
  have hzr : 1 < gammaGLMZr ν c := one_lt_gammaGLMZr hν hc
  have hzr0 : 0 ≤ gammaGLMZr ν c := (zero_lt_one.trans hzr).le
  have hnonpos : ∫ z in Set.Iic 0, gammaGLMPDF ν c z = 0 := by
    rw [setIntegral_congr_fun measurableSet_Iic (fun z hz ↦ gammaGLMPDF_of_nonpos hz),
      integral_zero]
  have hright : ∫ z in Set.Ioi (gammaGLMZr ν c), gammaGLMPDF ν c z =
      (gammaMeasure ν ν).real (Set.Ioi (gammaGLMZr ν c)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (fun z hz ↦ gammaGLMPDF_of_zr_lt_of_nonneg hc.le hz)]
    exact integral_gammaGLMRight_Ioi hν hc
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
      hint.integrableOn, hnonpos, zero_add, ← Set.Ioc_union_Ioi_eq_Ioi hzr0,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.integrableOn.mono_set (Set.Ioc_subset_Ioi_self))
      (hint.integrableOn.mono_set (Set.Ioi_subset_Ioi hzr0)), hright]
  by_cases hzl : gammaGLMZl ν c = 0
  · have hmid : ∫ z in Set.Ioc 0 (gammaGLMZr ν c), gammaGLMPDF ν c z =
        (gammaMeasure ν ν).real (Set.Ioc 0 (gammaGLMZr ν c)) := by
      rw [setIntegral_congr_fun measurableSet_Ioc
        (fun z hz ↦ gammaGLMPDF_of_mem_Icc hz.1 (hzl ▸ hz.1.le) hz.2)]
      exact integral_gammaGLMMid_eq_measureReal hν measurableSet_Ioc Set.Ioc_subset_Ioi_self
    rw [hmid, ← measureReal_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi,
      Set.Ioc_union_Ioi_eq_Ioi hzr0,
      measureReal_congr (ae_eq_univ.mpr (ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure ν ν)))]
    exact probReal_univ
  · have hzl_pos : 0 < gammaGLMZl ν c :=
      lt_of_le_of_ne (gammaGLMZl_nonneg ν c) (Ne.symm hzl)
    obtain ⟨hν1, hcsqrt⟩ := params_of_gammaGLMZl_pos hzl_pos
    have hdisj :
        Disjoint (Set.Ioo 0 (gammaGLMZl ν c)) (Set.Icc (gammaGLMZl ν c) (gammaGLMZr ν c)) :=
      Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt.mpr hz2.1 hz1.2
    have hpart : Set.Ioo 0 (gammaGLMZl ν c) ∪ Set.Icc (gammaGLMZl ν c) (gammaGLMZr ν c) =
        Set.Ioc 0 (gammaGLMZr ν c) := by
      ext z
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · rintro (⟨hz0, h1⟩ | ⟨h1, h2⟩)
        · exact ⟨hz0, h1.le.trans ((gammaGLMZl_le_one hc.le).trans hzr.le)⟩
        · exact ⟨hzl_pos.trans_le h1, h2⟩
      · intro ⟨hz0, h2⟩
        by_cases h1 : z < gammaGLMZl ν c
        · exact Or.inl ⟨hz0, h1⟩
        · exact Or.inr ⟨not_lt.mp h1, h2⟩
    have hleft : ∫ z in Set.Ioo 0 (gammaGLMZl ν c), gammaGLMPDF ν c z =
        (gammaMeasure ν ν).real (Set.Iio (gammaGLMZl ν c)) := by
      rw [setIntegral_congr_fun measurableSet_Ioo (fun z hz ↦ gammaGLMPDF_of_lt_zl hz.1 hz.2)]
      exact integral_gammaGLMLeft_Ioo hν1 hc hcsqrt
    have hmid : ∫ z in Set.Icc (gammaGLMZl ν c) (gammaGLMZr ν c), gammaGLMPDF ν c z =
        (gammaMeasure ν ν).real (Set.Icc (gammaGLMZl ν c) (gammaGLMZr ν c)) := by
      rw [setIntegral_congr_fun measurableSet_Icc
        (fun z hz ↦ gammaGLMPDF_of_mem_Icc (hzl_pos.trans_le hz.1) hz.1 hz.2)]
      exact integral_gammaGLMMid_eq_measureReal hν measurableSet_Icc
        (fun z hz ↦ hzl_pos.trans_le hz.1)
    have hdisj_iio : Disjoint (Set.Iio (gammaGLMZl ν c))
        (Set.Icc (gammaGLMZl ν c) (gammaGLMZr ν c)) :=
      (Set.Iio_disjoint_Ici le_rfl).mono le_rfl Set.Icc_subset_Ici_self
    rw [← hpart, setIntegral_union hdisj measurableSet_Icc
      (hint.integrableOn.mono_set (hpart ▸ Set.subset_union_left))
      (hint.integrableOn.mono_set (hpart ▸ Set.subset_union_right)),
      hleft, hmid, ← measureReal_union hdisj_iio measurableSet_Icc,
      Set.Iio_union_Icc_eq_Iic ((gammaGLMZl_le_one hc.le).trans hzr.le),
      ← measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Set.Iic_union_Ioi]
    exact probReal_univ

/-! ### Tail-ratio limits (`prop:limit_PDFGLM`) -/

/-- General positive-scale right-tail ratio limit for `gammaGLMPDF`: for `ν > 0`, `c > 0`, and
`μ > 0`, `(f_{ν,c}(y / μ) / μ) / f_{ν,c}(y) → 1` as `y → ∞`. -/
theorem tendsto_gammaGLMPDF_ratio_atTop_of_pos {ν c μ : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (hμ : 0 < μ) :
    Tendsto (fun y : ℝ ↦ (gammaGLMPDF ν c (y / μ) / μ) / gammaGLMPDF ν c y) atTop (𝓝 1) := by
  have hzr : 1 < gammaGLMZr ν c := one_lt_gammaGLMZr hν hc
  have hzr0 : 0 < gammaGLMZr ν c := zero_lt_one.trans hzr
  have hlog_zr : 0 < Real.log (gammaGLMZr ν c) := Real.log_pos hzr
  have hmid : 0 < gammaGLMMid ν (gammaGLMZr ν c) := gammaGLMMid_pos hν hzr0
  have hev : ∀ᶠ y : ℝ in atTop,
      (gammaGLMPDF ν c (y / μ) / μ) / gammaGLMPDF ν c y =
        (1 - Real.log μ / Real.log y)⁻¹ ^ gammaGLMLambdaR ν c := by
    filter_upwards [eventually_gt_atTop (max (gammaGLMZr ν c) (gammaGLMZr ν c * μ))] with y hy
    have hyzr : gammaGLMZr ν c < y := lt_of_le_of_lt (le_max_left _ _) hy
    have hymzr : gammaGLMZr ν c * μ < y := lt_of_le_of_lt (le_max_right _ _) hy
    have hy_div : gammaGLMZr ν c < y / μ := (lt_div_iff₀ hμ).mpr hymzr
    have hy0 : 0 < y := hzr0.trans hyzr
    have hlog_y : 0 < Real.log y := Real.log_pos (hzr.trans hyzr)
    have hlog_div : 0 < Real.log (y / μ) := Real.log_pos (hzr.trans hy_div)
    rw [gammaGLMPDF_of_zr_lt_of_nonneg hc.le hy_div, gammaGLMPDF_of_zr_lt_of_nonneg hc.le hyzr,
      gammaGLMRight_def, gammaGLMRight_def]
    have hdiv_eq : (gammaGLMMid ν (gammaGLMZr ν c) * (gammaGLMZr ν c / (y / μ)) *
        (Real.log (gammaGLMZr ν c) / Real.log (y / μ)) ^ gammaGLMLambdaR ν c / μ) /
        (gammaGLMMid ν (gammaGLMZr ν c) * (gammaGLMZr ν c / y) *
          (Real.log (gammaGLMZr ν c) / Real.log y) ^ gammaGLMLambdaR ν c) =
        (Real.log y / Real.log (y / μ)) ^ gammaGLMLambdaR ν c := by
      rw [Real.div_rpow hlog_zr.le hlog_div.le, Real.div_rpow hlog_zr.le hlog_y.le,
        Real.div_rpow hlog_y.le hlog_div.le]
      field_simp [hmid.ne', hzr0.ne', hμ.ne', hy0.ne', hlog_zr.ne', hlog_y.ne', hlog_div.ne']
    rw [hdiv_eq]
    congr 1
    rw [Real.log_div hy0.ne' hμ.ne']
    field_simp [hlog_y.ne', hlog_div.ne']
  have hlim_sub : Tendsto (fun y : ℝ ↦ (1 - Real.log μ / Real.log y)⁻¹) atTop (𝓝 1) := by
    simpa using
      ((tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).const_sub 1).inv₀ (by norm_num)
  have hlim : Tendsto (fun y : ℝ ↦ (1 - Real.log μ / Real.log y)⁻¹ ^ gammaGLMLambdaR ν c)
      atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.one_rpow] using
      (continuousAt_id.rpow_const (Or.inl one_ne_zero)).tendsto.comp hlim_sub
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- Right-tail ratio limit for the heavy-tailed gamma GLM error density: for `ν > 0`, `c > 0`,
and any `x, β : Fin p → ℝ`, `(f_{ν,c}(y / μ) / μ) / f_{ν,c}(y) → 1` as `y → ∞`, where
`μ = exp (x ⬝ᵥ β)`. -/
theorem tendsto_gammaGLMPDF_ratio_atTop {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) {p : ℕ}
    (x β : Fin p → ℝ) :
    Tendsto
      (fun y : ℝ ↦
        (gammaGLMPDF ν c (y / Real.exp (x ⬝ᵥ β)) / Real.exp (x ⬝ᵥ β)) / gammaGLMPDF ν c y)
      atTop (𝓝 1) :=
  tendsto_gammaGLMPDF_ratio_atTop_of_pos hν hc (Real.exp_pos _)

/-- General positive-scale left-tail ratio limit for `gammaGLMPDF`: for `ν > 1`, `0 < c < √ν`,
and `μ > 0`, `(f_{ν,c}(y / μ) / μ) / f_{ν,c}(y) → 1` as `y → 0⁺`. -/
theorem tendsto_gammaGLMPDF_ratio_nhdsGT_of_pos {ν c μ : ℝ} (hν : 1 < ν) (hc0 : 0 < c)
    (hc : c < Real.sqrt ν) (hμ : 0 < μ) :
    Tendsto (fun y : ℝ ↦ (gammaGLMPDF ν c (y / μ) / μ) / gammaGLMPDF ν c y) (𝓝[>] 0) (𝓝 1) := by
  have hν0 : 0 < ν := zero_lt_one.trans hν
  have hzl_pos : 0 < gammaGLMZl ν c := gammaGLMZl_pos hν hc
  have hzl_lt : gammaGLMZl ν c < 1 := gammaGLMZl_lt_one hc0
  have hlog_zl : 0 < Real.log (1 / gammaGLMZl ν c) := Real.log_pos ((one_lt_div hzl_pos).mpr hzl_lt)
  have hmid : 0 < gammaGLMMid ν (gammaGLMZl ν c) := gammaGLMMid_pos hν0 hzl_pos
  have hev : ∀ᶠ y : ℝ in 𝓝[>] 0,
      (gammaGLMPDF ν c (y / μ) / μ) / gammaGLMPDF ν c y =
        (1 + Real.log μ / Real.log (1 / y))⁻¹ ^ gammaGLMLambdaL ν c := by
    have hm : Set.Ioo 0 (min (gammaGLMZl ν c) (gammaGLMZl ν c * μ)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min hzl_pos (mul_pos hzl_pos hμ))
    filter_upwards [hm] with y hy
    have hy0 : 0 < y := hy.1
    have hyzl : y < gammaGLMZl ν c := lt_of_lt_of_le hy.2 (min_le_left _ _)
    have hymzl : y < gammaGLMZl ν c * μ := lt_of_lt_of_le hy.2 (min_le_right _ _)
    have hy_div0 : 0 < y / μ := div_pos hy0 hμ
    have hy_div_zl : y / μ < gammaGLMZl ν c := (div_lt_iff₀ hμ).mpr hymzl
    have hlog_y : 0 < Real.log (1 / y) :=
      Real.log_pos ((one_lt_div hy0).mpr (hyzl.trans hzl_lt))
    have hlog_div : 0 < Real.log (1 / (y / μ)) :=
      Real.log_pos ((one_lt_div hy_div0).mpr (hy_div_zl.trans hzl_lt))
    rw [gammaGLMPDF_of_lt_zl hy_div0 hy_div_zl, gammaGLMPDF_of_lt_zl hy0 hyzl,
      gammaGLMLeft_def, gammaGLMLeft_def]
    have hdiv_eq : (gammaGLMMid ν (gammaGLMZl ν c) * (gammaGLMZl ν c / (y / μ)) *
        (Real.log (1 / gammaGLMZl ν c) / Real.log (1 / (y / μ))) ^ gammaGLMLambdaL ν c / μ) /
        (gammaGLMMid ν (gammaGLMZl ν c) * (gammaGLMZl ν c / y) *
          (Real.log (1 / gammaGLMZl ν c) / Real.log (1 / y)) ^ gammaGLMLambdaL ν c) =
        (Real.log (1 / y) / Real.log (1 / (y / μ))) ^ gammaGLMLambdaL ν c := by
      rw [Real.div_rpow hlog_zl.le hlog_div.le, Real.div_rpow hlog_zl.le hlog_y.le,
        Real.div_rpow hlog_y.le hlog_div.le]
      field_simp [hmid.ne', hzl_pos.ne', hμ.ne', hy0.ne', hlog_zl.ne', hlog_y.ne', hlog_div.ne']
    rw [hdiv_eq]
    congr 1
    have hlog_eq : Real.log (1 / (y / μ)) = Real.log (1 / y) + Real.log μ := by
      rw [one_div_div, Real.log_div hμ.ne' hy0.ne', one_div, Real.log_inv]
      ring
    rw [hlog_eq]
    field_simp [hlog_y.ne', hlog_div.ne']
  have hlog_inv : Tendsto (fun y : ℝ ↦ Real.log (1 / y)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hlim_add : Tendsto (fun y : ℝ ↦ (1 + Real.log μ / Real.log (1 / y))⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_const_nhds.div_atTop hlog_inv).const_add 1).inv₀ (by norm_num)
  have hlim : Tendsto (fun y : ℝ ↦ (1 + Real.log μ / Real.log (1 / y))⁻¹ ^ gammaGLMLambdaL ν c)
      (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def, Real.one_rpow] using
      (continuousAt_id.rpow_const (Or.inl one_ne_zero)).tendsto.comp hlim_add
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- Left-tail ratio limit for the heavy-tailed gamma GLM error density: for `ν > 1`,
`0 < c < √ν`, and any `x, β : Fin p → ℝ`, `(f_{ν,c}(y / μ) / μ) / f_{ν,c}(y) → 1` as
`y → 0⁺`, where `μ = exp (x ⬝ᵥ β)`. -/
theorem tendsto_gammaGLMPDF_ratio_nhdsGT {ν c : ℝ} (hν : 1 < ν) (hc0 : 0 < c)
    (hc : c < Real.sqrt ν) {p : ℕ} (x β : Fin p → ℝ) :
    Tendsto
      (fun y : ℝ ↦
        (gammaGLMPDF ν c (y / Real.exp (x ⬝ᵥ β)) / Real.exp (x ⬝ᵥ β)) / gammaGLMPDF ν c y)
      (𝓝[>] 0) (𝓝 1) :=
  tendsto_gammaGLMPDF_ratio_nhdsGT_of_pos hν hc0 hc (Real.exp_pos _)

/-! ### Unimodality and uniform bound (`lemma:1GLM`) -/

private lemma mul_gammaGLMMid_eq_exp {ν z : ℝ} (hz : 0 < z) :
    z * gammaGLMMid ν z = (ν ^ ν / Real.Gamma ν) * Real.exp (ν * (Real.log z - z)) := by
  have hzpow : z * z ^ (ν - 1) = z ^ ν := by
    calc
      z * z ^ (ν - 1) = z ^ (1 : ℝ) * z ^ (ν - 1) := by rw [Real.rpow_one]
      _ = z ^ (1 + (ν - 1)) := (Real.rpow_add hz 1 (ν - 1)).symm
      _ = z ^ ν := by ring_nf
  have hexp : Real.exp (-ν * z) * z ^ ν = Real.exp (ν * (Real.log z - z)) := by
    rw [Real.rpow_def_of_pos hz, ← Real.exp_add]
    congr 1
    ring
  rw [gammaGLMMid_def]
  calc
    z * (Real.exp (-ν * z) * z ^ (ν - 1) * ν ^ ν / Real.Gamma ν) =
      (ν ^ ν / Real.Gamma ν) * (Real.exp (-ν * z) * (z * z ^ (ν - 1))) := by ring
    _ = (ν ^ ν / Real.Gamma ν) * (Real.exp (-ν * z) * z ^ ν) := by rw [hzpow]
    _ = (ν ^ ν / Real.Gamma ν) * Real.exp (ν * (Real.log z - z)) := by rw [hexp]

private lemma strictMonoOn_log_sub_Ioc :
    StrictMonoOn (fun z : ℝ ↦ Real.log z - z) (Set.Ioc 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have hdiv_pos : 0 < z₁ / z₂ := div_pos hz₁.1 hz₂.1
  have hdiv_ne : z₁ / z₂ ≠ 1 := ne_of_lt ((div_lt_one hz₂.1).mpr hlt)
  have hlog := Real.log_lt_sub_one_of_pos hdiv_pos hdiv_ne
  rw [Real.log_div hz₁.1.ne' hz₂.1.ne'] at hlog
  have hsub_le : z₁ / z₂ - 1 ≤ z₁ - z₂ := by
    have hdiff : z₁ - z₂ < 0 := sub_neg.mpr hlt
    have hmul : (z₁ - z₂) * (1 - z₂) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hdiff.le (sub_nonneg.mpr hz₂.2)
    have hkey : (z₁ - z₂) / z₂ ≤ z₁ - z₂ := by
      rw [div_le_iff₀ hz₂.1]
      linarith
    have heq : z₁ / z₂ - 1 = (z₁ - z₂) / z₂ := by field_simp [hz₂.1.ne']
    rwa [heq]
  linarith

private lemma strictAntiOn_log_sub_Ici :
    StrictAntiOn (fun z : ℝ ↦ Real.log z - z) (Set.Ici 1) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have hz₁_pos : 0 < z₁ := zero_lt_one.trans_le hz₁
  have hz₂_pos : 0 < z₂ := zero_lt_one.trans_le hz₂
  have hdiv_pos : 0 < z₂ / z₁ := div_pos hz₂_pos hz₁_pos
  have hdiv_ne : z₂ / z₁ ≠ 1 := ne_of_gt ((one_lt_div hz₁_pos).mpr hlt)
  have hlog := Real.log_lt_sub_one_of_pos hdiv_pos hdiv_ne
  rw [Real.log_div hz₂_pos.ne' hz₁_pos.ne'] at hlog
  have hsub_le : z₂ / z₁ - 1 ≤ z₂ - z₁ := by
    have hdiff : 0 < z₂ - z₁ := sub_pos.mpr hlt
    have hmul : 0 ≤ (z₂ - z₁) * (z₁ - 1) := mul_nonneg hdiff.le (sub_nonneg.mpr hz₁)
    have hkey : (z₂ - z₁) / z₁ ≤ z₂ - z₁ := by
      rw [div_le_iff₀ hz₁_pos]
      linarith
    have heq : z₂ / z₁ - 1 = (z₂ - z₁) / z₁ := by field_simp [hz₁_pos.ne']
    rwa [heq]
  linarith

private lemma strictMonoOn_mul_gammaGLMMid_Ioc {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (fun z : ℝ ↦ z * gammaGLMMid ν z) (Set.Ioc 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  dsimp only
  rw [mul_gammaGLMMid_eq_exp hz₁.1, mul_gammaGLMMid_eq_exp hz₂.1]
  have hconst : 0 < ν ^ ν / Real.Gamma ν :=
    div_pos (Real.rpow_pos_of_pos hν _) (Real.Gamma_pos_of_pos hν)
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (strictMonoOn_log_sub_Ioc hz₁ hz₂ hlt) hν))
    hconst

private lemma strictAntiOn_mul_gammaGLMMid_Ici {ν : ℝ} (hν : 0 < ν) :
    StrictAntiOn (fun z : ℝ ↦ z * gammaGLMMid ν z) (Set.Ici 1) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  dsimp only
  rw [mul_gammaGLMMid_eq_exp (zero_lt_one.trans_le hz₁),
    mul_gammaGLMMid_eq_exp (zero_lt_one.trans_le hz₂)]
  have hconst : 0 < ν ^ ν / Real.Gamma ν :=
    div_pos (Real.rpow_pos_of_pos hν _) (Real.Gamma_pos_of_pos hν)
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (strictAntiOn_log_sub_Ici hz₁ hz₂ hlt) hν))
    hconst

private lemma strictMonoOn_mul_gammaGLMLeft {ν c : ℝ} (hν : 1 < ν) (hc0 : 0 < c)
    (hc : c < Real.sqrt ν) :
    StrictMonoOn (fun z : ℝ ↦ z * gammaGLMLeft ν c z) (Set.Ioo 0 1) := by
  have hν0 : 0 < ν := zero_lt_one.trans hν
  have hzl_pos : 0 < gammaGLMZl ν c := gammaGLMZl_pos hν hc
  have hzl_lt : gammaGLMZl ν c < 1 := gammaGLMZl_lt_one hc0
  have hlog_zl : 0 < Real.log (1 / gammaGLMZl ν c) := Real.log_pos ((one_lt_div hzl_pos).mpr hzl_lt)
  have hlam : 0 < gammaGLMLambdaL ν c := zero_lt_one.trans (one_lt_gammaGLMLambdaL hν hc0 hc)
  have hconst : 0 < gammaGLMMid ν (gammaGLMZl ν c) * gammaGLMZl ν c :=
    mul_pos (gammaGLMMid_pos hν0 hzl_pos) hzl_pos
  intro z₁ hz₁ z₂ hz₂ hlt
  dsimp only
  have hlog₁ : 0 < Real.log (1 / z₁) := Real.log_pos ((one_lt_div hz₁.1).mpr hz₁.2)
  have hlog₂ : 0 < Real.log (1 / z₂) := Real.log_pos ((one_lt_div hz₂.1).mpr hz₂.2)
  have hlog_lt : Real.log (1 / z₂) < Real.log (1 / z₁) :=
    Real.log_lt_log (one_div_pos.mpr hz₂.1) (one_div_lt_one_div_of_lt hz₁.1 hlt)
  have hdiv_lt : Real.log (1 / gammaGLMZl ν c) / Real.log (1 / z₁) <
      Real.log (1 / gammaGLMZl ν c) / Real.log (1 / z₂) :=
    div_lt_div_of_pos_left hlog_zl hlog₂ hlog_lt
  have hrpow_lt : (Real.log (1 / gammaGLMZl ν c) / Real.log (1 / z₁)) ^ gammaGLMLambdaL ν c <
      (Real.log (1 / gammaGLMZl ν c) / Real.log (1 / z₂)) ^ gammaGLMLambdaL ν c :=
    Real.rpow_lt_rpow (div_pos hlog_zl hlog₁).le hdiv_lt hlam
  have hsimp (z : ℝ) (hz : z ≠ 0) : z * gammaGLMLeft ν c z =
      (gammaGLMMid ν (gammaGLMZl ν c) * gammaGLMZl ν c) *
        (Real.log (1 / gammaGLMZl ν c) / Real.log (1 / z)) ^ gammaGLMLambdaL ν c := by
    rw [gammaGLMLeft_def]
    field_simp [hz]
  rw [hsimp z₁ hz₁.1.ne', hsimp z₂ hz₂.1.ne']
  exact mul_lt_mul_of_pos_left hrpow_lt hconst

private lemma strictAntiOn_mul_gammaGLMRight {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    StrictAntiOn (fun z : ℝ ↦ z * gammaGLMRight ν c z) (Set.Ioi 1) := by
  have hzr : 1 < gammaGLMZr ν c := one_lt_gammaGLMZr hν hc
  have hzr0 : 0 < gammaGLMZr ν c := zero_lt_one.trans hzr
  have hlog_zr : 0 < Real.log (gammaGLMZr ν c) := Real.log_pos hzr
  have hlam : 0 < gammaGLMLambdaR ν c := zero_lt_one.trans (one_lt_gammaGLMLambdaR hν hc)
  have hconst : 0 < gammaGLMMid ν (gammaGLMZr ν c) * gammaGLMZr ν c :=
    mul_pos (gammaGLMMid_pos hν hzr0) hzr0
  intro z₁ hz₁ z₂ hz₂ hlt
  dsimp only
  have hlog₁ : 0 < Real.log z₁ := Real.log_pos hz₁
  have hlog₂ : 0 < Real.log z₂ := Real.log_pos hz₂
  have hlog_lt : Real.log z₁ < Real.log z₂ := Real.log_lt_log (zero_lt_one.trans hz₁) hlt
  have hdiv_lt : Real.log (gammaGLMZr ν c) / Real.log z₂ <
      Real.log (gammaGLMZr ν c) / Real.log z₁ :=
    div_lt_div_of_pos_left hlog_zr hlog₁ hlog_lt
  have hrpow_lt : (Real.log (gammaGLMZr ν c) / Real.log z₂) ^ gammaGLMLambdaR ν c <
      (Real.log (gammaGLMZr ν c) / Real.log z₁) ^ gammaGLMLambdaR ν c :=
    Real.rpow_lt_rpow (div_pos hlog_zr hlog₂).le hdiv_lt hlam
  have hsimp (z : ℝ) (hz : z ≠ 0) : z * gammaGLMRight ν c z =
      (gammaGLMMid ν (gammaGLMZr ν c) * gammaGLMZr ν c) *
        (Real.log (gammaGLMZr ν c) / Real.log z) ^ gammaGLMLambdaR ν c := by
    rw [gammaGLMRight_def]
    field_simp [hz]
  rw [hsimp z₁ (zero_lt_one.trans hz₁).ne', hsimp z₂ (zero_lt_one.trans hz₂).ne']
  exact mul_lt_mul_of_pos_left hrpow_lt hconst

private lemma strictMonoOn_mul_gammaGLMPDF_Ioc {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    StrictMonoOn (fun z : ℝ ↦ z * gammaGLMPDF ν c z) (Set.Ioc 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  dsimp only
  have hzr : 1 < gammaGLMZr ν c := one_lt_gammaGLMZr hν hc
  by_cases hzl : gammaGLMZl ν c = 0
  · rw [gammaGLMPDF_of_mem_Icc hz₁.1 (hzl ▸ hz₁.1.le) (hz₁.2.trans hzr.le),
      gammaGLMPDF_of_mem_Icc hz₂.1 (hzl ▸ hz₂.1.le) (hz₂.2.trans hzr.le)]
    exact strictMonoOn_mul_gammaGLMMid_Ioc hν hz₁ hz₂ hlt
  · have hzl_pos : 0 < gammaGLMZl ν c := lt_of_le_of_ne (gammaGLMZl_nonneg ν c) (Ne.symm hzl)
    obtain ⟨hν1, hcsqrt⟩ := params_of_gammaGLMZl_pos hzl_pos
    have hzl_lt : gammaGLMZl ν c < 1 := gammaGLMZl_lt_one hc
    have hleft_lt {u v : ℝ} (hu : u ∈ Set.Ioo 0 1) (hv : v ∈ Set.Ioo 0 1) (huv : u < v) :
        u * gammaGLMLeft ν c u < v * gammaGLMLeft ν c v :=
      strictMonoOn_mul_gammaGLMLeft hν1 hc hcsqrt hu hv huv
    have hmid_lt {u v : ℝ} (hu : u ∈ Set.Ioc 0 1) (hv : v ∈ Set.Ioc 0 1) (huv : u < v) :
        u * gammaGLMMid ν u < v * gammaGLMMid ν v :=
      strictMonoOn_mul_gammaGLMMid_Ioc hν hu hv huv
    have hzl_at : gammaGLMZl ν c * gammaGLMLeft ν c (gammaGLMZl ν c) =
        gammaGLMZl ν c * gammaGLMMid ν (gammaGLMZl ν c) := by
      rw [gammaGLMLeft_at_zl hν1 hc hcsqrt]
    rcases lt_or_ge z₁ (gammaGLMZl ν c) with hz₁_lt | hz₁_ge
    · rcases lt_or_ge z₂ (gammaGLMZl ν c) with hz₂_lt | hz₂_ge
      · rw [gammaGLMPDF_of_lt_zl hz₁.1 hz₁_lt, gammaGLMPDF_of_lt_zl hz₂.1 hz₂_lt]
        exact hleft_lt ⟨hz₁.1, hz₁_lt.trans hzl_lt⟩ ⟨hz₂.1, hz₂_lt.trans hzl_lt⟩ hlt
      · rw [gammaGLMPDF_of_lt_zl hz₁.1 hz₁_lt,
          gammaGLMPDF_of_mem_Icc hz₂.1 hz₂_ge (hz₂.2.trans hzr.le)]
        calc
          z₁ * gammaGLMLeft ν c z₁ < gammaGLMZl ν c * gammaGLMLeft ν c (gammaGLMZl ν c) :=
            hleft_lt ⟨hz₁.1, hz₁_lt.trans hzl_lt⟩ ⟨hzl_pos, hzl_lt⟩ hz₁_lt
          _ = gammaGLMZl ν c * gammaGLMMid ν (gammaGLMZl ν c) := hzl_at
          _ ≤ z₂ * gammaGLMMid ν z₂ := by
            rcases eq_or_lt_of_le hz₂_ge with rfl | hz₂_gt
            · exact le_rfl
            · exact (hmid_lt ⟨hzl_pos, hzl_lt.le⟩ hz₂ hz₂_gt).le
    · have hz₂_ge : gammaGLMZl ν c ≤ z₂ := hz₁_ge.trans hlt.le
      rw [gammaGLMPDF_of_mem_Icc hz₁.1 hz₁_ge (hz₁.2.trans hzr.le),
        gammaGLMPDF_of_mem_Icc hz₂.1 hz₂_ge (hz₂.2.trans hzr.le)]
      exact hmid_lt hz₁ hz₂ hlt

private lemma strictAntiOn_mul_gammaGLMPDF_Ici {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    StrictAntiOn (fun z : ℝ ↦ z * gammaGLMPDF ν c z) (Set.Ici 1) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  dsimp only
  have hzl : gammaGLMZl ν c ≤ 1 := gammaGLMZl_le_one hc.le
  have hzr : 1 < gammaGLMZr ν c := one_lt_gammaGLMZr hν hc
  have hmid_lt {u v : ℝ} (hu : u ∈ Set.Ici 1) (hv : v ∈ Set.Ici 1) (huv : u < v) :
      v * gammaGLMMid ν v < u * gammaGLMMid ν u :=
    strictAntiOn_mul_gammaGLMMid_Ici hν hu hv huv
  have hright_lt {u v : ℝ} (hu : u ∈ Set.Ioi 1) (hv : v ∈ Set.Ioi 1) (huv : u < v) :
      v * gammaGLMRight ν c v < u * gammaGLMRight ν c u :=
    strictAntiOn_mul_gammaGLMRight hν hc hu hv huv
  have hzr_at : gammaGLMZr ν c * gammaGLMRight ν c (gammaGLMZr ν c) =
      gammaGLMZr ν c * gammaGLMMid ν (gammaGLMZr ν c) := by
    rw [gammaGLMRight_at_zr hν hc]
  rcases le_or_gt z₂ (gammaGLMZr ν c) with hz₂_le | hz₂_gt
  · have hz₁_le : z₁ ≤ gammaGLMZr ν c := hlt.le.trans hz₂_le
    rw [gammaGLMPDF_of_mem_Icc (zero_lt_one.trans_le hz₁) (hzl.trans hz₁) hz₁_le,
      gammaGLMPDF_of_mem_Icc (zero_lt_one.trans_le hz₂) (hzl.trans hz₂) hz₂_le]
    exact hmid_lt hz₁ hz₂ hlt
  · rcases le_or_gt z₁ (gammaGLMZr ν c) with hz₁_le | hz₁_gt
    · rw [gammaGLMPDF_of_mem_Icc (zero_lt_one.trans_le hz₁) (hzl.trans hz₁) hz₁_le,
        gammaGLMPDF_of_zr_lt_of_nonneg hc.le hz₂_gt]
      calc
        z₂ * gammaGLMRight ν c z₂ < gammaGLMZr ν c * gammaGLMRight ν c (gammaGLMZr ν c) :=
          hright_lt hzr (hzr.trans hz₂_gt) hz₂_gt
        _ = gammaGLMZr ν c * gammaGLMMid ν (gammaGLMZr ν c) := hzr_at
        _ ≤ z₁ * gammaGLMMid ν z₁ := by
          rcases eq_or_lt_of_le hz₁_le with rfl | hz₁_lt
          · exact le_rfl
          · exact (hmid_lt hz₁ hzr.le hz₁_lt).le
    · rw [gammaGLMPDF_of_zr_lt_of_nonneg hc.le hz₁_gt,
        gammaGLMPDF_of_zr_lt_of_nonneg hc.le hz₂_gt]
      exact hright_lt (hzr.trans hz₁_gt) (hzr.trans hz₂_gt) hlt

/-- For `ν, c, y > 0`, `μ ↦ gammaGLMPDF ν c (y / μ) / μ` is strictly increasing on `(0, y]`. -/
theorem strictMonoOn_gammaGLMPDF_scale_Ioc {ν c y : ℝ} (hν : 0 < ν) (hc : 0 < c) (hy : 0 < y) :
    StrictMonoOn (fun μ : ℝ ↦ gammaGLMPDF ν c (y / μ) / μ) (Set.Ioc 0 y) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hlt
  dsimp only
  have h1 : 1 ≤ y / μ₂ := (one_le_div hμ₂.1).mpr hμ₂.2
  have hdiv : y / μ₂ < y / μ₁ := div_lt_div_of_pos_left hy hμ₁.1 hlt
  have hmono := strictAntiOn_mul_gammaGLMPDF_Ici hν hc h1 (h1.trans hdiv.le) hdiv
  have hrew (μ : ℝ) (hμ : μ ≠ 0) :
      gammaGLMPDF ν c (y / μ) / μ = (y / μ * gammaGLMPDF ν c (y / μ)) / y := by
    field_simp [hμ, hy.ne']
  rw [hrew μ₁ hμ₁.1.ne', hrew μ₂ hμ₂.1.ne']
  exact div_lt_div_of_pos_right hmono hy

/-- For `ν, c, y > 0`, `μ ↦ gammaGLMPDF ν c (y / μ) / μ` is strictly increasing on `(0, y)`. -/
theorem strictMonoOn_gammaGLMPDF_scale {ν c y : ℝ} (hν : 0 < ν) (hc : 0 < c) (hy : 0 < y) :
    StrictMonoOn (fun μ : ℝ ↦ gammaGLMPDF ν c (y / μ) / μ) (Set.Ioo 0 y) :=
  (strictMonoOn_gammaGLMPDF_scale_Ioc hν hc hy).mono Set.Ioo_subset_Ioc_self

/-- For `ν, c, y > 0`, `μ ↦ gammaGLMPDF ν c (y / μ) / μ` is strictly decreasing on `[y, ∞)`. -/
theorem strictAntiOn_gammaGLMPDF_scale_Ici {ν c y : ℝ} (hν : 0 < ν) (hc : 0 < c) (hy : 0 < y) :
    StrictAntiOn (fun μ : ℝ ↦ gammaGLMPDF ν c (y / μ) / μ) (Set.Ici y) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hlt
  dsimp only
  have hμ₁_pos : 0 < μ₁ := hy.trans_le hμ₁
  have hμ₂_pos : 0 < μ₂ := hy.trans_le hμ₂
  have h1 : y / μ₂ ∈ Set.Ioc 0 1 := ⟨div_pos hy hμ₂_pos, (div_le_one hμ₂_pos).mpr hμ₂⟩
  have h2 : y / μ₁ ∈ Set.Ioc 0 1 := ⟨div_pos hy hμ₁_pos, (div_le_one hμ₁_pos).mpr hμ₁⟩
  have hdiv : y / μ₂ < y / μ₁ := div_lt_div_of_pos_left hy hμ₁_pos hlt
  have hmono := strictMonoOn_mul_gammaGLMPDF_Ioc hν hc h1 h2 hdiv
  have hrew (μ : ℝ) (hμ : μ ≠ 0) :
      gammaGLMPDF ν c (y / μ) / μ = (y / μ * gammaGLMPDF ν c (y / μ)) / y := by
    field_simp [hμ, hy.ne']
  rw [hrew μ₁ hμ₁_pos.ne', hrew μ₂ hμ₂_pos.ne']
  exact div_lt_div_of_pos_right hmono hy

/-- For `ν, c, y > 0`, `μ ↦ gammaGLMPDF ν c (y / μ) / μ` is strictly decreasing on `(y, ∞)`. -/
theorem strictAntiOn_gammaGLMPDF_scale {ν c y : ℝ} (hν : 0 < ν) (hc : 0 < c) (hy : 0 < y) :
    StrictAntiOn (fun μ : ℝ ↦ gammaGLMPDF ν c (y / μ) / μ) (Set.Ioi y) :=
  (strictAntiOn_gammaGLMPDF_scale_Ici hν hc hy).mono Set.Ioi_subset_Ici_self

/-- Value at the mode `μ = y`: for `ν, c, y > 0`,
`gammaGLMPDF ν c (y / y) / y = (exp (-1) * ν) ^ ν / (y * Γ(ν))`. -/
theorem gammaGLMPDF_scale_at_self {ν c y : ℝ} (hν : 0 < ν) (hc : 0 < c) (hy : 0 < y) :
    gammaGLMPDF ν c (y / y) / y = (Real.exp (-1) * ν) ^ ν / (y * Real.Gamma ν) := by
  have hzl : gammaGLMZl ν c ≤ 1 := gammaGLMZl_le_one hc.le
  have hzr : 1 ≤ gammaGLMZr ν c := one_le_gammaGLMZr hc.le
  rw [div_self hy.ne', gammaGLMPDF_of_mem_Icc zero_lt_one hzl hzr, gammaGLMMid_def]
  have hexp : Real.exp (-ν * 1) = Real.exp (-1) ^ ν := by
    rw [Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp]
    ring_nf
  rw [Real.one_rpow, mul_one, hexp, ← Real.mul_rpow (Real.exp_pos (-1)).le hν.le]
  ring

/-- Uniform upper bound at the mode: for all `ν, c, y, μ > 0`,
`gammaGLMPDF ν c (y / μ) / μ ≤ (exp (-1) * ν) ^ ν / (y * Γ(ν))`. -/
theorem gammaGLMPDF_scale_le {ν c y μ : ℝ} (hν : 0 < ν) (hc : 0 < c) (hy : 0 < y)
    (hμ : 0 < μ) :
    gammaGLMPDF ν c (y / μ) / μ ≤ (Real.exp (-1) * ν) ^ ν / (y * Real.Gamma ν) := by
  rw [← gammaGLMPDF_scale_at_self hν hc hy]
  rcases le_or_gt μ y with hle | hgt
  · exact (strictMonoOn_gammaGLMPDF_scale_Ioc hν hc hy).monotoneOn
      ⟨hμ, hle⟩ ⟨hy, le_rfl⟩ hle
  · exact (strictAntiOn_gammaGLMPDF_scale_Ici hν hc hy).antitoneOn
      le_rfl hgt.le hgt.le

end Papers.arxiv_2501_06349

end
