module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Ian Välimaa, "Sub-Poisson
   distributions: Concentration inequalities, optimal variance proxies, and closure properties",
   arXiv:2508.12103 (Revision 1), https://arxiv.org/abs/2508.12103, DOI:
   https://doi.org/10.1007/s13171-026-00444-x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2508_12103.Defs
public import Papers.arxiv_2508_12103.VarianceProxy

import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Probability.Moments.Basic

/-!
# Closure Properties of Sub-Poisson Distributions

This module formalizes the closure properties of sub-Poisson distributions and their optimal
variance proxies:

- **Convexity and balanced scaling**: convexity of `optUpperSubPoissonVarProxy`,
  `optLowerSubPoissonVarProxy`, and `optSubPoissonVarProxy` under convex combinations, balanced
  scaling `σ_{\mathrm{SP}}^2(a X) ≤ a^2 σ_{\mathrm{SP}}^2(X) ≤ σ_{\mathrm{SP}}^2(X)` for
  `|a| ≤ 1`, centered specializations showing that centered sub-Poisson random variables form a
  convex and balanced subset of `L^1_0(P)`, and closure for `Has*SubPoissonMGF` and
  `Is*SubPoisson`.
- **Independent sums**: subadditivity of optimal upper, lower, and two-sided sub-Poisson variance
  proxies over finite sums of mutually independent integrable random variables, along with closure
  for `Has*SubPoissonMGF` and `Is*SubPoisson`.
- **Absolute values**: `|X - E[X]|` is upper sub-Poisson with variance proxy at most `2 v`
  whenever `X` is sub-Poisson with variance proxy `v`, and
  `σ_{\mathrm{SP}+}^2(|X - E[X]|) ≤ 2 σ_{\mathrm{SP}}^2(X)`.

## Main declarations

- `Papers.arxiv_2508_12103.optUpperSubPoissonVarProxy_convex_comb_le`,
  `Papers.arxiv_2508_12103.optLowerSubPoissonVarProxy_convex_comb_le`,
  `Papers.arxiv_2508_12103.optSubPoissonVarProxy_convex_comb_le`,
  `Papers.arxiv_2508_12103.HasSubPoissonMGF.convex_comb`,
  `Papers.arxiv_2508_12103.IsSubPoisson.convex_comb`: convexity of optimal variance proxies and
  closure under convex combinations.
- `Papers.arxiv_2508_12103.bennettPhi_abs_const_mul_le`,
  `Papers.arxiv_2508_12103.optSubPoissonVarProxy_const_mul_le`,
  `Papers.arxiv_2508_12103.optSubPoissonVarProxy_const_mul_le_self`,
  `Papers.arxiv_2508_12103.HasSubPoissonMGF.const_mul_of_abs_le_one`,
  `Papers.arxiv_2508_12103.IsSubPoisson.const_mul_of_abs_le_one`: balanced scaling closure for
  `|a| ≤ 1`.
- `Papers.arxiv_2508_12103.optUpperSubPoissonVarProxy_sum_le`,
  `Papers.arxiv_2508_12103.optLowerSubPoissonVarProxy_sum_le`,
  `Papers.arxiv_2508_12103.optSubPoissonVarProxy_sum_le`,
  `Papers.arxiv_2508_12103.HasUpperSubPoissonMGF.sum_of_iIndepFun`,
  `Papers.arxiv_2508_12103.HasLowerSubPoissonMGF.sum_of_iIndepFun`,
  `Papers.arxiv_2508_12103.HasSubPoissonMGF.sum_of_iIndepFun`,
  `Papers.arxiv_2508_12103.IsUpperSubPoisson.sum_of_iIndepFun`,
  `Papers.arxiv_2508_12103.IsLowerSubPoisson.sum_of_iIndepFun`,
  `Papers.arxiv_2508_12103.IsSubPoisson.sum_of_iIndepFun`: subadditivity over finite independent
  sums.
- `Papers.arxiv_2508_12103.HasSubPoissonMGF.abs_sub_mean`,
  `Papers.arxiv_2508_12103.IsSubPoisson.abs_sub_mean`,
  `Papers.arxiv_2508_12103.optUpperSubPoissonVarProxy_abs_sub_mean_le`: upper sub-Poisson bound
  for `|X - E[X]|`.

## Source correspondence

- `Manuscript-Revision1-arxiv-journal-reference.tex`:
  - Section 5:
    - `\label{the:Convexity}`: `optUpperSubPoissonVarProxy_convex_comb_le`,
      `optLowerSubPoissonVarProxy_convex_comb_le`, `optSubPoissonVarProxy_convex_comb_le`,
      `convex_comb_centered_subPoisson`, `HasUpperSubPoissonMGF.convex_comb`,
      `HasLowerSubPoissonMGF.convex_comb`, `HasSubPoissonMGF.convex_comb`,
      `IsUpperSubPoisson.convex_comb`, `IsLowerSubPoisson.convex_comb`, `IsSubPoisson.convex_comb`,
      `IsSubPoisson.convex_comb_centered`, `bennettPhi_abs_const_mul_le`,
      `optSubPoissonVarProxy_const_mul_le`, `optSubPoissonVarProxy_const_mul_le_self`,
      `const_mul_centered_subPoisson`, `HasSubPoissonMGF.const_mul_of_abs_le_one`,
      `IsSubPoisson.const_mul_of_abs_le_one`, `IsSubPoisson.const_mul_centered_of_abs_le_one`.
    - `\label{the:IndependentSum}` (Eq. (5.1)–(5.2)): `optUpperSubPoissonVarProxy_sum_le`,
      `optLowerSubPoissonVarProxy_sum_le`, `optSubPoissonVarProxy_sum_le`,
      `HasUpperSubPoissonMGF.sum_of_iIndepFun`, `HasLowerSubPoissonMGF.sum_of_iIndepFun`,
      `HasSubPoissonMGF.sum_of_iIndepFun`, `IsUpperSubPoisson.sum_of_iIndepFun`,
      `IsLowerSubPoisson.sum_of_iIndepFun`, `IsSubPoisson.sum_of_iIndepFun`.
    - `\label{the:AbsoluteValue}`: `HasSubPoissonMGF.abs_sub_mean`, `IsSubPoisson.abs_sub_mean`,
      `optUpperSubPoissonVarProxy_abs_sub_mean_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_12103

/-! ### Convexity and balanced scaling -/

section Convexity

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_convex_comb {X Y : Ω → ℝ} {P : Measure Ω} (hX : Integrable X P)
    (hY : Integrable Y P) (a : ℝ) :
    Integrable (fun ω ↦ (1 - a) * X ω + a * Y ω) P :=
  (hX.const_mul (1 - a)).add (hY.const_mul a)

private lemma integral_convex_comb {X Y : Ω → ℝ} {P : Measure Ω} (hX : Integrable X P)
    (hY : Integrable Y P) (a : ℝ) :
    P[fun ω ↦ (1 - a) * X ω + a * Y ω] = (1 - a) * P[X] + a * P[Y] := by
  rw [integral_add (hX.const_mul (1 - a)) (hY.const_mul a), integral_const_mul,
    integral_const_mul]

/-- The mean-zero property is preserved under convex (and affine) combinations. -/
theorem integral_convex_comb_eq_zero {X Y : Ω → ℝ} {P : Measure Ω} (hX : Integrable X P)
    (hY : Integrable Y P) (hX0 : P[X] = 0) (hY0 : P[Y] = 0) (a : ℝ) :
    P[fun ω ↦ (1 - a) * X ω + a * Y ω] = 0 := by
  rw [integral_convex_comb hX hY a, hX0, hY0]
  ring

private lemma eMgf_centered_convex_comb_le {X Y : Ω → ℝ} {P : Measure Ω}
    (hX : Integrable X P) (hY : Integrable Y P) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (lam : ℝ) :
    eMgf (fun ω ↦ ((1 - a) * X ω + a * Y ω) - P[fun ω' ↦ (1 - a) * X ω' + a * Y ω']) P lam ≤
      eMgf (fun ω ↦ X ω - P[X]) P lam ^ (1 - a) * eMgf (fun ω ↦ Y ω - P[Y]) P lam ^ a := by
  let X' : Ω → ℝ := fun ω ↦ X ω - P[X]
  let Y' : Ω → ℝ := fun ω ↦ Y ω - P[Y]
  let Z' : Ω → ℝ := fun ω ↦
    ((1 - a) * X ω + a * Y ω) - P[fun ω' ↦ (1 - a) * X ω' + a * Y ω']
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (lam * X' ω))
  let g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (lam * Y' ω))
  have ha1 : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  have ha0 : 0 ≤ a := ha.1
  have hZ'_eq : ∀ ω : Ω, Z' ω = (1 - a) * X' ω + a * Y' ω := by
    intro ω
    dsimp only [Z', X', Y']
    rw [integral_convex_comb hX hY a]
    ring
  have hf_meas : AEMeasurable f P := ENNReal.measurable_ofReal.comp_aemeasurable
    (measurable_exp.comp_aemeasurable ((hX.aemeasurable.sub_const _).const_mul lam))
  have hg_meas : AEMeasurable g P := ENNReal.measurable_ofReal.comp_aemeasurable
    (measurable_exp.comp_aemeasurable ((hY.aemeasurable.sub_const _).const_mul lam))
  have hpt : ∀ ω : Ω, ENNReal.ofReal (Real.exp (lam * Z' ω)) =
      f ω ^ (1 - a) * g ω ^ a := by
    intro ω
    dsimp only [f, g]
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _)]
    congr 1
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp, Real.log_exp, ← Real.exp_add, hZ'_eq ω]
    congr 1
    ring
  have heq : eMgf Z' P lam = ∫⁻ ω, f ω ^ (1 - a) * g ω ^ a ∂P := by
    rw [eMgf_def]
    congr 1 with ω
    exact hpt ω
  rw [heq, eMgf_def, eMgf_def]
  exact ENNReal.lintegral_mul_norm_pow_le hf_meas hg_meas ha1 ha0 (sub_add_cancel 1 a)

private lemma eRatioSubPoisson_convex_comb_le {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) (hY : Integrable Y P) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) {lam : ℝ} (hlam : lam ≠ 0) :
    eRatioSubPoisson (fun ω ↦ (1 - a) * X ω + a * Y ω) P lam ≤
      ENNReal.ofReal (1 - a) * eRatioSubPoisson X P lam +
        ENNReal.ofReal a * eRatioSubPoisson Y P lam := by
  rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
  · have hZ : (fun ω ↦ (1 - (0 : ℝ)) * X ω + 0 * Y ω) = X := by
      ext ω
      ring
    rw [hZ]
    simp
  rcases eq_or_lt_of_le ha.2 with rfl | ha_lt
  · have hZ : (fun ω ↦ (1 - (1 : ℝ)) * X ω + 1 * Y ω) = Y := by
      ext ω
      ring
    rw [hZ]
    simp
  have ha1_pos : 0 < 1 - a := sub_pos.mpr ha_lt
  let X' : Ω → ℝ := fun ω ↦ X ω - P[X]
  let Y' : Ω → ℝ := fun ω ↦ Y ω - P[Y]
  let Z : Ω → ℝ := fun ω ↦ (1 - a) * X ω + a * Y ω
  let Z' : Ω → ℝ := fun ω ↦ Z ω - P[Z]
  by_cases hXt : eMgf X' P lam = ⊤
  · have hXr : eRatioSubPoisson X P lam = ⊤ := by
      simp [eRatioSubPoisson_def, X', hXt]
    have h1a0 : ENNReal.ofReal (1 - a) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ha1_pos
    rw [hXr, ENNReal.mul_top h1a0, top_add]
    exact le_top
  by_cases hYt : eMgf Y' P lam = ⊤
  · have hYr : eRatioSubPoisson Y P lam = ⊤ := by
      simp [eRatioSubPoisson_def, Y', hYt]
    have ha0 : ENNReal.ofReal a ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ha_pos
    rw [hYr, ENNReal.mul_top ha0, add_top]
    exact le_top
  have hZ_int : Integrable Z P := integrable_convex_comb hX hY a
  have hbound := eMgf_centered_convex_comb_le hX hY ha lam
  have hpowX_lt : eMgf X' P lam ^ (1 - a) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg ha1_pos.le hXt
  have hpowY_lt : eMgf Y' P lam ^ a < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg ha_pos.le hYt
  have hZt_lt : eMgf Z' P lam < ⊤ :=
    hbound.trans_lt (ENNReal.mul_lt_top hpowX_lt hpowY_lt)
  have hZt : eMgf Z' P lam ≠ ⊤ := hZt_lt.ne
  have hX'_mean : P[X'] = 0 := by
    rw [integral_sub hX (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hY'_mean : P[Y'] = 0 := by
    rw [integral_sub hY (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hZ'_mean : P[Z'] = 0 := by
    rw [integral_sub hZ_int (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hX1 : 1 ≤ eMgf X' P lam :=
    one_le_eMgf_of_integral_eq_zero (hX.sub (integrable_const _)) hX'_mean lam
  have hY1 : 1 ≤ eMgf Y' P lam :=
    one_le_eMgf_of_integral_eq_zero (hY.sub (integrable_const _)) hY'_mean lam
  have hZ1 : 1 ≤ eMgf Z' P lam :=
    one_le_eMgf_of_integral_eq_zero (hZ_int.sub (integrable_const _)) hZ'_mean lam
  set MX : ℝ := (eMgf X' P lam).toReal
  set MY : ℝ := (eMgf Y' P lam).toReal
  set MZ : ℝ := (eMgf Z' P lam).toReal
  have hMX1 : 1 ≤ MX := by
    simpa [MX] using ENNReal.toReal_mono hXt hX1
  have hMY1 : 1 ≤ MY := by
    simpa [MY] using ENNReal.toReal_mono hYt hY1
  have hMZ1 : 1 ≤ MZ := by
    simpa [MZ] using ENNReal.toReal_mono hZt hZ1
  have hMX_pos : 0 < MX := zero_lt_one.trans_le hMX1
  have hMY_pos : 0 < MY := zero_lt_one.trans_le hMY1
  have hMZ_pos : 0 < MZ := zero_lt_one.trans_le hMZ1
  have hofReal : ENNReal.ofReal MZ ≤ ENNReal.ofReal (MX ^ (1 - a) * MY ^ a) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hMX_pos.le _),
      ← ENNReal.ofReal_rpow_of_pos hMX_pos, ← ENNReal.ofReal_rpow_of_pos hMY_pos,
      ENNReal.ofReal_toReal hXt, ENNReal.ofReal_toReal hYt, ENNReal.ofReal_toReal hZt]
    exact hbound
  have hMZ_le : MZ ≤ MX ^ (1 - a) * MY ^ a :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hMX_pos.le _)
      (Real.rpow_nonneg hMY_pos.le _))).mp hofReal
  have hlog : Real.log MZ ≤ (1 - a) * Real.log MX + a * Real.log MY := by
    have h1 := Real.log_le_log hMZ_pos hMZ_le
    rw [Real.log_mul (Real.rpow_pos_of_pos hMX_pos _).ne'
      (Real.rpow_pos_of_pos hMY_pos _).ne',
      Real.log_rpow hMX_pos, Real.log_rpow hMY_pos] at h1
    exact h1
  have hphi_pos : 0 < ProbabilityTheory.bennettPhi |lam| :=
    ProbabilityTheory.bennettPhi_pos (abs_ne_zero.mpr hlam)
  have hdiv : Real.log MZ / ProbabilityTheory.bennettPhi |lam| ≤
      (1 - a) * (Real.log MX / ProbabilityTheory.bennettPhi |lam|) +
        a * (Real.log MY / ProbabilityTheory.bennettPhi |lam|) := by
    have h1 := div_le_div_of_nonneg_right hlog hphi_pos.le
    calc
      Real.log MZ / ProbabilityTheory.bennettPhi |lam|
        ≤ ((1 - a) * Real.log MX + a * Real.log MY) / ProbabilityTheory.bennettPhi |lam| := h1
      _ = (1 - a) * (Real.log MX / ProbabilityTheory.bennettPhi |lam|) +
            a * (Real.log MY / ProbabilityTheory.bennettPhi |lam|) := by ring
  have hlogX_nonneg : 0 ≤ Real.log MX / ProbabilityTheory.bennettPhi |lam| :=
    div_nonneg (Real.log_nonneg hMX1) hphi_pos.le
  have hlogY_nonneg : 0 ≤ Real.log MY / ProbabilityTheory.bennettPhi |lam| :=
    div_nonneg (Real.log_nonneg hMY1) hphi_pos.le
  have hrZ : eRatioSubPoisson Z P lam =
      ENNReal.ofReal (Real.log MZ / ProbabilityTheory.bennettPhi |lam|) := by
    simp [eRatioSubPoisson_def, Z', hZt, MZ]
  have hrX : eRatioSubPoisson X P lam =
      ENNReal.ofReal (Real.log MX / ProbabilityTheory.bennettPhi |lam|) := by
    simp [eRatioSubPoisson_def, X', hXt, MX]
  have hrY : eRatioSubPoisson Y P lam =
      ENNReal.ofReal (Real.log MY / ProbabilityTheory.bennettPhi |lam|) := by
    simp [eRatioSubPoisson_def, Y', hYt, MY]
  rw [hrZ, hrX, hrY]
  calc
    ENNReal.ofReal (Real.log MZ / ProbabilityTheory.bennettPhi |lam|)
      ≤ ENNReal.ofReal ((1 - a) * (Real.log MX / ProbabilityTheory.bennettPhi |lam|) +
          a * (Real.log MY / ProbabilityTheory.bennettPhi |lam|)) :=
        ENNReal.ofReal_le_ofReal hdiv
    _ = ENNReal.ofReal ((1 - a) * (Real.log MX / ProbabilityTheory.bennettPhi |lam|)) +
          ENNReal.ofReal (a * (Real.log MY / ProbabilityTheory.bennettPhi |lam|)) :=
        ENNReal.ofReal_add (mul_nonneg ha1_pos.le hlogX_nonneg) (mul_nonneg ha_pos.le hlogY_nonneg)
    _ = ENNReal.ofReal (1 - a) * ENNReal.ofReal (Real.log MX / ProbabilityTheory.bennettPhi |lam|) +
          ENNReal.ofReal a * ENNReal.ofReal (Real.log MY / ProbabilityTheory.bennettPhi |lam|) := by
        rw [ENNReal.ofReal_mul ha1_pos.le, ENNReal.ofReal_mul ha_pos.le]

/-- Convexity of `optUpperSubPoissonVarProxy`: for integrable `X, Y` and `a ∈ [0, 1]`,
`σ_{\mathrm{SP}+}^2((1 - a) X + a Y) ≤ (1 - a) σ_{\mathrm{SP}+}^2(X) + a σ_{\mathrm{SP}+}^2(Y)`. -/
theorem optUpperSubPoissonVarProxy_convex_comb_le {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) (hY : Integrable Y P) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    optUpperSubPoissonVarProxy (fun ω ↦ (1 - a) * X ω + a * Y ω) P ≤
      ENNReal.ofReal (1 - a) * optUpperSubPoissonVarProxy X P +
        ENNReal.ofReal a * optUpperSubPoissonVarProxy Y P := by
  rw [optUpperSubPoissonVarProxy_def]
  refine iSup_le fun ⟨lam, hlam⟩ ↦ ?_
  calc
    eRatioSubPoisson (fun ω ↦ (1 - a) * X ω + a * Y ω) P lam
      ≤ ENNReal.ofReal (1 - a) * eRatioSubPoisson X P lam +
          ENNReal.ofReal a * eRatioSubPoisson Y P lam :=
        eRatioSubPoisson_convex_comb_le hX hY ha hlam.ne'
    _ ≤ ENNReal.ofReal (1 - a) * optUpperSubPoissonVarProxy X P +
          ENNReal.ofReal a * optUpperSubPoissonVarProxy Y P := by
        gcongr
        · exact le_iSup (fun (μ : {μ : ℝ // 0 < μ}) ↦ eRatioSubPoisson X P μ.1) ⟨lam, hlam⟩
        · exact le_iSup (fun (μ : {μ : ℝ // 0 < μ}) ↦ eRatioSubPoisson Y P μ.1) ⟨lam, hlam⟩

/-- Convexity of `optLowerSubPoissonVarProxy`: for integrable `X, Y` and `a ∈ [0, 1]`,
`σ_{\mathrm{SP}-}^2((1 - a) X + a Y) ≤ (1 - a) σ_{\mathrm{SP}-}^2(X) + a σ_{\mathrm{SP}-}^2(Y)`. -/
theorem optLowerSubPoissonVarProxy_convex_comb_le {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) (hY : Integrable Y P) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    optLowerSubPoissonVarProxy (fun ω ↦ (1 - a) * X ω + a * Y ω) P ≤
      ENNReal.ofReal (1 - a) * optLowerSubPoissonVarProxy X P +
        ENNReal.ofReal a * optLowerSubPoissonVarProxy Y P := by
  rw [optLowerSubPoissonVarProxy_def, optLowerSubPoissonVarProxy_def,
    optLowerSubPoissonVarProxy_def]
  have hneg : (-(fun ω ↦ (1 - a) * X ω + a * Y ω)) =
      fun ω ↦ (1 - a) * (-X) ω + a * (-Y) ω := by
    ext ω
    dsimp
    ring
  rw [hneg]
  exact optUpperSubPoissonVarProxy_convex_comb_le hX.neg hY.neg ha

/-- Convexity of `optSubPoissonVarProxy`: for integrable `X, Y` and `a ∈ [0, 1]`,
`σ_{\mathrm{SP}}^2((1 - a) X + a Y) ≤ (1 - a) σ_{\mathrm{SP}}^2(X) + a σ_{\mathrm{SP}}^2(Y)`. -/
theorem optSubPoissonVarProxy_convex_comb_le {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) (hY : Integrable Y P) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    optSubPoissonVarProxy (fun ω ↦ (1 - a) * X ω + a * Y ω) P ≤
      ENNReal.ofReal (1 - a) * optSubPoissonVarProxy X P +
        ENNReal.ofReal a * optSubPoissonVarProxy Y P := by
  rw [optSubPoissonVarProxy_def]
  refine iSup_le fun ⟨lam, hlam⟩ ↦ ?_
  calc
    eRatioSubPoisson (fun ω ↦ (1 - a) * X ω + a * Y ω) P lam
      ≤ ENNReal.ofReal (1 - a) * eRatioSubPoisson X P lam +
          ENNReal.ofReal a * eRatioSubPoisson Y P lam :=
        eRatioSubPoisson_convex_comb_le hX hY ha hlam
    _ ≤ ENNReal.ofReal (1 - a) * optSubPoissonVarProxy X P +
          ENNReal.ofReal a * optSubPoissonVarProxy Y P := by
        gcongr
        · exact le_iSup (fun (μ : {μ : ℝ // μ ≠ 0}) ↦ eRatioSubPoisson X P μ.1) ⟨lam, hlam⟩
        · exact le_iSup (fun (μ : {μ : ℝ // μ ≠ 0}) ↦ eRatioSubPoisson Y P μ.1) ⟨lam, hlam⟩

/-- Centered specialization of convexity for `optSubPoissonVarProxy`: convex combinations of
centered integrable random variables remain centered and satisfy the convex variance-proxy
bound. -/
theorem convex_comb_centered_subPoisson {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Integrable X P) (hY : Integrable Y P) (hX0 : P[X] = 0) (hY0 : P[Y] = 0) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    P[fun ω ↦ (1 - a) * X ω + a * Y ω] = 0 ∧
      optSubPoissonVarProxy (fun ω ↦ (1 - a) * X ω + a * Y ω) P ≤
        ENNReal.ofReal (1 - a) * optSubPoissonVarProxy X P +
          ENNReal.ofReal a * optSubPoissonVarProxy Y P :=
  ⟨integral_convex_comb_eq_zero hX hY hX0 hY0 a, optSubPoissonVarProxy_convex_comb_le hX hY ha⟩

/-- Convex combinations preserve upper sub-Poisson MGF bounds with the convex combination of the
variance proxies. -/
theorem HasUpperSubPoissonMGF.convex_comb {X Y : Ω → ℝ} {v w : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : HasUpperSubPoissonMGF X v P)
    (hY : HasUpperSubPoissonMGF Y w P) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    HasUpperSubPoissonMGF (fun ω ↦ (1 - a) * X ω + a * Y ω)
      (Real.toNNReal (1 - a) * v + Real.toNNReal a * w) P := by
  have hZ := integrable_convex_comb hX.integrable hY.integrable a
  refine (optUpperSubPoissonVarProxy_le_coe_iff hZ _).mp ?_
  have hv := (optUpperSubPoissonVarProxy_le_coe_iff hX.integrable v).mpr hX
  have hw := (optUpperSubPoissonVarProxy_le_coe_iff hY.integrable w).mpr hY
  calc
    optUpperSubPoissonVarProxy (fun ω ↦ (1 - a) * X ω + a * Y ω) P
      ≤ ENNReal.ofReal (1 - a) * optUpperSubPoissonVarProxy X P +
          ENNReal.ofReal a * optUpperSubPoissonVarProxy Y P :=
        optUpperSubPoissonVarProxy_convex_comb_le hX.integrable hY.integrable ha
    _ ≤ ENNReal.ofReal (1 - a) * (v : ℝ≥0∞) + ENNReal.ofReal a * (w : ℝ≥0∞) := by gcongr
    _ = ((Real.toNNReal (1 - a) * v + Real.toNNReal a * w : ℝ≥0) : ℝ≥0∞) := by
        simp [ENNReal.ofReal]

/-- Convex combinations preserve lower sub-Poisson MGF bounds with the convex combination of the
variance proxies. -/
theorem HasLowerSubPoissonMGF.convex_comb {X Y : Ω → ℝ} {v w : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : HasLowerSubPoissonMGF X v P)
    (hY : HasLowerSubPoissonMGF Y w P) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    HasLowerSubPoissonMGF (fun ω ↦ (1 - a) * X ω + a * Y ω)
      (Real.toNNReal (1 - a) * v + Real.toNNReal a * w) P := by
  rw [hasLowerSubPoissonMGF_iff] at hX hY ⊢
  have hneg : (-(fun ω ↦ (1 - a) * X ω + a * Y ω)) =
      fun ω ↦ (1 - a) * (-X) ω + a * (-Y) ω := by
    ext ω
    dsimp
    ring
  rw [hneg]
  exact HasUpperSubPoissonMGF.convex_comb hX hY ha

/-- Convex combinations preserve two-sided sub-Poisson MGF bounds with the convex combination of
the variance proxies. -/
theorem HasSubPoissonMGF.convex_comb {X Y : Ω → ℝ} {v w : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : HasSubPoissonMGF X v P) (hY : HasSubPoissonMGF Y w P)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    HasSubPoissonMGF (fun ω ↦ (1 - a) * X ω + a * Y ω)
      (Real.toNNReal (1 - a) * v + Real.toNNReal a * w) P :=
  ⟨hX.upper.convex_comb hY.upper ha, hX.lower.convex_comb hY.lower ha⟩

/-- The class of upper sub-Poisson random variables is closed under convex combinations. -/
theorem IsUpperSubPoisson.convex_comb {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsUpperSubPoisson X P) (hY : IsUpperSubPoisson Y P) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    IsUpperSubPoisson (fun ω ↦ (1 - a) * X ω + a * Y ω) P :=
  let ⟨_, hv⟩ := hX
  let ⟨_, hw⟩ := hY
  ⟨_, hv.convex_comb hw ha⟩

/-- The class of lower sub-Poisson random variables is closed under convex combinations. -/
theorem IsLowerSubPoisson.convex_comb {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsLowerSubPoisson X P) (hY : IsLowerSubPoisson Y P) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    IsLowerSubPoisson (fun ω ↦ (1 - a) * X ω + a * Y ω) P := by
  rw [isLowerSubPoisson_iff] at hX hY ⊢
  have hneg : (-(fun ω ↦ (1 - a) * X ω + a * Y ω)) =
      fun ω ↦ (1 - a) * (-X) ω + a * (-Y) ω := by
    ext ω
    dsimp
    ring
  rw [hneg]
  exact IsUpperSubPoisson.convex_comb hX hY ha

/-- The class of sub-Poisson random variables is closed under convex combinations. -/
theorem IsSubPoisson.convex_comb {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsSubPoisson X P) (hY : IsSubPoisson Y P) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    IsSubPoisson (fun ω ↦ (1 - a) * X ω + a * Y ω) P :=
  let ⟨_, hv⟩ := hX
  let ⟨_, hw⟩ := hY
  ⟨_, hv.convex_comb hw ha⟩

/-- Centered sub-Poisson random variables form a convex subset of `L^1_0(P)`. -/
theorem IsSubPoisson.convex_comb_centered {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsSubPoisson X P) (hY : IsSubPoisson Y P) (hX0 : P[X] = 0) (hY0 : P[Y] = 0) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    P[fun ω ↦ (1 - a) * X ω + a * Y ω] = 0 ∧
      IsSubPoisson (fun ω ↦ (1 - a) * X ω + a * Y ω) P :=
  ⟨integral_convex_comb_eq_zero hX.integrable hY.integrable hX0 hY0 a, hX.convex_comb hY ha⟩

/-- Contraction inequality for `bennettPhi` under scaling by `|a| ≤ 1`:
`bennettPhi |a * λ| ≤ a^2 * bennettPhi |λ|`. -/
theorem bennettPhi_abs_const_mul_le {a : ℝ} (ha : |a| ≤ 1) (lam : ℝ) :
    ProbabilityTheory.bennettPhi |a * lam| ≤ a ^ 2 * ProbabilityTheory.bennettPhi |lam| := by
  have hle : |a * lam| ≤ |lam| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg lam) ha
  have hmono := ProbabilityTheory.monotone_intervalIntegral_bennettKernel hle
  rw [ProbabilityTheory.bennettPhi_eq_sq_mul_intervalIntegral |a * lam|,
    ProbabilityTheory.bennettPhi_eq_sq_mul_intervalIntegral |lam|]
  calc
    |a * lam| ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * |a * lam|)
      ≤ |a * lam| ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * |lam|) :=
        mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
    _ = a ^ 2 * (|lam| ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * |lam|)) := by
        rw [abs_mul, mul_pow, sq_abs]
        ring

private lemma eRatioSubPoisson_const_mul_le {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Integrable X P) {a : ℝ} (ha : |a| ≤ 1) (ha_ne : a ≠ 0) {lam : ℝ} (hlam : lam ≠ 0) :
    eRatioSubPoisson (fun ω ↦ a * X ω) P lam ≤
      ENNReal.ofReal (a ^ 2) * eRatioSubPoisson X P (a * lam) := by
  let X' : Ω → ℝ := fun ω ↦ X ω - P[X]
  let aX' : Ω → ℝ := fun ω ↦ a * X ω - P[fun ω' ↦ a * X ω']
  have haX'_eq : aX' = fun ω ↦ a * X' ω := by
    ext ω
    dsimp only [aX', X']
    rw [integral_const_mul]
    ring
  have heMgf_eq : eMgf aX' P lam = eMgf X' P (a * lam) := by
    rw [haX'_eq, eMgf_const_mul]
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha_ne
  by_cases hXt : eMgf X' P (a * lam) = ⊤
  · have hXr : eRatioSubPoisson X P (a * lam) = ⊤ := by
      simp [eRatioSubPoisson_def, X', hXt]
    have ha2_ne : ENNReal.ofReal (a ^ 2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ha2_pos
    rw [hXr, ENNReal.mul_top ha2_ne]
    exact le_top
  · have hX'_mean : P[X'] = 0 := by
      rw [integral_sub hX (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
    have hX1 : 1 ≤ eMgf X' P (a * lam) :=
      one_le_eMgf_of_integral_eq_zero (hX.sub (integrable_const _)) hX'_mean (a * lam)
    set M : ℝ := (eMgf X' P (a * lam)).toReal
    have hM1 : 1 ≤ M := by
      simpa [M] using ENNReal.toReal_mono hXt hX1
    have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM1
    have hphi_lam : 0 < ProbabilityTheory.bennettPhi |lam| :=
      ProbabilityTheory.bennettPhi_pos (abs_ne_zero.mpr hlam)
    have hphi_alam : 0 < ProbabilityTheory.bennettPhi |a * lam| :=
      ProbabilityTheory.bennettPhi_pos (abs_ne_zero.mpr (mul_ne_zero ha_ne hlam))
    have hphi_le := bennettPhi_abs_const_mul_le ha lam
    have hdiv : Real.log M / ProbabilityTheory.bennettPhi |lam| ≤
        a ^ 2 * (Real.log M / ProbabilityTheory.bennettPhi |a * lam|) := by
      have h1 := div_le_div_of_nonneg_left (mul_nonneg ha2_pos.le hlogM_nonneg) hphi_alam hphi_le
      have hrew : (a ^ 2 * Real.log M) / (a ^ 2 * ProbabilityTheory.bennettPhi |lam|) =
          Real.log M / ProbabilityTheory.bennettPhi |lam| := by
        field_simp [ha2_pos.ne']
      rw [hrew] at h1
      calc
        Real.log M / ProbabilityTheory.bennettPhi |lam|
          ≤ a ^ 2 * Real.log M / ProbabilityTheory.bennettPhi |a * lam| := h1
        _ = a ^ 2 * (Real.log M / ProbabilityTheory.bennettPhi |a * lam|) := by ring
    have hr_aX : eRatioSubPoisson (fun ω ↦ a * X ω) P lam =
        ENNReal.ofReal (Real.log M / ProbabilityTheory.bennettPhi |lam|) := by
      simp [eRatioSubPoisson_def, aX', heMgf_eq, hXt, M]
    have hr_X : eRatioSubPoisson X P (a * lam) =
        ENNReal.ofReal (Real.log M / ProbabilityTheory.bennettPhi |a * lam|) := by
      simp [eRatioSubPoisson_def, X', hXt, M]
    rw [hr_aX, hr_X]
    calc
      ENNReal.ofReal (Real.log M / ProbabilityTheory.bennettPhi |lam|)
        ≤ ENNReal.ofReal (a ^ 2 * (Real.log M / ProbabilityTheory.bennettPhi |a * lam|)) :=
          ENNReal.ofReal_le_ofReal hdiv
      _ = ENNReal.ofReal (a ^ 2) *
            ENNReal.ofReal (Real.log M / ProbabilityTheory.bennettPhi |a * lam|) :=
          ENNReal.ofReal_mul ha2_pos.le

/-- Balanced scaling of `optSubPoissonVarProxy`: for integrable `X` and `|a| ≤ 1`,
`σ_{\mathrm{SP}}^2(a X) ≤ a^2 σ_{\mathrm{SP}}^2(X)`. -/
theorem optSubPoissonVarProxy_const_mul_le {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Integrable X P) {a : ℝ} (ha : |a| ≤ 1) :
    optSubPoissonVarProxy (fun ω ↦ a * X ω) P ≤
      ENNReal.ofReal (a ^ 2) * optSubPoissonVarProxy X P := by
  rcases eq_or_ne a 0 with rfl | ha_ne
  · simp
  · rw [optSubPoissonVarProxy_def]
    refine iSup_le fun ⟨lam, hlam⟩ ↦ ?_
    calc
      eRatioSubPoisson (fun ω ↦ a * X ω) P lam
        ≤ ENNReal.ofReal (a ^ 2) * eRatioSubPoisson X P (a * lam) :=
          eRatioSubPoisson_const_mul_le hX ha ha_ne hlam
      _ ≤ ENNReal.ofReal (a ^ 2) * optSubPoissonVarProxy X P := by
          gcongr
          exact le_iSup (fun (μ : {μ : ℝ // μ ≠ 0}) ↦ eRatioSubPoisson X P μ.1)
            ⟨a * lam, mul_ne_zero ha_ne hlam⟩

/-- Balanced monotonicity of `optSubPoissonVarProxy`: for integrable `X` and `|a| ≤ 1`,
`σ_{\mathrm{SP}}^2(a X) ≤ σ_{\mathrm{SP}}^2(X)`. -/
theorem optSubPoissonVarProxy_const_mul_le_self {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) {a : ℝ} (ha : |a| ≤ 1) :
    optSubPoissonVarProxy (fun ω ↦ a * X ω) P ≤ optSubPoissonVarProxy X P := by
  have ha2 : a ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg a]
  calc
    optSubPoissonVarProxy (fun ω ↦ a * X ω) P
      ≤ ENNReal.ofReal (a ^ 2) * optSubPoissonVarProxy X P :=
        optSubPoissonVarProxy_const_mul_le hX ha
    _ ≤ 1 * optSubPoissonVarProxy X P := by
        gcongr
        exact ENNReal.ofReal_le_one.mpr ha2
    _ = optSubPoissonVarProxy X P := one_mul _

/-- Centered specialization of balanced scaling for `optSubPoissonVarProxy`: scaling a centered
integrable random variable by `a` with `|a| ≤ 1` preserves mean zero and scales the optimal
variance proxy by at most `a^2`. -/
theorem const_mul_centered_subPoisson {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Integrable X P) (hX0 : P[X] = 0) {a : ℝ} (ha : |a| ≤ 1) :
    P[fun ω ↦ a * X ω] = 0 ∧
      optSubPoissonVarProxy (fun ω ↦ a * X ω) P ≤
        ENNReal.ofReal (a ^ 2) * optSubPoissonVarProxy X P := by
  refine ⟨?_, optSubPoissonVarProxy_const_mul_le hX ha⟩
  rw [integral_const_mul, hX0, mul_zero]

/-- Scaling by `a` with `|a| ≤ 1` preserves two-sided sub-Poisson MGF bounds with variance proxy
`a^2 v`. -/
theorem HasSubPoissonMGF.const_mul_of_abs_le_one {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : HasSubPoissonMGF X v P) {a : ℝ} (ha : |a| ≤ 1) :
    HasSubPoissonMGF (fun ω ↦ a * X ω) (Real.toNNReal (a ^ 2) * v) P := by
  have haX : Integrable (fun ω ↦ a * X ω) P := hX.integrable.const_mul a
  refine (optSubPoissonVarProxy_le_coe_iff haX _).mp ?_
  have hv := (optSubPoissonVarProxy_le_coe_iff hX.integrable v).mpr hX
  calc
    optSubPoissonVarProxy (fun ω ↦ a * X ω) P
      ≤ ENNReal.ofReal (a ^ 2) * optSubPoissonVarProxy X P :=
        optSubPoissonVarProxy_const_mul_le hX.integrable ha
    _ ≤ ENNReal.ofReal (a ^ 2) * (v : ℝ≥0∞) := by gcongr
    _ = ((Real.toNNReal (a ^ 2) * v : ℝ≥0) : ℝ≥0∞) := by
        simp [ENNReal.ofReal]

/-- Scaling by `a` with `|a| ≤ 1` preserves two-sided sub-Poisson MGF bounds with the original
variance proxy `v`. -/
theorem HasSubPoissonMGF.const_mul_le_of_abs_le_one {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : HasSubPoissonMGF X v P) {a : ℝ} (ha : |a| ≤ 1) :
    HasSubPoissonMGF (fun ω ↦ a * X ω) v P := by
  have hle : Real.toNNReal (a ^ 2) * v ≤ v := by
    have ha2 : Real.toNNReal (a ^ 2) ≤ 1 := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sq_nonneg a), NNReal.coe_one, ← sq_abs]
      nlinarith [abs_nonneg a]
    exact mul_le_of_le_one_left' ha2
  exact (hX.const_mul_of_abs_le_one ha).mono hle

/-- The class of sub-Poisson random variables is balanced: if `X` is sub-Poisson and `|a| ≤ 1`,
then `a * X` is sub-Poisson. -/
theorem IsSubPoisson.const_mul_of_abs_le_one {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsSubPoisson X P) {a : ℝ} (ha : |a| ≤ 1) :
    IsSubPoisson (fun ω ↦ a * X ω) P :=
  let ⟨_, hv⟩ := hX
  ⟨_, hv.const_mul_of_abs_le_one ha⟩

/-- Centered sub-Poisson random variables form a balanced subset of `L^1_0(P)`. -/
theorem IsSubPoisson.const_mul_centered_of_abs_le_one {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsSubPoisson X P) (hX0 : P[X] = 0) {a : ℝ} (ha : |a| ≤ 1) :
    P[fun ω ↦ a * X ω] = 0 ∧ IsSubPoisson (fun ω ↦ a * X ω) P :=
  ⟨by rw [integral_const_mul, hX0, mul_zero], hX.const_mul_of_abs_le_one ha⟩

end Convexity

/-! ### Independent sums -/

section IndependentSums

variable {Ω ι : Type*} [MeasurableSpace Ω]

private lemma eRatioSubPoisson_sum_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, Integrable (X i) P) {lam : ℝ} (hlam : lam ≠ 0) :
    eRatioSubPoisson (fun ω ↦ ∑ i ∈ s, X i ω) P lam ≤
      ∑ i ∈ s, eRatioSubPoisson (X i) P lam := by
  classical
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω - P[X i]
  let S : Ω → ℝ := fun ω ↦ ∑ i ∈ s, X i ω
  let S' : Ω → ℝ := fun ω ↦ S ω - P[S]
  by_cases hex : ∃ i ∈ s, eMgf (Y i) P lam = ⊤
  · rcases hex with ⟨i, hi, hitop⟩
    have hratio_top : eRatioSubPoisson (X i) P lam = ⊤ := by
      simp [eRatioSubPoisson_def, Y, hitop]
    have hle : eRatioSubPoisson (X i) P lam ≤ ∑ j ∈ s, eRatioSubPoisson (X j) P lam :=
      Finset.single_le_sum (f := fun j ↦ eRatioSubPoisson (X j) P lam) (fun _ _ ↦ zero_le) hi
    have hsum_top : ∑ j ∈ s, eRatioSubPoisson (X j) P lam = ⊤ :=
      top_unique (hratio_top.ge.trans hle)
    rw [hsum_top]
    exact le_top
  · push Not at hex
    have hY_indep : iIndepFun Y P := by
      have hc := h_indep.comp (fun i (x : ℝ) ↦ x - P[X i]) (fun i ↦ measurable_id.sub_const _)
      exact hc
    have hY_meas : ∀ i ∈ s, AEMeasurable (Y i) P := fun i hi ↦
      (hX i hi).aemeasurable.sub_const _
    have hY_exp_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (lam * Y i ω)) P := fun i hi ↦
      (eMgf_lt_top_iff_integrable (hY_meas i hi) lam).mp (lt_top_iff_ne_top.mpr (hex i hi))
    have hS_int : Integrable S P := integrable_finsetSum s hX
    have hS'_eq : S' = fun ω ↦ ∑ i ∈ s, Y i ω := by
      ext ω
      dsimp only [S', S, Y]
      rw [integral_finsetSum s hX, Finset.sum_sub_distrib]
    have hS'_exp_int : Integrable (fun ω ↦ Real.exp (lam * S' ω)) P := by
      rw [hS'_eq]
      exact hY_indep.integrable_exp_mul_sum_of_aemeasurable hY_meas hY_exp_int
    have hS'_mgf_eq : mgf S' P lam = ∏ i ∈ s, mgf (Y i) P lam := by
      rw [hS'_eq]
      exact hY_indep.mgf_sum_of_aemeasurable hY_meas
    have hS'_not_top : eMgf S' P lam ≠ ⊤ :=
      ((eMgf_lt_top_iff_integrable (hS_int.aemeasurable.sub_const _) lam).mpr hS'_exp_int).ne
    have hY_mean : ∀ i ∈ s, P[Y i] = 0 := fun i hi ↦ by
      rw [integral_sub (hX i hi) (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_self]
    have hY_mgf_ge_one : ∀ i ∈ s, 1 ≤ mgf (Y i) P lam := fun i hi ↦
      one_le_mgf_of_integral_eq_zero ((hX i hi).sub (integrable_const _)) (hY_mean i hi)
        (hY_exp_int i hi)
    have hY_mgf_ne_zero : ∀ i ∈ s, mgf (Y i) P lam ≠ 0 := fun i hi ↦
      (zero_lt_one.trans_le (hY_mgf_ge_one i hi)).ne'
    have hS'_toReal : (eMgf S' P lam).toReal = mgf S' P lam := by
      rw [eMgf_eq_ofReal_mgf hS'_exp_int, ENNReal.toReal_ofReal mgf_nonneg]
    have hY_toReal : ∀ i ∈ s, (eMgf (Y i) P lam).toReal = mgf (Y i) P lam := fun i hi ↦ by
      rw [eMgf_eq_ofReal_mgf (hY_exp_int i hi), ENNReal.toReal_ofReal mgf_nonneg]
    have hphi_pos : 0 < ProbabilityTheory.bennettPhi |lam| :=
      ProbabilityTheory.bennettPhi_pos (abs_ne_zero.mpr hlam)
    have hlog_sum : Real.log (mgf S' P lam) / ProbabilityTheory.bennettPhi |lam| =
        ∑ i ∈ s, Real.log (mgf (Y i) P lam) / ProbabilityTheory.bennettPhi |lam| := by
      rw [hS'_mgf_eq, Real.log_prod hY_mgf_ne_zero, Finset.sum_div]
    have hnonneg : ∀ i ∈ s,
        0 ≤ Real.log (mgf (Y i) P lam) / ProbabilityTheory.bennettPhi |lam| := fun i hi ↦
      div_nonneg (Real.log_nonneg (hY_mgf_ge_one i hi)) hphi_pos.le
    refine le_of_eq ?_
    calc
      eRatioSubPoisson S P lam
        = ENNReal.ofReal
            (Real.log (eMgf S' P lam).toReal / ProbabilityTheory.bennettPhi |lam|) := by
            simp [eRatioSubPoisson_def, S', hS'_not_top]
      _ = ENNReal.ofReal (∑ i ∈ s,
            Real.log (mgf (Y i) P lam) / ProbabilityTheory.bennettPhi |lam|) := by
            rw [hS'_toReal, hlog_sum]
      _ = ∑ i ∈ s, ENNReal.ofReal
            (Real.log (mgf (Y i) P lam) / ProbabilityTheory.bennettPhi |lam|) :=
            ENNReal.ofReal_sum_of_nonneg hnonneg
      _ = ∑ i ∈ s, eRatioSubPoisson (X i) P lam := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp [eRatioSubPoisson_def, Y, hex i hi, hY_toReal i hi]

/-- Subadditivity of `optUpperSubPoissonVarProxy` over finite sums of mutually independent
integrable random variables:
`σ_{\mathrm{SP}+}^2(∑_{i ∈ s} X_i) ≤ ∑_{i ∈ s} σ_{\mathrm{SP}+}^2(X_i)`. -/
theorem optUpperSubPoissonVarProxy_sum_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, Integrable (X i) P) :
    optUpperSubPoissonVarProxy (fun ω ↦ ∑ i ∈ s, X i ω) P ≤
      ∑ i ∈ s, optUpperSubPoissonVarProxy (X i) P := by
  rw [optUpperSubPoissonVarProxy_def]
  refine iSup_le fun ⟨lam, hlam⟩ ↦ ?_
  calc
    eRatioSubPoisson (fun ω ↦ ∑ i ∈ s, X i ω) P lam
      ≤ ∑ i ∈ s, eRatioSubPoisson (X i) P lam :=
        eRatioSubPoisson_sum_le h_indep hX hlam.ne'
    _ ≤ ∑ i ∈ s, optUpperSubPoissonVarProxy (X i) P :=
        Finset.sum_le_sum fun i _ ↦
          le_iSup (fun (μ : {μ : ℝ // 0 < μ}) ↦ eRatioSubPoisson (X i) P μ.1) ⟨lam, hlam⟩

/-- Subadditivity of `optLowerSubPoissonVarProxy` over finite sums of mutually independent
integrable random variables:
`σ_{\mathrm{SP}-}^2(∑_{i ∈ s} X_i) ≤ ∑_{i ∈ s} σ_{\mathrm{SP}-}^2(X_i)`. -/
theorem optLowerSubPoissonVarProxy_sum_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, Integrable (X i) P) :
    optLowerSubPoissonVarProxy (fun ω ↦ ∑ i ∈ s, X i ω) P ≤
      ∑ i ∈ s, optLowerSubPoissonVarProxy (X i) P := by
  simp only [optLowerSubPoissonVarProxy_def]
  have hneg : (-(fun ω ↦ ∑ i ∈ s, X i ω)) = fun ω ↦ ∑ i ∈ s, (-X i) ω := by
    ext ω
    simp [Finset.sum_neg_distrib]
  rw [hneg]
  have hneg_indep : iIndepFun (fun i ω ↦ (-X i) ω) P :=
    h_indep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  exact optUpperSubPoissonVarProxy_sum_le hneg_indep fun i hi ↦ (hX i hi).neg

/-- Subadditivity of `optSubPoissonVarProxy` over finite sums of mutually independent integrable
random variables: `σ_{\mathrm{SP}}^2(∑_{i ∈ s} X_i) ≤ ∑_{i ∈ s} σ_{\mathrm{SP}}^2(X_i)`. -/
theorem optSubPoissonVarProxy_sum_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, Integrable (X i) P) :
    optSubPoissonVarProxy (fun ω ↦ ∑ i ∈ s, X i ω) P ≤
      ∑ i ∈ s, optSubPoissonVarProxy (X i) P := by
  rw [optSubPoissonVarProxy_eq_sup]
  refine sup_le ?_ ?_
  · calc
      optUpperSubPoissonVarProxy (fun ω ↦ ∑ i ∈ s, X i ω) P
        ≤ ∑ i ∈ s, optUpperSubPoissonVarProxy (X i) P :=
          optUpperSubPoissonVarProxy_sum_le h_indep hX
      _ ≤ ∑ i ∈ s, optSubPoissonVarProxy (X i) P :=
          Finset.sum_le_sum fun i _ ↦ optUpperSubPoissonVarProxy_le_optSubPoissonVarProxy (X i) P
  · calc
      optLowerSubPoissonVarProxy (fun ω ↦ ∑ i ∈ s, X i ω) P
        ≤ ∑ i ∈ s, optLowerSubPoissonVarProxy (X i) P :=
          optLowerSubPoissonVarProxy_sum_le h_indep hX
      _ ≤ ∑ i ∈ s, optSubPoissonVarProxy (X i) P :=
          Finset.sum_le_sum fun i _ ↦ optLowerSubPoissonVarProxy_le_optSubPoissonVarProxy (X i) P

/-- A finite sum of mutually independent random variables with upper sub-Poisson MGFs has upper
sub-Poisson MGF with variance proxy equal to the sum of the individual variance proxies. -/
theorem HasUpperSubPoissonMGF.sum_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι} {v : ι → ℝ≥0}
    (hX : ∀ i ∈ s, HasUpperSubPoissonMGF (X i) (v i) P) :
    HasUpperSubPoissonMGF (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, v i) P := by
  have h_int : ∀ i ∈ s, Integrable (X i) P := fun i hi ↦ (hX i hi).integrable
  have hS_int : Integrable (fun ω ↦ ∑ i ∈ s, X i ω) P := integrable_finsetSum s h_int
  refine (optUpperSubPoissonVarProxy_le_coe_iff hS_int _).mp ?_
  calc
    optUpperSubPoissonVarProxy (fun ω ↦ ∑ i ∈ s, X i ω) P
      ≤ ∑ i ∈ s, optUpperSubPoissonVarProxy (X i) P :=
        optUpperSubPoissonVarProxy_sum_le h_indep h_int
    _ ≤ ∑ i ∈ s, (v i : ℝ≥0∞) :=
        Finset.sum_le_sum fun i hi ↦
          (optUpperSubPoissonVarProxy_le_coe_iff (h_int i hi) (v i)).mpr (hX i hi)
    _ = ((∑ i ∈ s, v i : ℝ≥0) : ℝ≥0∞) := (ENNReal.ofNNReal_finsetSum s v).symm

/-- A finite sum of mutually independent random variables with lower sub-Poisson MGFs has lower
sub-Poisson MGF with variance proxy equal to the sum of the individual variance proxies. -/
theorem HasLowerSubPoissonMGF.sum_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι} {v : ι → ℝ≥0}
    (hX : ∀ i ∈ s, HasLowerSubPoissonMGF (X i) (v i) P) :
    HasLowerSubPoissonMGF (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, v i) P := by
  have h_int : ∀ i ∈ s, Integrable (X i) P := fun i hi ↦ (hX i hi).integrable
  have hS_int : Integrable (fun ω ↦ ∑ i ∈ s, X i ω) P := integrable_finsetSum s h_int
  refine (optLowerSubPoissonVarProxy_le_coe_iff hS_int _).mp ?_
  calc
    optLowerSubPoissonVarProxy (fun ω ↦ ∑ i ∈ s, X i ω) P
      ≤ ∑ i ∈ s, optLowerSubPoissonVarProxy (X i) P :=
        optLowerSubPoissonVarProxy_sum_le h_indep h_int
    _ ≤ ∑ i ∈ s, (v i : ℝ≥0∞) :=
        Finset.sum_le_sum fun i hi ↦
          (optLowerSubPoissonVarProxy_le_coe_iff (h_int i hi) (v i)).mpr (hX i hi)
    _ = ((∑ i ∈ s, v i : ℝ≥0) : ℝ≥0∞) := (ENNReal.ofNNReal_finsetSum s v).symm

/-- A finite sum of mutually independent random variables with two-sided sub-Poisson MGFs has
two-sided sub-Poisson MGF with variance proxy equal to the sum of the individual variance
proxies. -/
theorem HasSubPoissonMGF.sum_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι} {v : ι → ℝ≥0}
    (hX : ∀ i ∈ s, HasSubPoissonMGF (X i) (v i) P) :
    HasSubPoissonMGF (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, v i) P :=
  ⟨HasUpperSubPoissonMGF.sum_of_iIndepFun h_indep fun i hi ↦ (hX i hi).upper,
    HasLowerSubPoissonMGF.sum_of_iIndepFun h_indep fun i hi ↦ (hX i hi).lower⟩

/-- A finite sum of mutually independent upper sub-Poisson random variables is upper
sub-Poisson. -/
theorem IsUpperSubPoisson.sum_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, IsUpperSubPoisson (X i) P) :
    IsUpperSubPoisson (fun ω ↦ ∑ i ∈ s, X i ω) P := by
  have h_int : ∀ i ∈ s, Integrable (X i) P := fun i hi ↦ (hX i hi).integrable
  have hS_int : Integrable (fun ω ↦ ∑ i ∈ s, X i ω) P := integrable_finsetSum s h_int
  refine (isUpperSubPoisson_iff_optUpperSubPoissonVarProxy_lt_top hS_int).mpr ?_
  have hsum_lt : ∑ i ∈ s, optUpperSubPoissonVarProxy (X i) P < ⊤ :=
    ENNReal.sum_lt_top.mpr fun i hi ↦
      (isUpperSubPoisson_iff_optUpperSubPoissonVarProxy_lt_top (h_int i hi)).mp (hX i hi)
  exact (optUpperSubPoissonVarProxy_sum_le h_indep h_int).trans_lt hsum_lt

/-- A finite sum of mutually independent lower sub-Poisson random variables is lower
sub-Poisson. -/
theorem IsLowerSubPoisson.sum_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, IsLowerSubPoisson (X i) P) :
    IsLowerSubPoisson (fun ω ↦ ∑ i ∈ s, X i ω) P := by
  have h_int : ∀ i ∈ s, Integrable (X i) P := fun i hi ↦ (hX i hi).integrable
  have hS_int : Integrable (fun ω ↦ ∑ i ∈ s, X i ω) P := integrable_finsetSum s h_int
  refine (isLowerSubPoisson_iff_optLowerSubPoissonVarProxy_lt_top hS_int).mpr ?_
  have hsum_lt : ∑ i ∈ s, optLowerSubPoissonVarProxy (X i) P < ⊤ :=
    ENNReal.sum_lt_top.mpr fun i hi ↦
      (isLowerSubPoisson_iff_optLowerSubPoissonVarProxy_lt_top (h_int i hi)).mp (hX i hi)
  exact (optLowerSubPoissonVarProxy_sum_le h_indep h_int).trans_lt hsum_lt

/-- A finite sum of mutually independent sub-Poisson random variables is sub-Poisson. -/
theorem IsSubPoisson.sum_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, IsSubPoisson (X i) P) :
    IsSubPoisson (fun ω ↦ ∑ i ∈ s, X i ω) P := by
  have h_int : ∀ i ∈ s, Integrable (X i) P := fun i hi ↦ (hX i hi).integrable
  have hS_int : Integrable (fun ω ↦ ∑ i ∈ s, X i ω) P := integrable_finsetSum s h_int
  refine (isSubPoisson_iff_optSubPoissonVarProxy_lt_top hS_int).mpr ?_
  have hsum_lt : ∑ i ∈ s, optSubPoissonVarProxy (X i) P < ⊤ :=
    ENNReal.sum_lt_top.mpr fun i hi ↦
      (isSubPoisson_iff_optSubPoissonVarProxy_lt_top (h_int i hi)).mp (hX i hi)
  exact (optSubPoissonVarProxy_sum_le h_indep h_int).trans_lt hsum_lt

end IndependentSums

/-! ### Absolute values -/

section AbsoluteValues

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma bennettPhi_abs_le_add_neg (u : ℝ) :
    ProbabilityTheory.bennettPhi |u| ≤
      ProbabilityTheory.bennettPhi u + ProbabilityTheory.bennettPhi (-u) := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    linarith [ProbabilityTheory.bennettPhi_nonneg (-u)]
  · rw [abs_of_nonpos hu]
    linarith [ProbabilityTheory.bennettPhi_nonneg u]

/-- If `X` has sub-Poisson MGF with variance proxy `v`, then `|X - E[X]|` has upper sub-Poisson
MGF with variance proxy `2 * v`. -/
theorem HasSubPoissonMGF.abs_sub_mean {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : HasSubPoissonMGF X v P) :
    HasUpperSubPoissonMGF (fun ω ↦ |X ω - P[X]|) (2 * v) P := by
  let Y : Ω → ℝ := fun ω ↦ X ω - P[X]
  let Z : Ω → ℝ := fun ω ↦ |Y ω|
  have hX : Integrable X P := h.integrable
  have hY_int : Integrable Y P := hX.sub (integrable_const _)
  have hZ_int : Integrable Z P := hY_int.norm
  have hZ_nonneg : ∀ ω : Ω, 0 ≤ Z ω := fun ω ↦ abs_nonneg _
  have hPZ_nonneg : 0 ≤ P[Z] := integral_nonneg hZ_nonneg
  have hZ_exp_int : ∀ lam : ℝ, 0 ≤ lam → Integrable (fun ω ↦ Real.exp (lam * Z ω)) P := by
    intro lam hlam
    have hpos : Integrable (fun ω ↦ Real.exp (lam * Y ω)) P := h.integrable_exp_mul lam
    have hneg : Integrable (fun ω ↦ Real.exp (-lam * Y ω)) P := h.integrable_exp_mul (-lam)
    refine (hpos.add hneg).mono ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact (measurable_exp.comp_aemeasurable
        ((hZ_int.aemeasurable).const_mul lam)).aestronglyMeasurable
    · change ‖Real.exp (lam * Z ω)‖ ≤ ‖Real.exp (lam * Y ω) + Real.exp (-lam * Y ω)‖
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      rcases le_total 0 (Y ω) with hy | hy
      · have habs : Z ω = Y ω := abs_of_nonneg hy
        rw [habs]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · have habs : Z ω = -Y ω := abs_of_nonpos hy
        have hmul : lam * Z ω = -lam * Y ω := by
          rw [habs]
          ring
        rw [hmul]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine ⟨hZ_int, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · have heq : (fun ω ↦ Real.exp (lam * (Z ω - P[Z]))) =
        fun ω ↦ Real.exp (-lam * P[Z]) * Real.exp (lam * Z ω) := by
      ext ω
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact (hZ_exp_int lam hlam).const_mul _
  · have hpos_int : Integrable (fun ω ↦ Real.exp (lam * Y ω)) P := h.integrable_exp_mul lam
    have hneg_int : Integrable (fun ω ↦ Real.exp ((-lam) * Y ω)) P :=
      h.integrable_exp_mul (-lam)
    have hphiZ_int : Integrable (fun ω ↦ ProbabilityTheory.bennettPhi (lam * Z ω)) P := by
      have hfn : (fun ω ↦ ProbabilityTheory.bennettPhi (lam * Z ω)) =
          fun ω ↦ Real.exp (lam * Z ω) - 1 - lam * Z ω := by
        ext ω
        exact ProbabilityTheory.bennettPhi_def _
      rw [hfn]
      exact ((hZ_exp_int lam hlam).sub (integrable_const 1)).sub (hZ_int.const_mul lam)
    have h_sum_int : Integrable (fun ω ↦ 1 + lam * Z ω) P :=
      (integrable_const 1).add (hZ_int.const_mul lam)
    have h_expZ_eq : ∫ ω, Real.exp (lam * Z ω) ∂P =
        1 + lam * P[Z] + ∫ ω, ProbabilityTheory.bennettPhi (lam * Z ω) ∂P := by
      have hfn : (fun ω ↦ Real.exp (lam * Z ω)) =
          fun ω ↦ (1 + lam * Z ω) + ProbabilityTheory.bennettPhi (lam * Z ω) := by
        ext ω
        rw [ProbabilityTheory.bennettPhi_def]
        ring
      rw [hfn, integral_add h_sum_int hphiZ_int, integral_add (integrable_const 1)
        (hZ_int.const_mul lam), integral_const, probReal_univ, one_smul, integral_const_mul]
    have hmgf_eq : mgf (fun ω ↦ Z ω - P[Z]) P lam =
        Real.exp (-lam * P[Z]) *
          (1 + lam * P[Z] + ∫ ω, ProbabilityTheory.bennettPhi (lam * Z ω) ∂P) := by
      have heq : (fun ω ↦ Real.exp (lam * (Z ω - P[Z]))) =
          fun ω ↦ Real.exp (-lam * P[Z]) * Real.exp (lam * Z ω) := by
        ext ω
        rw [← Real.exp_add]
        congr 1
        ring
      rw [mgf, heq, integral_const_mul, h_expZ_eq]
    have h1_le : Real.exp (-lam * P[Z]) * (1 + lam * P[Z]) ≤ 1 := by
      have h1 := Real.add_one_le_exp (lam * P[Z])
      have h2 := mul_le_mul_of_nonneg_left (by linarith : 1 + lam * P[Z] ≤ Real.exp (lam * P[Z]))
        (Real.exp_pos (-lam * P[Z])).le
      rw [← Real.exp_add] at h2
      have hzero : -lam * P[Z] + lam * P[Z] = 0 := by ring
      rwa [hzero, Real.exp_zero] at h2
    have hexp_le_one : Real.exp (-lam * P[Z]) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hphi_int_nonneg : 0 ≤ ∫ ω, ProbabilityTheory.bennettPhi (lam * Z ω) ∂P :=
      integral_nonneg fun ω ↦ ProbabilityTheory.bennettPhi_nonneg _
    have h2_le : Real.exp (-lam * P[Z]) * ∫ ω, ProbabilityTheory.bennettPhi (lam * Z ω) ∂P ≤
        ∫ ω, ProbabilityTheory.bennettPhi (lam * Z ω) ∂P := by
      simpa using mul_le_mul_of_nonneg_right hexp_le_one hphi_int_nonneg
    have hstep1 : mgf (fun ω ↦ Z ω - P[Z]) P lam ≤
        1 + ∫ ω, ProbabilityTheory.bennettPhi (lam * Z ω) ∂P := by
      rw [hmgf_eq]
      have hdist : Real.exp (-lam * P[Z]) *
            (1 + lam * P[Z] + ∫ ω, ProbabilityTheory.bennettPhi (lam * Z ω) ∂P) =
          Real.exp (-lam * P[Z]) * (1 + lam * P[Z]) +
            Real.exp (-lam * P[Z]) * ∫ ω, ProbabilityTheory.bennettPhi (lam * Z ω) ∂P := by
        ring
      linarith
    have hpt_phi : ∀ ω : Ω, ProbabilityTheory.bennettPhi (lam * Z ω) ≤
        Real.exp (lam * Y ω) + Real.exp ((-lam) * Y ω) - 2 := by
      intro ω
      have habs : lam * Z ω = |lam * Y ω| := by
        dsimp only [Z]
        rw [abs_mul, abs_of_nonneg hlam]
      rw [habs]
      refine (bennettPhi_abs_le_add_neg (lam * Y ω)).trans_eq ?_
      rw [ProbabilityTheory.bennettPhi_def, ProbabilityTheory.bennettPhi_def, neg_mul]
      ring
    have hsum_int : Integrable (fun ω ↦ Real.exp (lam * Y ω) + Real.exp ((-lam) * Y ω)) P :=
      hpos_int.add hneg_int
    have hrhs_int : Integrable (fun ω ↦ Real.exp (lam * Y ω) + Real.exp ((-lam) * Y ω) - 2) P :=
      hsum_int.sub (integrable_const 2)
    have hstep2 : 1 + ∫ ω, ProbabilityTheory.bennettPhi (lam * Z ω) ∂P ≤
        -1 + mgf Y P lam + mgf Y P (-lam) := by
      have hint_mono : ∫ ω, ProbabilityTheory.bennettPhi (lam * Z ω) ∂P ≤
          ∫ ω, (Real.exp (lam * Y ω) + Real.exp ((-lam) * Y ω) - 2) ∂P :=
        integral_mono hphiZ_int hrhs_int hpt_phi
      have hint_eval : ∫ ω, (Real.exp (lam * Y ω) + Real.exp ((-lam) * Y ω) - 2) ∂P =
          mgf Y P lam + mgf Y P (-lam) - 2 := by
        rw [integral_sub hsum_int (integrable_const 2), integral_add hpos_int hneg_int,
          integral_const, probReal_univ, one_smul]
        rfl
      linarith
    have hmgf_pos : mgf Y P lam ≤ Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam) := by
      simpa [abs_of_nonneg hlam] using h.mgf_le lam
    have hmgf_neg : mgf Y P (-lam) ≤ Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam) := by
      simpa [abs_neg, abs_of_nonneg hlam] using h.mgf_le (-lam)
    have hstep3 : -1 + mgf Y P lam + mgf Y P (-lam) ≤
        Real.exp (((2 * v : ℝ≥0) : ℝ) * ProbabilityTheory.bennettPhi lam) := by
      set t : ℝ := Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam)
      have hquad : -1 + 2 * t ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
      have ht2 : t ^ 2 = Real.exp (((2 * v : ℝ≥0) : ℝ) * ProbabilityTheory.bennettPhi lam) := by
        dsimp only [t]
        rw [sq, ← Real.exp_add]
        congr 1
        push_cast
        ring
      linarith
    exact hstep1.trans (hstep2.trans hstep3)

/-- If `X` is sub-Poisson, then `|X - E[X]|` is upper sub-Poisson. -/
theorem IsSubPoisson.abs_sub_mean {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsSubPoisson X P) :
    IsUpperSubPoisson (fun ω ↦ |X ω - P[X]|) P :=
  let ⟨v, hv⟩ := h
  ⟨2 * v, hv.abs_sub_mean⟩

/-- Optimal upper sub-Poisson variance proxy bound for the absolute centered variable:
`σ_{\mathrm{SP}+}^2(|X - E[X]|) ≤ 2 σ_{\mathrm{SP}}^2(X)`. -/
theorem optUpperSubPoissonVarProxy_abs_sub_mean_le {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) :
    optUpperSubPoissonVarProxy (fun ω ↦ |X ω - P[X]|) P ≤ 2 * optSubPoissonVarProxy X P := by
  by_cases htop : optSubPoissonVarProxy X P = ⊤
  · rw [htop, ENNReal.mul_top (by norm_num)]
    exact le_top
  · have hlt : optSubPoissonVarProxy X P < ⊤ := lt_top_iff_ne_top.mpr htop
    have hSP : IsSubPoisson X P := (isSubPoisson_iff_optSubPoissonVarProxy_lt_top hX).mpr hlt
    have hHas := (hasSubPoissonMGF_optSubPoissonVarProxy hSP).abs_sub_mean
    have hAbs_int : Integrable (fun ω ↦ |X ω - P[X]|) P := (hX.sub (integrable_const _)).norm
    calc
      optUpperSubPoissonVarProxy (fun ω ↦ |X ω - P[X]|) P
        ≤ ((2 * (optSubPoissonVarProxy X P).toNNReal : ℝ≥0) : ℝ≥0∞) :=
          (optUpperSubPoissonVarProxy_le_coe_iff hAbs_int _).mpr hHas
      _ = 2 * ((optSubPoissonVarProxy X P).toNNReal : ℝ≥0∞) := by
          push_cast
          rfl
      _ = 2 * optSubPoissonVarProxy X P := by
          rw [ENNReal.coe_toNNReal htop]

end AbsoluteValues

end Papers.arxiv_2508_12103
