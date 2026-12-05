module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Yuetian Luo, and
   Rina Foygel Barber, "Are all models wrong? Fundamental limits in distribution-free empirical
   model falsification", arXiv:2502.06765 (2025-06-05), https://arxiv.org/abs/2502.06765.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2502_06765.Regression
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Wishart.Agreement

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Wishart.Basic
import TauCeti.Probability.Distributions.Wishart.Determinant

/-!
# Gaussian–Wishart Total-Variation Bound for Linear Models

Analytic and probabilistic core of Corollary `cor:Gaussian-error` (`main.tex`, lines 450–455;
`supp.tex`, lines 412–459):

1. **Pinsker's inequality for nonnegative unit-mean random variables (`supp.tex:417-420`)**:
   `half_integral_abs_sub_one_le_sqrt_neg_integral_log` and its unnormalized corollary
   `half_integral_abs_div_integral_sub_one_le_sqrt_log_sub`.
2. **Logarithmic moment of the chi-squared distribution (`supp.tex:430-434`)**:
   `integrable_log_chiSquaredMeasure` and `integral_log_chiSquaredMeasure`, proved by
   differentiating `q ↦ E[G_k^q]` at `q = 0`.
3. **Digamma telescoping upper bound (`supp.tex:443-456`)**:
   `log_gamma_sub_add_half_digamma_le` and `sum_log_gamma_div_add_half_digamma_le`, via the
   mean-value theorem on `log ∘ Gamma` together with monotonicity, concavity, and the recurrence
   of `Real.digamma`.
4. **Wishart determinant law and Gaussian Gram-determinant bound (`supp.tex:421-458`)**:
   whitening `X_i ~ N(0, S)` by `(S⁻¹)^{1/2}`, transposing rows and columns to identify
   `X S⁻¹ Xᵀ ~ W_n(I_n, d)`, applying Goodman's chi-squared product determinant law, and
   combining all steps to obtain
   `(1 / 2) * E[|h_{S⁻¹}(X) / E[h_{S⁻¹}(X)] - 1|] ≤ (1 / 2) * √(n / (d - n - 1))`
   for `d ≥ n + 2`.

## Main declarations

- `Papers.arxiv_2502_06765.half_integral_abs_sub_one_le_sqrt_neg_integral_log`
- `Papers.arxiv_2502_06765.half_integral_abs_div_integral_sub_one_le_sqrt_log_sub`
- `Papers.arxiv_2502_06765.integrable_log_chiSquaredMeasure`
- `Papers.arxiv_2502_06765.integral_log_chiSquaredMeasure`
- `Papers.arxiv_2502_06765.log_gamma_sub_add_half_digamma_le`
- `Papers.arxiv_2502_06765.sum_log_gamma_div_add_half_digamma_le`
- `Papers.arxiv_2502_06765.map_gramMatΩ_inv_gaussian`
- `Papers.arxiv_2502_06765.map_det_gramMatΩ_inv_gaussian`
- `Papers.arxiv_2502_06765.ae_det_gramMatΩ_inv_pos_gaussian`
- `Papers.arxiv_2502_06765.integrable_invSqrtDetGramΩ_gaussian`
- `Papers.arxiv_2502_06765.integral_invSqrtDetGramΩ_gaussian`
- `Papers.arxiv_2502_06765.integral_invSqrtDetGramΩ_gaussian_pos`
- `Papers.arxiv_2502_06765.integrable_log_invSqrtDetGramΩ_gaussian`
- `Papers.arxiv_2502_06765.integral_log_invSqrtDetGramΩ_gaussian`
- `Papers.arxiv_2502_06765.half_integral_abs_invSqrtDetGramΩ_ratio_sub_one_le_gaussian`

## Source correspondence

Formalizes the analytic/probabilistic calculations in the proof of Corollary `cor:Gaussian-error`
in `main.tex` (lines 450–455) and
`supp.tex` (lines 412–459).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2502_06765

/-! ### 1. Pinsker's Inequality for Nonnegative Random Variables (`supp.tex:417-420`) -/

section Pinsker

/-- **Pinsker's inequality for positive unit-mean random variables**: if `Z > 0` almost surely
with `E[Z] = 1` and `E[|log Z|] < ∞`, then
`(1 / 2) * E[|Z - 1|] ≤ √((1 / 2) * (-E[log Z]))`. -/
theorem half_integral_abs_sub_one_le_sqrt_neg_integral_log
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ_pos : ∀ᵐ ω ∂μ, 0 < Z ω) (hZ_int : Integrable Z μ)
    (hZ_mean : ∫ ω, Z ω ∂μ = 1) (hlog_int : Integrable (fun ω ↦ Real.log (Z ω)) μ) :
    (1 / 2) * ∫ ω, |Z ω - 1| ∂μ ≤ Real.sqrt ((1 / 2) * (-∫ ω, Real.log (Z ω) ∂μ)) := by
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Z ω)
  let ν : Measure Ω := μ.withDensity f
  have hZ_nn : 0 ≤ᵐ[μ] Z := hZ_pos.mono fun _ h ↦ h.le
  have hf_aem : AEMeasurable f μ := hZ_int.aemeasurable.ennreal_ofReal
  have hf_lint : ∫⁻ ω, f ω ∂μ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hZ_int hZ_nn, hZ_mean, ENNReal.ofReal_one]
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hf_lint]
  have hf_int : Integrable f μ := by
    refine ⟨hf_aem.aestronglyMeasurable, ?_⟩
    change (∫⁻ ω, ‖f ω‖ₑ ∂μ) < ⊤
    simp [hf_lint]
  have htv : tvDist ν μ = ∫ ω, |Z ω - 1| ∂μ := by
    rw [tvDist_withDensity_self_eq_integral hf_int]
    refine integral_congr_ae ?_
    filter_upwards [hZ_nn] with ω hω
    rw [ENNReal.toReal_ofReal hω, abs_sub_comm]
  have hμν : μ ≪ ν := by
    refine withDensity_absolutelyContinuous' hf_aem ?_
    filter_upwards [hZ_pos] with ω hω
    exact (ENNReal.ofReal_pos.mpr hω).ne'
  have hllr : llr μ ν =ᵐ[μ] fun ω ↦ -Real.log (Z ω) := by
    have hrn : ν.rnDeriv μ =ᵐ[μ] f := Measure.rnDeriv_withDensity₀ μ hf_aem
    filter_upwards [neg_llr hμν, hrn, hZ_nn] with ω hneg hωrn hωnn
    have h1 : llr μ ν ω = -llr ν μ ω := by
      have := congrArg Neg.neg hneg
      simpa using this
    rw [h1, llr, hωrn, ENNReal.toReal_ofReal hωnn]
  have hllr_int : Integrable (llr μ ν) μ := by
    rw [integrable_congr hllr]
    exact hlog_int.neg
  have hkl : klDiv μ ν = ENNReal.ofReal (-∫ ω, Real.log (Z ω) ∂μ) := by
    rw [klDiv_of_ac_of_integrable hμν hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right,
      integral_congr_ae hllr, integral_neg]
  have hneg_nn : 0 ≤ -∫ ω, Real.log (Z ω) ∂μ := by
    have hle : ∫ ω, Real.log (Z ω) ∂μ ≤ ∫ ω, (Z ω - 1) ∂μ := by
      refine integral_mono_ae hlog_int (hZ_int.sub (integrable_const 1)) ?_
      filter_upwards [hZ_pos] with ω hω
      exact Real.log_le_sub_one_of_pos hω
    rw [integral_sub hZ_int (integrable_const 1), hZ_mean, integral_const, probReal_univ,
      smul_eq_mul, mul_one, sub_self] at hle
    linarith
  have hpinsker : etvDist μ ν ^ 2 ≤ 2 * klDiv μ ν := TauCeti.etvDist_sq_le_two_mul_klDiv
  rw [etvDist_comm, ← ofReal_tvDist ν μ, htv, hkl,
    ← ENNReal.ofReal_pow (integral_nonneg fun _ ↦ abs_nonneg _),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hpinsker
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith

private lemma integral_pos_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh_pos : ∀ᵐ ω ∂μ, 0 < h ω) (hh_int : Integrable h μ) :
    0 < ∫ ω, h ω ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (hh_pos.mono fun _ h ↦ h.le) hh_int]
  have hcompl : μ (Function.support h)ᶜ = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hh_pos)
    simp only [mem_compl_iff, Function.mem_support, not_not] at hω
    simp [hω]
  have hmeas : NullMeasurableSet (Function.support h) μ :=
    (hh_int.aemeasurable.nullMeasurable (measurableSet_singleton (0 : ℝ))).compl
  have h1 : μ (Function.support h) = 1 := by
    have hadd := measure_add_measure_compl₀ hmeas
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  rw [h1]
  exact zero_lt_one

/-- Unnormalized form of Pinsker's inequality: for an almost-everywhere positive integrable random
variable `h` with integrable `log h`,
`(1 / 2) * E[|h / E[h] - 1|] ≤ √((1 / 2) * (log E[h] - E[log h]))`. -/
theorem half_integral_abs_div_integral_sub_one_le_sqrt_log_sub
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h : Ω → ℝ} (hh_pos : ∀ᵐ ω ∂μ, 0 < h ω) (hh_int : Integrable h μ)
    (hlog_int : Integrable (fun ω ↦ Real.log (h ω)) μ) :
    (1 / 2) * ∫ ω, |h ω / (∫ x, h x ∂μ) - 1| ∂μ ≤
      Real.sqrt ((1 / 2) * (Real.log (∫ x, h x ∂μ) - ∫ ω, Real.log (h ω) ∂μ)) := by
  set c : ℝ := ∫ x, h x ∂μ
  have hc_pos : 0 < c := integral_pos_of_ae_pos hh_pos hh_int
  let Z : Ω → ℝ := fun ω ↦ h ω / c
  have hZ_pos : ∀ᵐ ω ∂μ, 0 < Z ω := hh_pos.mono fun _ hω ↦ div_pos hω hc_pos
  have hZ_int : Integrable Z μ := hh_int.div_const c
  have hZ_mean : ∫ ω, Z ω ∂μ = 1 := by
    rw [integral_div, div_self hc_pos.ne']
  have hlogZ_eq : (fun ω ↦ Real.log (Z ω)) =ᵐ[μ] fun ω ↦ Real.log (h ω) - Real.log c := by
    filter_upwards [hh_pos] with ω hω
    exact Real.log_div hω.ne' hc_pos.ne'
  have hlogZ_int : Integrable (fun ω ↦ Real.log (Z ω)) μ := by
    rw [integrable_congr hlogZ_eq]
    exact hlog_int.sub (integrable_const (Real.log c))
  have hlogZ_mean : -∫ ω, Real.log (Z ω) ∂μ = Real.log c - ∫ ω, Real.log (h ω) ∂μ := by
    rw [integral_congr_ae hlogZ_eq, integral_sub hlog_int (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    ring
  simpa only [Z, hlogZ_mean] using
    half_integral_abs_sub_one_le_sqrt_neg_integral_log hZ_pos hZ_int hZ_mean hlogZ_int

end Pinsker

/-! ### 2. Logarithmic Moment of the Chi-Squared Distribution (`supp.tex:430-434`) -/

section ChiSquaredLog

private lemma abs_rpow_mul_log_le {x q δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hq : |q| ≤ δ) :
    |x ^ q * Real.log x| ≤ δ⁻¹ * (x ^ (2 * δ) + x ^ (-2 * δ)) := by
  have hq_lo : -δ ≤ q := (abs_le.mp hq).1
  have hq_hi : q ≤ δ := (abs_le.mp hq).2
  have hxpow_pos : 0 < x ^ q := Real.rpow_pos_of_pos hx q
  rw [abs_mul, abs_of_pos hxpow_pos]
  by_cases hx1 : 1 ≤ x
  · have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlog_le : Real.log x ≤ δ⁻¹ * x ^ δ := by
      have h1 : Real.log (x ^ δ) ≤ x ^ δ :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)).trans (by linarith)
      rw [Real.log_rpow hx] at h1
      calc
        Real.log x = δ⁻¹ * (δ * Real.log x) := by field_simp [hδ.ne']
        _ ≤ δ⁻¹ * x ^ δ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)
    have hxq : x ^ q ≤ x ^ δ := Real.rpow_le_rpow_of_exponent_le hx1 hq_hi
    calc
      x ^ q * |Real.log x| = x ^ q * Real.log x := by rw [abs_of_nonneg hlog_nn]
      _ ≤ x ^ δ * (δ⁻¹ * x ^ δ) :=
        mul_le_mul hxq hlog_le hlog_nn (Real.rpow_pos_of_pos hx δ).le
      _ = δ⁻¹ * x ^ (2 * δ) := by
        rw [show (2 : ℝ) * δ = δ + δ by ring, Real.rpow_add hx]
        ring
      _ ≤ δ⁻¹ * (x ^ (2 * δ) + x ^ (-2 * δ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le)
        linarith [Real.rpow_pos_of_pos hx (-2 * δ)]
  · push Not at hx1
    have hlog_np : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1.le
    have hlog_le : -Real.log x ≤ δ⁻¹ * x ^ (-δ) := by
      have h1 : Real.log (x ^ (-δ)) ≤ x ^ (-δ) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-δ))).trans (by linarith)
      rw [Real.log_rpow hx] at h1
      calc
        -Real.log x = δ⁻¹ * (-δ * Real.log x) := by field_simp [hδ.ne']
        _ ≤ δ⁻¹ * x ^ (-δ) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)
    have hxq : x ^ q ≤ x ^ (-δ) := Real.rpow_le_rpow_of_exponent_ge hx hx1.le hq_lo
    calc
      x ^ q * |Real.log x| = x ^ q * (-Real.log x) := by rw [abs_of_nonpos hlog_np]
      _ ≤ x ^ (-δ) * (δ⁻¹ * x ^ (-δ)) :=
        mul_le_mul hxq hlog_le (neg_nonneg.mpr hlog_np) (Real.rpow_pos_of_pos hx (-δ)).le
      _ = δ⁻¹ * x ^ (-2 * δ) := by
        rw [show -(2 : ℝ) * δ = -δ + -δ by ring, Real.rpow_add hx]
        ring
      _ ≤ δ⁻¹ * (x ^ (2 * δ) + x ^ (-2 * δ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le)
        linarith [Real.rpow_pos_of_pos hx (2 * δ)]

private lemma hasDerivAt_integral_rpow_chiSquaredMeasure {k : ℝ} (hk : 0 < k) :
    Integrable Real.log (TauCeti.Probability.chiSquaredMeasure k) ∧
      HasDerivAt (fun q : ℝ ↦ ∫ x, x ^ q ∂TauCeti.Probability.chiSquaredMeasure k)
        (∫ x, Real.log x ∂TauCeti.Probability.chiSquaredMeasure k) 0 := by
  let μ : Measure ℝ := TauCeti.Probability.chiSquaredMeasure k
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  set δ : ℝ := k / 8
  have hδ : 0 < δ := by positivity
  let s : Set ℝ := Set.Ioo (-δ) δ
  have hs : s ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hδ
  have hF_meas : ∀ᶠ q : ℝ in 𝓝 0, AEStronglyMeasurable (fun x : ℝ ↦ x ^ q) μ :=
    Eventually.of_forall fun q ↦ (measurable_id.pow_const q).aestronglyMeasurable
  have hF_int : Integrable (fun x : ℝ ↦ x ^ (0 : ℝ)) μ := by
    simp [Real.rpow_zero]
  have hF'_meas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (0 : ℝ) * Real.log x) μ :=
    ((measurable_id.pow_const (0 : ℝ)).mul Real.measurable_log).aestronglyMeasurable
  let bound : ℝ → ℝ := fun x ↦ δ⁻¹ * (x ^ (2 * δ) + x ^ (-2 * δ))
  have h_bound : ∀ᵐ x ∂μ, ∀ q ∈ s, ‖x ^ q * Real.log x‖ ≤ bound x := by
    filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hk] with x hx q hq
    rw [Real.norm_eq_abs]
    exact abs_rpow_mul_log_le hx hδ (abs_le.mpr ⟨hq.1.le, hq.2.le⟩)
  have hbound_int : Integrable bound μ := by
    have h1 : Integrable (fun x : ℝ ↦ x ^ (2 * δ)) μ :=
      (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hk (2 * δ)).mpr
        (by dsimp [δ]; linarith)
    have h2 : Integrable (fun x : ℝ ↦ x ^ (-2 * δ)) μ :=
      (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hk (-2 * δ)).mpr
        (by dsimp [δ]; linarith)
    exact (h1.add h2).const_mul δ⁻¹
  have h_diff : ∀ᵐ x ∂μ, ∀ q ∈ s, HasDerivAt (fun t : ℝ ↦ x ^ t) (x ^ q * Real.log x) q := by
    filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hk] with x hx q _
    simpa [mul_comm] using (hasDerivAt_id q).const_rpow hx
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff
  simpa [Real.rpow_zero, one_mul] using hres

/-- `Real.log` is integrable under `chiSquaredMeasure k` for every `k > 0`. -/
theorem integrable_log_chiSquaredMeasure {k : ℝ} (hk : 0 < k) :
    Integrable Real.log (TauCeti.Probability.chiSquaredMeasure k) :=
  (hasDerivAt_integral_rpow_chiSquaredMeasure hk).1

/-- **Logarithmic moment of a chi-squared random variable**: for `k > 0`,
`E[log G_k] = ψ(k / 2) + log 2`. -/
theorem integral_log_chiSquaredMeasure {k : ℝ} (hk : 0 < k) :
    ∫ x, Real.log x ∂TauCeti.Probability.chiSquaredMeasure k =
      Real.digamma (k / 2) + Real.log 2 := by
  have hderiv1 := (hasDerivAt_integral_rpow_chiSquaredMeasure hk).2
  set g : ℝ → ℝ := fun q ↦ (2 : ℝ) ^ q * Real.Gamma (k / 2 + q) / Real.Gamma (k / 2)
  have heq : (fun q : ℝ ↦ ∫ x, x ^ q ∂TauCeti.Probability.chiSquaredMeasure k) =ᶠ[𝓝 0] g := by
    filter_upwards [Ioo_mem_nhds (show -(k / 2) < (0 : ℝ) by linarith) zero_lt_one] with q hq
    exact TauCeti.Probability.integral_rpow_chiSquaredMeasure hk hq.1
  have hderiv_g1 : HasDerivAt g (∫ x, Real.log x ∂TauCeti.Probability.chiSquaredMeasure k) 0 :=
    hderiv1.congr_of_eventuallyEq heq.symm
  have hk2_pos : 0 < k / 2 := half_pos hk
  have hk2_reg : ∀ m : ℕ, k / 2 ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hΓ_pos : 0 < Real.Gamma (k / 2) := Real.Gamma_pos_of_pos hk2_pos
  have hΓ_deriv : HasDerivAt Real.Gamma (Real.Gamma (k / 2) * Real.digamma (k / 2)) (k / 2) := by
    have h1 : HasDerivAt Real.Gamma (deriv Real.Gamma (k / 2)) (k / 2) :=
      (Real.differentiableAt_Gamma hk2_reg).hasDerivAt
    have hdig : Real.digamma (k / 2) = deriv Real.Gamma (k / 2) / Real.Gamma (k / 2) := by
      rw [Real.digamma_def, logDeriv_apply]
    have hmul : deriv Real.Gamma (k / 2) = Real.Gamma (k / 2) * Real.digamma (k / 2) := by
      rw [hdig]
      field_simp [hΓ_pos.ne']
    rwa [hmul] at h1
  have hΓ_shift : HasDerivAt (fun q : ℝ ↦ Real.Gamma (k / 2 + q))
      (Real.Gamma (k / 2) * Real.digamma (k / 2)) 0 := by
    have hadd : HasDerivAt (fun q : ℝ ↦ k / 2 + q) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (k / 2)
    have hΓ0 : HasDerivAt Real.Gamma (Real.Gamma (k / 2) * Real.digamma (k / 2)) (k / 2 + 0) := by
      simpa [add_zero] using hΓ_deriv
    have hcomp := hΓ0.comp 0 hadd
    simpa [Function.comp_def, mul_one] using hcomp
  have h2pow : HasDerivAt (fun q : ℝ ↦ (2 : ℝ) ^ q) (Real.log 2) 0 := by
    simpa [Real.rpow_zero] using (hasDerivAt_id (0 : ℝ)).const_rpow (by norm_num : (0 : ℝ) < 2)
  have hderiv_g2 : HasDerivAt g (Real.digamma (k / 2) + Real.log 2) 0 := by
    have hnum := h2pow.mul hΓ_shift
    have hdiv := hnum.div_const (Real.Gamma (k / 2))
    convert hdiv using 1
    simp only [Real.rpow_zero, add_zero, one_mul]
    field_simp [hΓ_pos.ne']
    ring
  exact hderiv_g1.unique hderiv_g2

end ChiSquaredLog

/-! ### 3. Digamma Telescoping Upper Bound (`supp.tex:443-456`) -/

section DigammaBound

/-- Pointwise digamma telescoping bound: for `u > 1`,
`log Γ(u - 1/2) - log Γ(u) + (1 / 2) * ψ(u) ≤ 1 / (4 * (u - 1))`. -/
theorem log_gamma_sub_add_half_digamma_le {u : ℝ} (hu : 1 < u) :
    Real.log (Real.Gamma (u - 1 / 2)) - Real.log (Real.Gamma u) + (1 / 2) * Real.digamma u ≤
      1 / (4 * (u - 1)) := by
  have hpos_reg : ∀ {t : ℝ}, 0 < t → ∀ m : ℕ, t ≠ -(m : ℝ) :=
    fun ht m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcont : ContinuousOn (Real.log ∘ Real.Gamma) (Set.Icc (u - 1 / 2) u) := by
    intro t ht
    exact (Real.differentiableAt_log_Gamma (hpos_reg (by linarith [ht.1]))).continuousAt
      |>.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo (u - 1 / 2) u,
      HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma t) t :=
    fun t ht ↦ Real.hasDerivAt_log_Gamma (hpos_reg (by linarith [ht.1]))
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    exists_hasDerivAt_eq_slope (Real.log ∘ Real.Gamma) Real.digamma (by linarith) hcont hderiv
  have hmvt : Real.log (Real.Gamma u) - Real.log (Real.Gamma (u - 1 / 2)) =
      (1 / 2) * Real.digamma ξ := by
    have hden : u - (u - 1 / 2) = (1 : ℝ) / 2 := by ring
    simp only [Function.comp_apply, hden] at hξ_eq
    linarith
  have hmono : Real.digamma (u - 1 / 2) ≤ Real.digamma ξ :=
    (Real.strictMonoOn_digamma_Ioi (Set.mem_Ioi.mpr (by linarith))
      (Set.mem_Ioi.mpr (by linarith [hξ_mem.1])) hξ_mem.1).le
  have hconc : (1 / 2 : ℝ) * Real.digamma (u - 1) + (1 / 2 : ℝ) * Real.digamma u ≤
      Real.digamma (u - 1 / 2) := by
    have h := Real.strictConcaveOn_digamma_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr (by linarith : 0 < u - 1))
      (Set.mem_Ioi.mpr (by linarith : 0 < u))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    have hmid : (1 / 2 : ℝ) * (u - 1) + (1 / 2 : ℝ) * u = u - 1 / 2 := by ring
    rwa [hmid] at h
  have hrec : Real.digamma u = Real.digamma (u - 1) + 1 / (u - 1) := by
    simpa [sub_add_cancel] using Real.digamma_apply_add_one (hpos_reg (by linarith : 0 < u - 1))
  have hquarter : (1 / 4 : ℝ) * (1 / (u - 1)) = 1 / (4 * (u - 1)) := by
    rw [one_div_mul_one_div]
  linarith

/-- Summed digamma telescoping bound: for `n + 2 ≤ d`,
`∑_{i < n} (log (Γ((d - i - 1)/2) / Γ((d - i)/2)) + (1 / 2) * ψ((d - i)/2)) ≤ n / (2(d - n - 1))`.
-/
theorem sum_log_gamma_div_add_half_digamma_le {n d : ℕ} (hd : n + 2 ≤ d) :
    ∑ i : Fin n,
        (Real.log (Real.Gamma (((d : ℝ) - i - 1) / 2) / Real.Gamma (((d : ℝ) - i) / 2)) +
          (1 / 2) * Real.digamma (((d : ℝ) - i) / 2)) ≤
      (n : ℝ) / (2 * ((d : ℝ) - (n : ℝ) - 1)) := by
  have hdn_pos : 0 < (d : ℝ) - (n : ℝ) - 1 := by
    have : (n : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  calc
    ∑ i : Fin n,
        (Real.log (Real.Gamma (((d : ℝ) - i - 1) / 2) / Real.Gamma (((d : ℝ) - i) / 2)) +
          (1 / 2) * Real.digamma (((d : ℝ) - i) / 2))
        ≤ ∑ _i : Fin n, (1 : ℝ) / (2 * ((d : ℝ) - (n : ℝ) - 1)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : (i.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.2
          have hdi : (d : ℝ) - (n : ℝ) - 1 ≤ (d : ℝ) - (i.1 : ℝ) - 2 := by linarith
          set u : ℝ := ((d : ℝ) - (i.1 : ℝ)) / 2
          have hu1 : 1 < u := by dsimp [u]; linarith
          have hu_sub : u - 1 / 2 = ((d : ℝ) - (i.1 : ℝ) - 1) / 2 := by dsimp [u]; ring
          have hu_sub1 : 4 * (u - 1) = 2 * ((d : ℝ) - (i.1 : ℝ) - 2) := by dsimp [u]; ring
          have hΓ1 : Real.Gamma (((d : ℝ) - (i.1 : ℝ) - 1) / 2) ≠ 0 :=
            (Real.Gamma_pos_of_pos (by linarith)).ne'
          have hΓ2 : Real.Gamma (((d : ℝ) - (i.1 : ℝ)) / 2) ≠ 0 :=
            (Real.Gamma_pos_of_pos (by linarith)).ne'
          rw [Real.log_div hΓ1 hΓ2, ← hu_sub]
          calc
            Real.log (Real.Gamma (u - 1 / 2)) - Real.log (Real.Gamma u) + (1 / 2) * Real.digamma u
                ≤ 1 / (4 * (u - 1)) := log_gamma_sub_add_half_digamma_le hu1
            _ = 1 / (2 * ((d : ℝ) - (i.1 : ℝ) - 2)) := by rw [hu_sub1]
            _ ≤ 1 / (2 * ((d : ℝ) - (n : ℝ) - 1)) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = (n : ℝ) / (2 * ((d : ℝ) - (n : ℝ) - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]

end DigammaBound

/-! ### 4. Wishart Determinant Law and Gaussian Bound (`supp.tex:421-458`) -/

section GaussianWishart

private lemma sqrt_inv_posDef_properties {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    let A := CFC.sqrt S⁻¹
    Aᵀ = A ∧ Aᵀ * A = S⁻¹ ∧ A * S * Aᵀ = 1 := by
  dsimp only
  have hSinv : S⁻¹.PosDef := hS.inv
  have hA_psd : (CFC.sqrt S⁻¹).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S⁻¹)
  have hAT : (CFC.sqrt S⁻¹)ᵀ = CFC.sqrt S⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA_psd.isHermitian.eq
  have hAA : CFC.sqrt S⁻¹ * CFC.sqrt S⁻¹ = S⁻¹ := by
    simpa [hAT] using hSinv.posSemidef.sqrt_mul_transpose_sqrt
  have hATA : (CFC.sqrt S⁻¹)ᵀ * CFC.sqrt S⁻¹ = S⁻¹ := by rw [hAT, hAA]
  have hSinv_mul : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hleft : CFC.sqrt S⁻¹ * (CFC.sqrt S⁻¹ * S) = 1 := by
    rw [← Matrix.mul_assoc, hAA, hSinv_mul]
  have hright : (CFC.sqrt S⁻¹ * S) * CFC.sqrt S⁻¹ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin d))).mp hleft
  exact ⟨hAT, hATA, by rw [hAT]; exact hright⟩

private lemma measurePreserving_transpose_pi (n d : ℕ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun (M : Fin n → Fin d → ℝ) (k : Fin d) (i : Fin n) ↦ M i k)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ ρ)
      (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : Fin n ↦ ρ) := by
  let e1 := MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin d) ↦ ℝ)
  let e2 := MeasurableEquiv.piCurry (fun (_ : Fin d) (_ : Fin n) ↦ ℝ)
  let swap : ((_ : Fin n) × Fin d) ≃ ((_ : Fin d) × Fin n) :=
    { toFun := fun p ↦ ⟨p.2, p.1⟩
      invFun := fun p ↦ ⟨p.2, p.1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have h1 : MeasurePreserving e1.symm
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ ρ)
      (Measure.pi fun _ : (_ : Fin n) × Fin d ↦ ρ) :=
    (TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin d) ↦ ρ)).symm e1
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : (_ : Fin d) × Fin n ↦ ℝ) swap)
      (Measure.pi fun _ : (_ : Fin n) × Fin d ↦ ρ)
      (Measure.pi fun _ : (_ : Fin d) × Fin n ↦ ρ) :=
    measurePreserving_piCongrLeft (α := fun _ : (_ : Fin d) × Fin n ↦ ℝ)
      (fun _ : (_ : Fin d) × Fin n ↦ ρ) swap
  have h3 : MeasurePreserving e2
      (Measure.pi fun _ : (_ : Fin d) × Fin n ↦ ρ)
      (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : Fin n ↦ ρ) :=
    TauCeti.measurePreserving_piCurry (fun (_ : Fin d) (_ : Fin n) ↦ ρ)
  have hcomp := (h3.comp h2).comp h1
  have hfun : ((⇑e2 ∘ ⇑(MeasurableEquiv.piCongrLeft (fun _ : (_ : Fin d) × Fin n ↦ ℝ) swap)) ∘
      ⇑e1.symm) = fun (M : Fin n → Fin d → ℝ) (k : Fin d) (i : Fin n) ↦ M i k := by
    funext M k i
    rfl
  rwa [hfun] at hcomp

private lemma measurable_transpose_euclidean (n d : ℕ) :
    Measurable (fun (Z : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin d) ↦
      WithLp.toLp 2 fun i : Fin n ↦ Z i k) :=
  measurable_pi_iff.mpr fun k ↦
    (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp <|
      measurable_pi_iff.mpr fun i ↦
        ((EuclideanSpace.proj k).continuous.measurable).comp (measurable_pi_apply i)

private lemma map_toLp_pi_gaussianReal (m k : ℕ) :
    (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin k ↦ gaussianReal 0 1).map
        (fun (M : Fin m → Fin k → ℝ) (i : Fin m) ↦ WithLp.toLp 2 (M i)) =
      Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) 1 := by
  have hmap := Measure.pi_map_pi
    (μ := fun _ : Fin m ↦ Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)
    (f := fun _ : Fin m ↦ WithLp.toLp 2)
    (fun _ ↦ (WithLp.measurable_toLp 2 (Fin k → ℝ)).aemeasurable)
  rw [hmap]
  congr 1
  funext _
  simpa using (TauCeti.Probability.multivariateGaussian_one_eq_map_pi
    (0 : EuclideanSpace ℝ (Fin k))).symm

private lemma map_transpose_pi_multivariateGaussian_one (n d : ℕ) :
    (Measure.pi fun _ : Fin n ↦
        ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1).map
      (fun (Z : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin d) ↦
        WithLp.toLp 2 fun i : Fin n ↦ Z i k) =
      Measure.pi fun _ : Fin d ↦
        ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  let ρ : Measure ℝ := gaussianReal 0 1
  let toEucD : (Fin n → Fin d → ℝ) → (Fin n → EuclideanSpace ℝ (Fin d)) :=
    fun M i ↦ WithLp.toLp 2 (M i)
  let toEucN : (Fin d → Fin n → ℝ) → (Fin d → EuclideanSpace ℝ (Fin n)) :=
    fun M k ↦ WithLp.toLp 2 (M k)
  let trMat : (Fin n → Fin d → ℝ) → (Fin d → Fin n → ℝ) := fun M k i ↦ M i k
  let trEuc : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin d → EuclideanSpace ℝ (Fin n)) :=
    fun Z k ↦ WithLp.toLp 2 fun i : Fin n ↦ Z i k
  have htoEucD_meas : Measurable toEucD :=
    measurable_pi_iff.mpr fun i ↦
      (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_apply i)
  have htoEucN_meas : Measurable toEucN :=
    measurable_pi_iff.mpr fun k ↦
      (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_pi_apply k)
  have hcomm : trEuc ∘ toEucD = toEucN ∘ trMat := by funext M; ext k i; rfl
  rw [← map_toLp_pi_gaussianReal n d,
    Measure.map_map (measurable_transpose_euclidean n d) htoEucD_meas, hcomm,
    ← Measure.map_map htoEucN_meas (measurePreserving_transpose_pi n d ρ).measurable,
    (measurePreserving_transpose_pi n d ρ).map_eq, map_toLp_pi_gaussianReal d n]

/-- **Wishart law of `X S⁻¹ Xᵀ` for i.i.d. `N(0, S)` rows**: for `S ≻ 0` and `n ≤ d`, the
weighted Gram matrix `gramMatΩ S⁻¹ X` has the standard nonsingular Wishart law `W_n(I_n, d)`. -/
theorem map_gramMatΩ_inv_gaussian {n d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hnd : n ≤ d) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S).map
        (fun X ↦ gramMatΩ S⁻¹ X) =
      (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)).map
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
          (A : Matrix (Fin n) (Fin n) ℝ)) := by
  let A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S⁻¹
  obtain ⟨_, hATA, hASA⟩ := sqrt_inv_posDef_properties hS
  let whiten : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin d)) :=
    fun X i ↦ Matrix.toEuclideanLin A (X i)
  have hlin_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ Matrix.toEuclideanLin A x) :=
    (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.measurable
  have hwhiten_meas : Measurable whiten :=
    measurable_pi_iff.mpr fun i ↦ hlin_meas.comp (measurable_pi_apply i)
  have hwhiten_coord :
      (ProbabilityTheory.multivariateGaussian 0 S).map (fun x ↦ Matrix.toEuclideanLin A x) =
        ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) hS.posSemidef A 0
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
        Matrix.toEuclideanLin A x + (0 : EuclideanSpace ℝ (Fin d))) =
        fun x ↦ Matrix.toEuclideanLin A x := funext fun x ↦ add_zero _
    rw [hfun, map_zero, add_zero, hASA] at h
    exact h
  have hwhiten_pi :
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S).map whiten =
        Measure.pi fun _ : Fin n ↦
          ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hmap := Measure.pi_map_pi
      (μ := fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S)
      (f := fun _ : Fin n ↦ fun x ↦ Matrix.toEuclideanLin A x)
      (fun _ ↦ hlin_meas.aemeasurable)
    simpa only [whiten, hwhiten_coord] using hmap
  let trEuc : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin d → EuclideanSpace ℝ (Fin n)) :=
    fun Z k ↦ WithLp.toLp 2 fun i : Fin n ↦ Z i k
  have htrEuc_meas : Measurable trEuc := measurable_transpose_euclidean n d
  have hgram_eq : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ gramMatΩ S⁻¹ X) =
      (fun Z ↦ gramMat Z) ∘ whiten := by
    funext X
    rw [Function.comp_apply, ← hATA, gramMatΩ_factor]
  have hwish_eq : gramMat (n := n) (d := d) =
      (fun B : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        (B : Matrix (Fin n) (Fin n) ℝ)) ∘
        TauCeti.Probability.wishartGram ∘ trEuc := by
    funext Z
    ext i j
    simp [Function.comp_apply, gramMat_apply, TauCeti.Probability.coe_wishartGram,
      Matrix.sum_apply, Matrix.vecMulVec_apply, PiLp.inner_apply, trEuc, mul_comm]
  have hgram_meas : Measurable (gramMat (n := n) (d := d)) := by
    have h : gramMat (n := n) (d := d) = gramMatΩ 1 := funext fun _ ↦ gramMat_def _
    rw [h]
    exact (continuous_gramMatΩ 1).measurable
  have hval_meas : Measurable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
      (B : Matrix (Fin n) (Fin n) ℝ)) := continuous_subtype_val.measurable
  rw [hgram_eq, ← Measure.map_map hgram_meas hwhiten_meas, hwhiten_pi,
    hwish_eq,
    ← Measure.map_map hval_meas (TauCeti.Probability.measurable_wishartGram.comp htrEuc_meas),
    ← Measure.map_map TauCeti.Probability.measurable_wishartGram htrEuc_meas,
    map_transpose_pi_multivariateGaussian_one,
    ← TauCeti.Probability.wishartGramMeasure_eq_map_pi,
    TauCeti.Probability.wishartGramMeasure_eq_nonsingularWishartMeasure Matrix.PosDef.one hnd]

/-- **Goodman's determinant law for `X S⁻¹ Xᵀ`**: for `S ≻ 0` and `n ≤ d`, `det(X S⁻¹ Xᵀ)` under
i.i.d. `N(0, S)` rows has the law of the product of independent `χ²_{d - i}` random variables for
`i ∈ Fin n`. -/
theorem map_det_gramMatΩ_inv_gaussian {n d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hnd : n ≤ d) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S).map
        (fun X ↦ (gramMatΩ S⁻¹ X).det) =
      (Measure.pi fun i : Fin n ↦ TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - i.1)).map
        (fun v ↦ ∏ i, v i) := by
  have hndR : (n : ℝ) - 1 < (d : ℝ) := by
    have : (n : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hnd
    linarith
  have hdet_meas : Measurable (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
    continuous_id.matrix_det.measurable
  have hval_meas : Measurable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
      (B : Matrix (Fin n) (Fin n) ℝ)) := continuous_subtype_val.measurable
  have hcomp : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ (gramMatΩ S⁻¹ X).det) =
      Matrix.det ∘ (fun X ↦ gramMatΩ S⁻¹ X) := rfl
  rw [hcomp, ← Measure.map_map hdet_meas (continuous_gramMatΩ S⁻¹).measurable,
    map_gramMatΩ_inv_gaussian hS hnd, Measure.map_map hdet_meas hval_meas]
  exact TauCeti.Probability.map_det_nonsingularWishartMeasure_one hndR

private lemma chiSquared_deg_pos {n d : ℕ} (hnd : n ≤ d) (i : Fin n) :
    0 < (d : ℝ) - i.1 := by
  have hi : (i.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le i.2 hnd
  linarith

private lemma ae_pos_pi_chiSquared {n d : ℕ} (hnd : n ≤ d) :
    ∀ᵐ v ∂(Measure.pi fun i : Fin n ↦ TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - i.1)),
      ∀ i : Fin n, 0 < v i := by
  let _ (i : Fin n) :
      IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - i.1)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (chiSquared_deg_pos hnd i).le
  exact Filter.eventually_all.mpr fun i ↦
    Measure.tendsto_eval_ae_ae.eventually
      (TauCeti.Probability.ae_pos_chiSquaredMeasure (chiSquared_deg_pos hnd i))

/-- Almost surely under i.i.d. `N(0, S)` rows with `S ≻ 0` and `n ≤ d`, `det(X S⁻¹ Xᵀ) > 0`. -/
theorem ae_det_gramMatΩ_inv_pos_gaussian {n d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hnd : n ≤ d) :
    ∀ᵐ X ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S),
      0 < (gramMatΩ S⁻¹ X).det := by
  let μ := Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S
  have hdet_meas : Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ (gramMatΩ S⁻¹ X).det) :=
    (continuous_gramMatΩ S⁻¹).matrix_det.measurable
  have hprod_meas : Measurable (fun v : Fin n → ℝ ↦ ∏ i, v i) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ measurable_pi_apply i
  have hae_map : ∀ᵐ y ∂(μ.map (fun X ↦ (gramMatΩ S⁻¹ X).det)), 0 < y := by
    rw [map_det_gramMatΩ_inv_gaussian hS hnd, ae_map_iff hprod_meas.aemeasurable measurableSet_Ioi]
    filter_upwards [ae_pos_pi_chiSquared hnd] with v hv
    exact Finset.prod_pos fun i _ ↦ hv i
  exact (ae_map_iff hdet_meas.aemeasurable measurableSet_Ioi).mp hae_map

private lemma integrable_comp_det_gramMatΩ_inv_gaussian_iff
    {n d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (hnd : n ≤ d)
    {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable (fun X ↦ g (gramMatΩ S⁻¹ X).det)
        (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S) ↔
      Integrable (fun v : Fin n → ℝ ↦ g (∏ i, v i))
        (Measure.pi fun i : Fin n ↦ TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - i.1)) := by
  have hdet_meas : Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ (gramMatΩ S⁻¹ X).det) :=
    (continuous_gramMatΩ S⁻¹).matrix_det.measurable
  have hprod_meas : Measurable (fun v : Fin n → ℝ ↦ ∏ i, v i) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ measurable_pi_apply i
  change Integrable (g ∘ fun X ↦ (gramMatΩ S⁻¹ X).det) _ ↔
    Integrable (g ∘ fun v : Fin n → ℝ ↦ ∏ i, v i) _
  rw [← integrable_map_measure hg.aestronglyMeasurable hdet_meas.aemeasurable,
    map_det_gramMatΩ_inv_gaussian hS hnd,
    integrable_map_measure hg.aestronglyMeasurable hprod_meas.aemeasurable]

private lemma integral_comp_det_gramMatΩ_inv_gaussian
    {n d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (hnd : n ≤ d)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ X, g (gramMatΩ S⁻¹ X).det
        ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S) =
      ∫ v, g (∏ i, v i)
        ∂(Measure.pi fun i : Fin n ↦ TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - i.1)) := by
  have hdet_meas : Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ (gramMatΩ S⁻¹ X).det) :=
    (continuous_gramMatΩ S⁻¹).matrix_det.measurable
  have hprod_meas : Measurable (fun v : Fin n → ℝ ↦ ∏ i, v i) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ measurable_pi_apply i
  rw [← integral_map hdet_meas.aemeasurable hg.aestronglyMeasurable,
    map_det_gramMatΩ_inv_gaussian hS hnd,
    integral_map hprod_meas.aemeasurable hg.aestronglyMeasurable]

/-- Integrability of `h_{S⁻¹}(X) = det(X S⁻¹ Xᵀ)^{-1/2}` under i.i.d. `N(0, S)` rows for
`S ≻ 0` and `n + 1 ≤ d`. -/
theorem integrable_invSqrtDetGramΩ_gaussian {n d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hd : n + 1 ≤ d) :
    Integrable (invSqrtDetGramΩ S⁻¹)
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S) := by
  have hnd : n ≤ d := by omega
  have hfun : invSqrtDetGramΩ (n := n) S⁻¹ = fun X ↦ (gramMatΩ S⁻¹ X).det ^ (-(1 : ℝ) / 2) := by
    funext X; exact invSqrtDetGramΩ_def S⁻¹ X
  rw [hfun, integrable_comp_det_gramMatΩ_inv_gaussian_iff hS hnd
    (g := fun y : ℝ ↦ y ^ (-(1 : ℝ) / 2)) (measurable_id.pow_const _)]
  have hae : (fun v : Fin n → ℝ ↦ (∏ i, v i) ^ (-(1 : ℝ) / 2)) =ᵐ[
      Measure.pi fun i : Fin n ↦ TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - i.1)]
      fun v ↦ ∏ i : Fin n, (v i) ^ (-(1 : ℝ) / 2) := by
    filter_upwards [ae_pos_pi_chiSquared hnd] with v hv
    exact (Real.finsetProd_rpow Finset.univ v (fun i _ ↦ (hv i).le) _).symm
  rw [integrable_congr hae,
    TauCeti.Probability.integrable_prod_rpow_pi_chiSquaredMeasure_iff
      (chiSquared_deg_pos hnd) (-(1 : ℝ) / 2)]
  intro i
  have hi : (i.1 : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast (show i.1 + 2 ≤ d by omega)
  linarith

/-- Explicit gamma-product formula for `E[h_{S⁻¹}(X)]`: for `S ≻ 0` and `n + 1 ≤ d`,
`E[det(X S⁻¹ Xᵀ)^{-1/2}] = ∏_{i < n} (2^{-1/2} * Γ((d - i - 1)/2) / Γ((d - i)/2))`. -/
theorem integral_invSqrtDetGramΩ_gaussian {n d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hd : n + 1 ≤ d) :
    ∫ X, invSqrtDetGramΩ S⁻¹ X
        ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S) =
      ∏ i : Fin n,
        (2 ^ (-(1 : ℝ) / 2) * Real.Gamma (((d : ℝ) - i.1 - 1) / 2) /
          Real.Gamma (((d : ℝ) - i.1) / 2)) := by
  have hnd : n ≤ d := by omega
  let νchi := Measure.pi fun i : Fin n ↦ TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - i.1)
  let _ (i : Fin n) :
      IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - i.1)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (chiSquared_deg_pos hnd i).le
  calc
    ∫ X, invSqrtDetGramΩ S⁻¹ X
        ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S)
        = ∫ v, (∏ i, v i) ^ (-(1 : ℝ) / 2) ∂νchi := by
          simp_rw [invSqrtDetGramΩ_def]
          exact integral_comp_det_gramMatΩ_inv_gaussian hS hnd (measurable_id.pow_const _)
    _ = ∫ v, ∏ i : Fin n, (v i) ^ (-(1 : ℝ) / 2) ∂νchi := by
          refine integral_congr_ae ?_
          filter_upwards [ae_pos_pi_chiSquared hnd] with v hv
          exact (Real.finsetProd_rpow Finset.univ v (fun i _ ↦ (hv i).le) _).symm
    _ = ∏ i : Fin n,
          ∫ x, x ^ (-(1 : ℝ) / 2) ∂TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - i.1) :=
          integral_fintype_prod_eq_prod (fun (_ : Fin n) (x : ℝ) ↦ x ^ (-(1 : ℝ) / 2))
    _ = ∏ i : Fin n,
          (2 ^ (-(1 : ℝ) / 2) * Real.Gamma (((d : ℝ) - i.1 - 1) / 2) /
            Real.Gamma (((d : ℝ) - i.1) / 2)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hqi : -(((d : ℝ) - i.1) / 2) < -(1 : ℝ) / 2 := by
            have hi : (i.1 : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast (show i.1 + 2 ≤ d by omega)
            linarith
          rw [TauCeti.Probability.integral_rpow_chiSquaredMeasure (chiSquared_deg_pos hnd i) hqi,
            show ((d : ℝ) - i.1) / 2 + -(1 : ℝ) / 2 = ((d : ℝ) - i.1 - 1) / 2 by ring]

/-- Positivity of `E[h_{S⁻¹}(X)]` under i.i.d. `N(0, S)` rows for `S ≻ 0` and `n + 1 ≤ d`. -/
theorem integral_invSqrtDetGramΩ_gaussian_pos {n d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hd : n + 1 ≤ d) :
    0 < ∫ X, invSqrtDetGramΩ S⁻¹ X
      ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S) := by
  rw [integral_invSqrtDetGramΩ_gaussian hS hd]
  refine Finset.prod_pos fun i _ ↦ ?_
  have hi : (i.1 : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast (show i.1 + 2 ≤ d by omega)
  have h1 : 0 < (2 : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : 0 < Real.Gamma (((d : ℝ) - i.1 - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma (((d : ℝ) - i.1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Integrability of `log (h_{S⁻¹}(X))` under i.i.d. `N(0, S)` rows for `S ≻ 0` and `n ≤ d`. -/
theorem integrable_log_invSqrtDetGramΩ_gaussian {n d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hnd : n ≤ d) :
    Integrable (fun X ↦ Real.log (invSqrtDetGramΩ S⁻¹ X))
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S) := by
  let νchi := Measure.pi fun i : Fin n ↦ TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - i.1)
  let _ (i : Fin n) :
      IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - i.1)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (chiSquared_deg_pos hnd i).le
  simp_rw [invSqrtDetGramΩ_def]
  rw [integrable_comp_det_gramMatΩ_inv_gaussian_iff hS hnd
    (g := fun y : ℝ ↦ Real.log (y ^ (-(1 : ℝ) / 2))) ((measurable_id.pow_const _).log)]
  have hae : (fun v : Fin n → ℝ ↦ Real.log ((∏ i, v i) ^ (-(1 : ℝ) / 2))) =ᵐ[νchi]
      fun v ↦ (-(1 : ℝ) / 2) * ∑ i : Fin n, Real.log (v i) := by
    filter_upwards [ae_pos_pi_chiSquared hnd] with v hv
    rw [Real.log_rpow (Finset.prod_pos fun i _ ↦ hv i), Real.log_prod fun i _ ↦ (hv i).ne']
  rw [integrable_congr hae]
  refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
  exact (measurePreserving_eval (fun j : Fin n ↦
    TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - j.1)) i).integrable_comp_of_integrable
    (integrable_log_chiSquaredMeasure (chiSquared_deg_pos hnd i))

/-- Explicit digamma-sum formula for `E[log h_{S⁻¹}(X)]`: for `S ≻ 0` and `n ≤ d`,
`E[log (det(X S⁻¹ Xᵀ)^{-1/2})] = -(1 / 2) * ∑_{i < n} (ψ((d - i)/2) + log 2)`. -/
theorem integral_log_invSqrtDetGramΩ_gaussian {n d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hnd : n ≤ d) :
    ∫ X, Real.log (invSqrtDetGramΩ S⁻¹ X)
        ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S) =
      -(1 / 2) * ∑ i : Fin n, (Real.digamma (((d : ℝ) - i.1) / 2) + Real.log 2) := by
  let νchi := Measure.pi fun i : Fin n ↦ TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - i.1)
  let _ (i : Fin n) :
      IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - i.1)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (chiSquared_deg_pos hnd i).le
  have hterm_int (i : Fin n) : Integrable (fun v : Fin n → ℝ ↦ Real.log (v i)) νchi :=
    (measurePreserving_eval (fun j : Fin n ↦
      TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - j.1)) i).integrable_comp_of_integrable
      (integrable_log_chiSquaredMeasure (chiSquared_deg_pos hnd i))
  calc
    ∫ X, Real.log (invSqrtDetGramΩ S⁻¹ X)
        ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S)
        = ∫ v, Real.log ((∏ i, v i) ^ (-(1 : ℝ) / 2)) ∂νchi := by
          simp_rw [invSqrtDetGramΩ_def]
          exact integral_comp_det_gramMatΩ_inv_gaussian hS hnd ((measurable_id.pow_const _).log)
    _ = ∫ v, (-(1 : ℝ) / 2) * ∑ i : Fin n, Real.log (v i) ∂νchi := by
          refine integral_congr_ae ?_
          filter_upwards [ae_pos_pi_chiSquared hnd] with v hv
          rw [Real.log_rpow (Finset.prod_pos fun i _ ↦ hv i), Real.log_prod fun i _ ↦ (hv i).ne']
    _ = -(1 / 2) * ∑ i : Fin n, ∫ v, Real.log (v i) ∂νchi := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
          ring
    _ = -(1 / 2) * ∑ i : Fin n, (Real.digamma (((d : ℝ) - i.1) / 2) + Real.log 2) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hmp := measurePreserving_eval (fun j : Fin n ↦
            TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - j.1)) i
          have hcomp : ∫ v, Real.log (v i) ∂νchi =
              ∫ x, Real.log x ∂TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - i.1) := by
            rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
              Real.measurable_log.aestronglyMeasurable]
          rw [hcomp, integral_log_chiSquaredMeasure (chiSquared_deg_pos hnd i)]

/-- **Gaussian–Wishart total-variation bound**: for `S ≻ 0` and `n + 2 ≤ d`, under
`X₁, ..., Xₙ ~ N(0, S)` i.i.d.,
`(1 / 2) * E[|h_{S⁻¹}(X) / E[h_{S⁻¹}(X)] - 1|] ≤ (1 / 2) * √(n / (d - n - 1))`. -/
theorem half_integral_abs_invSqrtDetGramΩ_ratio_sub_one_le_gaussian
    {n d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (hd : n + 2 ≤ d) :
    (1 / 2) *
        ∫ X,
          |invSqrtDetGramΩ S⁻¹ X /
              (∫ X', invSqrtDetGramΩ S⁻¹ X'
                ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S)) -
            1|
          ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S) ≤
      (1 / 2) * Real.sqrt ((n : ℝ) / ((d : ℝ) - (n : ℝ) - 1)) := by
  have hnd1 : n + 1 ≤ d := by omega
  have hnd : n ≤ d := by omega
  let μ := Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S
  have hh_pos : ∀ᵐ X ∂μ, 0 < invSqrtDetGramΩ S⁻¹ X := by
    filter_upwards [ae_det_gramMatΩ_inv_pos_gaussian hS hnd] with X hX
    rw [invSqrtDetGramΩ_def]
    exact Real.rpow_pos_of_pos hX _
  have hh_int : Integrable (invSqrtDetGramΩ S⁻¹) μ :=
    integrable_invSqrtDetGramΩ_gaussian hS hnd1
  have hlog_int : Integrable (fun X ↦ Real.log (invSqrtDetGramΩ S⁻¹ X)) μ :=
    integrable_log_invSqrtDetGramΩ_gaussian hS hnd
  have hpinsker := half_integral_abs_div_integral_sub_one_le_sqrt_log_sub hh_pos hh_int hlog_int
  have hdiff_eq :
      Real.log (∫ X', invSqrtDetGramΩ S⁻¹ X' ∂μ) -
          ∫ X, Real.log (invSqrtDetGramΩ S⁻¹ X) ∂μ =
        ∑ i : Fin n,
          (Real.log (Real.Gamma (((d : ℝ) - i.1 - 1) / 2) / Real.Gamma (((d : ℝ) - i.1) / 2)) +
            (1 / 2) * Real.digamma (((d : ℝ) - i.1) / 2)) := by
    rw [integral_invSqrtDetGramΩ_gaussian hS hnd1, integral_log_invSqrtDetGramΩ_gaussian hS hnd]
    have hfac_ne (i : Fin n) :
        (2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.Gamma (((d : ℝ) - i.1 - 1) / 2) /
          Real.Gamma (((d : ℝ) - i.1) / 2) ≠ 0 := by
      have hi : (i.1 : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast (show i.1 + 2 ≤ d by omega)
      have h1 : 0 < (2 : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
      have h2 : 0 < Real.Gamma (((d : ℝ) - i.1 - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
      have h3 : 0 < Real.Gamma (((d : ℝ) - i.1) / 2) := Real.Gamma_pos_of_pos (by linarith)
      positivity
    rw [Real.log_prod fun i _ ↦ hfac_ne i, sub_eq_add_neg, neg_mul, neg_neg, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i.1 : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast (show i.1 + 2 ≤ d by omega)
    have h1 : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h2 : Real.Gamma (((d : ℝ) - i.1 - 1) / 2) / Real.Gamma (((d : ℝ) - i.1) / 2) ≠ 0 := by
      have hg1 : 0 < Real.Gamma (((d : ℝ) - i.1 - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hg2 : 0 < Real.Gamma (((d : ℝ) - i.1) / 2) := Real.Gamma_pos_of_pos (by linarith)
      positivity
    rw [mul_div_assoc, Real.log_mul h1 h2, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    ring
  have hdiff_le :
      Real.log (∫ X', invSqrtDetGramΩ S⁻¹ X' ∂μ) -
          ∫ X, Real.log (invSqrtDetGramΩ S⁻¹ X) ∂μ ≤
        (n : ℝ) / (2 * ((d : ℝ) - (n : ℝ) - 1)) := by
    rw [hdiff_eq]
    exact sum_log_gamma_div_add_half_digamma_le hd
  calc
    (1 / 2) * ∫ X, |invSqrtDetGramΩ S⁻¹ X / (∫ X', invSqrtDetGramΩ S⁻¹ X' ∂μ) - 1| ∂μ
        ≤ Real.sqrt ((1 / 2) * (Real.log (∫ X', invSqrtDetGramΩ S⁻¹ X' ∂μ) -
            ∫ X, Real.log (invSqrtDetGramΩ S⁻¹ X) ∂μ)) := hpinsker
    _ ≤ Real.sqrt ((1 / 2) * ((n : ℝ) / (2 * ((d : ℝ) - (n : ℝ) - 1)))) := by
          gcongr
    _ = (1 / 2) * Real.sqrt ((n : ℝ) / ((d : ℝ) - (n : ℝ) - 1)) := by
          have hr : (1 / 2 : ℝ) * ((n : ℝ) / (2 * ((d : ℝ) - (n : ℝ) - 1))) =
              ((1 / 2 : ℝ) ^ 2) * ((n : ℝ) / ((d : ℝ) - (n : ℝ) - 1)) := by
            field_simp
          rw [hr, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]

end GaussianWishart

end Papers.arxiv_2502_06765
