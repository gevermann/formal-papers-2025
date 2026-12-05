module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, Anastassia
   Baxevani, Giorgio Kaniadakis, "Stochastic Processes with Modified Lognormal Distribution
   Featuring Flexible Upper Tail", arXiv:2505.14713 (v1), https://arxiv.org/abs/2505.14713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14713.Defs
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Probability.Moments.Central
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf.Density

/-!
# Lognormal Review and Marginal Distribution Functions of the κ-Lognormal Model

Formalization of Section 2.3 and Section 3.1 of `arXiv:2505.14713v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): lognormal PDF, mode, mean, variance, skewness, CDF,
quantile inversion, and stationary lognormal process covariance kernel; together with κ-lognormal
PDF nonnegativity/positivity/symmetry, `κ = 0` reduction, Lebesgue density `HasPDF` and
Radon–Nikodym derivative, support `[0, ∞)`, closed-form CDF, median invariance, CDF derivative, and
quantile-CDF mutual inversion.

## Source correspondence

* `Main_and_Supplement_IEEE_arxiv.tex` (`arXiv:2505.14713v1`):
  Section 2.3 (L519–580) and Section 3.1 (L610–696).

## Formalization notes

None for the results in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Papers.arxiv_2505_14713

namespace Papers.arxiv_2505_14713

/-! ### 1. Lognormal review formulas (Section 2.3) -/

private lemma sqrt_two_pi_sq (σ : ℝ) (hσ : 0 ≤ σ) :
    √(2 * Real.pi * σ ^ 2) = √(2 * Real.pi) * σ := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ]

private lemma sqrt_two_sq (σ : ℝ) (hσ : 0 ≤ σ) : √(2 * σ ^ 2) = σ * √2 := by
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ, mul_comm]

private lemma nnreal_coe_sq_ne_zero {v : ℝ≥0} {σ : ℝ} (hv : (v : ℝ) = σ ^ 2) (hσ : σ ≠ 0) :
    v ≠ 0 :=
  fun h ↦ hσ (sq_eq_zero_iff.mp (by rw [← hv, h, NNReal.coe_zero]))

private lemma half_one_add_erf_quantile (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    (1 + TauCeti.Real.erf ((μ + σ * √2 * Real.erfInv (2 * p - 1) - μ) / (σ * √2))) / 2 =
      p := by
  have hden : σ * √2 ≠ 0 := by positivity
  rw [show (μ + σ * √2 * Real.erfInv (2 * p - 1) - μ) / (σ * √2) = Real.erfInv (2 * p - 1) by
    field_simp [hden]; ring, Real.erf_erfInv ⟨by linarith, by linarith⟩]; ring

private lemma quantile_of_half_one_add_erf (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    μ + σ * √2 * Real.erfInv (2 * ((1 + TauCeti.Real.erf ((y - μ) / (σ * √2))) / 2) - 1) =
      y := by
  have hden : σ * √2 ≠ 0 := by positivity
  rw [show 2 * ((1 + TauCeti.Real.erf ((y - μ) / (σ * √2))) / 2) - 1 =
      TauCeti.Real.erf ((y - μ) / (σ * √2)) by ring, Real.erfInv_erf]
  field_simp [hden]; ring

/-- Standard-normal PDF representation of `TauCeti.Probability.logNormalPDFReal` on `(0, ∞)`. -/
theorem logNormalPDFReal_eq_div_mul_gaussianPDFReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ}
    (hx : 0 < x) :
    TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      (x * σ)⁻¹ * gaussianPDFReal 0 1 ((Real.log x - μ) / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; have hv : (v : ℝ) = σ ^ 2 := rfl
  change TauCeti.Probability.logNormalPDFReal μ v x = _
  rw [TauCeti.Probability.logNormalPDFReal_eq_gaussianPDFReal hx,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one, hv, Real.sqrt_sq hσ.le]; ring

/-- Explicit exponential formula for `TauCeti.Probability.logNormalPDFReal` on `(0, ∞)`. -/
theorem logNormalPDFReal_eq_exp_of_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      (√(2 * Real.pi) * σ * x)⁻¹ * Real.exp (-(Real.log x - μ) ^ 2 / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; have hv : (v : ℝ) = σ ^ 2 := rfl
  change TauCeti.Probability.logNormalPDFReal μ v x = _
  rw [TauCeti.Probability.logNormalPDFReal_of_pos hx, hv, sqrt_two_pi_sq σ hσ.le]; ring

/-- The median of `TauCeti.Probability.logNormalMeasure μ v` is `Real.exp μ`. -/
theorem cdf_logNormalMeasure_exp (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    cdf (TauCeti.Probability.logNormalMeasure μ v) (Real.exp μ) = 1 / 2 := by
  rw [TauCeti.Probability.cdf_logNormalMeasure_eq μ hv,
    ite_eq_right_iff.mpr (fun h ↦ absurd (Real.exp_pos μ) h.not_gt), Real.log_exp, sub_self,
    zero_div, TauCeti.Real.erf_zero, add_zero]

private lemma logNormalPDFReal_sq_complete (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      (√(2 * Real.pi) * σ)⁻¹ *
        Real.exp (-((Real.log x - (μ - σ ^ 2)) ^ 2 / (2 * σ ^ 2)) - μ + σ ^ 2 / 2) := by
  rw [logNormalPDFReal_eq_exp_of_pos μ hσ hx,
    show (√(2 * Real.pi) * σ * x)⁻¹ = (√(2 * Real.pi) * σ)⁻¹ * x⁻¹ by ring,
    show x⁻¹ = Real.exp (-Real.log x) by rw [Real.exp_neg, Real.exp_log hx],
    mul_assoc, ← Real.exp_add]
  congr 2; field_simp [hσ.ne']; ring

/-- Strict global uniqueness of the mode `Real.exp (μ - σ ^ 2)` for `logNormalPDFReal`. -/
theorem logNormalPDFReal_lt_mode (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ}
    (hx : x ≠ Real.exp (μ - σ ^ 2)) :
    TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x <
      TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (Real.exp (μ - σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change TauCeti.Probability.logNormalPDFReal μ v x <
    TauCeti.Probability.logNormalPDFReal μ v (Real.exp (μ - σ ^ 2))
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [TauCeti.Probability.logNormalPDFReal_of_nonpos hx0]
    exact TauCeti.Probability.logNormalPDFReal_pos μ (nnreal_coe_sq_ne_zero rfl hσ.ne')
      (Real.exp_pos _)
  · have hne : Real.log x ≠ μ - σ ^ 2 := fun h ↦ hx (by rw [← Real.exp_log hx0, h])
    rw [logNormalPDFReal_sq_complete μ hσ hx0, logNormalPDFReal_sq_complete μ hσ (Real.exp_pos _),
      Real.log_exp, sub_self, zero_pow two_ne_zero, zero_div, neg_zero, zero_sub]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
    linarith [div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity : 0 < 2 * σ ^ 2)]

/-- Global maximality of the mode `Real.exp (μ - σ ^ 2)` for `logNormalPDFReal`. -/
theorem logNormalPDFReal_le_mode (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x ≤
      TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (Real.exp (μ - σ ^ 2)) :=
  (eq_or_ne x (Real.exp (μ - σ ^ 2))).elim (fun h ↦ h ▸ le_rfl)
    fun h ↦ (logNormalPDFReal_lt_mode μ hσ h).le

/-- Mean `Real.exp (μ + σ ^ 2 / 2)` of `TauCeti.Probability.logNormalMeasure`. -/
theorem mean_logNormalMeasure (μ σ : ℝ) :
    ∫ x, x ∂TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ =
      Real.exp (μ + σ ^ 2 / 2) :=
  TauCeti.Probability.integral_id_logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩

/-- Variance of `TauCeti.Probability.logNormalMeasure` expressed in terms of its mean. -/
theorem variance_logNormalMeasure_eq_mean_sq (μ σ : ℝ) :
    Var[id; TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩] =
      (Real.exp (μ + σ ^ 2 / 2)) ^ 2 * (Real.exp (σ ^ 2) - 1) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; have hv : (v : ℝ) = σ ^ 2 := rfl
  change Var[id; TauCeti.Probability.logNormalMeasure μ v] = _
  rw [TauCeti.Probability.variance_id_logNormalMeasure, hv, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (μ + σ ^ 2 / 2) = 2 * μ + σ ^ 2 by push_cast; ring, mul_comm]

/-- Skewness `(Real.exp (σ ^ 2) + 2) * √(Real.exp (σ ^ 2) - 1)` of `logNormalMeasure`. -/
theorem skewness_logNormalMeasure (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    centralMoment id 3 (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) /
        √(Var[id; TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩]) ^ 3 =
      (Real.exp (σ ^ 2) + 2) * √(Real.exp (σ ^ 2) - 1) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; have hv : (v : ℝ) = σ ^ 2 := rfl
  let ν := TauCeti.Probability.logNormalMeasure μ v
  change centralMoment id 3 ν / √(Var[id; ν]) ^ 3 = _
  have hm (k : ℕ) : moment id k ν = Real.exp ((k : ℝ) * μ + (k : ℝ) ^ 2 * σ ^ 2 / 2) := by
    change ∫ x, x ^ k ∂TauCeti.Probability.logNormalMeasure μ v = _
    rw [TauCeti.Probability.integral_pow_logNormalMeasure μ v k, hv]
  have hm0 : moment id 0 ν = 1 := by simp [moment_zero_right, ν]
  have hm1 : moment id 1 ν = Real.exp (μ + σ ^ 2 / 2) := by rw [hm 1]; congr 1; norm_num
  have hm2 : moment id 2 ν = Real.exp (μ + σ ^ 2 / 2) ^ 2 * Real.exp (σ ^ 2) := by
    rw [hm 2, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hm3 : moment id 3 ν = Real.exp (μ + σ ^ 2 / 2) ^ 3 * Real.exp (σ ^ 2) ^ 3 := by
    rw [hm 3, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hcm := centralMoment_eq_sum_moment (μ := ν) (X := id) (n := 3)
    fun k _ ↦ TauCeti.Probability.integrable_pow_logNormalMeasure μ v k
  have hcm_eq : centralMoment id 3 ν =
      Real.exp (μ + σ ^ 2 / 2) ^ 3 * (Real.exp (σ ^ 2) - 1) ^ 2 * (Real.exp (σ ^ 2) + 2) := by
    rw [hcm, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [hm0, hm1, hm2, hm3]; norm_num [Nat.choose]; ring
  have hB : 0 < Real.exp (σ ^ 2) - 1 := by linarith [Real.one_lt_exp_iff.mpr (sq_pos_of_pos hσ)]
  have hA : 0 < Real.exp (μ + σ ^ 2 / 2) := Real.exp_pos _
  have hvar := variance_logNormalMeasure_eq_mean_sq μ σ; change Var[id; ν] = _ at hvar
  have hsqrt_var : √(Var[id; ν]) = Real.exp (μ + σ ^ 2 / 2) * √(Real.exp (σ ^ 2) - 1) := by
    rw [hvar, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA.le]
  rw [hcm_eq, hsqrt_var, mul_pow, pow_three √(Real.exp (σ ^ 2) - 1), Real.mul_self_sqrt hB.le]
  field_simp [hA.ne', hB.ne', (Real.sqrt_pos.mpr hB).ne']; rw [Real.sq_sqrt hB.le]

/-- Closed-form CDF of `TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, _⟩` for `0 < σ`. -/
theorem cdf_logNormalMeasure_sq_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    cdf (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) x =
      if x ≤ 0 then 0 else (1 + TauCeti.Real.erf ((Real.log x - μ) / (σ * √2))) / 2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; have hv : (v : ℝ) = σ ^ 2 := rfl
  change cdf (TauCeti.Probability.logNormalMeasure μ v) x = _
  rw [TauCeti.Probability.cdf_logNormalMeasure_eq μ (nnreal_coe_sq_ne_zero hv hσ.ne'), hv,
    sqrt_two_sq σ hσ.le]

/-- Standardization of the lognormal CDF on `(0, ∞)` via the standard Gaussian CDF. -/
theorem cdf_logNormalMeasure_eq_gaussian_cdf (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 < x) :
    cdf (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) x =
      cdf (gaussianReal 0 1) ((Real.log x - μ) / σ) := by
  rw [cdf_logNormalMeasure_sq_eq μ hσ, ite_eq_right_iff.mpr (fun h ↦ absurd hx h.not_gt),
    TauCeti.Probability.cdf_gaussianReal_zero_one, div_div]

/-- The lognormal quantile formula inverts `cdf (logNormalMeasure μ ⟨σ ^ 2, _⟩)` on `(0, 1)`. -/
theorem cdf_logNormalMeasure_quantile (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    cdf (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩)
        (Real.exp (μ + √(2 * σ ^ 2) * Real.erfInv (2 * p - 1))) = p := by
  rw [cdf_logNormalMeasure_sq_eq μ hσ,
    ite_eq_right_iff.mpr (fun h ↦ absurd (Real.exp_pos _) h.not_gt), Real.log_exp,
    sqrt_two_sq σ hσ.le, half_one_add_erf_quantile μ hσ hp0 hp1]

/-- Applying the lognormal quantile formula to `cdf (logNormalMeasure μ ⟨σ ^ 2, _⟩) x` recovers
`x` on `(0, ∞)`. -/
theorem logNormalQuantile_cdf_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 < x) :
    Real.exp (μ + √(2 * σ ^ 2) *
      Real.erfInv (2 * cdf (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) x - 1)) =
      x := by
  rw [cdf_logNormalMeasure_sq_eq μ hσ, ite_eq_right_iff.mpr (fun h ↦ absurd hx h.not_gt),
    sqrt_two_sq σ hσ.le, quantile_of_half_one_add_erf μ hσ, Real.exp_log hx]

/-- Covariance kernel of a stationary lognormal stochastic process `X = exp ∘ Y` with latent
Gaussian mean `μ` and covariance kernel `C_Y`. -/
theorem isLognormalProcess_cov_eq {Ω D : Type*} [MeasurableSpace Ω] {X : D → Ω → ℝ}
    {P : Measure Ω} {μ σ : ℝ} {C_Y : D → D → ℝ} (hX : IsLognormalProcess X P μ σ C_Y)
    (s t : D) :
    cov[X s, X t; P] = (Real.exp (μ + σ ^ 2 / 2)) ^ 2 * (Real.exp (C_Y s t) - 1) := by
  rw [isLognormalProcess_def] at hX
  obtain ⟨Y, hY, hdiag, hXY⟩ := hX
  have hP : IsProbabilityMeasure P := hY.isGaussianProcess.isProbabilityMeasure
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; have hv : (v : ℝ) = σ ^ 2 := rfl
  have hlaw_X (r : D) : HasLaw (X r) (TauCeti.Probability.logNormalMeasure μ v) P := by
    have hYr := hY.hasLaw_eval r
    rw [show (C_Y r r).toNNReal = v from
      NNReal.eq (by simp [hv, hdiag r, Real.coe_toNNReal', max_eq_left (sq_nonneg σ)])] at hYr
    have hfun : X r = Real.exp ∘ Y r := funext (hXY r)
    refine ⟨hfun ▸ Real.measurable_exp.comp_aemeasurable hYr.aemeasurable, ?_⟩
    rw [hfun, ← AEMeasurable.map_map_of_aemeasurable Real.measurable_exp.aemeasurable
      hYr.aemeasurable, hYr.map_eq, TauCeti.Probability.logNormalMeasure_map_exp]
  have hmem_X (r : D) : MemLp (X r) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hlaw_X r).aemeasurable).mp
      (by rw [(hlaw_X r).map_eq, memLp_two_iff_integrable_sq aestronglyMeasurable_id]
          simpa using TauCeti.Probability.integrable_pow_logNormalMeasure μ v 2)
  have hmean_X (r : D) : ∫ ω, X r ω ∂P = Real.exp (μ + σ ^ 2 / 2) := by
    have hm := mean_logNormalMeasure μ σ
    change ∫ x, x ∂TauCeti.Probability.logNormalMeasure μ v = _ at hm
    rw [← hm]; exact (hlaw_X r).integral_eq
  have hG_sum := hY.isGaussianProcess.hasGaussianLaw_add (s := s) (t := t)
  have hYs_g := hY.isGaussianProcess.hasGaussianLaw_eval s
  have hYt_g := hY.isGaussianProcess.hasGaussianLaw_eval t
  have hmean_sum : P[Y s + Y t] = 2 * μ := by
    change ∫ ω, (Y s ω + Y t ω) ∂P = 2 * μ
    rw [integral_add hYs_g.integrable hYt_g.integrable, hY.integral_eq s, hY.integral_eq t]; ring
  have hvar_sum : Var[Y s + Y t; P] = 2 * σ ^ 2 + 2 * C_Y s t := by
    rw [variance_add hYs_g.memLp_two hYt_g.memLp_two, hY.variance_eq s, hY.variance_eq t,
      hY.covariance_eq s t, hdiag s, hdiag t]; ring
  have hprod : P[X s * X t] = Real.exp (2 * μ + σ ^ 2 + C_Y s t) := by
    have hmul_eq : P[X s * X t] = mgf (Y s + Y t) P 1 :=
      integral_congr_ae (ae_of_all P fun ω ↦ by
        simp only [Pi.mul_apply, Pi.add_apply, one_mul, hXY s ω, hXY t ω, Real.exp_add])
    rw [hmul_eq, mgf_gaussianReal ⟨hG_sum.aemeasurable, hG_sum.map_eq_gaussianReal⟩ 1, hmean_sum,
      Real.coe_toNNReal _ (variance_nonneg _ _), hvar_sum]
    congr 1; ring
  rw [covariance_eq_sub (hmem_X s) (hmem_X t), hprod]
  change Real.exp (2 * μ + σ ^ 2 + C_Y s t) - (∫ ω, X s ω ∂P) * (∫ ω, X t ω ∂P) = _
  rw [hmean_X s, hmean_X t, ← Real.exp_add, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (μ + σ ^ 2 / 2) = 2 * μ + σ ^ 2 by push_cast; ring, mul_sub, mul_one,
    ← Real.exp_add]
  congr 1; congr 1; ring

/-! ### 2. Probability functions of the κ-lognormal distribution (Section 3.1) -/

/-- Nonnegativity of `kappaLogNormalPDFReal` for `0 ≤ σ`. -/
theorem kappaLogNormalPDFReal_nonneg (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (κ x : ℝ) :
    0 ≤ kappaLogNormalPDFReal μ σ κ x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [kappaLogNormalPDFReal_of_nonpos μ σ κ hx]
  · rw [kappaLogNormalPDFReal_of_pos μ σ κ hx]; positivity

/-- Positivity of `kappaLogNormalPDFReal` on `(0, ∞)` for `0 < σ`. -/
theorem kappaLogNormalPDFReal_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < kappaLogNormalPDFReal μ σ κ x := by
  rw [kappaLogNormalPDFReal_of_pos μ σ κ hx]; positivity

/-- Positivity of `kappaLogNormalPDF` on `(0, ∞)` for `0 < σ`. -/
theorem kappaLogNormalPDF_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < kappaLogNormalPDF μ σ κ x :=
  (kappaLogNormalPDF_def μ σ κ x).symm ▸
    ENNReal.ofReal_pos.mpr (kappaLogNormalPDFReal_pos μ hσ κ hx)

/-- Converting `(kappaLogNormalPDF μ σ κ x).toReal` to `kappaLogNormalPDFReal` for `0 ≤ σ`. -/
@[simp]
theorem toReal_kappaLogNormalPDF (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (κ x : ℝ) :
    (kappaLogNormalPDF μ σ κ x).toReal = kappaLogNormalPDFReal μ σ κ x :=
  (kappaLogNormalPDF_def μ σ κ x).symm ▸
    ENNReal.toReal_ofReal (kappaLogNormalPDFReal_nonneg μ hσ κ x)

/-- For `0 < σ`, the function support of `kappaLogNormalPDF μ σ κ` is `(0, ∞)`. -/
@[simp]
theorem support_kappaLogNormalPDF (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) :
    Function.support (kappaLogNormalPDF μ σ κ) = Set.Ioi 0 := by
  ext x; rw [Function.mem_support, Set.mem_Ioi]
  exact ⟨fun h ↦ by by_contra hx; exact h (kappaLogNormalPDF_of_nonpos μ σ κ (not_lt.mp hx)),
    fun hx ↦ (kappaLogNormalPDF_pos μ hσ κ hx).ne'⟩

/-- Expressing `kappaLogNormalPDFReal` on `(0, ∞)` via the standard Gaussian PDF. -/
theorem kappaLogNormalPDFReal_eq_gaussianPDFReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) {x : ℝ}
    (hx : 0 < x) :
    kappaLogNormalPDFReal μ σ κ x =
      gaussianPDFReal 0 1 ((Real.kappaLog κ x - μ) / σ) * (x ^ (κ - 1) + x ^ (-κ - 1)) /
        (2 * σ) := by
  rw [kappaLogNormalPDFReal_of_pos μ σ κ hx, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [show -((Real.kappaLog κ x - μ) / σ) ^ 2 / 2 =
    -((Real.kappaLog κ x - μ) ^ 2) / (2 * σ ^ 2) by field_simp [hσ.ne']]; ring

/-- Parameter parity of `kappaLogNormalPDFReal` under `κ ↦ -κ`. -/
theorem kappaLogNormalPDFReal_neg_param (μ σ κ x : ℝ) :
    kappaLogNormalPDFReal μ σ (-κ) x = kappaLogNormalPDFReal μ σ κ x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [kappaLogNormalPDFReal_of_nonpos μ σ (-κ) hx, kappaLogNormalPDFReal_of_nonpos μ σ κ hx]
  · rw [kappaLogNormalPDFReal_of_pos μ σ (-κ) hx, kappaLogNormalPDFReal_of_pos μ σ κ hx,
      Real.kappaLog_neg_param, neg_neg, add_comm (x ^ (κ - 1))]

/-- At `κ = 0`, `kappaLogNormalPDFReal` coincides with `TauCeti.Probability.logNormalPDFReal`. -/
@[simp, grind =]
theorem kappaLogNormalPDFReal_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    kappaLogNormalPDFReal μ σ 0 x =
      TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change kappaLogNormalPDFReal μ σ 0 x = TauCeti.Probability.logNormalPDFReal μ v x
  rcases le_or_gt x 0 with hx | hx
  · rw [kappaLogNormalPDFReal_of_nonpos μ σ 0 hx,
      TauCeti.Probability.logNormalPDFReal_of_nonpos hx]
  · rw [kappaLogNormalPDFReal_of_pos μ σ 0 hx, logNormalPDFReal_eq_exp_of_pos μ hσ hx,
      Real.kappaLog_zero_left, show x ^ ((0 : ℝ) - 1) + x ^ (-(0 : ℝ) - 1) = 2 * x⁻¹ by
        rw [zero_sub, neg_zero, zero_sub, Real.rpow_neg_one]; ring]
    field_simp [hσ.ne', hx.ne']

/-- At `κ = 0`, `kappaLogNormalPDF` coincides with `TauCeti.Probability.logNormalPDF`. -/
@[simp, grind =]
theorem kappaLogNormalPDF_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    kappaLogNormalPDF μ σ 0 x = TauCeti.Probability.logNormalPDF μ ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change kappaLogNormalPDF μ σ 0 x = TauCeti.Probability.logNormalPDF μ v x
  rw [kappaLogNormalPDF_def, kappaLogNormalPDFReal_zero μ hσ,
    TauCeti.Probability.logNormalPDF_eq_ofReal]

/-- Measurability of `kappaLogNormalPDFReal`. -/
@[fun_prop]
theorem measurable_kappaLogNormalPDFReal (μ σ κ : ℝ) :
    Measurable (kappaLogNormalPDFReal μ σ κ) := by
  rw [show kappaLogNormalPDFReal μ σ κ = _ from funext (kappaLogNormalPDFReal_def μ σ κ)]
  exact Measurable.ite measurableSet_Iic measurable_const (by fun_prop)

/-- Measurability of `kappaLogNormalPDF`. -/
@[fun_prop]
theorem measurable_kappaLogNormalPDF (μ σ κ : ℝ) : Measurable (kappaLogNormalPDF μ σ κ) := by
  rw [show kappaLogNormalPDF μ σ κ = _ from funext (kappaLogNormalPDF_def μ σ κ)]
  exact (measurable_kappaLogNormalPDFReal μ σ κ).ennreal_ofReal

/-- Continuity of `kappaLogNormalPDFReal` on `(0, ∞)`. -/
theorem continuousOn_kappaLogNormalPDFReal (μ σ κ : ℝ) :
    ContinuousOn (kappaLogNormalPDFReal μ σ κ) (Set.Ioi 0) := by
  refine ContinuousOn.congr ?_ fun _ hx ↦ kappaLogNormalPDFReal_of_pos μ σ κ hx
  exact (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
    ((((Real.continuousOn_kappaLog κ).sub continuousOn_const).pow 2).neg.div_const _))).mul
    ((continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)).add
      (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)))

/-- Pointwise continuity of `kappaLogNormalPDFReal` at every `0 < x`. -/
theorem continuousAt_kappaLogNormalPDFReal (μ σ κ : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (kappaLogNormalPDFReal μ σ κ) x :=
  (continuousOn_kappaLogNormalPDFReal μ σ κ).continuousAt (Ioi_mem_nhds hx)

private lemma indicator_Ioi_kappaLogNormalPDF (μ σ κ : ℝ) :
    (Set.Ioi (0 : ℝ)).indicator (kappaLogNormalPDF μ σ κ) = kappaLogNormalPDF μ σ κ := by
  ext x; simp only [Set.indicator_apply, Set.mem_Ioi]
  rcases le_or_gt x 0 with hx | hx
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx.not_gt), kappaLogNormalPDF_of_nonpos μ σ κ hx]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

private lemma ofReal_abs_deriv_kappaExp_mul_pdf (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ y : ℝ) :
    ENNReal.ofReal |Real.kappaExp κ y / √(1 + κ ^ 2 * y ^ 2)| *
        kappaLogNormalPDF μ σ κ (Real.kappaExp κ y) =
      gaussianPDF μ ⟨σ ^ 2, sq_nonneg σ⟩ y := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; have hv : (v : ℝ) = σ ^ 2 := rfl
  change _ = gaussianPDF μ v y
  set x := Real.kappaExp κ y; have hx : 0 < x := Real.kappaExp_pos κ y
  have hcomp : HasDerivAt (fun t ↦ Real.kappaLog κ (Real.kappaExp κ t)) 1 y := by
    simp only [Real.kappaLog_kappaExp]; exact hasDerivAt_id y
  have hchain := ((Real.hasDerivAt_kappaLog κ hx).comp y (Real.hasDerivAt_kappaExp κ y)).unique
    hcomp
  have hjac : ((x ^ (κ - 1) + x ^ (-κ - 1)) / 2) * (x / √(1 + κ ^ 2 * y ^ 2)) = 1 := by
    rw [Real.rpow_sub hx, Real.rpow_sub hx, Real.rpow_one,
      show (x ^ κ / x + x ^ (-κ) / x) / 2 = (x ^ κ + x ^ (-κ)) / (2 * x) by field_simp [hx.ne']]
    exact hchain
  have hpos_d : 0 ≤ x / √(1 + κ ^ 2 * y ^ 2) := by positivity
  rw [abs_of_nonneg hpos_d, kappaLogNormalPDF_def, gaussianPDF, ← ENNReal.ofReal_mul hpos_d,
    kappaLogNormalPDFReal_of_pos μ σ κ hx, Real.kappaLog_kappaExp, gaussianPDFReal_def, hv,
    sqrt_two_pi_sq σ hσ.le]
  congr 1
  rw [show x / √(1 + κ ^ 2 * y ^ 2) *
      ((1 / (2 * √(2 * Real.pi) * σ)) * Real.exp (-((y - μ) ^ 2) / (2 * σ ^ 2)) *
        (x ^ (κ - 1) + x ^ (-κ - 1))) =
    (((x ^ (κ - 1) + x ^ (-κ - 1)) / 2) * (x / √(1 + κ ^ 2 * y ^ 2))) *
      ((√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(y - μ) ^ 2 / (2 * σ ^ 2))) by ring, hjac, one_mul]

/-- Lebesgue density identity for `kappaLogNormalMeasure`: for `0 < σ`,
`kappaLogNormalMeasure μ ⟨σ ^ 2, _⟩ κ = volume.withDensity (kappaLogNormalPDF μ σ κ)`. -/
theorem kappaLogNormalMeasure_eq_withDensity (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) :
    kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ =
      volume.withDensity (kappaLogNormalPDF μ σ κ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change kappaLogNormalMeasure μ v κ = volume.withDensity (kappaLogNormalPDF μ σ κ)
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := kappaLogNormalPDF μ σ κ) MeasurableSet.univ
    (fun y _ ↦ (Real.hasDerivAt_kappaExp κ y).hasDerivWithinAt)
    (Real.strictMono_kappaExp κ).injective.injOn
  simp only [Measure.restrict_univ, ofReal_abs_deriv_kappaExp_mul_pdf μ hσ κ, Set.image_univ,
    Real.range_kappaExp] at hmap
  rw [kappaLogNormalMeasure_def, gaussianReal_of_var_ne_zero μ (nnreal_coe_sq_ne_zero rfl hσ.ne'),
    hmap, ← withDensity_indicator measurableSet_Ioi, indicator_Ioi_kappaLogNormalPDF]

private lemma kappaLogNormalMeasure_eq_withDensity_ofReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) :
    kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ =
      volume.withDensity fun x ↦ ENNReal.ofReal (kappaLogNormalPDFReal μ σ κ x) := by
  rw [kappaLogNormalMeasure_eq_withDensity μ hσ κ]
  simp only [funext (kappaLogNormalPDF_def μ σ κ)]

/-- Normalization integral `∫ x, kappaLogNormalPDFReal μ σ κ x = 1` for `0 < σ`. -/
theorem integral_kappaLogNormalPDFReal_eq_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) :
    ∫ x, kappaLogNormalPDFReal μ σ κ x = 1 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hdens := kappaLogNormalMeasure_eq_withDensity_ofReal μ hσ κ
  change kappaLogNormalMeasure μ v κ = _ at hdens
  have hint : ∫ x, (1 : ℝ) ∂kappaLogNormalMeasure μ v κ =
      ∫ x, kappaLogNormalPDFReal μ σ κ x * 1 :=
    hdens ▸ TauCeti.Probability.integral_withDensity_ofReal
      (measurable_kappaLogNormalPDFReal μ σ κ).aemeasurable
      (ae_of_all _ (kappaLogNormalPDFReal_nonneg μ hσ.le κ)) (fun _ ↦ (1 : ℝ))
  have hprob : IsProbabilityMeasure (kappaLogNormalMeasure μ v κ) := inferInstance
  simpa [probReal_univ] using hint.symm

/-- Every `κ`-lognormal random variable with `0 < σ` has a Lebesgue PDF. -/
theorem hasPDF_of_isKappaLogNormalRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ κ : ℝ} (hσ : 0 < σ)
    (hX : IsKappaLogNormalRV X P μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) : HasPDF X P volume := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; change IsKappaLogNormalRV X P μ v κ at hX
  rw [isKappaLogNormalRV_iff, kappaLogNormalMeasure_eq_withDensity μ hσ κ] at hX
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_kappaLogNormalPDF μ σ κ).aemeasurable hX

/-- The Lebesgue PDF of a `κ`-lognormal random variable equals `kappaLogNormalPDF μ σ κ` a.e. -/
theorem pdf_eq_kappaLogNormalPDF_of_isKappaLogNormalRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ σ κ : ℝ} (hσ : 0 < σ)
    (hX : IsKappaLogNormalRV X P μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) :
    pdf X P volume =ᵐ[volume] kappaLogNormalPDF μ σ κ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; change IsKappaLogNormalRV X P μ v κ at hX
  rw [isKappaLogNormalRV_iff, kappaLogNormalMeasure_eq_withDensity μ hσ κ] at hX
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_kappaLogNormalPDF μ σ κ).aemeasurable hX

/-- Radon–Nikodym derivative of `kappaLogNormalMeasure` with respect to Lebesgue measure. -/
theorem rnDeriv_kappaLogNormalMeasure (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) :
    (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ).rnDeriv volume =ᵐ[volume]
      kappaLogNormalPDF μ σ κ :=
  (kappaLogNormalMeasure_eq_withDensity μ hσ κ).symm ▸
    Measure.rnDeriv_withDensity volume (measurable_kappaLogNormalPDF μ σ κ)

/-- Topological support of a nondegenerate `κ`-lognormal law (`0 < σ`) is `[0, ∞)`. -/
@[simp]
theorem support_kappaLogNormalMeasure (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) :
    (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ).support = Set.Ici 0 := by
  rw [kappaLogNormalMeasure_eq_withDensity μ hσ κ,
    Measure.support_withDensity_eq_closure (measurable_kappaLogNormalPDF μ σ κ) isOpen_Ioi
      (support_kappaLogNormalPDF μ hσ κ), closure_Ioi]

/-- Positivity of the median `kappaLogNormalMedian μ κ = Real.kappaExp κ μ`. -/
theorem kappaLogNormalMedian_pos (μ κ : ℝ) : 0 < kappaLogNormalMedian μ κ :=
  (kappaLogNormalMedian_def μ κ).symm ▸ Real.kappaExp_pos κ μ

/-- Closed-form CDF of `kappaLogNormalMeasure μ ⟨σ ^ 2, _⟩ κ` for `0 < σ`. -/
theorem cdf_kappaLogNormalMeasure_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ x : ℝ) :
    cdf (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) x = kappaLogNormalCDFReal μ σ κ x := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; have hv : (v : ℝ) = σ ^ 2 := rfl
  change cdf (kappaLogNormalMeasure μ v κ) x = _
  rw [cdf_eq_real, measureReal_def, kappaLogNormalCDFReal_def]
  split_ifs with hx
  · rw [measure_mono_null (Set.Iic_subset_Iic.mpr hx) (kappaLogNormalMeasure_Iic_zero _ _ _),
      ENNReal.toReal_zero]
  · have hxpos : 0 < x := not_le.mp hx
    have hpre : Real.kappaExp κ ⁻¹' Set.Iic x = Set.Iic (Real.kappaLog κ x) := by
      ext y; exact (Real.le_kappaLog_iff κ hxpos y).symm
    rw [kappaLogNormalMeasure_def, Measure.map_apply (Real.measurable_kappaExp κ)
        measurableSet_Iic, hpre, ← measureReal_def, ← cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_eq μ (nnreal_coe_sq_ne_zero hv hσ.ne'), hv,
      sqrt_two_sq σ hσ.le]

/-- Standardization of `kappaLogNormalCDFReal` on `(0, ∞)` via the standard Gaussian CDF. -/
theorem kappaLogNormalCDFReal_eq_normal_cdf (μ σ κ : ℝ) {x : ℝ} (hx : 0 < x) :
    kappaLogNormalCDFReal μ σ κ x =
      cdf (gaussianReal 0 1) ((Real.kappaLog κ x - μ) / σ) := by
  rw [kappaLogNormalCDFReal_of_pos μ σ κ hx, TauCeti.Probability.cdf_gaussianReal_zero_one,
    div_div]

/-- At `κ = 0`, `kappaLogNormalCDFReal` equals the lognormal CDF. -/
@[simp]
theorem kappaLogNormalCDFReal_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    kappaLogNormalCDFReal μ σ 0 x =
      cdf (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) x := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have h := cdf_kappaLogNormalMeasure_eq μ hσ 0 x
  change cdf (kappaLogNormalMeasure μ v 0) x = _ at h
  rw [← h, kappaLogNormalMeasure_zero]

/-- For `0 < σ`, the `κ`-lognormal CDF is strictly less than `1` everywhere. -/
theorem cdf_kappaLogNormalMeasure_lt_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ x : ℝ) :
    cdf (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) x < 1 := by
  rw [cdf_kappaLogNormalMeasure_eq μ hσ κ x, kappaLogNormalCDFReal_def]
  split_ifs
  · norm_num
  · linarith [TauCeti.Real.erf_lt_one ((Real.kappaLog κ x - μ) / (σ * √2))]

/-- Median invariance:
`cdf (kappaLogNormalMeasure μ ⟨σ ^ 2, _⟩ κ) (kappaLogNormalMedian μ κ) = 1 / 2`. -/
theorem cdf_kappaLogNormalMeasure_median (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) :
    cdf (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) (kappaLogNormalMedian μ κ) = 1 / 2 := by
  rw [cdf_kappaLogNormalMeasure_eq μ hσ κ, kappaLogNormalMedian_def,
    kappaLogNormalCDFReal_of_pos μ σ κ (Real.kappaExp_pos κ μ), Real.kappaLog_kappaExp, sub_self,
    zero_div, TauCeti.Real.erf_zero, add_zero]

/-- Pointwise derivative of `cdf (kappaLogNormalMeasure μ ⟨σ ^ 2, _⟩ κ)` on `(0, ∞)`. -/
theorem hasDerivAt_cdf_kappaLogNormalMeasure (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) {x : ℝ}
    (hx : 0 < x) :
    HasDerivAt (cdf (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ))
      (kappaLogNormalPDFReal μ σ κ x) x := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change HasDerivAt (cdf (kappaLogNormalMeasure μ v κ)) (kappaLogNormalPDFReal μ σ κ x) x
  have hprob : IsProbabilityMeasure (kappaLogNormalMeasure μ v κ) := inferInstance
  have hdens := kappaLogNormalMeasure_eq_withDensity_ofReal μ hσ κ
  change kappaLogNormalMeasure μ v κ = _ at hdens
  exact TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hdens
    (measurable_kappaLogNormalPDFReal μ σ κ).aemeasurable
    (ae_of_all _ (kappaLogNormalPDFReal_nonneg μ hσ.le κ))
    (continuousAt_kappaLogNormalPDFReal μ σ κ hx)

/-- Positivity of `kappaLogNormalQuantile`. -/
theorem kappaLogNormalQuantile_pos (μ σ κ p : ℝ) : 0 < kappaLogNormalQuantile μ σ κ p :=
  (kappaLogNormalQuantile_def μ σ κ p).symm ▸ Real.kappaExp_pos κ _

/-- Right-inversion of `cdf (kappaLogNormalMeasure μ ⟨σ ^ 2, _⟩ κ)` by `kappaLogNormalQuantile`
for `0 < p < 1`. -/
theorem cdf_kappaLogNormalQuantile (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    cdf (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ)
      (kappaLogNormalQuantile μ σ κ p) = p := by
  rw [cdf_kappaLogNormalMeasure_eq μ hσ κ,
    kappaLogNormalCDFReal_of_pos μ σ κ (kappaLogNormalQuantile_pos μ σ κ p),
    kappaLogNormalQuantile_def, Real.kappaLog_kappaExp, sqrt_two_sq σ hσ.le,
    half_one_add_erf_quantile μ hσ hp0 hp1]

/-- Left-inversion of `cdf (kappaLogNormalMeasure μ ⟨σ ^ 2, _⟩ κ)` by `kappaLogNormalQuantile`
on `(0, ∞)`. -/
theorem kappaLogNormalQuantile_cdf (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    kappaLogNormalQuantile μ σ κ
      (cdf (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) x) = x := by
  rw [cdf_kappaLogNormalMeasure_eq μ hσ κ, kappaLogNormalCDFReal_of_pos μ σ κ hx,
    kappaLogNormalQuantile_def, sqrt_two_sq σ hσ.le, quantile_of_half_one_add_erf μ hσ,
    Real.kappaExp_kappaLog κ hx]

end Papers.arxiv_2505_14713
