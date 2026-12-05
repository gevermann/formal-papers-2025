module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Helton Saulo, "On the bias of
   the Gini coefficient estimator for zero-truncated Poisson distributions", arXiv:2504.04518
   (v1), https://arxiv.org/abs/2504.04518. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04518.LaplaceTransform

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Auxiliary Functionals `R_ε(F)`, `g(u, v)`, and Theorems 3.6–3.7

Formalizes the auxiliary functionals `R_ε(F)`, `R_1(F)`, `R_∞(F)`,
`g(u, v)`, improper-integral existence and limit proofs (`Filter.limUnder`),
and Theorems 3.6 and 3.7 of Roberto Vila and
Helton Saulo, *"On the bias of the Gini coefficient estimator for zero-truncated Poisson
distributions"* (`arXiv:2504.04518v1`):

1. **Improper-integral existence and `R_ε(F)` limits**: `ztpR`, `ztpR1`, `ztpRInfty`,
   `integrableOn_ztpR`, `integrableOn_ztpR1`, `integrableOn_ztpRInfty`, `tendsto_ztpR_nhds_one`,
   `tendsto_ztpR_atTop`, `limUnder_ztpR_nhds_one`, and `limUnder_ztpR_atTop`.
2. **Theorem 3.6**: `ztpR1_eq` (via Brychkov's diagonal Marcum Q-function
   identity `ProbabilityTheory.marcumQ_one_self` from `PaperLib`) and `ztpRInfty_eq`.
3. **Auxiliary kernel `g(u, v)` and Theorem 3.7**:
   `ztpGKernel`, `integrableOn_ztpGKernel`, `ztpGKernel_diag_eq`, `ztpDiagGExpectedValue`,
   `ztpDiagGExpectedValue_eq`, and `integral_ztpGKernel_indicator_diag_rv`.

## Main declarations

* `Papers.arxiv_2504_04518.ztpR`, `Papers.arxiv_2504_04518.ztpR1`,
  `Papers.arxiv_2504_04518.ztpRInfty`,
  `Papers.arxiv_2504_04518.integrableOn_ztpR`,
  `Papers.arxiv_2504_04518.integrableOn_ztpRInfty`,
  `Papers.arxiv_2504_04518.limUnder_ztpR_nhds_one`,
  `Papers.arxiv_2504_04518.limUnder_ztpR_atTop`,
  `Papers.arxiv_2504_04518.ztpR1_eq`, `Papers.arxiv_2504_04518.ztpRInfty_eq`.
* `Papers.arxiv_2504_04518.ztpGKernel`, `Papers.arxiv_2504_04518.integrableOn_ztpGKernel`,
  `Papers.arxiv_2504_04518.ztpGKernel_diag_eq`,
  `Papers.arxiv_2504_04518.ztpDiagGExpectedValue`,
  `Papers.arxiv_2504_04518.ztpDiagGExpectedValue_eq`,
  `Papers.arxiv_2504_04518.integral_ztpGKernel_indicator_diag_rv`.

## Source correspondence

* `Bias-Gini-ZTP.tex` (`arXiv:2504.04518v1`):
  - `\label{def-R-function}` (lines 436–449): `ztpR`, `ztpR1`, `ztpRInfty`, `integrableOn_ztpR`,
    `limUnder_ztpR_nhds_one`, `limUnder_ztpR_atTop`.
  - `\label{def-g}` (lines 465–470): `ztpGKernel`, `integrableOn_ztpGKernel`.
  - `\label{pro-main-1}` (Theorem 3.6, lines 741–958): `ztpR1_eq`, `ztpRInfty_eq`.
  - `\label{pro-main-2}` (Theorem 3.7, lines 966–1060): `ztpGKernel_diag_eq`,
    `ztpDiagGExpectedValue_eq_tsum`, `ztpDiagGExpectedValue_eq`,
    `integral_ztpGKernel_indicator_diag_rv`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology Interval

namespace Papers.arxiv_2504_04518

/-! ### Part 5: `R_ε(F)`, `R_1(F)`, `R_∞(F)`, improper-integral existence, and Theorem 3.6 -/

private lemma hasSum_expSeries_local (u : ℝ) :
    HasSum (fun k : ℕ ↦ u ^ k / (k.factorial : ℝ)) (Real.exp u) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp u

private lemma summable_regularizedUpperGamma_mul_expSeries_local (f : ℕ → ℝ) {u : ℝ}
    (hu : 0 ≤ u) :
    Summable (fun k : ℕ ↦ Real.regularizedUpperGamma (f k) u * (u ^ k / (k.factorial : ℝ))) := by
  refine Summable.of_norm_bounded (hasSum_expSeries_local u).summable fun k ↦ ?_
  have h1 : 0 ≤ Real.regularizedUpperGamma (f k) u := Real.regularizedUpperGamma_nonneg _ _
  have h3 : 0 ≤ u ^ k / (k.factorial : ℝ) := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg h1 h3)]
  exact mul_le_of_le_one_left h3 (Real.regularizedUpperGamma_le_one _ _)

private lemma integral_tsum_of_nonneg_local {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hf_meas : ∀ k, AEStronglyMeasurable (f k) μ)
    (hf_int : ∀ k, Integrable (f k) μ) (hf_nn : ∀ k, ∀ᵐ x ∂μ, 0 ≤ f k x)
    (hsum : Summable (fun k ↦ ∫ x, f k x ∂μ)) :
    (∑' k : ℕ, ∫ x, f k x ∂μ) = ∫ x, (∑' k : ℕ, f k x) ∂μ := by
  have hlintegral_ne_top : (∑' k : ℕ, ∫⁻ x, ‖f k x‖ₑ ∂μ) ≠ ⊤ := by
    have hterm (k : ℕ) : (∫⁻ x, ‖f k x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, f k x ∂μ) := by
      have h1 : (∫⁻ x, ‖f k x‖ₑ ∂μ) = ∫⁻ x, ENNReal.ofReal (f k x) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hf_nn k] with x hx using Real.eNorm_eq_ofReal hx
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hf_int k) (hf_nn k)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg_of_ae (hf_nn k)) hsum]
    exact ENNReal.ofReal_ne_top
  exact (MeasureTheory.integral_tsum hf_meas hlintegral_ne_top).symm

/-- The auxiliary integral `R_ε(F)`. -/
def ztpR (n : ℕ) (r ε : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), ztpSizeBiasedExpH r x ε * ztpLaplace r x ^ (n - 2)

/-- Unfolding lemma for `ztpR`. -/
theorem ztpR_def (n : ℕ) (r ε : ℝ) :
    ztpR n r ε = ∫ x in Ioi (0 : ℝ), ztpSizeBiasedExpH r x ε * ztpLaplace r x ^ (n - 2) := by rfl

/-- The quantity `R_1(F)`. -/
def ztpR1 (n : ℕ) (r : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), ztpSizeBiasedExpH r x 1 * ztpLaplace r x ^ (n - 2)

/-- Unfolding lemma for `ztpR1`. -/
theorem ztpR1_def (n : ℕ) (r : ℝ) :
    ztpR1 n r = ∫ x in Ioi (0 : ℝ), ztpSizeBiasedExpH r x 1 * ztpLaplace r x ^ (n - 2) := by rfl

/-- `ztpR n r 1` equals `ztpR1 n r`. -/
@[simp, grind =]
theorem ztpR_one_eq_ztpR1 (n : ℕ) (r : ℝ) : ztpR n r 1 = ztpR1 n r := by rfl

/-- The quantity `R_∞(F)`. -/
def ztpRInfty (n : ℕ) (r : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ),
    (Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (r * Real.exp (-x) - x) *
      (Real.exp (r * Real.exp (-x)) - 1)) * ztpLaplace r x ^ (n - 2)

/-- Unfolding lemma for `ztpRInfty`. -/
theorem ztpRInfty_def (n : ℕ) (r : ℝ) :
    ztpRInfty n r =
      ∫ x in Ioi (0 : ℝ),
        (Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (r * Real.exp (-x) - x) *
          (Real.exp (r * Real.exp (-x)) - 1)) * ztpLaplace r x ^ (n - 2) := by rfl

/-- For `0 < r` and every `x : ℝ`, `0 ≤ ztpLaplace r x`. -/
theorem ztpLaplace_nonneg {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 ≤ ztpLaplace r x := by
  rw [ztpLaplace_eq hr x]
  have h1 : 0 < 1 - Real.exp (-r) := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact hr
  have h2 : 0 ≤ Real.exp (r * Real.exp (-x)) - 1 := by
    rw [sub_nonneg, Real.one_le_exp_iff]
    positivity
  positivity

/-- For `0 < r` and `0 ≤ x`, `ztpLaplace r x ≤ 1`. -/
theorem ztpLaplace_le_one_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    ztpLaplace r x ≤ 1 := by
  rw [ztpLaplace_eq hr x]
  have h1 : 0 < 1 - Real.exp (-r) := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact hr
  have h2 : Real.exp (r * Real.exp (-x)) - 1 ≤ Real.exp r - 1 := by
    gcongr
    exact mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.mpr (by linarith))
  have hfac : Real.exp r - 1 = Real.exp r * (1 - Real.exp (-r)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp : Real.exp (-r) * Real.exp r = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    Real.exp (-r) / (1 - Real.exp (-r)) * (Real.exp (r * Real.exp (-x)) - 1) ≤
        Real.exp (-r) / (1 - Real.exp (-r)) * (Real.exp r - 1) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.exp (-r) * Real.exp r) * ((1 - Real.exp (-r)) / (1 - Real.exp (-r))) := by
      rw [hfac]
      ring
    _ = 1 := by rw [hexp, div_self h1.ne', one_mul]

private lemma norm_ztpSizeBiasedExpH_mul_laplace_pow_le (n : ℕ) {r x ε : ℝ} (hr : 0 < r)
    (hx : 0 < x) (hε : 0 < ε) :
    ‖ztpSizeBiasedExpH r x ε * ztpLaplace r x ^ (n - 2)‖ ≤
      (Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp r * (Real.exp r + 1)) *
        Real.exp (-x) := by
  let u : ℝ := r * Real.exp (-x)
  have hu_le : u ≤ r := mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.mpr (by linarith))
  have h1 : 0 < 1 - Real.exp (-r) := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact hr
  have htsum_nn :
      0 ≤ ∑' k : ℕ, Real.regularizedUpperGamma (ε * ((k : ℝ) + 1)) u *
        (u ^ k / (k.factorial : ℝ)) :=
    tsum_nonneg fun k ↦ mul_nonneg (Real.regularizedUpperGamma_nonneg _ _) (by positivity)
  have htsum_le :
      (∑' k : ℕ, Real.regularizedUpperGamma (ε * ((k : ℝ) + 1)) u *
        (u ^ k / (k.factorial : ℝ))) ≤ Real.exp r := by
    have hle_u :
        (∑' k : ℕ, Real.regularizedUpperGamma (ε * ((k : ℝ) + 1)) u *
          (u ^ k / (k.factorial : ℝ))) ≤ ∑' k : ℕ, u ^ k / (k.factorial : ℝ) :=
      Summable.tsum_le_tsum
        (fun k ↦ mul_le_of_le_one_left (by positivity) (Real.regularizedUpperGamma_le_one _ _))
        (summable_regularizedUpperGamma_mul_expSeries_local _ (by positivity))
        (hasSum_expSeries_local u).summable
    rw [(hasSum_expSeries_local u).tsum_eq] at hle_u
    exact hle_u.trans (Real.exp_le_exp.mpr hu_le)
  have habs_sub :
      |(∑' k : ℕ, Real.regularizedUpperGamma (ε * ((k : ℝ) + 1)) u *
        (u ^ k / (k.factorial : ℝ))) - 1| ≤ Real.exp r + 1 := by
    rw [abs_le]
    constructor <;> linarith [Real.exp_pos r]
  have hpow_le : |ztpLaplace r x ^ (n - 2)| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg (ztpLaplace_nonneg hr x) _)]
    exact pow_le_one₀ (ztpLaplace_nonneg hr x) (ztpLaplace_le_one_of_nonneg hr hx.le)
  have hexp_ux : Real.exp (u - x) ≤ Real.exp r * Real.exp (-x) := by
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu_le) (Real.exp_nonneg _)
  rw [ztpSizeBiasedExpH_eq_tsum_regularized hr x hε, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (div_pos (Real.exp_pos _) h1), abs_of_pos (Real.exp_pos _)]
  have hstep1 :
      Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (u - x) ≤
        Real.exp (-2 * r) / (1 - Real.exp (-r)) * (Real.exp r * Real.exp (-x)) :=
    mul_le_mul_of_nonneg_left hexp_ux (by positivity)
  have hstep2 := mul_le_mul hstep1 habs_sub (abs_nonneg _) (by positivity)
  exact (mul_le_mul hstep2 hpow_le (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma aestronglyMeasurable_ztpSizeBiasedExpH_mul_laplace (n : ℕ) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) :
    AEStronglyMeasurable
      (fun x : ℝ ↦ ztpSizeBiasedExpH r x ε * ztpLaplace r x ^ (n - 2))
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hcont_lap : Continuous (ztpLaplace r) := by
    rw [funext (ztpLaplace_eq hr)]
    fun_prop
  have hmeas_tsum :
      Measurable (fun x : ℝ ↦
        ∑' k : ℕ, Real.regularizedUpperGamma (ε * ((k : ℝ) + 1)) (r * Real.exp (-x)) *
          ((r * Real.exp (-x)) ^ k / (k.factorial : ℝ))) :=
    Measurable.tsum fun _ ↦
      ((Real.continuous_regularizedUpperGamma _).comp (by fun_prop)).measurable.mul (by fun_prop)
  have hmeas_expH :
      AEStronglyMeasurable (fun x : ℝ ↦ ztpSizeBiasedExpH r x ε)
        (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 :
        Measurable (fun x : ℝ ↦
          Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (r * Real.exp (-x) - x) *
            ((∑' k : ℕ, Real.regularizedUpperGamma (ε * ((k : ℝ) + 1)) (r * Real.exp (-x)) *
              ((r * Real.exp (-x)) ^ k / (k.factorial : ℝ))) - 1)) :=
      (by fun_prop : Measurable fun x : ℝ ↦
        Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (r * Real.exp (-x) - x)).mul
        (hmeas_tsum.sub measurable_const)
    refine h1.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    exact (ztpSizeBiasedExpH_eq_tsum_regularized hr x hε).symm
  exact hmeas_expH.mul (hcont_lap.pow (n - 2)).aestronglyMeasurable

private lemma integrableOn_ztpR_bound (r : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦ (Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp r * (Real.exp r + 1)) *
        Real.exp (-x)) (Ioi (0 : ℝ)) volume := by
  let C : ℝ := Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp r * (Real.exp r + 1)
  refine IntegrableOn.congr_fun
    ((Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos zero_lt_one le_rfl).const_mul C)
    (fun x _ ↦ ?_) measurableSet_Ioi
  rw [sub_self, Real.rpow_zero, one_mul]

/-- Unconditional improper-integral existence for `R_ε(F)`: for all
`n : ℕ`, `0 < r`, and `0 < ε`, the defining integrand of `ztpR n r ε` is `IntegrableOn` over
`(0, ∞)`. -/
theorem integrableOn_ztpR (n : ℕ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    IntegrableOn (fun x : ℝ ↦ ztpSizeBiasedExpH r x ε * ztpLaplace r x ^ (n - 2))
      (Ioi (0 : ℝ)) volume := by
  refine (integrableOn_ztpR_bound r).mono'
    (aestronglyMeasurable_ztpSizeBiasedExpH_mul_laplace n hr hε) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact norm_ztpSizeBiasedExpH_mul_laplace_pow_le n hr hx hε

/-- Improper-integral existence for `R_1(F)`. -/
theorem integrableOn_ztpR1 (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ ztpSizeBiasedExpH r x 1 * ztpLaplace r x ^ (n - 2))
      (Ioi (0 : ℝ)) volume :=
  integrableOn_ztpR n hr zero_lt_one

/-- Improper-integral existence for `R_∞(F)`. -/
theorem integrableOn_ztpRInfty (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn
      (fun x : ℝ ↦
        (Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (r * Real.exp (-x) - x) *
          (Real.exp (r * Real.exp (-x)) - 1)) * ztpLaplace r x ^ (n - 2))
      (Ioi (0 : ℝ)) volume := by
  have hcont_lap : Continuous (ztpLaplace r) := by
    rw [funext (ztpLaplace_eq hr)]
    fun_prop
  have hcont : Continuous fun x : ℝ ↦
      (Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (r * Real.exp (-x) - x) *
        (Real.exp (r * Real.exp (-x)) - 1)) * ztpLaplace r x ^ (n - 2) :=
    (by fun_prop : Continuous fun x : ℝ ↦
      Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (r * Real.exp (-x) - x) *
        (Real.exp (r * Real.exp (-x)) - 1)).mul (hcont_lap.pow (n - 2))
  refine (integrableOn_ztpR_bound r).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : (0 : ℝ) < x)
  have hu_le : r * Real.exp (-x) ≤ r :=
    mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.mpr (by linarith))
  have h1 : 0 < 1 - Real.exp (-r) := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact hr
  have hexp_nn : 0 ≤ Real.exp (r * Real.exp (-x)) - 1 := by
    rw [sub_nonneg, Real.one_le_exp_iff]
    positivity
  have hexp_le : Real.exp (r * Real.exp (-x)) - 1 ≤ Real.exp r + 1 := by
    linarith [Real.exp_le_exp.mpr hu_le, Real.exp_pos r]
  have hpow_le : |ztpLaplace r x ^ (n - 2)| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg (ztpLaplace_nonneg hr x) _)]
    exact pow_le_one₀ (ztpLaplace_nonneg hr x) (ztpLaplace_le_one_of_nonneg hr hx.le)
  have hexp_ux : Real.exp (r * Real.exp (-x) - x) ≤ Real.exp r * Real.exp (-x) := by
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu_le) (Real.exp_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (div_pos (Real.exp_pos _) h1), abs_of_pos (Real.exp_pos _), abs_of_nonneg hexp_nn]
  have hstep1 :
      Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (r * Real.exp (-x) - x) ≤
        Real.exp (-2 * r) / (1 - Real.exp (-r)) * (Real.exp r * Real.exp (-x)) :=
    mul_le_mul_of_nonneg_left hexp_ux (by positivity)
  have hstep2 := mul_le_mul hstep1 hexp_le hexp_nn (by positivity)
  exact (mul_le_mul hstep2 hpow_le (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Limit connection `lim_{ε → 1} R_ε(F) = R_1(F)`. -/
theorem tendsto_ztpR_nhds_one (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (ztpR n r) (𝓝 1) (𝓝 (ztpR1 n r)) := by
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (integrableOn_ztpR_bound r) ?_
  · filter_upwards [eventually_gt_nhds zero_lt_one] with ε hε
    exact aestronglyMeasurable_ztpSizeBiasedExpH_mul_laplace n hr hε
  · filter_upwards [eventually_gt_nhds zero_lt_one] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_ztpSizeBiasedExpH_mul_laplace_pow_le n hr hx hε
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    have hlim := tendsto_ztpSizeBiasedExpH_nhds_one hr x
    rw [← ztpSizeBiasedExpH_one hr x] at hlim
    exact hlim.mul_const _

/-- Limit connection `lim_{ε → ∞} R_ε(F) = R_∞(F)`. -/
theorem tendsto_ztpR_atTop (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (ztpR n r) atTop (𝓝 (ztpRInfty n r)) := by
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (integrableOn_ztpR_bound r) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    exact aestronglyMeasurable_ztpSizeBiasedExpH_mul_laplace n hr hε
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_ztpSizeBiasedExpH_mul_laplace_pow_le n hr hx hε
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    exact (tendsto_ztpSizeBiasedExpH_atTop hr x).mul_const _

/-- Explicit `Filter.limUnder` identity identifying `lim_{ε → 1} R_ε(F)` with `ztpR1 n r`. -/
theorem limUnder_ztpR_nhds_one (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Filter.limUnder (𝓝 (1 : ℝ)) (ztpR n r) = ztpR1 n r :=
  (tendsto_ztpR_nhds_one n hr).limUnder_eq

/-- Explicit `Filter.limUnder` identity identifying `lim_{ε → ∞} R_ε(F)` with `ztpRInfty n r`. -/
theorem limUnder_ztpR_atTop (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Filter.limUnder atTop (ztpR n r) = ztpRInfty n r :=
  (tendsto_ztpR_atTop n hr).limUnder_eq

/-- Substitution `y = exp (-x)` transforming an integral over `(0, ∞)` into an interval integral
over `0..1`. -/
private lemma integral_Ioi_exp_neg_mul_comp (F : ℝ → ℝ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x) * F (Real.exp (-x))) = ∫ y in (0 : ℝ)..1, F y := by
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (-x)
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (-Real.exp (-x)) (Ioi (0 : ℝ)) x :=
    fun x _ ↦ ((hasDerivAt_neg x).exp.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn ψ (Ioi (0 : ℝ)) := (Real.exp_injective.comp neg_injective).injOn
  have himg : ψ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext y
    simp only [mem_image, mem_Ioi, mem_Ioo, ψ]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Real.exp_pos (-x), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
    · rintro ⟨hy0, hy1⟩
      refine ⟨-Real.log y, neg_pos.mpr (Real.log_neg hy0 hy1), ?_⟩
      rw [neg_neg, Real.exp_log hy0]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj F
  rw [himg] at hchg
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo, hchg]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [abs_neg, abs_of_pos (Real.exp_pos (-x)), smul_eq_mul]

private lemma intervalIntegral_exp_mul_exp_sub_one_pow (m : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ y in (0 : ℝ)..1, Real.exp (r * y) * (Real.exp (r * y) - 1) ^ m) =
      (Real.exp r - 1) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * r) := by
  let G : ℝ → ℝ := fun y ↦ (Real.exp (r * y) - 1) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * r)
  have hm1 : ((m + 1 : ℕ) : ℝ) * r ≠ 0 := by positivity
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G (Real.exp (r * y) * (Real.exp (r * y) - 1) ^ m) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (r * y) - 1) (r * Real.exp (r * y)) y :=
      ((((hasDerivAt_id y).const_mul r).exp).sub_const 1).congr_deriv (by simp [mul_comm])
    refine ((h1.pow (m + 1)).div_const (((m + 1 : ℕ) : ℝ) * r)).congr_deriv ?_
    rw [Nat.add_sub_cancel]
    field_simp [hm1]
  have hint :
      IntervalIntegrable (fun y : ℝ ↦ Real.exp (r * y) * (Real.exp (r * y) - 1) ^ m)
        volume (0 : ℝ) 1 :=
    (by fun_prop : Continuous fun y : ℝ ↦
      Real.exp (r * y) * (Real.exp (r * y) - 1) ^ m).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [G]
  rw [mul_one, mul_zero, Real.exp_zero, sub_self, zero_pow (Nat.succ_ne_zero m), zero_div, sub_zero]

private lemma exp_neg_mul_mul_exp_sub_one_pow (m : ℕ) {r : ℝ} (hr : 0 < r) :
    Real.exp (-((m + 1 : ℕ) : ℝ) * r) / (1 - Real.exp (-r)) ^ m *
      ((Real.exp r - 1) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * r)) =
    (1 - Real.exp (-r)) / (((m + 1 : ℕ) : ℝ) * r) := by
  have h1 : 1 - Real.exp (-r) ≠ 0 := by
    rw [sub_ne_zero]
    exact ne_of_gt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have hfac : Real.exp r - 1 = Real.exp r * (1 - Real.exp (-r)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpow :
      (Real.exp r - 1) ^ (m + 1) =
        Real.exp (((m + 1 : ℕ) : ℝ) * r) * (1 - Real.exp (-r)) ^ m * (1 - Real.exp (-r)) := by
    rw [hfac, mul_pow, ← Real.exp_nat_mul, mul_comm ((m + 1 : ℕ) : ℝ) r, pow_succ, mul_assoc]
  have hexp_cancel :
      Real.exp (-((m + 1 : ℕ) : ℝ) * r) * Real.exp (((m + 1 : ℕ) : ℝ) * r) = 1 := by
    rw [← Real.exp_add, show -((m + 1 : ℕ) : ℝ) * r + ((m + 1 : ℕ) : ℝ) * r = 0 by ring,
      Real.exp_zero]
  have hpow_ne : (1 - Real.exp (-r)) ^ m ≠ 0 := pow_ne_zero m h1
  rw [hpow]
  calc
    Real.exp (-((m + 1 : ℕ) : ℝ) * r) / (1 - Real.exp (-r)) ^ m *
        (Real.exp (((m + 1 : ℕ) : ℝ) * r) * (1 - Real.exp (-r)) ^ m *
          (1 - Real.exp (-r)) / (((m + 1 : ℕ) : ℝ) * r)) =
      (Real.exp (-((m + 1 : ℕ) : ℝ) * r) * Real.exp (((m + 1 : ℕ) : ℝ) * r)) *
        ((1 - Real.exp (-r)) ^ m / (1 - Real.exp (-r)) ^ m) *
        ((1 - Real.exp (-r)) / (((m + 1 : ℕ) : ℝ) * r)) := by ring
    _ = (1 - Real.exp (-r)) / (((m + 1 : ℕ) : ℝ) * r) := by
      rw [hexp_cancel, div_self hpow_ne, one_mul, one_mul]

/-- **Theorem 3.6, Item 2**:
For `2 ≤ n` and `0 < λ`, `R_∞(F) = (1 - exp (-λ)) / (n * λ)`. -/
theorem ztpRInfty_eq {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    ztpRInfty n r = (1 - Real.exp (-r)) / ((n : ℝ) * r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ztpRInfty_def, show m + 2 - 2 = m by omega]
  have hint_eq :
      (∫ x in Ioi (0 : ℝ),
        (Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (r * Real.exp (-x) - x) *
          (Real.exp (r * Real.exp (-x)) - 1)) * ztpLaplace r x ^ m) =
      Real.exp (-((m + 2 : ℕ) : ℝ) * r) / (1 - Real.exp (-r)) ^ (m + 1) *
        ∫ x in Ioi (0 : ℝ),
          Real.exp (-x) * (Real.exp (r * Real.exp (-x)) *
            (Real.exp (r * Real.exp (-x)) - 1) ^ (m + 1)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [ztpLaplace_eq hr x, mul_pow, div_pow]
    have hexp_r :
        Real.exp (-2 * r) * (Real.exp (-r)) ^ m = Real.exp (-((m + 2 : ℕ) : ℝ) * r) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hexp_x :
        Real.exp (r * Real.exp (-x) - x) = Real.exp (-x) * Real.exp (r * Real.exp (-x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_x, pow_succ (1 - Real.exp (-r)) m, pow_succ' (Real.exp (r * Real.exp (-x)) - 1) m,
      ← hexp_r, ← div_div]
    ring
  rw [hint_eq,
    integral_Ioi_exp_neg_mul_comp (fun y ↦ Real.exp (r * y) * (Real.exp (r * y) - 1) ^ (m + 1)),
    intervalIntegral_exp_mul_exp_sub_one_pow (m + 1) hr]
  exact exp_neg_mul_mul_exp_sub_one_pow (m + 1) hr

/-- `Filter.limUnder` form of **Theorem 3.6, Item 2**:
for `2 ≤ n` and `0 < λ`, `lim_{ε → ∞} R_ε(F) = (1 - exp (-λ)) / (n * λ)`. -/
theorem limUnder_ztpR_atTop_eq {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    Filter.limUnder atTop (ztpR n r) = (1 - Real.exp (-r)) / ((n : ℝ) * r) := by
  rw [limUnder_ztpR_atTop n hr, ztpRInfty_eq hn hr]

/-- **Theorem 3.6, Item 1**, using Brychkov's diagonal Marcum Q-function
identity `ProbabilityTheory.marcumQ_one_self` from `PaperLib`. -/
theorem ztpR1_eq {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    ztpR1 n r =
      Real.exp (-(n : ℝ) * r) / (2 * (1 - Real.exp (-r)) ^ (n - 1)) *
          (∫ y in (0 : ℝ)..1, Real.besselI 0 (2 * r * y) * (Real.exp (r * y) - 1) ^ (n - 2)) +
        (Real.exp (-r) + (n : ℝ) - 1) / (2 * (n : ℝ) * ((n : ℝ) - 1) * r) -
        Real.exp (-r) / (((n : ℝ) - 1) * r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ztpR1_def, show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega]
  have hint_eq :
      (∫ x in Ioi (0 : ℝ), ztpSizeBiasedExpH r x 1 * ztpLaplace r x ^ m) =
        Real.exp (-((m + 2 : ℕ) : ℝ) * r) / (1 - Real.exp (-r)) ^ (m + 1) *
          ∫ x in Ioi (0 : ℝ),
            Real.exp (-x) * (Real.exp (r * Real.exp (-x)) *
              (Real.exp (r * Real.exp (-x)) *
                ProbabilityTheory.marcumQ 1
                  (√(2 * r * Real.exp (-x))) (√(2 * r * Real.exp (-x))) - 1) *
              (Real.exp (r * Real.exp (-x)) - 1) ^ m) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [ztpSizeBiasedExpH_one hr x, ztpLaplace_eq hr x, mul_pow, div_pow]
    have hexp_r :
        Real.exp (-2 * r) * (Real.exp (-r)) ^ m = Real.exp (-((m + 2 : ℕ) : ℝ) * r) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hexp_x :
        Real.exp (r * Real.exp (-x) - x) = Real.exp (-x) * Real.exp (r * Real.exp (-x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_x, pow_succ (1 - Real.exp (-r)) m, ← hexp_r, ← div_div]
    ring
  rw [hint_eq,
    integral_Ioi_exp_neg_mul_comp (fun y ↦ Real.exp (r * y) *
      (Real.exp (r * y) * ProbabilityTheory.marcumQ 1 (√(2 * r * y)) (√(2 * r * y)) - 1) *
      (Real.exp (r * y) - 1) ^ m)]
  have hcongr :
      (∫ y in (0 : ℝ)..1, Real.exp (r * y) *
        (Real.exp (r * y) * ProbabilityTheory.marcumQ 1 (√(2 * r * y)) (√(2 * r * y)) - 1) *
        (Real.exp (r * y) - 1) ^ m) =
      ∫ y in (0 : ℝ)..1,
        ((1 / 2 : ℝ) * (Real.besselI 0 (2 * r * y) * (Real.exp (r * y) - 1) ^ m) +
          ((1 / 2 : ℝ) * (Real.exp (r * y) * (Real.exp (r * y) - 1) ^ (m + 1)) -
            (1 / 2 : ℝ) * (Real.exp (r * y) * (Real.exp (r * y) - 1) ^ m))) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    have hy0 : 0 ≤ y := hy.1
    rw [ProbabilityTheory.marcumQ_one_self (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    have hexp2 : Real.exp (r * y) * Real.exp (r * y) = Real.exp (2 * r * y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_cancel : Real.exp (2 * r * y) * Real.exp (-(2 * r * y)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [pow_succ']
    calc
      Real.exp (r * y) *
          (Real.exp (r * y) *
            ((Real.exp (-(2 * r * y)) * Real.besselI 0 (2 * r * y) + 1) / 2) - 1) *
          (Real.exp (r * y) - 1) ^ m =
        (1 / 2 : ℝ) * ((Real.exp (r * y) * Real.exp (r * y)) * Real.exp (-(2 * r * y)) *
          Real.besselI 0 (2 * r * y) * (Real.exp (r * y) - 1) ^ m) +
        (1 / 2 : ℝ) * (Real.exp (r * y) * ((Real.exp (r * y) - 1) * (Real.exp (r * y) - 1) ^ m)) -
        (1 / 2 : ℝ) * (Real.exp (r * y) * (Real.exp (r * y) - 1) ^ m) := by ring
      _ = (1 / 2 : ℝ) * (Real.besselI 0 (2 * r * y) * (Real.exp (r * y) - 1) ^ m) +
          ((1 / 2 : ℝ) *
            (Real.exp (r * y) * ((Real.exp (r * y) - 1) * (Real.exp (r * y) - 1) ^ m)) -
            (1 / 2 : ℝ) * (Real.exp (r * y) * (Real.exp (r * y) - 1) ^ m)) := by
        rw [hexp2, hexp_cancel, one_mul]
        ring
  have hint1 :
      IntervalIntegrable
        (fun y : ℝ ↦ (1 / 2 : ℝ) * (Real.besselI 0 (2 * r * y) * (Real.exp (r * y) - 1) ^ m))
        volume (0 : ℝ) 1 := by
    have hcont0 : Continuous (Real.besselI 0) := by
      simpa only [Nat.cast_zero] using Real.continuous_besselI_natCast 0
    have hcont1 : Continuous (fun y : ℝ ↦ Real.besselI 0 (2 * r * y)) :=
      hcont0.comp (by fun_prop : Continuous fun y : ℝ ↦ 2 * r * y)
    have hcont2 : Continuous (fun y : ℝ ↦ (Real.exp (r * y) - 1) ^ m) := by fun_prop
    exact ((hcont1.mul hcont2).const_mul (1 / 2)).intervalIntegrable 0 1
  have hint2 :
      IntervalIntegrable
        (fun y : ℝ ↦ (1 / 2 : ℝ) * (Real.exp (r * y) * (Real.exp (r * y) - 1) ^ (m + 1)))
        volume (0 : ℝ) 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint3 :
      IntervalIntegrable
        (fun y : ℝ ↦ (1 / 2 : ℝ) * (Real.exp (r * y) * (Real.exp (r * y) - 1) ^ m))
        volume (0 : ℝ) 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [hcongr, intervalIntegral.integral_add hint1 (hint2.sub hint3),
    intervalIntegral.integral_sub hint2 hint3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral_exp_mul_exp_sub_one_pow (m + 1) hr,
    intervalIntegral_exp_mul_exp_sub_one_pow m hr]
  have hterm1 := exp_neg_mul_mul_exp_sub_one_pow (m + 1) hr
  have hterm0 :
      Real.exp (-((m + 2 : ℕ) : ℝ) * r) / (1 - Real.exp (-r)) ^ (m + 1) *
        ((Real.exp r - 1) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * r)) =
      Real.exp (-r) / (((m + 1 : ℕ) : ℝ) * r) := by
    have h1 : 1 - Real.exp (-r) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)))
    have hexp_split :
        Real.exp (-((m + 2 : ℕ) : ℝ) * r) =
          Real.exp (-r) * Real.exp (-((m + 1 : ℕ) : ℝ) * r) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have hrew :
        Real.exp (-((m + 2 : ℕ) : ℝ) * r) / (1 - Real.exp (-r)) ^ (m + 1) *
          ((Real.exp r - 1) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * r)) =
        (Real.exp (-r) / (1 - Real.exp (-r))) *
          (Real.exp (-((m + 1 : ℕ) : ℝ) * r) / (1 - Real.exp (-r)) ^ m *
            ((Real.exp r - 1) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * r))) := by
      rw [hexp_split, pow_succ, ← div_div]
      ring
    rw [hrew, exp_neg_mul_mul_exp_sub_one_pow m hr]
    field_simp [h1]
  let A : ℝ := Real.exp (-((m + 2 : ℕ) : ℝ) * r) / (1 - Real.exp (-r)) ^ (m + 1)
  let I : ℝ := ∫ y in (0 : ℝ)..1, Real.besselI 0 (2 * r * y) * (Real.exp (r * y) - 1) ^ m
  let T1 : ℝ := (Real.exp r - 1) ^ (m + 2) / (((m + 2 : ℕ) : ℝ) * r)
  let T0 : ℝ := (Real.exp r - 1) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * r)
  change A * (1 / 2 * I + (1 / 2 * T1 - 1 / 2 * T0)) = _
  have hdistrib :
      A * (1 / 2 * I + (1 / 2 * T1 - 1 / 2 * T0)) =
        (A / 2) * I + ((1 / 2) * (A * T1) - (1 / 2) * (A * T0)) := by ring
  have hAT1 : A * T1 = (1 - Real.exp (-r)) / (((m + 2 : ℕ) : ℝ) * r) := hterm1
  have hAT0 : A * T0 = Real.exp (-r) / (((m + 1 : ℕ) : ℝ) * r) := hterm0
  have hA2 :
      A / 2 = Real.exp (-((m + 2 : ℕ) : ℝ) * r) / (2 * (1 - Real.exp (-r)) ^ (m + 1)) := by
    dsimp [A]
    rw [div_div, mul_comm _ (2 : ℝ)]
  have hrat :
      (1 / 2 : ℝ) * ((1 - Real.exp (-r)) / (((m + 2 : ℕ) : ℝ) * r)) -
          (1 / 2 : ℝ) * (Real.exp (-r) / (((m + 1 : ℕ) : ℝ) * r)) =
        (Real.exp (-r) + ((m + 2 : ℕ) : ℝ) - 1) /
            (2 * ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * r) -
          Real.exp (-r) / ((((m + 2 : ℕ) : ℝ) - 1) * r) := by
    have hm2_pos : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm1_pos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
    field_simp [hm2_pos, hm1_pos, hr.ne']
    push_cast
    ring
  rw [hdistrib, hAT1, hAT0, hA2, hrat]
  dsimp [I]
  ring

/-- `Filter.limUnder` form of **Theorem 3.6, Item 1**. -/
theorem limUnder_ztpR_nhds_one_eq {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    Filter.limUnder (𝓝 (1 : ℝ)) (ztpR n r) =
      Real.exp (-(n : ℝ) * r) / (2 * (1 - Real.exp (-r)) ^ (n - 1)) *
          (∫ y in (0 : ℝ)..1, Real.besselI 0 (2 * r * y) * (Real.exp (r * y) - 1) ^ (n - 2)) +
        (Real.exp (-r) + (n : ℝ) - 1) / (2 * (n : ℝ) * ((n : ℝ) - 1) * r) -
        Real.exp (-r) / (((n : ℝ) - 1) * r) := by
  rw [limUnder_ztpR_nhds_one n hr, ztpR1_eq hn hr]

/-! ### Part 6: Auxiliary function `g(u, v)` and Theorem 3.7 -/

/-- The auxiliary kernel `g(u, v) = ∫_0^∞ exp (-(u + v) x) ℒ_F(x)^(n - 2) dx`
from Theorem 3.1. -/
def ztpGKernel (n : ℕ) (r u v : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), Real.exp (-(u + v) * x) * ztpLaplace r x ^ (n - 2)

/-- Unfolding lemma for `ztpGKernel`. -/
theorem ztpGKernel_def (n : ℕ) (r u v : ℝ) :
    ztpGKernel n r u v =
      ∫ x in Ioi (0 : ℝ), Real.exp (-(u + v) * x) * ztpLaplace r x ^ (n - 2) := by rfl

/-- Symmetry of the auxiliary kernel `ztpGKernel n r u v` in `u` and `v`. -/
theorem ztpGKernel_comm (n : ℕ) (r u v : ℝ) :
    ztpGKernel n r u v = ztpGKernel n r v u := by
  rw [ztpGKernel_def, ztpGKernel_def, add_comm u v]

/-- Unconditional improper-integral existence for `g(u, v)`: for every
`n : ℕ`, `0 < r`, and `0 < u + v` (in particular for `u > 0` and `v > 0`), the defining
integrand of `ztpGKernel n r u v` is `IntegrableOn` over `(0, ∞)`. -/
theorem integrableOn_ztpGKernel (n : ℕ) {r u v : ℝ} (hr : 0 < r) (huv : 0 < u + v) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(u + v) * x) * ztpLaplace r x ^ (n - 2))
      (Ioi (0 : ℝ)) volume := by
  have hcont_lap : Continuous (ztpLaplace r) := by
    rw [funext (ztpLaplace_eq hr)]
    fun_prop
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-(u + v) * x) * ztpLaplace r x ^ (n - 2)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(u + v) * x)).mul (hcont_lap.pow (n - 2))
  have hdom : IntegrableOn (fun x : ℝ ↦ Real.exp (-((u + v) * x))) (Ioi (0 : ℝ)) volume := by
    refine IntegrableOn.congr_fun
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos zero_lt_one huv le_rfl)
      (fun x _ ↦ ?_) measurableSet_Ioi
    rw [sub_self, Real.rpow_zero, one_mul]
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : (0 : ℝ) < x)
  have hlap_nn : 0 ≤ ztpLaplace r x ^ (n - 2) :=
    pow_nonneg (ztpLaplace_nonneg hr x) _
  have hlap_le : ztpLaplace r x ^ (n - 2) ≤ 1 :=
    pow_le_one₀ (ztpLaplace_nonneg hr x) (ztpLaplace_le_one_of_nonneg hr hx.le)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hlap_nn)]
  simpa only [mul_one, neg_mul] using
    mul_le_mul_of_nonneg_left hlap_le (Real.exp_nonneg _)

/-- Diagonal `[0, 1]` integral representation of `g(k, k)` for `1 ≤ k`. -/
theorem ztpGKernel_diag_eq {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) :
    ztpGKernel n r (k : ℝ) (k : ℝ) =
      Real.exp (-(((n - 2 : ℕ) : ℝ) * r)) / (1 - Real.exp (-r)) ^ (n - 2) *
        ∫ y in (0 : ℝ)..1, y ^ (2 * k - 1) * (Real.exp (r * y) - 1) ^ (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ztpGKernel_def, show m + 2 - 2 = m by omega]
  have hk1 : 1 ≤ 2 * k := by omega
  have hint_eq :
      (∫ x in Ioi (0 : ℝ), Real.exp (-((k : ℝ) + (k : ℝ)) * x) * ztpLaplace r x ^ m) =
        Real.exp (-((m : ℝ) * r)) / (1 - Real.exp (-r)) ^ m *
          ∫ x in Ioi (0 : ℝ), Real.exp (-x) *
            ((Real.exp (-x)) ^ (2 * k - 1) * (Real.exp (r * Real.exp (-x)) - 1) ^ m) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [ztpLaplace_eq hr x, mul_pow, div_pow, ← Real.exp_nat_mul]
    have hexp_k :
        Real.exp (-((k : ℝ) + (k : ℝ)) * x) =
          Real.exp (-x) * (Real.exp (-x)) ^ (2 * k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk1, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [show (m : ℝ) * (-r) = -((m : ℝ) * r) by ring, hexp_k]
    ring
  rw [hint_eq,
    integral_Ioi_exp_neg_mul_comp (fun y ↦ y ^ (2 * k - 1) * (Real.exp (r * y) - 1) ^ m)]

private lemma ztpGKernel_diag_nonneg {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {k : ℕ} (hk : 1 ≤ k) : 0 ≤ ztpGKernel n r (k : ℝ) (k : ℝ) := by
  rw [ztpGKernel_diag_eq hn hr hk]
  have h1 : 0 < 1 - Real.exp (-r) := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact hr
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun y hy ↦ ?_)
  have hy0 : 0 ≤ y := hy.1
  have hexp : 0 ≤ Real.exp (r * y) - 1 := by
    rw [sub_nonneg, Real.one_le_exp_iff]
    positivity
  positivity

private lemma ztpGKernel_diag_le_one {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {k : ℕ} (hk : 1 ≤ k) : ztpGKernel n r (k : ℝ) (k : ℝ) ≤ 1 := by
  rw [ztpGKernel_diag_eq hn hr hk]
  have h1 : 0 < 1 - Real.exp (-r) := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact hr
  have hint_le :
      (∫ y in (0 : ℝ)..1, y ^ (2 * k - 1) * (Real.exp (r * y) - 1) ^ (n - 2)) ≤
        ∫ y in (0 : ℝ)..1, (Real.exp r - 1) ^ (n - 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1) intervalIntegrable_const fun y hy ↦ ?_
    have hexp0 : 0 ≤ Real.exp (r * y) - 1 := by
      have hy0 : 0 ≤ y := hy.1
      rw [sub_nonneg, Real.one_le_exp_iff]
      positivity
    have hexp1 : Real.exp (r * y) - 1 ≤ Real.exp r - 1 := by
      gcongr
      exact mul_le_of_le_one_right hr.le hy.2
    exact (mul_le_of_le_one_left (pow_nonneg hexp0 _) (pow_le_one₀ hy.1 hy.2)).trans
      (pow_le_pow_left₀ hexp0 hexp1 _)
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hint_le
  have hfac : Real.exp r - 1 = Real.exp r * (1 - Real.exp (-r)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcancel :
      Real.exp (-(((n - 2 : ℕ) : ℝ) * r)) / (1 - Real.exp (-r)) ^ (n - 2) *
        (Real.exp r - 1) ^ (n - 2) = 1 := by
    rw [hfac, mul_pow, ← Real.exp_nat_mul]
    have hpow_ne : (1 - Real.exp (-r)) ^ (n - 2) ≠ 0 := pow_ne_zero _ h1.ne'
    have hexp_cancel :
        Real.exp (-(((n - 2 : ℕ) : ℝ) * r)) * Real.exp (((n - 2 : ℕ) : ℝ) * r) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      Real.exp (-(((n - 2 : ℕ) : ℝ) * r)) / (1 - Real.exp (-r)) ^ (n - 2) *
          (Real.exp (((n - 2 : ℕ) : ℝ) * r) * (1 - Real.exp (-r)) ^ (n - 2)) =
        (Real.exp (-(((n - 2 : ℕ) : ℝ) * r)) * Real.exp (((n - 2 : ℕ) : ℝ) * r)) *
          ((1 - Real.exp (-r)) ^ (n - 2) / (1 - Real.exp (-r)) ^ (n - 2)) := by ring
      _ = 1 := by rw [hexp_cancel, div_self hpow_ne, one_mul]
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq hcancel

/-- The diagonal expectation `E[g(X*, X) 1_{X = X*}]`. -/
def ztpDiagGExpectedValue (n : ℕ) (r : ℝ) : ℝ :=
  ∫ p : ℕ × ℕ, (if p.1 = p.2 then ztpGKernel n r (p.2 : ℝ) (p.1 : ℝ) else 0)
    ∂((ztpMeasure r).prod (ztpSizeBiasedMeasure r))

/-- Unfolding lemma for `ztpDiagGExpectedValue`. -/
theorem ztpDiagGExpectedValue_def (n : ℕ) (r : ℝ) :
    ztpDiagGExpectedValue n r =
      ∫ p : ℕ × ℕ, (if p.1 = p.2 then ztpGKernel n r (p.2 : ℝ) (p.1 : ℝ) else 0)
        ∂((ztpMeasure r).prod (ztpSizeBiasedMeasure r)) := by rfl

private lemma integrable_ztpGKernel_indicator_diag {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    Integrable
      (fun p : ℕ × ℕ ↦ if p.1 = p.2 then ztpGKernel n r (p.2 : ℝ) (p.1 : ℝ) else 0)
      ((ztpMeasure r).prod (ztpSizeBiasedMeasure r)) := by
  let B : ℝ := max 1 |ztpGKernel n r 0 0|
  refine (integrable_const B).mono' AEStronglyMeasurable.of_discrete (ae_of_all _ fun p ↦ ?_)
  split_ifs with hp
  · rw [← hp]
    rcases p.1 with _ | m
    · rw [Nat.cast_zero, Real.norm_eq_abs]
      exact le_max_right 1 _
    · rw [Real.norm_of_nonneg (ztpGKernel_diag_nonneg hn hr (Nat.le_add_left 1 m))]
      exact (ztpGKernel_diag_le_one hn hr (Nat.le_add_left 1 m)).trans (le_max_left 1 _)
  · rw [norm_zero]
    exact zero_le_one.trans (le_max_left 1 _)

/-- Series expansion `E[g(X*, X) 1_{X = X*}] = ∑_{k=1}^∞ g(k, k) P_λ(k) P_λ^*(k)`. -/
theorem ztpDiagGExpectedValue_eq_tsum {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    ztpDiagGExpectedValue n r =
      ∑' k : ℕ, ztpGKernel n r ((k + 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) *
        ztpPmf r (k + 1) * ztpSizeBiasedPmf r (k + 1) := by
  rw [ztpDiagGExpectedValue_def,
    integral_prod_symm _ (integrable_ztpGKernel_indicator_diag hn hr),
    integral_ztpSizeBiasedMeasure hr.le]
  refine tsum_congr fun k ↦ ?_
  have hfun :
      (fun j : ℕ ↦ if j = k + 1 then ztpGKernel n r ((k + 1 : ℕ) : ℝ) (j : ℝ) else 0) =
        fun j : ℕ ↦ ztpGKernel n r ((k + 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) *
          ({k + 1} : Set ℕ).indicator (1 : ℕ → ℝ) j := by
    ext j
    by_cases hj : j = k + 1 <;> simp [Set.indicator, hj]
  rw [hfun, integral_const_mul, integral_indicator_one MeasurableSet.of_discrete,
    ztpMeasure_real_singleton hr (k + 1)]
  ring

/-- **Theorem 3.7**. -/
theorem ztpDiagGExpectedValue_eq {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    ztpDiagGExpectedValue n r =
      Real.exp (-(n : ℝ) * r) / (1 - Real.exp (-r)) ^ (n - 1) *
        ∫ y in (0 : ℝ)..1, Real.besselI 1 (2 * r * y) * (Real.exp (r * y) - 1) ^ (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub2 : m + 2 - 2 = m := by omega
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  rw [ztpDiagGExpectedValue_eq_tsum hn hr]
  let C : ℝ := Real.exp (-((m + 2 : ℕ) : ℝ) * r) / (1 - Real.exp (-r)) ^ (m + 1)
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let f : ℕ → ℝ → ℝ := fun k y ↦
    ((r * y) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) *
      (Real.exp (r * y) - 1) ^ m
  have hf_meas (k : ℕ) : AEStronglyMeasurable (f k) μ := by
    dsimp [f]
    fun_prop
  have hf_nn (k : ℕ) : ∀ᵐ y ∂μ, 0 ≤ f k y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    dsimp [f]
    have hy0 : 0 ≤ y := hy.1.le
    have hexp : 0 ≤ Real.exp (r * y) - 1 := by
      rw [sub_nonneg, Real.one_le_exp_iff]
      positivity
    positivity
  have hf_int (k : ℕ) : Integrable (f k) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (Continuous.intervalIntegrable (by dsimp [f]; fun_prop) 0 1)
  have hterm_eq (k : ℕ) :
      ztpGKernel (m + 2) r ((k + 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) *
          ztpPmf r (k + 1) * ztpSizeBiasedPmf r (k + 1) = C * ∫ y, f k y ∂μ := by
    rw [ztpGKernel_diag_eq hn hr (Nat.le_add_left 1 k), hsub2,
      ztpPmf_of_ne_zero r (Nat.succ_ne_zero k), ztpSizeBiasedPmf_succ,
      intervalIntegral.integral_of_le zero_le_one]
    have hexp_r :
        Real.exp (-((m : ℝ) * r)) * Real.exp (-r) * Real.exp (-r) =
          Real.exp (-((m + 2 : ℕ) : ℝ) * r) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hpow_r : r ^ (k + 1) * r ^ k = r ^ (2 * k + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    have hint_mul :
        (∫ y, f k y ∂μ) =
          (r ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) *
            ∫ y in Ioc (0 : ℝ) 1, y ^ (2 * k + 1) * (Real.exp (r * y) - 1) ^ m := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by dsimp [f]; rw [mul_pow]; ring
    rw [hint_mul]
    dsimp [C]
    rw [pow_succ (1 - Real.exp (-r)) m, ← hexp_r, ← hpow_r, ← div_div]
    ring
  simp_rw [hterm_eq, tsum_mul_left, hsub2, hsub1]
  congr 1
  have hsum_real : Summable (fun k : ℕ ↦ ∫ y, f k y ∂μ) := by
    refine Summable.of_norm_bounded
      (((Real.hasSum_besselI_natCast 1 (2 * r)).mul_left ((Real.exp r - 1) ^ m)).summable)
      fun k ↦ ?_
    rw [Real.norm_of_nonneg (integral_nonneg_of_ae (hf_nn k))]
    have hle :
        (∫ y in (0 : ℝ)..1, f k y) ≤
          ∫ _ in (0 : ℝ)..1, (Real.exp r - 1) ^ m *
            ((2 * r / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by dsimp [f]; fun_prop) 0 1)
        intervalIntegrable_const fun y hy ↦ ?_
      dsimp [f]
      rw [mul_div_cancel_left₀ r two_ne_zero]
      have hy0 : 0 ≤ y := hy.1
      have hry : r * y ≤ r := mul_le_of_le_one_right hr.le hy.2
      have hexp0 : 0 ≤ Real.exp (r * y) - 1 := by
        rw [sub_nonneg, Real.one_le_exp_iff]
        positivity
      have hexp1 : Real.exp (r * y) - 1 ≤ Real.exp r - 1 := by gcongr
      rw [mul_comm]
      exact mul_le_mul (pow_le_pow_left₀ hexp0 hexp1 m)
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hry _) (by positivity))
        (by positivity) (pow_nonneg (hexp0.trans hexp1) m)
    rw [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const, sub_zero, one_smul] at hle
    exact hle
  rw [integral_tsum_of_nonneg_local hf_meas hf_int hf_nn hsum_real,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
  dsimp [f]
  rw [tsum_mul_right]
  congr 1
  have hb := Real.hasSum_besselI_natCast 1 (2 * r * y)
  rw [Nat.cast_one] at hb
  refine (hb.congr_fun fun k ↦ ?_).tsum_eq
  rw [show 2 * r * y / 2 = r * y by ring]

/-- Random-variable formulation of **Theorem 3.7**. -/
theorem integral_ztpGKernel_indicator_diag_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) {X Xstar : Ω → ℕ}
    (h_indep : IndepFun X Xstar P) (hX : HasLaw X (ztpMeasure r) P)
    (hXstar : HasLaw Xstar (ztpSizeBiasedMeasure r) P) :
    (∫ ω, (if X ω = Xstar ω then ztpGKernel n r (Xstar ω : ℝ) (X ω : ℝ) else 0) ∂P) =
      Real.exp (-(n : ℝ) * r) / (1 - Real.exp (-r)) ^ (n - 1) *
        ∫ y in (0 : ℝ)..1, Real.besselI 1 (2 * r * y) * (Real.exp (r * y) - 1) ^ (n - 2) := by
  have hprod :
      HasLaw (fun ω ↦ (X ω, Xstar ω)) ((ztpMeasure r).prod (ztpSizeBiasedMeasure r)) P :=
    h_indep.hasLaw_prod hX hXstar
  have hint_eq :
      (∫ ω, (if X ω = Xstar ω then ztpGKernel n r (Xstar ω : ℝ) (X ω : ℝ) else 0) ∂P) =
        ztpDiagGExpectedValue n r := by
    rw [ztpDiagGExpectedValue_def]
    simpa [Function.comp_def] using
      hprod.integral_comp
        (f := fun p : ℕ × ℕ ↦ if p.1 = p.2 then ztpGKernel n r (p.2 : ℝ) (p.1 : ℝ) else 0)
        AEStronglyMeasurable.of_discrete
  rw [hint_eq, ztpDiagGExpectedValue_eq hn hr]

end Papers.arxiv_2504_04518

end
