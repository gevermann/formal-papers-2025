module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Models with Accelerated
   Failure Conditionals", arXiv:2511.15769 (v1), https://arxiv.org/abs/2511.15769v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertLower
public import PaperLib.Statistics.Dependence.Correlation
public import Papers.arxiv_2511_15769.DependenceSimulation
public import Papers.arxiv_2511_15769.JointMeasure
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Exponential.Quantile

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential Accelerated Failure Conditionals Model

This module formalizes the bivariate exponential model with accelerated failure conditionals
(`arXiv:2511.15769v1`) under standard Lean axioms:

- Exponential survival, density, acceleration $\beta(x) = \gamma e^{\alpha \tau x}$, planar joint
  density, sample log-likelihood, and bivariate law `expJointMeasure` with `expMeasure` marginals.
- Scale-score bounds $\inf_{0 < t < 1} S(t) = 1$, $\sup_{t > 1} S(t) = 0$, constant hazard, and
  counterexamples showing non-increasing density alone (`main.tex:147-149`) does not yield
  $S(t) \ge 1$ or sufficiency of $\beta'(x) \le h_0(x)\beta(x)$ for joint density nonnegativity.
- Marginal expectations and variances, survival Hoeffding covariance
  $-\tau / (\alpha \gamma (1 + \tau))$, and Pearson correlation $-\tau / (1 + \tau) \in [-1/2, 0]$.
- Conditional CDF $F_{Y \mid X = x}(y)$, conditional measure `expCondMeasure`, Lambert-$W_{-1}$
  inverse-transform simulator `expCondInvTransform`, and the repaired simulator `expCondSim`
  handling the $\tau = 0$ independence boundary (`main.tex:608-611`).
- Method of moments estimators `expMMEAlpha`, `expMMEGamma`, `expMMETau`, the zero-covariance
  repair `expMMETauRepaired`, and full moment recovery for $\tau \ge 0$.

## Main declarations

* `Papers.arxiv_2511_15769.expSurvival`, `Papers.arxiv_2511_15769.expDensity`,
  `Papers.arxiv_2511_15769.expAccel`, `Papers.arxiv_2511_15769.expJointDensity`,
  `Papers.arxiv_2511_15769.expLogLikelihood`, `Papers.arxiv_2511_15769.expJointMeasure`
* `Papers.arxiv_2511_15769.isSmoothLifetimePair_exp`,
  `Papers.arxiv_2511_15769.csInf_afcScaleScore_expDensity_one`,
  `Papers.arxiv_2511_15769.csSup_afcScaleScore_expDensity_one`,
  `Papers.arxiv_2511_15769.expDensity_one_deriv_neg`,
  `Papers.arxiv_2511_15769.expDensity_one_scaleScore_counterexample`,
  `Papers.arxiv_2511_15769.exp_beta_le_hazard_mul_not_sufficient_counterexample`
* `Papers.arxiv_2511_15769.afcJointDensity_exp_eq`,
  `Papers.arxiv_2511_15769.expJointDensity_pos`,
  `Papers.arxiv_2511_15769.sum_log_expJointDensity_eq_expLogLikelihood`
* `Papers.arxiv_2511_15769.isProbabilityMeasure_expJointMeasure`,
  `Papers.arxiv_2511_15769.jointSurvival_expJointMeasure`,
  `Papers.arxiv_2511_15769.hasAcceleratedFailureConditionals_expJointMeasure`,
  `Papers.arxiv_2511_15769.fst_expJointMeasure_eq_expMeasure`,
  `Papers.arxiv_2511_15769.snd_expJointMeasure_eq_expMeasure`
* `Papers.arxiv_2511_15769.covariance_of_afc_exp`,
  `Papers.arxiv_2511_15769.covariance_expJointMeasure`,
  `Papers.arxiv_2511_15769.pearsonCorr_expJointMeasure`,
  `Papers.arxiv_2511_15769.pearsonCorr_expJointMeasure_mem_Icc`
* `Papers.arxiv_2511_15769.expCondCdf`, `Papers.arxiv_2511_15769.expCondMeasure`,
  `Papers.arxiv_2511_15769.integral_Ioc_expJointDensity_div_expDensity`,
  `Papers.arxiv_2511_15769.expCondMeasure_tau_zero`,
  `Papers.arxiv_2511_15769.map_neg_log_one_sub_div_uniform`,
  `Papers.arxiv_2511_15769.expCondInvTransform`,
  `Papers.arxiv_2511_15769.expCondInvTransform_tau_zero_counterexample`,
  `Papers.arxiv_2511_15769.expCondSim`,
  `Papers.arxiv_2511_15769.map_expCondInvTransform_uniform`,
  `Papers.arxiv_2511_15769.map_expCondSim_uniform`
* `Papers.arxiv_2511_15769.expMMEAlpha`, `Papers.arxiv_2511_15769.expMMEGamma`,
  `Papers.arxiv_2511_15769.expMMETau`, `Papers.arxiv_2511_15769.expMMETauRepaired`,
  `Papers.arxiv_2511_15769.expMMETau_sampleCov_zero_counterexample`,
  `Papers.arxiv_2511_15769.expMME_recovery`, `Papers.arxiv_2511_15769.expMME_recovery_all`,
  `Papers.arxiv_2511_15769.exists_pos_sample_expMME`,
  `Papers.arxiv_2511_15769.exists_pos_sample_expMME_Icc`

## Source correspondence

Source file: `main.tex` (`arXiv:2511.15769v1`):
* Non-increasing density remark counterexamples (`main.tex:147-149`):
  `expDensity_one_deriv_neg`, `expDensity_one_strictAntiOn`,
  `expDensity_one_scaleScore_counterexample`,
  `exp_beta_le_hazard_mul_not_sufficient_counterexample`.
* `\label{eq: exp joint survival}` (`main.tex:280-294`): `expSurvival`, `expDensity`,
  `isSmoothLifetimePair_exp`, `isProbabilityMeasure_expJointMeasure`,
  `jointSurvival_expJointMeasure`, `hasAcceleratedFailureConditionals_expJointMeasure`,
  `fst_expJointMeasure_eq_expMeasure`, `hasLaw_fst_expJointMeasure`,
  `snd_expJointMeasure_eq_expMeasure`, `hasLaw_snd_expJointMeasure`.
* Scale-score bounds and acceleration (`main.tex:295-303`): `deriv_mul_expDensity_one`,
  `afcScaleScore_expDensity_one`, `strictMonoOn_afcScaleScore_expDensity_one_Ioo`,
  `strictMonoOn_afcScaleScore_expDensity_one_Ioi`, `csInf_afcScaleScore_expDensity_one`,
  `tendsto_afcScaleScore_expDensity_one_nhdsGT_zero`, `csSup_afcScaleScore_expDensity_one`,
  `tendsto_afcScaleScore_expDensity_one_atTop`, `expHazard_eq`, `hazardRatio_const`, `expAccel`,
  `expAccel_eq_afcAccel`.
* `\label{eq: exp ex}`–`\label{eq: exp cov}` (`main.tex:304-327`): `integral_fst_expJointMeasure`,
  `integral_snd_expJointMeasure`, `variance_fst_expJointMeasure`, `variance_snd_expJointMeasure`,
  `covariance_of_afc_exp`, `covariance_expJointMeasure`, `pearsonCorr_of_afc_exp`,
  `pearsonCorr_expJointMeasure`, `strictAntiOn_expCorr`, `pearsonCorr_expJointMeasure_mem_Icc`,
  `indepFun_expJointMeasure_zero`, `pearsonCorr_expJointMeasure_one`.
* `\label{eq: Fygivx exp}` and Lambert-$W_{-1}$ simulator (`main.tex:328-334`, `main.tex:607-611`):
  `expCondCdf`, `expCondMeasure`, `integral_Ioc_expJointDensity_div_expDensity`,
  `isProbabilityMeasure_expCondMeasure`, `cdf_expCondMeasure`, `expCondMeasure_tau_zero`,
  `map_neg_log_one_sub_div_uniform`, `expCondInvTransform`, `lambertArg_expCond_mem_Ioo`,
  `expCondInvTransform_pos`, `expCondCdf_expCondInvTransform`, `expCondInvTransform_expCondCdf`,
  `map_expCondInvTransform_uniform`, `expCondInvTransform_tau_zero_counterexample`, `expCondSim`,
  `map_expCondSim_uniform`.
* Appendix A.1 (`main.tex:1043-1058`): `expJointDensity`, `expLogLikelihood`,
  `afcJointDensity_exp_eq`, `expJointDensity_pos`, `sum_log_expJointDensity_eq_expLogLikelihood`.
* Appendix B.1 (`main.tex:1272, 1282-1291`): `expMMEAlpha`, `expMMEGamma`, `expMMETau`,
  `expMMETauRepaired`, `expMMETau_sampleCov_zero_counterexample`, `expMME_recovery`,
  `expMME_recovery_all`, `exists_pos_sample_expMME`, `exists_pos_sample_expMME_Icc`.

## Formalization Notes

Three discrepancies in `arXiv:2511.15769v1` are verified with counterexamples and repairs:
1. In `main.tex:147-149`, non-increasing $f_1$ ($f_1'(t) \le 0$) is claimed to imply $S(t) \ge 1$
   and $\beta'(x) \le h_0(x)\beta(x)$. On $f_1 = \mathrm{expDensity}\ 1$,
   `expDensity_one_deriv_neg` shows $f_1'(t) < 0$, yet `expDensity_one_scaleScore_counterexample`
   gives $[t f_1(t)]'|_{t=1} = 0$, $S(1) = 0 < 1$, and $S(2) = -1 < 1$, while
   `exp_beta_le_hazard_mul_not_sufficient_counterexample` exhibits $\beta(x) = e^{-2x}$ with
   $\beta'(1) \le h_0(1)\beta(1)$ whose joint density evaluates to $-e^{-5} < 0$.
2. In `main.tex:608-611`, the exponential Lambert-$W_{-1}$ simulator formula divides by $\tau$ and
   degenerates to `0` at $\tau = 0$ (`expCondInvTransform_tau_zero_counterexample`), whereas
   `expCondMeasure_tau_zero` equals `expMeasure γ`; `expCondSim` repairs $\tau = 0$ with
   $-\log(1 - u) / \gamma$ (`map_expCondSim_uniform`).
3. In `main.tex:1272, 1286, 1290`, line 1286 prints $\tilde{\lambda} = 1 / M_2$ for the
   second-marginal rate $\gamma$, and line 1290 prints $\tilde{\tau} = -1 / (M_1 M_2 / S_{12} + 1)$,
   which evaluates to $-1 \ne 0$ whenever $S_{12} = 0$ even if $M_1, M_2 > 0$
   (`expMMETau_sampleCov_zero_counterexample`); `expMMETauRepaired` repairs $S_{12} = 0$ to `0`
   (`expMME_recovery_all`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_15769

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Exponential model primitives and lifetime smoothness -/

/-- Exponential survival function equal to `exp (-α * x)` on `[0, ∞)` and `1` on `(-∞, 0)`. -/
def expSurvival (α x : ℝ) : ℝ := if 0 ≤ x then Real.exp (-α * x) else 1

theorem expSurvival_def (α x : ℝ) :
    expSurvival α x = if 0 ≤ x then Real.exp (-α * x) else 1 := by rfl

@[simp, grind =]
theorem expSurvival_of_nonneg (α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    expSurvival α x = Real.exp (-α * x) := by simp [expSurvival, hx]

@[simp, grind =]
theorem expSurvival_of_neg (α : ℝ) {x : ℝ} (hx : x < 0) :
    expSurvival α x = 1 := by simp [expSurvival, not_le.mpr hx]

theorem expSurvival_zero (α : ℝ) : expSurvival α 0 = 1 := by simp [expSurvival]

/-- Exponential probability density equal to `α * exp (-α * x)` on `(0, ∞)` and `0` on `(-∞, 0]`. -/
def expDensity (α x : ℝ) : ℝ := if 0 < x then α * Real.exp (-α * x) else 0

theorem expDensity_def (α x : ℝ) :
    expDensity α x = if 0 < x then α * Real.exp (-α * x) else 0 := by rfl

@[simp, grind =]
theorem expDensity_of_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    expDensity α x = α * Real.exp (-α * x) := by simp [expDensity, hx]

@[simp, grind =]
theorem expDensity_of_nonpos (α : ℝ) {x : ℝ} (hx : x ≤ 0) :
    expDensity α x = 0 := by simp [expDensity, not_lt.mpr hx]

/-- Exponential acceleration equal to `γ * exp (α * τ * x)` on `[0, ∞)` and `γ` on `(-∞, 0)`. -/
def expAccel (α γ τ x : ℝ) : ℝ := if 0 ≤ x then γ * Real.exp (α * τ * x) else γ

theorem expAccel_def (α γ τ x : ℝ) :
    expAccel α γ τ x = if 0 ≤ x then γ * Real.exp (α * τ * x) else γ := by rfl

@[simp, grind =]
theorem expAccel_of_nonneg (α γ τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    expAccel α γ τ x = γ * Real.exp (α * τ * x) := by simp [expAccel, hx]

@[simp, grind =]
theorem expAccel_of_neg (α γ τ : ℝ) {x : ℝ} (hx : x < 0) :
    expAccel α γ τ x = γ := by simp [expAccel, not_le.mpr hx]

theorem expAccel_zero (α γ τ : ℝ) : expAccel α γ τ 0 = γ := by simp [expAccel]

/-- For `0 ≤ τ`, `expAccel α γ τ` coincides with `afcAccel γ 1 (expSurvival α) τ` at `c* = 1`. -/
theorem expAccel_eq_afcAccel (α γ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) :
    expAccel α γ τ x = afcAccel γ 1 (expSurvival α) τ x := by
  by_cases hx : 0 ≤ x
  · rw [expAccel_of_nonneg α γ τ hx, afcAccel_of_nonneg γ 1 (expSurvival α) τ hx,
      expSurvival_of_nonneg α (mul_nonneg hτ hx), Real.rpow_one, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring
  · rw [expAccel_of_neg α γ τ (not_le.mp hx), afcAccel_of_neg γ 1 (expSurvival α) τ (not_le.mp hx)]

/-- Planar joint density of the exponential AFC model on `(0, ∞)²`, vanishing elsewhere. -/
def expJointDensity (α γ τ x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then
    α * γ * (γ * τ * y * Real.exp (α * τ * x) - τ + 1) *
      Real.exp (α * x * (τ - 1) - γ * y * Real.exp (α * τ * x))
  else 0

theorem expJointDensity_def (α γ τ x y : ℝ) :
    expJointDensity α γ τ x y =
      if 0 < x ∧ 0 < y then
        α * γ * (γ * τ * y * Real.exp (α * τ * x) - τ + 1) *
          Real.exp (α * x * (τ - 1) - γ * y * Real.exp (α * τ * x))
      else 0 := by rfl

@[simp, grind =]
theorem expJointDensity_of_pos (α γ τ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    expJointDensity α γ τ x y =
      α * γ * (γ * τ * y * Real.exp (α * τ * x) - τ + 1) *
        Real.exp (α * x * (τ - 1) - γ * y * Real.exp (α * τ * x)) := by
  simp [expJointDensity, hx, hy]

@[simp, grind =]
theorem expJointDensity_of_nonpos_left (α γ τ : ℝ) {x : ℝ} (hx : x ≤ 0) (y : ℝ) :
    expJointDensity α γ τ x y = 0 := by simp [expJointDensity, not_lt.mpr hx]

@[simp, grind =]
theorem expJointDensity_of_nonpos_right (α γ τ : ℝ) (x : ℝ) {y : ℝ} (hy : y ≤ 0) :
    expJointDensity α γ τ x y = 0 := by simp [expJointDensity, not_lt.mpr hy]

/-- Sample log-likelihood of `n` bivariate exponential AFC observations `(xᵢ, yᵢ)`. -/
def expLogLikelihood {n : ℕ} (obs : Fin n → ℝ × ℝ) (α γ τ : ℝ) : ℝ :=
  n * Real.log α + n * Real.log γ +
    (∑ i, Real.log (γ * τ * (obs i).2 * Real.exp (α * τ * (obs i).1) - τ + 1)) +
    α * (τ - 1) * (∑ i, (obs i).1) -
    γ * (∑ i, (obs i).2 * Real.exp (α * τ * (obs i).1))

theorem expLogLikelihood_def {n : ℕ} (obs : Fin n → ℝ × ℝ) (α γ τ : ℝ) :
    expLogLikelihood obs α γ τ =
      n * Real.log α + n * Real.log γ +
        (∑ i, Real.log (γ * τ * (obs i).2 * Real.exp (α * τ * (obs i).1) - τ + 1)) +
        α * (τ - 1) * (∑ i, (obs i).1) -
        γ * (∑ i, (obs i).2 * Real.exp (α * τ * (obs i).1)) := by rfl

/-- Canonical bivariate probability measure on `ℝ × ℝ` for the exponential AFC model. -/
def expJointMeasure (α γ τ : ℝ) : Measure (ℝ × ℝ) :=
  afcJointMeasure (expSurvival α) (expDensity α) (expDensity 1) (expAccel α γ τ)
    (fun x ↦ α * τ * expAccel α γ τ x)

theorem expJointMeasure_def (α γ τ : ℝ) :
    expJointMeasure α γ τ =
      afcJointMeasure (expSurvival α) (expDensity α) (expDensity 1) (expAccel α γ τ)
        (fun x ↦ α * τ * expAccel α γ τ x) := by rfl

/-- For `0 < α`, `(expSurvival α, expDensity α)` forms a smooth lifetime survival-density pair. -/
theorem isSmoothLifetimePair_exp {α : ℝ} (hα : 0 < α) :
    IsSmoothLifetimePair (expSurvival α) (expDensity α) := by
  rw [isSmoothLifetimePair_iff]
  refine ⟨expSurvival_zero α, ?_, ?_, ?_, ?_, ?_⟩
  · have hc : ContinuousWithinAt (fun x : ℝ ↦ Real.exp (-α * x)) (Ici 0) 0 := by fun_prop
    exact hc.congr (fun x hx ↦ expSurvival_of_nonneg α hx) (by simp)
  · have hlim : Tendsto (fun x : ℝ ↦ Real.exp (-(α * x))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.Tendsto.const_mul_atTop hα tendsto_id)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [expSurvival_of_nonneg α hx]; ring_nf
  · intro x hx
    have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u)) (-expDensity α x) x := by
      rw [expDensity_of_pos α hx]
      exact ((hasDerivAt_id' x).const_mul (-α)).exp.congr_deriv (by ring)
    exact hd.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hx] with u hu using expSurvival_of_nonneg α (mem_Ioi.mp hu).le)
  · intro x hx; rw [expDensity_of_pos α hx]; exact mul_pos hα (Real.exp_pos _)
  · exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-! ### Scale-score bounds and constant-hazard ratio -/

/-- Derivative `[t f₁(t)]' = (1 - t) e^{-t}` for `f₁ = expDensity 1` on `(0, ∞)`. -/
theorem deriv_mul_expDensity_one {t : ℝ} (ht : 0 < t) :
    deriv (fun u : ℝ ↦ u * expDensity 1 u) t = (1 - t) * Real.exp (-t) := by
  have hd : HasDerivAt (fun u : ℝ ↦ u * Real.exp (-u)) ((1 - t) * Real.exp (-t)) t :=
    ((hasDerivAt_id' t).mul (hasDerivAt_neg t).exp).congr_deriv (by ring)
  have heq : (fun u : ℝ ↦ u * expDensity 1 u) =ᶠ[𝓝 t] fun u : ℝ ↦ u * Real.exp (-u) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [expDensity_of_pos 1 (mem_Ioi.mp hu)]; simp
  rw [heq.deriv_eq, hd.deriv]

/-- Closed-form scale-score `S(t) = 1 / (1 - t)` for `expDensity 1` on `(0, ∞)`. -/
theorem afcScaleScore_expDensity_one {t : ℝ} (ht : 0 < t) :
    afcScaleScore (expDensity 1) t = 1 / (1 - t) := by
  rw [afcScaleScore_def, expDensity_of_pos 1 ht, deriv_mul_expDensity_one ht]
  simp only [neg_one_mul]
  exact mul_div_mul_right 1 (1 - t) (Real.exp_ne_zero (-t))

/-- Strict monotonicity of the exponential scale-score function on `(0, 1)`. -/
theorem strictMonoOn_afcScaleScore_expDensity_one_Ioo :
    StrictMonoOn (afcScaleScore (expDensity 1)) (Ioo 0 1) := fun a ha b hb hab ↦ by
  rw [afcScaleScore_expDensity_one ha.1, afcScaleScore_expDensity_one hb.1]
  exact one_div_lt_one_div_of_lt (by linarith [hb.2]) (by linarith)

/-- Strict monotonicity of the exponential scale-score function on `(1, ∞)`. -/
theorem strictMonoOn_afcScaleScore_expDensity_one_Ioi :
    StrictMonoOn (afcScaleScore (expDensity 1)) (Ioi 1) := fun a ha b hb hab ↦ by
  rw [afcScaleScore_expDensity_one (zero_lt_one.trans ha),
    afcScaleScore_expDensity_one (zero_lt_one.trans hb)]
  have hlt : 1 / (b - 1) < 1 / (a - 1) :=
    one_div_lt_one_div_of_lt (by linarith [mem_Ioi.mp ha]) (by linarith)
  rw [← neg_sub a 1, div_neg, ← neg_sub b 1, div_neg]
  exact neg_lt_neg hlt

/-- Right-hand limit `lim_{t → 0⁺} S(t) = 1` for `f₁ = expDensity 1`. -/
theorem tendsto_afcScaleScore_expDensity_one_nhdsGT_zero :
    Tendsto (afcScaleScore (expDensity 1)) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun t : ℝ ↦ 1 / (1 - t)) 0 :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  have hlim : Tendsto (fun t : ℝ ↦ 1 / (1 - t)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht using (afcScaleScore_expDensity_one ht).symm)

/-- Exact lower scale-score bound `inf_{0 < t < 1} S(t) = 1` (`c* = 1`) for `expDensity 1`. -/
theorem csInf_afcScaleScore_expDensity_one :
    sInf (afcScaleScore (expDensity 1) '' Ioo 0 1) = 1 := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ⟨afcScaleScore (expDensity 1) (1 / 2), ⟨1 / 2, by norm_num, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    rw [afcScaleScore_expDensity_one ht.1, le_div_iff₀ (by linarith [ht.2])]; linarith [ht.1]
  · intro w hw
    let t : ℝ := (w - 1) / (2 * w)
    have ht : t ∈ Ioo 0 1 :=
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    refine ⟨afcScaleScore (expDensity 1) t, ⟨t, ht, rfl⟩, ?_⟩
    rw [afcScaleScore_expDensity_one ht.1]
    have h1mt : 1 - t = (w + 1) / (2 * w) := by
      dsimp [t]; field_simp [(by linarith : (2 * w : ℝ) ≠ 0)]; ring
    rw [h1mt, one_div_div, div_lt_iff₀ (by linarith)]; nlinarith

/-- Asymptotic limit `lim_{t → ∞} S(t) = 0` for `f₁ = expDensity 1`. -/
theorem tendsto_afcScaleScore_expDensity_one_atTop :
    Tendsto (afcScaleScore (expDensity 1)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ -((t + -1)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)).neg
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  rw [afcScaleScore_expDensity_one (zero_lt_one.trans ht), one_div, ← neg_sub t 1, inv_neg,
    sub_eq_add_neg]

/-- Exact upper scale-score bound `sup_{t > 1} S(t) = 0` for `expDensity 1`. -/
theorem csSup_afcScaleScore_expDensity_one :
    sSup (afcScaleScore (expDensity 1) '' Ioi 1) = 0 := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨afcScaleScore (expDensity 1) 2, ⟨2, by norm_num, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    rw [afcScaleScore_expDensity_one (zero_lt_one.trans ht)]
    exact div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith [mem_Ioi.mp ht])
  · intro w hw
    have hpos : 0 < -2 / w := div_pos_of_neg_of_neg (by norm_num) hw
    have ht : 1 - 2 / w ∈ Ioi 1 := by rw [mem_Ioi]; linarith [neg_div w 2]
    refine ⟨afcScaleScore (expDensity 1) (1 - 2 / w), ⟨1 - 2 / w, ht, rfl⟩, ?_⟩
    rw [afcScaleScore_expDensity_one (zero_lt_one.trans ht)]
    have hsub : 1 - (1 - 2 / w) = 2 / w := by ring
    rw [hsub, one_div_div]; linarith

/-- Constant hazard rate `f(x) / S(x) = α` of the exponential distribution on `(0, ∞)`. -/
theorem expHazard_eq (α : ℝ) {x : ℝ} (hx : 0 < x) :
    expDensity α x / expSurvival α x = α := by
  rw [expDensity_of_pos α hx, expSurvival_of_nonneg α hx.le]
  exact mul_div_cancel_right₀ α (Real.exp_ne_zero _)

/-- Constant hazard rates satisfy `hazardRatio (fun _ ↦ α) x τ = τ` for `α ≠ 0`. -/
theorem hazardRatio_const {α : ℝ} (hα : α ≠ 0) (x τ : ℝ) :
    hazardRatio (fun _ ↦ α) x τ = τ := by
  by_cases hτ : τ = 0
  · simp [hτ]
  · rw [hazardRatio_of_ne_zero _ x hτ, mul_div_cancel_right₀ τ hα]

/-- For every `t > 0`, `expDensity 1` has strictly negative derivative `-expDensity 1 t` at `t`
(so `expDensity 1` is strictly decreasing on `(0, ∞)`). -/
theorem expDensity_one_deriv_neg :
    ∀ t > 0, HasDerivAt (expDensity 1) (-expDensity 1 t) t ∧ -expDensity 1 t < 0 := by
  intro t ht
  have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t :=
    (hasDerivAt_neg t).exp.congr_deriv (by ring)
  have heq : (fun u : ℝ ↦ Real.exp (-u)) =ᶠ[𝓝 t] expDensity 1 := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [expDensity_of_pos 1 (mem_Ioi.mp hu)]; simp
  have hdt : HasDerivAt (expDensity 1) (-expDensity 1 t) t := by
    rw [expDensity_of_pos 1 ht, one_mul, neg_one_mul]
    exact hd.congr_of_eventuallyEq heq.symm
  exact ⟨hdt, neg_lt_zero.mpr (by rw [expDensity_of_pos 1 ht]; positivity)⟩

/-- `expDensity 1` is strictly decreasing on `(0, ∞)`. -/
theorem expDensity_one_strictAntiOn : StrictAntiOn (expDensity 1) (Ioi 0) :=
  fun _ ha _ hb hab ↦ by
  rw [expDensity_of_pos 1 ha, expDensity_of_pos 1 hb, one_mul, one_mul]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- Erratum counterexample to `main.tex:147-149`: although `expDensity 1` is strictly decreasing on
`(0, ∞)`, `[t f₁(t)]'` vanishes at `t = 1` and is negative at `t = 2`, while the scale score
satisfies `S(1) = 0 < 1` and `S(2) = -1 < 1`. -/
theorem expDensity_one_scaleScore_counterexample :
    deriv (fun u : ℝ ↦ u * expDensity 1 u) 1 = 0 ∧
      afcScaleScore (expDensity 1) 1 = 0 ∧
      afcScaleScore (expDensity 1) 1 < 1 ∧
      deriv (fun u : ℝ ↦ u * expDensity 1 u) 2 < 0 ∧
      afcScaleScore (expDensity 1) 2 = -1 ∧
      afcScaleScore (expDensity 1) 2 < 1 := by
  have hd1 : deriv (fun u : ℝ ↦ u * expDensity 1 u) 1 = 0 := by
    rw [deriv_mul_expDensity_one zero_lt_one]; simp
  have hs1 : afcScaleScore (expDensity 1) 1 = 0 := by
    rw [afcScaleScore_expDensity_one zero_lt_one]; norm_num
  have hd2 : deriv (fun u : ℝ ↦ u * expDensity 1 u) 2 < 0 := by
    rw [deriv_mul_expDensity_one (by norm_num : (0 : ℝ) < 2)]
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)
  have hs2 : afcScaleScore (expDensity 1) 2 = -1 := by
    rw [afcScaleScore_expDensity_one (by norm_num : (0 : ℝ) < 2)]; norm_num
  exact ⟨hd1, hs1, by linarith, hd2, hs2, by linarith⟩

/-- Erratum counterexample to `main.tex:147-149`: satisfying `β'(x) ≤ h₀(x) β(x)` with a
strictly decreasing base density `f₁ = expDensity 1` does not ensure nonnegativity of the
mixed-partial density `afcJointDensity`. -/
theorem exp_beta_le_hazard_mul_not_sufficient_counterexample :
    let β : ℝ → ℝ := fun x ↦ Real.exp (-2 * x)
    let β' : ℝ → ℝ := fun x ↦ -2 * Real.exp (-2 * x)
    HasDerivAt β (β' 1) 1 ∧
      β' 1 ≤ (expDensity 1 1 / expSurvival 1 1) * β 1 ∧
      afcJointDensity (expSurvival 1) (expDensity 1) (expDensity 1) β β' 1 (2 * Real.exp 2) =
        -Real.exp (-5) ∧
      afcJointDensity (expSurvival 1) (expDensity 1) (expDensity 1) β β' 1
        (2 * Real.exp 2) < 0 := by
  intro β β'
  have hderiv : HasDerivAt β (β' 1) 1 := by
    simpa [β, β'] using ((hasDerivAt_id' (1 : ℝ)).const_mul (-2 : ℝ)).exp.congr_deriv
      (by simp [mul_comm])
  have hle : β' 1 ≤ (expDensity 1 1 / expSurvival 1 1) * β 1 := by
    rw [expHazard_eq 1 zero_lt_one, one_mul]
    dsimp [β, β']
    linarith [Real.exp_pos (-2 * (1 : ℝ))]
  have harg : β 1 * (2 * Real.exp 2) = 2 := by
    dsimp [β]
    calc Real.exp (-2 * 1) * (2 * Real.exp 2) = 2 * (Real.exp (-2) * Real.exp 2) := by
          rw [mul_one]; ring
      _ = 2 * Real.exp (-2 + 2) := by rw [← Real.exp_add]
      _ = 2 := by simp
  have hdens : afcJointDensity (expSurvival 1) (expDensity 1) (expDensity 1)
      β β' 1 (2 * Real.exp 2) = -Real.exp (-5) := by
    rw [afcJointDensity_of_pos _ _ _ _ _ zero_lt_one (by positivity), harg,
      expDensity_of_pos 1 zero_lt_one, expDensity_of_pos 1 (by norm_num : (0 : ℝ) < 2),
      expSurvival_of_nonneg 1 zero_le_one, deriv_mul_expDensity_one (by norm_num : (0 : ℝ) < 2)]
    dsimp [β, β']
    have hexp : Real.exp (-1 * 1) * Real.exp (-1 * 2) * Real.exp (-2 * 1) = Real.exp (-5) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (-2 * 1) * Real.exp (-1 * 1) * Real.exp (-2) = Real.exp (-5) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination hexp + (-2 : ℝ) * hexp2
  exact ⟨hderiv, hle, hdens, by rw [hdens]; exact neg_lt_zero.mpr (Real.exp_pos _)⟩

/-! ### Joint density, log-likelihood, probability measure, and canonical `expMeasure` marginals -/

/-- Agreement between `afcJointDensity` and `expJointDensity` whenever `0 < γ`. -/
theorem afcJointDensity_exp_eq {α γ τ : ℝ} (hγ : 0 < γ) (x y : ℝ) :
    afcJointDensity (expSurvival α) (expDensity α) (expDensity 1) (expAccel α γ τ)
      (fun u ↦ α * τ * expAccel α γ τ u) x y = expJointDensity α γ τ x y := by
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · have hβ : 0 < expAccel α γ τ x * y := by
        rw [expAccel_of_nonneg α γ τ hx.le]; exact mul_pos (mul_pos hγ (Real.exp_pos _)) hy
      rw [afcJointDensity_of_pos _ _ _ _ _ hx hy, expJointDensity_of_pos α γ τ hx hy,
        expDensity_of_pos α hx, expSurvival_of_nonneg α hx.le, expDensity_of_pos 1 hβ,
        deriv_mul_expDensity_one hβ, expAccel_of_nonneg α γ τ hx.le]
      simp only [neg_one_mul, one_mul]
      have hexp : Real.exp (-α * x) * Real.exp (-(γ * Real.exp (α * τ * x) * y)) *
          Real.exp (α * τ * x) =
          Real.exp (α * x * (τ - 1) - γ * y * Real.exp (α * τ * x)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination α * γ * (γ * τ * y * Real.exp (α * τ * x) - τ + 1) * hexp
    · rw [afcJointDensity_of_nonpos_right _ _ _ _ _ x (not_lt.mp hy),
        expJointDensity_of_nonpos_right α γ τ x (not_lt.mp hy)]
  · rw [afcJointDensity_of_nonpos_left _ _ _ _ _ (not_lt.mp hx) y,
      expJointDensity_of_nonpos_left α γ τ (not_lt.mp hx) y]

private lemma expPreFactor_pos {α γ τ x y : ℝ} (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) (hy : 0 < y) :
    0 < γ * τ * y * Real.exp (α * τ * x) - τ + 1 := by
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · simp
  · linarith [hτ.2, mul_pos (mul_pos (mul_pos hγ hτ_pos) hy) (Real.exp_pos (α * τ * x))]

/-- Strict positivity of `expJointDensity α γ τ` on `(0, ∞)²` for `0 < α`, `0 < γ`, `τ ∈ [0, 1]`. -/
theorem expJointDensity_pos {α γ τ x y : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < expJointDensity α γ τ x y := by
  rw [expJointDensity_of_pos α γ τ hx hy]
  exact mul_pos (mul_pos (mul_pos hα hγ) (expPreFactor_pos hγ hτ hy)) (Real.exp_pos _)

/-- Summing `log (expJointDensity α γ τ xᵢ yᵢ)` over positive observations yields
`expLogLikelihood obs α γ τ`. -/
theorem sum_log_expJointDensity_eq_expLogLikelihood {n : ℕ} {obs : Fin n → ℝ × ℝ}
    {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    (hobs : ∀ i, 0 < (obs i).1 ∧ 0 < (obs i).2) :
    (∑ i, Real.log (expJointDensity α γ τ (obs i).1 (obs i).2)) =
      expLogLikelihood obs α γ τ := by
  have hterm : ∀ i : Fin n,
      Real.log (expJointDensity α γ τ (obs i).1 (obs i).2) =
        Real.log α + Real.log γ +
          Real.log (γ * τ * (obs i).2 * Real.exp (α * τ * (obs i).1) - τ + 1) +
          α * (τ - 1) * (obs i).1 - γ * ((obs i).2 * Real.exp (α * τ * (obs i).1)) := by
    intro i
    obtain ⟨hxi, hyi⟩ := hobs i
    have hpre := expPreFactor_pos (α := α) (x := (obs i).1) hγ hτ hyi
    rw [expJointDensity_of_pos α γ τ hxi hyi,
      Real.log_mul (mul_pos (mul_pos hα hγ) hpre).ne' (Real.exp_ne_zero _),
      Real.log_mul (mul_pos hα hγ).ne' hpre.ne', Real.log_mul hα.ne' hγ.ne', Real.log_exp]
    ring
  simp_rw [hterm]
  rw [expLogLikelihood_def, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.mul_sum]

private lemma tendsto_mul_expDensity_one_atTop :
    Tendsto (fun t : ℝ ↦ t * expDensity 1 t) atTop (𝓝 0) :=
  (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; simp [expDensity_of_pos 1 ht])

private lemma differentiableAt_expDensity_one {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (expDensity 1) t :=
  (show DifferentiableAt ℝ (fun u : ℝ ↦ 1 * Real.exp (-1 * u)) t by fun_prop).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds ht] with u hu using expDensity_of_pos 1 hu)

private lemma continuousWithinAt_mul_expDensity_one_zero :
    ContinuousWithinAt (fun t : ℝ ↦ t * expDensity 1 t) (Ici 0) 0 := by
  have hc : ContinuousWithinAt (fun t : ℝ ↦ t * Real.exp (-t)) (Ici 0) 0 := by fun_prop
  refine hc.congr (fun t ht ↦ ?_) (by simp)
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hpos
  · simp
  · simp [expDensity_of_pos 1 hpos]

private lemma measurable_expSurvival (α : ℝ) : Measurable (expSurvival α) :=
  Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private lemma continuousWithinAt_expAccel_zero (α γ τ : ℝ) :
    ContinuousWithinAt (expAccel α γ τ) (Ici 0) 0 :=
  (show ContinuousWithinAt (fun x : ℝ ↦ γ * Real.exp (α * τ * x)) (Ici 0) 0 by fun_prop).congr
    (fun x hx ↦ expAccel_of_nonneg α γ τ hx) (by simp)

private lemma hasDerivAt_expAccel (α γ τ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (expAccel α γ τ) (α * τ * expAccel α γ τ x) x := by
  have hd : HasDerivAt (fun u : ℝ ↦ γ * Real.exp (α * τ * u))
      (α * τ * expAccel α γ τ x) x := by
    rw [expAccel_of_nonneg α γ τ hx.le]
    exact ((((hasDerivAt_id' x).const_mul (α * τ)).exp).const_mul γ).congr_deriv (by ring)
  exact hd.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx] with u hu using expAccel_of_nonneg α γ τ (mem_Ioi.mp hu).le)

private lemma measurable_expAccel (α γ τ : ℝ) : Measurable (expAccel α γ τ) :=
  Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private lemma expAccel_pos_of_nonneg (α : ℝ) {γ : ℝ} (hγ : 0 < γ) (τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 < expAccel α γ τ x := by
  rw [expAccel_of_nonneg α γ τ hx]; exact mul_pos hγ (Real.exp_pos _)

private lemma afcJointDensity_exp_nonneg {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hτ : τ ∈ Icc 0 1) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ afcJointDensity (expSurvival α) (expDensity α) (expDensity 1) (expAccel α γ τ)
      (fun u ↦ α * τ * expAccel α γ τ u) x y := by
  rw [afcJointDensity_exp_eq hγ x y]; exact (expJointDensity_pos hα hγ hτ hx hy).le

/-- For `0 < α`, `0 < γ`, and `τ ∈ [0, 1]`, `expJointMeasure α γ τ` is a probability measure. -/
theorem isProbabilityMeasure_expJointMeasure {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hτ : τ ∈ Icc 0 1) : IsProbabilityMeasure (expJointMeasure α γ τ) := by
  rw [expJointMeasure_def]
  exact isProbabilityMeasure_afcJointMeasure (isSmoothLifetimePair_exp hα)
    (isSmoothLifetimePair_exp zero_lt_one) tendsto_mul_expDensity_one_atTop
    (fun _ ht ↦ differentiableAt_expDensity_one ht) continuousWithinAt_mul_expDensity_one_zero
    (measurable_expSurvival α) (fun _ hx ↦ expAccel_pos_of_nonneg α hγ τ hx)
    (measurable_expAccel α γ τ) (measurable_const.mul (measurable_expAccel α γ τ))
    (fun _ hx _ hy ↦ afcJointDensity_exp_nonneg hα hγ hτ hx hy)

/-- `(Prod.fst, Prod.snd)` under `expJointMeasure α γ τ` has planar PDF `expJointDensity α γ τ`. -/
theorem hasBivariatePDF_expJointMeasure {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hτ : τ ∈ Icc 0 1) :
    HasBivariatePDF Prod.fst Prod.snd (expJointMeasure α γ τ) (expJointDensity α γ τ) := by
  have hpdf := hasBivariatePDF_afcJointMeasure (β' := fun x ↦ α * τ * expAccel α γ τ x)
    (measurable_expSurvival α) (isSmoothLifetimePair_iff.mp (isSmoothLifetimePair_exp hα)).2.2.2.2.2
    (isSmoothLifetimePair_iff.mp (isSmoothLifetimePair_exp zero_lt_one)).2.2.2.2.2
    (measurable_expAccel α γ τ) (measurable_const.mul (measurable_expAccel α γ τ))
    (fun _ hx _ hy ↦ afcJointDensity_exp_nonneg hα hγ hτ hx hy)
  have heq : afcJointDensity (expSurvival α) (expDensity α) (expDensity 1) (expAccel α γ τ)
      (fun x ↦ α * τ * expAccel α γ τ x) = expJointDensity α γ τ := by
    ext x y; exact afcJointDensity_exp_eq hγ x y
  rwa [← expJointMeasure_def, heq] at hpdf

/-- Closed-form joint survival `exp (-α * x - γ * exp (α * τ * x) * y)` on `[0, ∞)²`. -/
theorem jointSurvival_expJointMeasure {α γ τ x y : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hτ : τ ∈ Icc 0 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    jointSurvival (expJointMeasure α γ τ) x y =
      Real.exp (-α * x - γ * Real.exp (α * τ * x) * y) := by
  rw [expJointMeasure_def,
    jointSurvival_afcJointMeasure (isSmoothLifetimePair_exp hα)
      (isSmoothLifetimePair_exp zero_lt_one) tendsto_mul_expDensity_one_atTop
      (fun _ ht ↦ differentiableAt_expDensity_one ht) continuousWithinAt_mul_expDensity_one_zero
      (measurable_expSurvival α) (continuousWithinAt_expAccel_zero α γ τ)
      (fun _ hu ↦ expAccel_pos_of_nonneg α hγ τ hu) (fun _ hu ↦ hasDerivAt_expAccel α γ τ hu)
      (measurable_expAccel α γ τ) (measurable_const.mul (measurable_expAccel α γ τ))
      (fun _ hu _ hv ↦ afcJointDensity_exp_nonneg hα hγ hτ hu hv) hx hy]
  have hβy : 0 ≤ expAccel α γ τ x * y := mul_nonneg (expAccel_pos_of_nonneg α hγ τ hx).le hy
  rw [expSurvival_of_nonneg α hx, expSurvival_of_nonneg 1 hβy, expAccel_of_nonneg α γ τ hx,
    ← Real.exp_add]
  congr 1; ring

/-- `(Prod.fst, Prod.snd)` on `expJointMeasure α γ τ` satisfies
`HasAcceleratedFailureConditionals`. -/
theorem hasAcceleratedFailureConditionals_expJointMeasure {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hτ : τ ∈ Icc 0 1) :
    HasAcceleratedFailureConditionals Prod.fst Prod.snd (expJointMeasure α γ τ)
      (expSurvival α) (expSurvival 1) (expAccel α γ τ) := by
  rw [expJointMeasure_def]
  exact hasAcceleratedFailureConditionals_afcJointMeasure (isSmoothLifetimePair_exp hα)
    (isSmoothLifetimePair_exp zero_lt_one) tendsto_mul_expDensity_one_atTop
    (fun _ ht ↦ differentiableAt_expDensity_one ht) continuousWithinAt_mul_expDensity_one_zero
    (measurable_expSurvival α) (continuousWithinAt_expAccel_zero α γ τ)
    (fun _ hu ↦ expAccel_pos_of_nonneg α hγ τ hu) (fun _ hu ↦ hasDerivAt_expAccel α γ τ hu)
    (measurable_expAccel α γ τ) (measurable_const.mul (measurable_expAccel α γ τ))
    (fun _ hu _ hv ↦ afcJointDensity_exp_nonneg hα hγ hτ hu hv)

private lemma isProb_map {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → β} (hf : AEMeasurable f P) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma tendsto_expSurvival_nhdsGT_zero (α : ℝ) :
    Tendsto (expSurvival α) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousWithinAt (expSurvival α) (Ici 0) 0 :=
    (show ContinuousWithinAt (fun x : ℝ ↦ Real.exp (-α * x)) (Ici 0) 0 by fun_prop).congr
      (fun x hx ↦ expSurvival_of_nonneg α hx) (by simp)
  rw [← expSurvival_zero α]
  exact hc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)

private lemma tendsto_expAccel_nhdsGT_zero (α γ τ : ℝ) :
    Tendsto (expAccel α γ τ) (𝓝[>] 0) (𝓝 (expAccel α γ τ 0)) :=
  (continuousWithinAt_expAccel_zero α γ τ).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)

/-- Any exponential AFC pair `(X, Y)` has first marginal law `expMeasure α`. -/
theorem HasAcceleratedFailureConditionals.hasLaw_expMeasure_left {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {α γ τ : ℝ} (hα : 0 < α)
    (h : HasAcceleratedFailureConditionals X Y P (expSurvival α) (expSurvival 1)
      (expAccel α γ τ)) :
    HasLaw X (expMeasure α) P := by
  rw [hasAcceleratedFailureConditionals_iff] at h
  have : IsProbabilityMeasure (P.map X) := isProb_map h.1.aemeasurable
  have : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  refine ⟨h.1.aemeasurable, (survivalFun_eq_iff (P.map X) (expMeasure α)).mp fun x ↦ ?_⟩
  rw [survivalFun_eq_measureReal_Ioi (P.map X), Measure.real,
    Measure.map_apply h.1 measurableSet_Ioi, ← Measure.real]
  change P.real {ω | x < X ω} = survivalFun (expMeasure α) x
  by_cases hx : 0 < x
  · rw [h.2.2.2.2.1 x hx, expSurvival_of_nonneg α hx.le, survivalFun_expMeasure_of_nonneg hα hx.le]
  · have hle : x ≤ 0 := not_lt.mp hx
    have hxpos : ∀ᵐ ω ∂P, 0 < X ω := by rw [ae_iff]; simpa [not_lt] using h.2.2.1
    have huniv : P {ω | x < X ω} = P univ :=
      measure_congr (by filter_upwards [hxpos] with ω hω; simp [hle.trans_lt hω])
    rw [Measure.real, huniv, measure_univ, ENNReal.toReal_one]
    rcases eq_or_lt_of_le hle with rfl | hneg
    · rw [survivalFun_expMeasure_of_nonneg hα le_rfl, mul_zero, Real.exp_zero]
    · rw [survivalFun_expMeasure_of_neg hα hneg]

/-- Any exponential AFC pair `(X, Y)` has second marginal law `expMeasure γ`. -/
theorem HasAcceleratedFailureConditionals.hasLaw_expMeasure_right {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {α γ τ : ℝ} (hγ : 0 < γ)
    (h : HasAcceleratedFailureConditionals X Y P (expSurvival α) (expSurvival 1)
      (expAccel α γ τ)) :
    HasLaw Y (expMeasure γ) P := by
  have hraw := h; rw [hasAcceleratedFailureConditionals_iff] at hraw
  have : IsProbabilityMeasure (P.map Y) := isProb_map hraw.2.1.aemeasurable
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  refine ⟨hraw.2.1.aemeasurable, (survivalFun_eq_iff (P.map Y) (expMeasure γ)).mp fun y ↦ ?_⟩
  rw [survivalFun_eq_measureReal_Ioi (P.map Y), Measure.real,
    Measure.map_apply hraw.2.1 measurableSet_Ioi, ← Measure.real]
  change P.real {ω | y < Y ω} = survivalFun (expMeasure γ) y
  by_cases hy : 0 < y
  · have hgy : 0 < expAccel α γ τ 0 * y := by rw [expAccel_zero]; exact mul_pos hγ hy
    have hc : ContinuousAt (expSurvival 1) (expAccel α γ τ 0 * y) :=
      (show ContinuousAt (fun u : ℝ ↦ Real.exp (-1 * u)) _ by fun_prop).congr (by
        filter_upwards [Ioi_mem_nhds hgy] with u hu using
          (expSurvival_of_nonneg 1 (mem_Ioi.mp hu).le).symm)
    rw [h.marginal_snd_gt (tendsto_expSurvival_nhdsGT_zero α)
      (tendsto_expAccel_nhdsGT_zero α γ τ) hy hc, expAccel_zero,
      expSurvival_of_nonneg 1 (mul_pos hγ hy).le, survivalFun_expMeasure_of_nonneg hγ hy.le]
    congr 1; ring
  · have hle : y ≤ 0 := not_lt.mp hy
    have hypos : ∀ᵐ ω ∂P, 0 < Y ω := by rw [ae_iff]; simpa [not_lt] using hraw.2.2.2.1
    have huniv : P {ω | y < Y ω} = P univ :=
      measure_congr (by filter_upwards [hypos] with ω hω; simp [hle.trans_lt hω])
    rw [Measure.real, huniv, measure_univ, ENNReal.toReal_one]
    rcases eq_or_lt_of_le hle with rfl | hneg
    · rw [survivalFun_expMeasure_of_nonneg hγ le_rfl, mul_zero, Real.exp_zero]
    · rw [survivalFun_expMeasure_of_neg hγ hneg]

/-- `HasLaw Prod.fst (expMeasure α) (expJointMeasure α γ τ)` for `0 < α`, `0 < γ`, `τ ∈ [0, 1]`. -/
theorem hasLaw_fst_expJointMeasure {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    HasLaw Prod.fst (expMeasure α) (expJointMeasure α γ τ) := by
  have := isProbabilityMeasure_expJointMeasure hα hγ hτ
  exact (hasAcceleratedFailureConditionals_expJointMeasure hα hγ hτ).hasLaw_expMeasure_left hα

/-- First marginal measure identity `(expJointMeasure α γ τ).fst = expMeasure α`. -/
theorem fst_expJointMeasure_eq_expMeasure {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hτ : τ ∈ Icc 0 1) : (expJointMeasure α γ τ).fst = expMeasure α :=
  (hasLaw_fst_expJointMeasure hα hγ hτ).map_eq

/-- `HasLaw Prod.snd (expMeasure γ) (expJointMeasure α γ τ)` for `0 < α`, `0 < γ`, `τ ∈ [0, 1]`. -/
theorem hasLaw_snd_expJointMeasure {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    HasLaw Prod.snd (expMeasure γ) (expJointMeasure α γ τ) := by
  have := isProbabilityMeasure_expJointMeasure hα hγ hτ
  exact (hasAcceleratedFailureConditionals_expJointMeasure hα hγ hτ).hasLaw_expMeasure_right hγ

/-- Second marginal measure identity `(expJointMeasure α γ τ).snd = expMeasure γ`. -/
theorem snd_expJointMeasure_eq_expMeasure {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hτ : τ ∈ Icc 0 1) : (expJointMeasure α γ τ).snd = expMeasure γ :=
  (hasLaw_snd_expJointMeasure hα hγ hτ).map_eq

/-! ### Marginal moments, survival Hoeffding covariance, and Pearson correlation -/

/-- First marginal expectation `E[X] = 1 / α` under `expJointMeasure α γ τ`. -/
theorem integral_fst_expJointMeasure {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (∫ p, p.1 ∂expJointMeasure α γ τ) = 1 / α := by
  rw [(hasLaw_fst_expJointMeasure hα hγ hτ).integral_eq,
    TauCeti.Probability.integral_id_expMeasure hα, one_div]

/-- Second marginal expectation `E[Y] = 1 / γ` under `expJointMeasure α γ τ`. -/
theorem integral_snd_expJointMeasure {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (∫ p, p.2 ∂expJointMeasure α γ τ) = 1 / γ := by
  rw [(hasLaw_snd_expJointMeasure hα hγ hτ).integral_eq,
    TauCeti.Probability.integral_id_expMeasure hγ, one_div]

/-- First marginal variance `Var[X] = 1 / α ^ 2` under `expJointMeasure α γ τ`. -/
theorem variance_fst_expJointMeasure {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    Var[Prod.fst; expJointMeasure α γ τ] = 1 / α ^ 2 := by
  rw [(hasLaw_fst_expJointMeasure hα hγ hτ).variance_eq,
    TauCeti.Probability.variance_id_expMeasure hα, one_div]

/-- Second marginal variance `Var[Y] = 1 / γ ^ 2` under `expJointMeasure α γ τ`. -/
theorem variance_snd_expJointMeasure {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    Var[Prod.snd; expJointMeasure α γ τ] = 1 / γ ^ 2 := by
  rw [(hasLaw_snd_expJointMeasure hα hγ hτ).variance_eq,
    TauCeti.Probability.variance_id_expMeasure hγ, one_div]

private lemma integrableOn_and_integral_Ioi_exp_neg {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-r * u)) (Ioi 0) ∧
      (∫ u in Ioi 0, Real.exp (-r * u)) = 1 / r := by
  have hpair := isSmoothLifetimePair_exp hr
  have hint : IntegrableOn (fun u : ℝ ↦ r⁻¹ * expDensity r u) (Ioi 0) :=
    (hpair.integrableOn_Ioi le_rfl).const_mul r⁻¹
  have heq : EqOn (fun u : ℝ ↦ r⁻¹ * expDensity r u) (fun u : ℝ ↦ Real.exp (-r * u)) (Ioi 0) := by
    intro u hu; dsimp only; rw [expDensity_of_pos r hu, inv_mul_cancel_left₀ hr.ne']
  refine ⟨hint.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    hpair.integral_Ioi_eq le_rfl, expSurvival_zero, mul_one, one_div]

/-- Closed-form covariance `-τ / (α * γ * (1 + τ))` for any exponential AFC pair `(X, Y)`. -/
theorem covariance_of_afc_exp {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : -1 < τ)
    (h : HasAcceleratedFailureConditionals X Y P (expSurvival α) (expSurvival 1)
      (expAccel α γ τ)) :
    cov[X, Y; P] = -τ / (α * γ * (1 + τ)) := by
  have hX := (h.hasLaw_expMeasure_left hα).memLp (TauCeti.Probability.memLp_id_expMeasure hα)
  have hY := (h.hasLaw_expMeasure_right hγ).memLp (TauCeti.Probability.memLp_id_expMeasure hγ)
  have hS1_c := (isSmoothLifetimePair_exp zero_lt_one).continuousOn_Ici.mono Ioi_subset_Ici_self
  rw [covariance_eq_iteratedIntegral_afc h hX hY (tendsto_expSurvival_nhdsGT_zero α)
    (tendsto_expAccel_nhdsGT_zero α γ τ) (by rw [expAccel_zero]; exact hγ) hS1_c]
  have hinner : EqOn
      (fun x ↦ ∫ y in Ioi 0, expSurvival α x *
        (expSurvival 1 (expAccel α γ τ x * y) - expSurvival 1 (expAccel α γ τ 0 * y)))
      (fun x ↦ (1 / γ) * (Real.exp (-(α * (1 + τ)) * x) - Real.exp (-α * x))) (Ioi 0) := by
    intro x hx; dsimp only
    have hx0 : 0 < x := mem_Ioi.mp hx
    set βx := γ * Real.exp (α * τ * x)
    have hβx : 0 < βx := mul_pos hγ (Real.exp_pos _)
    have hcongr : EqOn
        (fun y ↦ expSurvival α x *
          (expSurvival 1 (expAccel α γ τ x * y) - expSurvival 1 (expAccel α γ τ 0 * y)))
        (fun y ↦ Real.exp (-α * x) * (Real.exp (-βx * y) - Real.exp (-γ * y))) (Ioi 0) := by
      intro y hy; dsimp only
      have hy0 : 0 < y := mem_Ioi.mp hy
      rw [expSurvival_of_nonneg α hx0.le, expAccel_of_nonneg α γ τ hx0.le, expAccel_zero,
        expSurvival_of_nonneg 1 (mul_pos hβx hy0).le, expSurvival_of_nonneg 1 (mul_pos hγ hy0).le]
      simp only [neg_mul, one_mul]
    obtain ⟨hi1, hv1⟩ := integrableOn_and_integral_Ioi_exp_neg hβx
    obtain ⟨hi2, hv2⟩ := integrableOn_and_integral_Ioi_exp_neg hγ
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_sub hi1 hi2, hv1, hv2]
    have hexp_inv : 1 / βx = (1 / γ) * Real.exp (-(α * τ * x)) := by
      dsimp [βx]; rw [one_div, mul_inv, ← Real.exp_neg, one_div]
    have hsum : Real.exp (-α * x) * Real.exp (-(α * τ * x)) =
        Real.exp (-(α * (1 + τ)) * x) := by rw [← Real.exp_add]; congr 1; ring
    rw [hexp_inv]; linear_combination (1 / γ) * hsum
  have hατ : 0 < α * (1 + τ) := mul_pos hα (by linarith)
  obtain ⟨ho1, hvo1⟩ := integrableOn_and_integral_Ioi_exp_neg hατ
  obtain ⟨ho2, hvo2⟩ := integrableOn_and_integral_Ioi_exp_neg hα
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
    integral_sub ho1 ho2, hvo1, hvo2]
  field_simp [hα.ne', hγ.ne', (by linarith : (1 + τ : ℝ) ≠ 0)]; ring

/-- Closed-form covariance `-τ / (α * γ * (1 + τ))` under `expJointMeasure α γ τ`. -/
theorem covariance_expJointMeasure {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    cov[Prod.fst, Prod.snd; expJointMeasure α γ τ] = -τ / (α * γ * (1 + τ)) := by
  have := isProbabilityMeasure_expJointMeasure hα hγ hτ
  exact covariance_of_afc_exp hα hγ (by linarith [hτ.1])
    (hasAcceleratedFailureConditionals_expJointMeasure hα hγ hτ)

/-- Closed-form Pearson correlation `-τ / (1 + τ)` for any exponential AFC pair `(X, Y)`. -/
theorem pearsonCorr_of_afc_exp {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : -1 < τ)
    (h : HasAcceleratedFailureConditionals X Y P (expSurvival α) (expSurvival 1)
      (expAccel α γ τ)) :
    pearsonCorr X Y P = -τ / (1 + τ) := by
  rw [pearsonCorr_def, covariance_of_afc_exp hα hγ hτ h,
    (h.hasLaw_expMeasure_left hα).variance_eq, (h.hasLaw_expMeasure_right hγ).variance_eq,
    TauCeti.Probability.variance_id_expMeasure hα, TauCeti.Probability.variance_id_expMeasure hγ,
    Real.sqrt_inv, Real.sqrt_inv, Real.sqrt_sq hα.le, Real.sqrt_sq hγ.le]
  field_simp [hα.ne', hγ.ne', (by linarith : (1 + τ : ℝ) ≠ 0)]

/-- Closed-form Pearson correlation `-τ / (1 + τ)` under `expJointMeasure α γ τ`. -/
theorem pearsonCorr_expJointMeasure {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    pearsonCorr Prod.fst Prod.snd (expJointMeasure α γ τ) = -τ / (1 + τ) := by
  have := isProbabilityMeasure_expJointMeasure hα hγ hτ
  exact pearsonCorr_of_afc_exp hα hγ (by linarith [hτ.1])
    (hasAcceleratedFailureConditionals_expJointMeasure hα hγ hτ)

/-- Strict antitonicity of the exponential correlation map `τ ↦ -τ / (1 + τ)` on `[0, 1]`. -/
theorem strictAntiOn_expCorr : StrictAntiOn (fun τ : ℝ ↦ -τ / (1 + τ)) (Icc 0 1) :=
  fun _ ha _ hb _ ↦ by rw [div_lt_div_iff₀ (by linarith [hb.1]) (by linarith [ha.1])]; nlinarith

/-- For `τ ∈ [0, 1]`, the Pearson correlation under `expJointMeasure α γ τ` lies in `[-1/2, 0]`. -/
theorem pearsonCorr_expJointMeasure_mem_Icc {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hτ : τ ∈ Icc 0 1) :
    pearsonCorr Prod.fst Prod.snd (expJointMeasure α γ τ) ∈ Icc (-1 / 2) 0 := by
  rw [pearsonCorr_expJointMeasure hα hγ hτ]
  refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (by linarith [hτ.1]) (by linarith [hτ.1])⟩
  rw [div_le_div_iff₀ (by norm_num) (by linarith [hτ.1])]; linarith [hτ.2]

/-- Boundary sharpness at `τ = 0`: coordinate projections are independent with correlation `0`. -/
theorem indepFun_expJointMeasure_zero {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    Prod.fst ⟂ᵢ[expJointMeasure α γ 0] Prod.snd ∧
      pearsonCorr Prod.fst Prod.snd (expJointMeasure α γ 0) = 0 := by
  have hτ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have := isProbabilityMeasure_expJointMeasure hα hγ hτ
  have hX := (hasLaw_fst_expJointMeasure hα hγ hτ).memLp
    (TauCeti.Probability.memLp_id_expMeasure hα)
  have hY := (hasLaw_snd_expJointMeasure hα hγ hτ).memLp
    (TauCeti.Probability.memLp_id_expMeasure hγ)
  have hpair := isSmoothLifetimePair_exp (zero_lt_one : (0 : ℝ) < 1)
  have hind := indepFun_and_covariance_eq_zero_of_afc_const
    (hasAcceleratedFailureConditionals_expJointMeasure hα hγ hτ) hX hY
    (tendsto_expSurvival_nhdsGT_zero α) hγ (fun x hx ↦ by simp [expAccel_of_nonneg α γ 0 hx])
    (hpair.strictAntiOn_Ici.antitoneOn.mono Ioi_subset_Ici_self)
    (hpair.continuousOn_Ici.mono Ioi_subset_Ici_self)
  exact ⟨hind.1, by simp [pearsonCorr_expJointMeasure hα hγ hτ]⟩

/-- Boundary sharpness at `τ = 1`: Pearson correlation attains its lower bound `-1 / 2`. -/
theorem pearsonCorr_expJointMeasure_one {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    pearsonCorr Prod.fst Prod.snd (expJointMeasure α γ 1) = -1 / 2 := by
  rw [pearsonCorr_expJointMeasure hα hγ ⟨zero_le_one, le_rfl⟩]; norm_num

/-! ### Conditional CDF, conditional law, and Lambert-`W_{-1}` inverse-transform simulation -/

/-- Conditional cumulative distribution function `F_{Y | X = x}(y)` of the exponential AFC model. -/
def expCondCdf (α γ τ x y : ℝ) : ℝ :=
  if 0 ≤ y then
    (-γ * τ * y * Real.exp (α * τ * x) + Real.exp (γ * y * Real.exp (α * τ * x)) - 1) *
      Real.exp (-γ * y * Real.exp (α * τ * x))
  else 0

theorem expCondCdf_def (α γ τ x y : ℝ) :
    expCondCdf α γ τ x y =
      if 0 ≤ y then
        (-γ * τ * y * Real.exp (α * τ * x) + Real.exp (γ * y * Real.exp (α * τ * x)) - 1) *
          Real.exp (-γ * y * Real.exp (α * τ * x))
      else 0 := by rfl

@[simp, grind =]
theorem expCondCdf_of_nonneg (α γ τ x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    expCondCdf α γ τ x y =
      (-γ * τ * y * Real.exp (α * τ * x) + Real.exp (γ * y * Real.exp (α * τ * x)) - 1) *
        Real.exp (-γ * y * Real.exp (α * τ * x)) := by simp [expCondCdf, hy]

@[simp, grind =]
theorem expCondCdf_of_neg (α γ τ x : ℝ) {y : ℝ} (hy : y < 0) :
    expCondCdf α γ τ x y = 0 := by simp [expCondCdf, not_le.mpr hy]

theorem expCondCdf_zero (α γ τ x : ℝ) : expCondCdf α γ τ x 0 = 0 := by simp [expCondCdf]

private lemma expCondCdf_eq_one_sub (α γ τ x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    expCondCdf α γ τ x y =
      1 - (1 + γ * τ * y * Real.exp (α * τ * x)) * Real.exp (-γ * y * Real.exp (α * τ * x)) := by
  rw [expCondCdf_of_nonneg α γ τ x hy]
  have hexp : Real.exp (γ * y * Real.exp (α * τ * x)) *
      Real.exp (-γ * y * Real.exp (α * τ * x)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  linear_combination hexp

private lemma hasDerivAt_expCondAntideriv (α γ τ x t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        1 - (1 + γ * τ * u * Real.exp (α * τ * x)) * Real.exp (-γ * u * Real.exp (α * τ * x)))
      (γ * (γ * τ * t * Real.exp (α * τ * x) - τ + 1) *
        Real.exp (α * τ * x - γ * t * Real.exp (α * τ * x))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + γ * τ * u * Real.exp (α * τ * x))
      (γ * τ * Real.exp (α * τ * x)) t := by
    simpa using (((hasDerivAt_id' t).const_mul (γ * τ)).mul_const
      (Real.exp (α * τ * x))).const_add 1
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-γ * u * Real.exp (α * τ * x)))
      (Real.exp (-γ * t * Real.exp (α * τ * x)) * (-γ * Real.exp (α * τ * x))) t :=
    (show HasDerivAt (fun u : ℝ ↦ -γ * u * Real.exp (α * τ * x)) (-γ * Real.exp (α * τ * x)) t by
      simpa using ((hasDerivAt_id' t).const_mul (-γ)).mul_const (Real.exp (α * τ * x))).exp
  refine ((hasDerivAt_const t (1 : ℝ)).sub (h1.mul h2)).congr_deriv ?_
  have hexp : Real.exp (α * τ * x) * Real.exp (-γ * t * Real.exp (α * τ * x)) =
      Real.exp (α * τ * x - γ * t * Real.exp (α * τ * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc 0 - (γ * τ * Real.exp (α * τ * x) * Real.exp (-γ * t * Real.exp (α * τ * x)) +
          (1 + γ * τ * t * Real.exp (α * τ * x)) *
            (Real.exp (-γ * t * Real.exp (α * τ * x)) * (-γ * Real.exp (α * τ * x))))
      = γ * (γ * τ * t * Real.exp (α * τ * x) - τ + 1) *
          (Real.exp (α * τ * x) * Real.exp (-γ * t * Real.exp (α * τ * x))) := by ring
    _ = γ * (γ * τ * t * Real.exp (α * τ * x) - τ + 1) *
          Real.exp (α * τ * x - γ * t * Real.exp (α * τ * x)) := by rw [hexp]

private lemma expJointDensity_div_expDensity_eq {α : ℝ} (hα : 0 < α) (γ τ : ℝ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    expJointDensity α γ τ x t / expDensity α x =
      γ * (γ * τ * t * Real.exp (α * τ * x) - τ + 1) *
        Real.exp (α * τ * x - γ * t * Real.exp (α * τ * x)) := by
  rw [expJointDensity_of_pos α γ τ hx ht, expDensity_of_pos α hx]
  have hexp : Real.exp (α * x * (τ - 1) - γ * t * Real.exp (α * τ * x)) / Real.exp (-α * x) =
      Real.exp (α * τ * x - γ * t * Real.exp (α * τ * x)) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [← hexp]; field_simp [hα.ne', Real.exp_ne_zero (-α * x)]

/-- Integrating `f_{X,Y}(x, t) / f_X(x)` over `t ∈ (0, y]` yields `expCondCdf α γ τ x y`. -/
theorem integral_Ioc_expJointDensity_div_expDensity {α γ τ x y : ℝ} (hα : 0 < α) (hx : 0 < x)
    (hy : 0 ≤ y) :
    (∫ t in Ioc 0 y, expJointDensity α γ τ x t / expDensity α x) = expCondCdf α γ τ x y := by
  let g : ℝ → ℝ := fun t ↦ γ * (γ * τ * t * Real.exp (α * τ * x) - τ + 1) *
    Real.exp (α * τ * x - γ * t * Real.exp (α * τ * x))
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hcongr : EqOn (fun t ↦ expJointDensity α γ τ x t / expDensity α x) g (Ioc 0 y) :=
    fun _ ht ↦ expJointDensity_div_expDensity_eq hα γ τ hx ht.1
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hy,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_expCondAntideriv α γ τ x t)
      (hg_cont.intervalIntegrable 0 y), expCondCdf_eq_one_sub α γ τ x hy]
  simp

/-- Conditional probability measure of `Y` given `X = x` weighted by `f_{X,Y}(x, y) / f_X(x)`. -/
def expCondMeasure (α γ τ x : ℝ) : Measure ℝ :=
  volume.withDensity
    (fun y : ℝ ↦ ENNReal.ofReal (if 0 < y then expJointDensity α γ τ x y / expDensity α x else 0))

theorem expCondMeasure_def (α γ τ x : ℝ) :
    expCondMeasure α γ τ x =
      volume.withDensity (fun y : ℝ ↦
        ENNReal.ofReal (if 0 < y then expJointDensity α γ τ x y / expDensity α x else 0)) := by
  rfl

private lemma expCondMeasure_Iic {α γ τ x : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    (hx : 0 < x) (y : ℝ) :
    expCondMeasure α γ τ x (Iic y) = ENNReal.ofReal (expCondCdf α γ τ x y) := by
  rw [expCondMeasure_def, withDensity_apply _ measurableSet_Iic]
  by_cases hy : 0 ≤ y
  · have hsplit :
        (∫⁻ t in Iic y, ENNReal.ofReal
            (if 0 < t then expJointDensity α γ τ x t / expDensity α x else 0)) =
          ∫⁻ t in Ioc 0 y, ENNReal.ofReal (expJointDensity α γ τ x t / expDensity α x) := by
      rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
      congr 1; ext t
      by_cases ht : 0 < t
      · by_cases hty : t ≤ y <;> simp [Set.indicator, ht, hty]
      · simp [Set.indicator, ht]
    let g : ℝ → ℝ := fun t ↦ γ * (γ * τ * t * Real.exp (α * τ * x) - τ + 1) *
      Real.exp (α * τ * x - γ * t * Real.exp (α * τ * x))
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    have hint : IntegrableOn (fun t ↦ expJointDensity α γ τ x t / expDensity α x) (Ioc 0 y) :=
      hg_cont.integrableOn_Ioc.congr_fun
        (fun _ ht ↦ (expJointDensity_div_expDensity_eq hα γ τ hx ht.1).symm) measurableSet_Ioc
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 y)]
        fun t ↦ expJointDensity α γ τ x t / expDensity α x :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦
        div_nonneg (expJointDensity_pos hα hγ hτ hx ht.1).le
          (by rw [expDensity_of_pos α hx]; exact mul_nonneg hα.le (Real.exp_nonneg _))
    rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_Ioc_expJointDensity_div_expDensity hα hx hy]
  · have hneg : y < 0 := not_le.mp hy
    have hzero : EqOn
        (fun t : ℝ ↦ ENNReal.ofReal
          (if 0 < t then expJointDensity α γ τ x t / expDensity α x else 0))
        (fun _ ↦ 0) (Iic y) := fun t ht ↦ by
      simp [not_lt.mpr ((mem_Iic.mp ht).trans hneg.le)]
    rw [expCondCdf_of_neg α γ τ x hneg, ENNReal.ofReal_zero,
      setLIntegral_congr_fun measurableSet_Iic hzero, lintegral_zero]

/-- For `0 < α`, `0 < γ`, `τ ∈ [0, 1]`, and `0 < x`, `expCondMeasure α γ τ x` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_expCondMeasure {α γ τ x : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hτ : τ ∈ Icc 0 1) (hx : 0 < x) :
    IsProbabilityMeasure (expCondMeasure α γ τ x) := by
  constructor
  let A : ℕ → Set ℝ := fun n ↦ Iic (n : ℝ)
  have hUnion : (⋃ n : ℕ, A n) = univ :=
    eq_univ_of_forall fun y ↦ mem_iUnion.mpr ⟨_, exists_nat_ge y |>.choose_spec⟩
  have hmeas_lim : Tendsto (fun n : ℕ ↦ expCondMeasure α γ τ x (A n)) atTop
      (𝓝 (expCondMeasure α γ τ x univ)) := by
    rw [← hUnion]
    exact tendsto_measure_iUnion_atTop fun _ _ hmn ↦ Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn)
  set βx := γ * Real.exp (α * τ * x)
  have hβx : 0 < βx := mul_pos hγ (Real.exp_pos _)
  have hcdf_lim : Tendsto (expCondCdf α γ τ x) atTop (𝓝 1) := by
    have he2 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hcomb : Tendsto (fun u : ℝ ↦ 1 - (Real.exp (-u) + τ * (u * Real.exp (-u))))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero.add
        (he2.const_mul τ))
    refine (hcomb.comp (Filter.Tendsto.const_mul_atTop hβx tendsto_id)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    rw [Function.comp_apply, expCondCdf_eq_one_sub α γ τ x hy]
    have harg : -γ * y * Real.exp (α * τ * x) = -(βx * y) := by dsimp [βx]; ring
    rw [harg]; dsimp [βx]; ring
  have hseq : (fun n : ℕ ↦ expCondMeasure α γ τ x (A n)) =
      ENNReal.ofReal ∘ expCondCdf α γ τ x ∘ Nat.cast :=
    funext fun n ↦ expCondMeasure_Iic hα hγ hτ hx n
  have hrhs_lim : Tendsto (ENNReal.ofReal ∘ expCondCdf α γ τ x ∘ Nat.cast) atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.continuous_ofReal.tendsto 1).comp (hcdf_lim.comp tendsto_natCast_atTop_atTop)
  rw [hseq] at hmeas_lim
  exact tendsto_nhds_unique hmeas_lim hrhs_lim

/-- Cumulative distribution function of `expCondMeasure α γ τ x` equals `expCondCdf α γ τ x`. -/
theorem cdf_expCondMeasure {α γ τ x : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    (hx : 0 < x) (y : ℝ) :
    cdf (expCondMeasure α γ τ x) y = expCondCdf α γ τ x y := by
  have := isProbabilityMeasure_expCondMeasure hα hγ hτ hx
  have hnn : 0 ≤ expCondCdf α γ τ x y := by
    by_cases hy : 0 ≤ y
    · rw [← integral_Ioc_expJointDensity_div_expDensity hα hx hy]
      exact setIntegral_nonneg measurableSet_Ioc fun _ ht ↦
        div_nonneg (expJointDensity_pos hα hγ hτ hx ht.1).le
          (by rw [expDensity_of_pos α hx]; exact mul_nonneg hα.le (Real.exp_nonneg _))
    · simp [expCondCdf_of_neg α γ τ x (not_le.mp hy)]
  rw [cdf_eq_real, measureReal_def, expCondMeasure_Iic hα hγ hτ hx y, ENNReal.toReal_ofReal hnn]

/-- Lambert-`W_{-1}` conditional inverse-transform simulator for `Y` given `X = x`. -/
def expCondInvTransform (α γ τ x u : ℝ) : ℝ :=
  -(τ * Real.lambertWLower ((u - 1) * Real.exp (-1 / τ) / τ) + 1) /
    (γ * τ * Real.exp (α * τ * x))

theorem expCondInvTransform_def (α γ τ x u : ℝ) :
    expCondInvTransform α γ τ x u =
      -(τ * Real.lambertWLower ((u - 1) * Real.exp (-1 / τ) / τ) + 1) /
        (γ * τ * Real.exp (α * τ * x)) := by rfl

private lemma exp_neg_inv_div_le_exp_neg_one (τ : ℝ) :
    Real.exp (-1 / τ) / τ ≤ Real.exp (-1) := by
  have hle : 1 / τ ≤ Real.exp (1 / τ - 1) := by simpa using Real.add_one_le_exp (1 / τ - 1)
  calc Real.exp (-1 / τ) / τ = (1 / τ) * Real.exp (-1 / τ) := by ring
    _ ≤ Real.exp (1 / τ - 1) * Real.exp (-1 / τ) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring

/-- For `0 < τ` and `u ∈ (0, 1)`, `(u - 1) * exp (-1 / τ) / τ ∈ (-e^{-1}, 0)`. -/
theorem lambertArg_expCond_mem_Ioo {τ u : ℝ} (hτ : 0 < τ) (hu : u ∈ Ioo 0 1) :
    (u - 1) * Real.exp (-1 / τ) / τ ∈ Ioo (-Real.exp (-1)) 0 := by
  have hpos_q : 0 < Real.exp (-1 / τ) / τ := div_pos (Real.exp_pos _) hτ
  have hlt1 : (1 - u) * (Real.exp (-1 / τ) / τ) < Real.exp (-1) :=
    (mul_lt_of_lt_one_left hpos_q (by linarith [hu.1])).trans_le
      (exp_neg_inv_div_le_exp_neg_one τ)
  refine ⟨?_, div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by linarith [hu.2]) (Real.exp_pos _)) hτ⟩
  have heq : (u - 1) * Real.exp (-1 / τ) / τ = -((1 - u) * (Real.exp (-1 / τ) / τ)) := by ring
  rw [heq]; exact neg_lt_neg hlt1

/-- Strict positivity `0 < expCondInvTransform α γ τ x u` for `0 < γ`, `τ ∈ (0, 1]`,
`u ∈ (0, 1)`. -/
theorem expCondInvTransform_pos (α : ℝ) {γ τ : ℝ} (hγ : 0 < γ) (hτ : τ ∈ Ioc 0 1)
    (x : ℝ) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    0 < expCondInvTransform α γ τ x u := by
  have hmem := lambertArg_expCond_mem_Ioo hτ.1 hu
  have hw : -1 / τ ≤ -1 := by rw [div_le_iff₀ hτ.1]; linarith [hτ.2]
  have hW_lt : Real.lambertWLower ((u - 1) * Real.exp (-1 / τ) / τ) < -1 / τ := by
    rw [Real.lambertWLower_lt_iff ⟨hmem.1.le, hmem.2⟩ hw]
    have hmul := mul_lt_mul_of_pos_right (by linarith [hu.1] : (-1 : ℝ) < u - 1)
      (div_pos (Real.exp_pos (-1 / τ)) hτ.1)
    linarith [show (-1 / τ) * Real.exp (-1 / τ) = (-1) * (Real.exp (-1 / τ) / τ) by ring,
      show (u - 1) * Real.exp (-1 / τ) / τ = (u - 1) * (Real.exp (-1 / τ) / τ) by ring]
  have hmul_lt : τ * Real.lambertWLower ((u - 1) * Real.exp (-1 / τ) / τ) < -1 :=
    (mul_lt_mul_of_pos_left hW_lt hτ.1).trans_eq (by field_simp [hτ.1.ne'])
  rw [expCondInvTransform_def]
  exact div_pos (by linarith) (mul_pos (mul_pos hγ hτ.1) (Real.exp_pos _))

/-- Right-inverse identity `expCondCdf α γ τ x (expCondInvTransform α γ τ x u) = u`. -/
theorem expCondCdf_expCondInvTransform (α : ℝ) {γ τ : ℝ} (hγ : 0 < γ) (hτ : τ ∈ Ioc 0 1)
    (x : ℝ) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    expCondCdf α γ τ x (expCondInvTransform α γ τ x u) = u := by
  have hy := expCondInvTransform_pos α hγ hτ x hu
  have hmem := lambertArg_expCond_mem_Ioo hτ.1 hu
  set z := (u - 1) * Real.exp (-1 / τ) / τ
  set W := Real.lambertWLower z
  have hW_eq : W * Real.exp W = z := Real.lambertWLower_mul_exp ⟨hmem.1.le, hmem.2⟩
  rw [expCondCdf_eq_one_sub α γ τ x hy.le, expCondInvTransform_def]
  have hτ_ne : τ ≠ 0 := hτ.1.ne'
  have hlin1 : 1 + γ * τ * (-(τ * W + 1) / (γ * τ * Real.exp (α * τ * x))) *
      Real.exp (α * τ * x) = -τ * W := by
    field_simp [hτ_ne, hγ.ne', Real.exp_ne_zero (α * τ * x)]; ring
  have hlin2 : -γ * (-(τ * W + 1) / (γ * τ * Real.exp (α * τ * x))) *
      Real.exp (α * τ * x) = W + 1 / τ := by
    field_simp [hτ_ne, hγ.ne', Real.exp_ne_zero (α * τ * x)]
  rw [hlin1, hlin2, Real.exp_add]
  have hz0 : -1 / τ + 1 / τ = 0 := by ring
  calc 1 - -τ * W * (Real.exp W * Real.exp (1 / τ))
      = 1 + (τ * (W * Real.exp W)) * Real.exp (1 / τ) := by ring
    _ = 1 + (τ * ((u - 1) * Real.exp (-1 / τ) / τ)) * Real.exp (1 / τ) := by rw [hW_eq]
    _ = 1 + (u - 1) * (Real.exp (-1 / τ) * Real.exp (1 / τ)) := by
        rw [mul_div_cancel₀ _ hτ_ne]; ring
    _ = u := by rw [← Real.exp_add, hz0, Real.exp_zero]; ring

/-- Left-inverse identity `expCondInvTransform α γ τ x (expCondCdf α γ τ x y) = y` for `0 ≤ y`. -/
theorem expCondInvTransform_expCondCdf (α : ℝ) {γ τ : ℝ} (hγ : 0 < γ) (hτ : τ ∈ Ioc 0 1)
    (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    expCondInvTransform α γ τ x (expCondCdf α γ τ x y) = y := by
  set βx := γ * Real.exp (α * τ * x)
  set w := -(1 + τ * βx * y) / τ
  have hw : w ≤ -1 := by
    dsimp [w]; rw [div_le_iff₀ hτ.1]
    have hnn : 0 ≤ τ * βx * y :=
      mul_nonneg (mul_nonneg hτ.1.le (mul_pos hγ (Real.exp_pos _)).le) hy
    linarith [hτ.2]
  have harg : (expCondCdf α γ τ x y - 1) * Real.exp (-1 / τ) / τ = w * Real.exp w := by
    rw [expCondCdf_eq_one_sub α γ τ x hy]
    have hexp : Real.exp (-γ * y * Real.exp (α * τ * x)) * Real.exp (-1 / τ) = Real.exp w := by
      rw [← Real.exp_add]; congr 1; dsimp [w, βx]; field_simp [hτ.1.ne']; ring
    linear_combination (-(1 + τ * βx * y) / τ) * hexp
  rw [expCondInvTransform_def, harg, Real.lambertWLower_mul_exp_self hw]
  dsimp [w, βx]; field_simp [hτ.1.ne', hγ.ne', Real.exp_ne_zero (α * τ * x)]; ring

private lemma strictMonoOn_expCondCdf (α : ℝ) {γ τ : ℝ} (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    (x : ℝ) : StrictMonoOn (expCondCdf α γ τ x) (Ici 0) := by
  let f : ℝ → ℝ := fun y ↦
    1 - (1 + γ * τ * y * Real.exp (α * τ * x)) * Real.exp (-γ * y * Real.exp (α * τ * x))
  have hf_mono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by dsimp [f]; fun_prop) fun y hy ↦ ?_
    rw [interior_Ici] at hy; rw [(hasDerivAt_expCondAntideriv α γ τ x y).deriv]
    exact mul_pos (mul_pos hγ (expPreFactor_pos hγ hτ hy)) (Real.exp_pos _)
  exact hf_mono.congr fun _ hy ↦ (expCondCdf_eq_one_sub α γ τ x hy).symm

/-- For `0 < γ`, `τ ∈ [0, 1]`, and `0 < y`, `expCondCdf α γ τ x y ∈ (0, 1)`. -/
theorem expCondCdf_mem_Ioo (α : ℝ) {γ τ : ℝ} (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    expCondCdf α γ τ x y ∈ Ioo 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [← expCondCdf_zero α γ τ x]
    exact strictMonoOn_expCondCdf α hγ hτ x le_rfl hy.le hy
  · rw [expCondCdf_eq_one_sub α γ τ x hy.le]
    have hnn : 0 ≤ γ * τ * y * Real.exp (α * τ * x) :=
      mul_nonneg (mul_nonneg (mul_nonneg hγ.le hτ.1) hy.le) (Real.exp_nonneg _)
    linarith [mul_pos (by linarith : 0 < 1 + γ * τ * y * Real.exp (α * τ * x))
      (Real.exp_pos (-γ * y * Real.exp (α * τ * x)))]

/-- Pushing forward the uniform distribution on `(0, 1)` by `expCondInvTransform α γ τ x` recovers
`expCondMeasure α γ τ x`. -/
theorem map_expCondInvTransform_uniform {α γ τ x : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hτ : τ ∈ Ioc 0 1) (hx : 0 < x) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (expCondInvTransform α γ τ x) =
      expCondMeasure α γ τ x := by
  let μ₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let g : ℝ → ℝ := expCondInvTransform α γ τ x
  have hτ_icc : τ ∈ Icc 0 1 := ⟨hτ.1.le, hτ.2⟩
  have : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  have hg_cont : ContinuousOn g (Ioo 0 1) := by
    have harg : ContinuousOn (fun v : ℝ ↦ (v - 1) * Real.exp (-1 / τ) / τ) (Ioo 0 1) := by fun_prop
    have hmaps : MapsTo (fun v : ℝ ↦ (v - 1) * Real.exp (-1 / τ) / τ) (Ioo 0 1)
        (Ico (-Real.exp (-1)) 0) := fun _ hv ↦
      ⟨(lambertArg_expCond_mem_Ioo hτ.1 hv).1.le, (lambertArg_expCond_mem_Ioo hτ.1 hv).2⟩
    have hW := Real.continuousOn_lambertWLower.comp harg hmaps
    exact (((continuousOn_const.mul hW).add continuousOn_const).neg).div_const _
  have hg_aem : AEMeasurable g μ₀ := hg_cont.aemeasurable measurableSet_Ioo
  have := isProb_map hg_aem
  have := isProbabilityMeasure_expCondMeasure hα hγ hτ_icc hx
  rw [← Measure.cdf_eq_iff (μ₀.map g) (expCondMeasure α γ τ x), StieltjesFunction.ext_iff]
  intro y
  rw [cdf_expCondMeasure hα hγ hτ_icc hx y, cdf_eq_real, measureReal_def,
    Measure.map_apply_of_aemeasurable hg_aem measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ioo]
  by_cases hy : 0 < y
  · set F := expCondCdf α γ τ x y
    have hF : F ∈ Ioo 0 1 := expCondCdf_mem_Ioo α hγ hτ_icc x hy
    have hset : g ⁻¹' Iic y ∩ Ioo (0 : ℝ) 1 = Ioc 0 F := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨hgu, hu0, hu1⟩
        dsimp only [g] at hgu
        have hmono := (strictMonoOn_expCondCdf α hγ hτ_icc x).le_iff_le
          (expCondInvTransform_pos α hγ hτ x ⟨hu0, hu1⟩).le hy.le
        rw [← hmono, expCondCdf_expCondInvTransform α hγ hτ x ⟨hu0, hu1⟩] at hgu
        exact ⟨hu0, hgu⟩
      · rintro ⟨hu0, huF⟩
        have hu1 : u < 1 := huF.trans_lt hF.2
        have hmono := (strictMonoOn_expCondCdf α hγ hτ_icc x).le_iff_le
          (expCondInvTransform_pos α hγ hτ x ⟨hu0, hu1⟩).le hy.le
        dsimp only [F] at huF
        rw [← expCondCdf_expCondInvTransform α hγ hτ x ⟨hu0, hu1⟩, hmono] at huF
        exact ⟨huF, hu0, hu1⟩
    rw [hset, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hF.1.le]
  · have hle : y ≤ 0 := not_lt.mp hy
    have hempty : g ⁻¹' Iic y ∩ Ioo (0 : ℝ) 1 = ∅ := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨hgu, hu⟩; linarith [expCondInvTransform_pos α hγ hτ x hu]
    rw [hempty, measure_empty, ENNReal.toReal_zero]
    rcases eq_or_lt_of_le hle with rfl | hneg
    · simp
    · simp [expCondCdf_of_neg α γ τ x hneg]

/-- At the independence boundary `τ = 0`, the conditional measure `expCondMeasure α γ 0 x`
coincides with the marginal exponential law `expMeasure γ`. -/
theorem expCondMeasure_tau_zero {α γ x : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hx : 0 < x) :
    expCondMeasure α γ 0 x = expMeasure γ := by
  have hτ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have := isProbabilityMeasure_expCondMeasure hα hγ hτ hx
  have := isProbabilityMeasure_expMeasure hγ
  rw [← Measure.cdf_eq_iff (expCondMeasure α γ 0 x) (expMeasure γ), StieltjesFunction.ext_iff]
  intro y
  rw [cdf_expCondMeasure hα hγ hτ hx y, cdf_expMeasure_eq hγ y]
  by_cases hy : 0 ≤ y
  · rw [expCondCdf_of_nonneg α γ 0 x hy, ite_eq_left_iff.mpr (fun h ↦ (h hy).elim)]
    have hexp : Real.exp (γ * y) * Real.exp (-(γ * y)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, zero_add]
    rw [show -γ * y = -(γ * y) by ring]
    linear_combination hexp
  · rw [expCondCdf_of_neg α γ 0 x (not_le.mp hy), ite_eq_right_iff.mpr (fun h ↦ (hy h).elim)]

/-- Pushing forward the uniform distribution on `(0, 1)` by `u ↦ -Real.log (1 - u) / γ` yields
`expMeasure γ`. -/
theorem map_neg_log_one_sub_div_uniform {γ : ℝ} (hγ : 0 < γ) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u : ℝ ↦ -Real.log (1 - u) / γ) =
      expMeasure γ := by
  have := isProbabilityMeasure_expMeasure hγ
  rw [← Measure.map_quantile_volume_Ioo (expMeasure γ)]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact (TauCeti.Probability.quantile_expMeasure hγ hu).symm

/-- Erratum counterexample to the `τ = 0` boundary of the Section 8.1 simulator (`main.tex:609`):
`expCondInvTransform α γ 0 x u` collapses to `0` for all `α, γ, x, u` and therefore disagrees with
the `expMeasure γ` quantile for every `γ > 0` and `u ∈ (0, 1)`. -/
theorem expCondInvTransform_tau_zero_counterexample :
    (∀ α γ x u : ℝ, expCondInvTransform α γ 0 x u = 0) ∧
      (∀ α γ x u : ℝ, 0 < γ → u ∈ Ioo 0 1 →
        expCondInvTransform α γ 0 x u ≠ (expMeasure γ).quantile u) := by
  have hzero : ∀ α γ x u : ℝ, expCondInvTransform α γ 0 x u = 0 := by
    intro α γ x u; simp [expCondInvTransform_def]
  refine ⟨hzero, fun α γ x u hγ hu ↦ ?_⟩
  rw [hzero α γ x u, TauCeti.Probability.quantile_expMeasure hγ hu]
  have hlog : Real.log (1 - u) < 0 := Real.log_neg (by linarith [hu.2]) (by linarith [hu.1])
  exact (div_pos (neg_pos.mpr hlog) hγ).ne

/-- Repaired conditional inverse-transform simulator for `Y` given `X = x` across all `τ ∈ [0, 1]`,
handling the `τ = 0` independence boundary via `-Real.log (1 - u) / γ`. -/
def expCondSim (α γ τ x u : ℝ) : ℝ :=
  if τ = 0 then -Real.log (1 - u) / γ else expCondInvTransform α γ τ x u

theorem expCondSim_def (α γ τ x u : ℝ) :
    expCondSim α γ τ x u =
      if τ = 0 then -Real.log (1 - u) / γ else expCondInvTransform α γ τ x u := by rfl

@[simp, grind =]
theorem expCondSim_tau_zero (α γ x u : ℝ) :
    expCondSim α γ 0 x u = -Real.log (1 - u) / γ := by simp [expCondSim]

@[simp, grind =]
theorem expCondSim_tau_ne_zero (α γ : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (x u : ℝ) :
    expCondSim α γ τ x u = expCondInvTransform α γ τ x u := by simp [expCondSim, hτ]

/-- For every `0 < α`, `0 < γ`, `τ ∈ [0, 1]`, and `0 < x`, pushing forward the uniform distribution
on `(0, 1)` by `expCondSim α γ τ x` recovers `expCondMeasure α γ τ x`. -/
theorem map_expCondSim_uniform {α γ τ x : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hτ : τ ∈ Icc 0 1) (hx : 0 < x) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (expCondSim α γ τ x) = expCondMeasure α γ τ x := by
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · have hfun : expCondSim α γ 0 x = fun u ↦ -Real.log (1 - u) / γ :=
      funext (expCondSim_tau_zero α γ x)
    rw [hfun, map_neg_log_one_sub_div_uniform hγ, expCondMeasure_tau_zero hα hγ hx]
  · have hfun : expCondSim α γ τ x = expCondInvTransform α γ τ x :=
      funext (expCondSim_tau_ne_zero α γ hτ_pos.ne' x)
    rw [hfun]
    exact map_expCondInvTransform_uniform hα hγ ⟨hτ_pos, hτ.2⟩ hx

/-! ### Method of moments estimators -/

/-- Method of moments estimator `1 / M₁` for the first-marginal exponential rate `α`. -/
def expMMEAlpha {n : ℕ} (obs : Fin n → ℝ × ℝ) : ℝ := 1 / sampleMeanFst obs

theorem expMMEAlpha_def {n : ℕ} (obs : Fin n → ℝ × ℝ) :
    expMMEAlpha obs = 1 / sampleMeanFst obs := by rfl

/-- Method of moments estimator `1 / M₂` for the second-marginal exponential rate `γ`. -/
def expMMEGamma {n : ℕ} (obs : Fin n → ℝ × ℝ) : ℝ := 1 / sampleMeanSnd obs

theorem expMMEGamma_def {n : ℕ} (obs : Fin n → ℝ × ℝ) :
    expMMEGamma obs = 1 / sampleMeanSnd obs := by rfl

/-- Method of moments estimator `-1 / (M₁ M₂ / S₁₂ + 1)` for the dependence parameter `τ`. -/
def expMMETau {n : ℕ} (obs : Fin n → ℝ × ℝ) : ℝ :=
  -1 / (sampleMeanFst obs * sampleMeanSnd obs / sampleCov obs + 1)

theorem expMMETau_def {n : ℕ} (obs : Fin n → ℝ × ℝ) :
    expMMETau obs = -1 / (sampleMeanFst obs * sampleMeanSnd obs / sampleCov obs + 1) := by rfl

/-- Exact population-moment recovery for the exponential AFC method of moments estimators. -/
theorem expMME_recovery {n : ℕ} {obs : Fin n → ℝ × ℝ} {α γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : 0 < τ)
    (hM1 : sampleMeanFst obs = 1 / α) (hM2 : sampleMeanSnd obs = 1 / γ)
    (hCov : sampleCov obs = -τ / (α * γ * (1 + τ))) :
    expMMEAlpha obs = α ∧ expMMEGamma obs = γ ∧ expMMETau obs = τ := by
  refine ⟨by rw [expMMEAlpha_def, hM1, one_div_one_div],
    by rw [expMMEGamma_def, hM2, one_div_one_div], ?_⟩
  rw [expMMETau_def, hM1, hM2, hCov]
  field_simp [hα.ne', hγ.ne', hτ.ne', (by linarith : (1 + τ : ℝ) ≠ 0)]; ring

/-- Non-vacuity witness: for every `0 < α`, `0 < γ`, and `τ ∈ (0, 1]`, there exists a two-point
positive-quadrant sample realizing `(1 / α, 1 / γ, -τ / (α * γ * (1 + τ)))`. -/
theorem exists_pos_sample_expMME {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Ioc 0 1) :
    ∃ obs : Fin 2 → ℝ × ℝ,
      (∀ i, 0 < (obs i).1 ∧ 0 < (obs i).2) ∧
        sampleMeanFst obs = 1 / α ∧ sampleMeanSnd obs = 1 / γ ∧
        sampleCov obs = -τ / (α * γ * (1 + τ)) := by
  obtain ⟨hτ0, hτ1⟩ := hτ
  let c : ℝ := 3 / (4 * α)
  let d : ℝ := 4 * τ / (3 * γ * (1 + τ))
  let obs : Fin 2 → ℝ × ℝ := ![((1 / α) + c, (1 / γ) - d), ((1 / α) - c, (1 / γ) + d)]
  have hc_pos : 0 < c := by positivity
  have hd_pos : 0 < d := by positivity
  have hc_lt : c < 1 / α := by dsimp [c]; rw [div_lt_div_iff₀ (by positivity) hα]; linarith
  have hd_lt : d < 1 / γ := by dsimp [d]; rw [div_lt_div_iff₀ (by positivity) hγ]; nlinarith
  have hM1 : sampleMeanFst obs = 1 / α := by
    rw [sampleMeanFst_def, Fin.sum_univ_two]; dsimp [obs]; ring
  have hM2 : sampleMeanSnd obs = 1 / γ := by
    rw [sampleMeanSnd_def, Fin.sum_univ_two]; dsimp [obs]; ring
  refine ⟨obs, fun i ↦ ?_, hM1, hM2, ?_⟩
  · fin_cases i <;> dsimp [obs] <;> constructor <;> linarith
  · rw [sampleCov_def, hM1, hM2, Fin.sum_univ_two]
    dsimp [obs, c, d]; field_simp [hα.ne', hγ.ne', (by linarith : (1 + τ : ℝ) ≠ 0)]; ring

/-- Erratum counterexample for the `τ = 0` / zero-covariance singularity of `expMMETau`
(`main.tex:1272, 1290`): whenever `sampleCov obs = 0` (including the constant positive sample
`![(1, 1), (1, 1)]` with `M₁ = M₂ = 1 > 0`), `expMMETau obs = -1 ≠ 0`. -/
theorem expMMETau_sampleCov_zero_counterexample :
    (∀ {n : ℕ} (obs : Fin n → ℝ × ℝ), sampleCov obs = 0 → expMMETau obs = -1) ∧
      let obs : Fin 2 → ℝ × ℝ := ![(1, 1), (1, 1)]
      (∀ i, 0 < (obs i).1 ∧ 0 < (obs i).2) ∧
        sampleMeanFst obs = 1 ∧ sampleMeanSnd obs = 1 ∧
        sampleVarFst obs = 0 ∧ sampleVarSnd obs = 0 ∧
        sampleCov obs = 0 ∧ expMMETau obs = -1 ∧ expMMETau obs ≠ 0 := by
  refine ⟨fun obs hcov ↦ by rw [expMMETau_def, hcov, div_zero, zero_add, div_one], ?_⟩
  dsimp only
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [sampleMeanFst_def, sampleMeanSnd_def, sampleVarFst_def, sampleVarSnd_def,
      sampleCov_def, expMMETau_def, Fin.sum_univ_two] <;>
    norm_num

/-- Repaired method-of-moments estimator for `τ`, returning `0` when `sampleCov obs = 0` and
`expMMETau obs` otherwise. -/
def expMMETauRepaired {n : ℕ} (obs : Fin n → ℝ × ℝ) : ℝ :=
  if sampleCov obs = 0 then 0 else expMMETau obs

theorem expMMETauRepaired_def {n : ℕ} (obs : Fin n → ℝ × ℝ) :
    expMMETauRepaired obs = if sampleCov obs = 0 then 0 else expMMETau obs := by rfl

@[simp, grind =]
theorem expMMETauRepaired_of_sampleCov_eq_zero {n : ℕ} {obs : Fin n → ℝ × ℝ}
    (hcov : sampleCov obs = 0) :
    expMMETauRepaired obs = 0 := by simp [expMMETauRepaired, hcov]

@[simp, grind =]
theorem expMMETauRepaired_of_sampleCov_ne_zero {n : ℕ} {obs : Fin n → ℝ × ℝ}
    (hcov : sampleCov obs ≠ 0) :
    expMMETauRepaired obs = expMMETau obs := by simp [expMMETauRepaired, hcov]

/-- Exact population-moment recovery across all `τ ≥ 0` (including `τ = 0`) using
`expMMETauRepaired`. -/
theorem expMME_recovery_all {n : ℕ} {obs : Fin n → ℝ × ℝ} {α γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (hM1 : sampleMeanFst obs = 1 / α) (hM2 : sampleMeanSnd obs = 1 / γ)
    (hCov : sampleCov obs = -τ / (α * γ * (1 + τ))) :
    expMMEAlpha obs = α ∧ expMMEGamma obs = γ ∧ expMMETauRepaired obs = τ := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · have hcov0 : sampleCov obs = 0 := by rw [hCov]; simp
    exact ⟨by rw [expMMEAlpha_def, hM1, one_div_one_div],
      by rw [expMMEGamma_def, hM2, one_div_one_div],
      expMMETauRepaired_of_sampleCov_eq_zero hcov0⟩
  · have hcov_ne : sampleCov obs ≠ 0 := by
      rw [hCov]; exact div_ne_zero (neg_ne_zero.mpr hτ_pos.ne') (by positivity)
    obtain ⟨ha, hg, ht⟩ := expMME_recovery hα hγ hτ_pos hM1 hM2 hCov
    exact ⟨ha, hg, by rw [expMMETauRepaired_of_sampleCov_ne_zero hcov_ne, ht]⟩

/-- Non-vacuity witness across the full closed parameter interval `τ ∈ [0, 1]`: for every
`0 < α`, `0 < γ`, and `τ ∈ [0, 1]`, there exists a two-point positive-quadrant sample realizing
`(1 / α, 1 / γ, -τ / (α * γ * (1 + τ)))`. -/
theorem exists_pos_sample_expMME_Icc {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    ∃ obs : Fin 2 → ℝ × ℝ,
      (∀ i, 0 < (obs i).1 ∧ 0 < (obs i).2) ∧
        sampleMeanFst obs = 1 / α ∧ sampleMeanSnd obs = 1 / γ ∧
        sampleCov obs = -τ / (α * γ * (1 + τ)) := by
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · let obs : Fin 2 → ℝ × ℝ := ![(1 / α, 1 / γ), (1 / α, 1 / γ)]
    have hM1 : sampleMeanFst obs = 1 / α := by
      rw [sampleMeanFst_def, Fin.sum_univ_two]; dsimp [obs]; ring
    have hM2 : sampleMeanSnd obs = 1 / γ := by
      rw [sampleMeanSnd_def, Fin.sum_univ_two]; dsimp [obs]; ring
    refine ⟨obs, fun i ↦ by fin_cases i <;> dsimp [obs] <;> exact ⟨by positivity, by positivity⟩,
      hM1, hM2, ?_⟩
    rw [sampleCov_def, hM1, hM2, Fin.sum_univ_two]; simp [obs]
  · exact exists_pos_sample_expMME hα hγ ⟨hτ_pos, hτ.2⟩

end Papers.arxiv_2511_15769
