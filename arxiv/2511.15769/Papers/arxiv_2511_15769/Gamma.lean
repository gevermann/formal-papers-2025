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

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2511_15769.DependenceSimulation
public import Papers.arxiv_2511_15769.HazardBounds
public import Papers.arxiv_2511_15769.JointMeasure
public import TauCeti.Probability.Distributions.Gamma.Cdf

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Gamma Accelerated Failure Conditionals Model

This module formalizes Section 7, Appendix A.6, and Theorem 6 of
`arXiv:2511.15769v1` for the bivariate Gamma model with accelerated failure conditionals under
standard Lean axioms:

- Gamma survival `Γ(lam, α * x) / Γ(lam) = 1 - γ*(lam, α * x) / Γ(lam)`, density
  `α ^ lam / Γ(lam) * x ^ (lam - 1) * exp (-α * x)`, and extreme-bound acceleration
  `β(x) = γ * (Γ(lam) / Γ(lam, α * τ * x)) ^ (1 / ν)`.
- Scale-score derivative `[t f₁(t)]' = t ^ (ν - 1) * (ν - t) * exp (-t) / Γ(ν)` and sharp bounds
  `inf_{0 < t < ν} S(t) = 1 / ν` (`c* = 1 / ν`) and `sup_{t > ν} S(t) = 0`, together with the
  exact ODE `β'(x) = (1 / ν) * (α ^ lam / Γ(lam, α * x) * x ^ (lam - 1) * exp (-α * x)) * β(x)`
  and a counterexample for the omitted `β(x)` factor in `main.tex:596`.
- Theorem 6: strict monotonicity of the Gamma scaled hazard
  `ϕ(x) = x * (α * (α * x) ^ (lam - 1) * exp (-α * x) / Γ(lam, α * x))` on `(0, ∞)` and the
  admissibility characterization `0 ≤ r(x, τ) ≤ 1 ↔ τ ∈ [0, 1]`.
- Appendix A.6 joint density `gammaJointDensity`, strict positivity on `(0, ∞)²` for
  `τ ∈ [0, 1]`, sample log-likelihood `gammaLogLikelihood`, and bivariate probability measure
  `gammaJointMeasure` with `ProbabilityTheory.gammaMeasure` marginals, marginal means and
  variances, negative quadrant dependence, nonpositive covariance, and independence at `τ = 0`.
- Non-increasing density counterexample for `main.tex:147-149`: `gammaDensity 1 (1 / 2)` is
  strictly decreasing with negative derivative on `(0, ∞)` yet achieves `c* = 2`, strictly
  positive `gammaJointDensity 1 1 (1 / 2) 1 1` on `(0, ∞)²`, and `β'(x) = 2 h₀(x) β(x)`.

## Main declarations

* `Papers.arxiv_2511_15769.gammaSurvival`, `Papers.arxiv_2511_15769.gammaDensity`,
  `Papers.arxiv_2511_15769.gammaAccel`, `Papers.arxiv_2511_15769.isSmoothLifetimePair_gamma`
* `Papers.arxiv_2511_15769.gammaSurvival_eq_one_sub_lower`,
  `Papers.arxiv_2511_15769.gamma_jointSurvival_formula`,
  `Papers.arxiv_2511_15769.deriv_mul_gammaDensity_one`,
  `Papers.arxiv_2511_15769.afcScaleScore_gammaDensity_one`,
  `Papers.arxiv_2511_15769.sInf_afcScaleScore_gammaDensity_one_Ioo`,
  `Papers.arxiv_2511_15769.sSup_afcScaleScore_gammaDensity_one_Ioi`,
  `Papers.arxiv_2511_15769.hasDerivAt_gammaAccel_one`,
  `Papers.arxiv_2511_15769.gamma_printed_ode_missing_beta_counterexample`
* `Papers.arxiv_2511_15769.strictMonoOn_scaledHazard_gamma`,
  `Papers.arxiv_2511_15769.gamma_hazardRatio_bounds_iff`
* `Papers.arxiv_2511_15769.gammaJointDensity`, `Papers.arxiv_2511_15769.gammaLogLikelihood`,
  `Papers.arxiv_2511_15769.gammaJointMeasure`,
  `Papers.arxiv_2511_15769.afcJointDensity_gamma_eq`,
  `Papers.arxiv_2511_15769.gammaJointDensity_pos`,
  `Papers.arxiv_2511_15769.sum_log_gammaJointDensity_eq_gammaLogLikelihood`
* `Papers.arxiv_2511_15769.isProbabilityMeasure_gammaJointMeasure`,
  `Papers.arxiv_2511_15769.jointSurvival_gammaJointMeasure`,
  `Papers.arxiv_2511_15769.hasAcceleratedFailureConditionals_gammaJointMeasure`,
  `Papers.arxiv_2511_15769.fst_gammaJointMeasure_eq`,
  `Papers.arxiv_2511_15769.snd_gammaJointMeasure_eq`,
  `Papers.arxiv_2511_15769.integral_fst_gammaJointMeasure`,
  `Papers.arxiv_2511_15769.integral_snd_gammaJointMeasure`,
  `Papers.arxiv_2511_15769.variance_fst_gammaJointMeasure`,
  `Papers.arxiv_2511_15769.variance_snd_gammaJointMeasure`,
  `Papers.arxiv_2511_15769.isNegQuadrantDepFun_gammaJointMeasure`,
  `Papers.arxiv_2511_15769.covariance_gammaJointMeasure_nonpos`,
  `Papers.arxiv_2511_15769.indepFun_gammaJointMeasure_zero`
* `Papers.arxiv_2511_15769.gammaDensity_one_half_deriv_neg`,
  `Papers.arxiv_2511_15769.gamma_half_deriv_neg_exceeds_one_mul_hazard`

## Source correspondence

Source file: `main.tex` (`arXiv:2511.15769v1`):
* Non-increasing density remark (`main.tex:147-149`):
  `gammaDensity_one_half_deriv_neg`, `gamma_half_deriv_neg_exceeds_one_mul_hazard`.
* Section 7 (`main.tex:577-601`) and `\label{eq: Gamma joint survival}`:
  `gammaSurvival`, `gammaSurvival_eq_one_sub_lower`, `gammaDensity`, `gammaAccel`,
  `gammaAccel_eq_afcAccel`, `isSmoothLifetimePair_gamma`, `gamma_jointSurvival_formula`,
  `deriv_mul_gammaDensity_one`, `deriv_mul_gammaDensity_one_sign`,
  `afcScaleScore_gammaDensity_one`, `strictMonoOn_afcScaleScore_gammaDensity_one_Ioo`,
  `strictMonoOn_afcScaleScore_gammaDensity_one_Ioi`,
  `sInf_afcScaleScore_gammaDensity_one_Ioo`, `sSup_afcScaleScore_gammaDensity_one_Ioi`,
  `hasDerivAt_gammaAccel_one`.
* Theorem 6 (`\label{thm: gamma}`, `main.tex:1413-1464`):
  `strictMonoOn_scaledHazard_gamma`, `gamma_hazardRatio_bounds_iff`.
* Appendix A.6 (`main.tex:1213-1269`):
  `gammaJointDensity`, `afcJointDensity_gamma_eq`, `gammaJointDensity_pos`,
  `gammaLogLikelihood`, `sum_log_gammaJointDensity_eq_gammaLogLikelihood`,
  `gammaJointMeasure`, `isProbabilityMeasure_gammaJointMeasure`,
  `jointSurvival_gammaJointMeasure`, `hasAcceleratedFailureConditionals_gammaJointMeasure`,
  `fst_gammaJointMeasure_eq`, `hasLaw_fst_gammaJointMeasure`, `snd_gammaJointMeasure_eq`,
  `hasLaw_snd_gammaJointMeasure`, `integral_fst_gammaJointMeasure`,
  `integral_snd_gammaJointMeasure`, `variance_fst_gammaJointMeasure`,
  `variance_snd_gammaJointMeasure`, `isNegQuadrantDepFun_gammaJointMeasure`,
  `covariance_gammaJointMeasure_nonpos`, `indepFun_gammaJointMeasure_zero`.

## Formalization Notes

* In `main.tex:147-149`, the remark on non-increasing densities ($f_1'(t) \le 0$) claims that
  $S(t) \ge 1$ for $t \ge 0$ and hence $\beta'(x) \le h_0(x)\,\beta(x)$ is necessary. Theorem
  `gammaDensity_one_half_deriv_neg` proves that `gammaDensity 1 (1 / 2)` has strictly negative
  derivative and is strictly decreasing on `(0, ∞)`, and
  `gamma_half_deriv_neg_exceeds_one_mul_hazard` proves that with unit-exponential baseline
  `(gammaSurvival 1 1, gammaDensity 1 1)`, it gives `c* = 2`, strictly positive
  `gammaJointDensity 1 1 (1 / 2) 1 1` on `(0, ∞)²`, and `β'(x) = 2 h₀(x) β(x) > h₀(x) β(x)` for
  all `x > 0`.
* In `main.tex:596`, the upper-bound differential equation for the acceleration function is printed
  as $\beta'(x) = \frac{1}{\nu}\frac{\alpha^\lambda}{\Gamma(\lambda, \alpha x)}x^{\lambda - 1}
  e^{-\alpha x}$ (omitting the factor $\beta(x)$ present on `main.tex:594`). Theorem
  `hasDerivAt_gammaAccel_one` proves the exact derivative carrying the factor $\beta(x)$, and
  `gamma_printed_ode_missing_beta_counterexample` verifies that at
  $(\alpha, \lambda, \gamma, \nu, x) = (1, 1, 2, 1, 1)$, $\beta'(1) = 2 e \neq 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_15769

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Gamma model primitives, acceleration, and lifetime smoothness -/

/-- Gamma survival function `Γ(lam, α * x) / Γ(lam)` on `[0, ∞)` and `1` on `(-∞, 0)`. -/
def gammaSurvival (α lam x : ℝ) : ℝ :=
  if 0 ≤ x then Real.upperIncompleteGamma lam (α * x) / Real.Gamma lam else 1

theorem gammaSurvival_def (α lam x : ℝ) :
    gammaSurvival α lam x =
      if 0 ≤ x then Real.upperIncompleteGamma lam (α * x) / Real.Gamma lam else 1 := by
  rfl

@[simp, grind =]
theorem gammaSurvival_of_nonneg (α lam : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    gammaSurvival α lam x = Real.upperIncompleteGamma lam (α * x) / Real.Gamma lam := by
  simp [gammaSurvival, hx]

@[simp, grind =]
theorem gammaSurvival_of_neg (α lam : ℝ) {x : ℝ} (hx : x < 0) :
    gammaSurvival α lam x = 1 := by
  simp [gammaSurvival, not_le.mpr hx]

theorem gammaSurvival_zero (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    gammaSurvival α lam 0 = 1 := by
  rw [gammaSurvival_of_nonneg α lam le_rfl, mul_zero, Real.upperIncompleteGamma_zero_right hlam,
    div_self (Real.Gamma_pos_of_pos hlam).ne']

/-- Complement identity `1 - γ*(lam, α * x) / Γ(lam) = gammaSurvival α lam x` (`main.tex:580`). -/
theorem gammaSurvival_eq_one_sub_lower (α : ℝ) {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) :
    1 - TauCeti.lowerIncompleteGamma lam (α * x) / Real.Gamma lam = gammaSurvival α lam x := by
  rw [gammaSurvival_of_nonneg α lam hx, Real.upperIncompleteGamma_eq_gamma_sub hlam (α * x),
    sub_div, div_self (Real.Gamma_pos_of_pos hlam).ne']

/-- Strict positivity of `gammaSurvival α lam x` for `lam > 0` and all `α, x : ℝ`. -/
theorem gammaSurvival_pos (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    0 < gammaSurvival α lam x := by
  by_cases hx : 0 ≤ x
  · rw [gammaSurvival_of_nonneg α lam hx]
    exact div_pos (Real.upperIncompleteGamma_pos hlam (α * x)) (Real.Gamma_pos_of_pos hlam)
  · rw [gammaSurvival_of_neg α lam (not_le.mp hx)]
    exact zero_lt_one

/-- Gamma probability density `α ^ lam / Γ(lam) * x ^ (lam - 1) * exp (-α * x)` on `(0, ∞)` and
`0` on `(-∞, 0]`. -/
def gammaDensity (α lam x : ℝ) : ℝ :=
  if 0 < x then α ^ lam / Real.Gamma lam * x ^ (lam - 1) * Real.exp (-α * x) else 0

theorem gammaDensity_def (α lam x : ℝ) :
    gammaDensity α lam x =
      if 0 < x then α ^ lam / Real.Gamma lam * x ^ (lam - 1) * Real.exp (-α * x) else 0 := by
  rfl

@[simp, grind =]
theorem gammaDensity_of_pos (α lam : ℝ) {x : ℝ} (hx : 0 < x) :
    gammaDensity α lam x = α ^ lam / Real.Gamma lam * x ^ (lam - 1) * Real.exp (-α * x) := by
  simp [gammaDensity, hx]

@[simp, grind =]
theorem gammaDensity_of_nonpos (α lam : ℝ) {x : ℝ} (hx : x ≤ 0) :
    gammaDensity α lam x = 0 := by
  simp [gammaDensity, not_lt.mpr hx]

/-- Strict positivity of `gammaDensity α lam x` on `(0, ∞)` for `α, lam > 0`. -/
theorem gammaDensity_pos {α lam x : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hx : 0 < x) :
    0 < gammaDensity α lam x := by
  rw [gammaDensity_of_pos α lam hx]
  have hG : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  positivity

/-- Gamma extreme-bound acceleration `γ * (Γ(lam) / Γ(lam, α * τ * x)) ^ (1 / ν)` on `[0, ∞)` and
`γ` on `(-∞, 0)`. -/
def gammaAccel (α lam γ ν τ x : ℝ) : ℝ :=
  if 0 ≤ x then γ * (Real.Gamma lam / Real.upperIncompleteGamma lam (α * τ * x)) ^ (1 / ν) else γ

theorem gammaAccel_def (α lam γ ν τ x : ℝ) :
    gammaAccel α lam γ ν τ x =
      if 0 ≤ x then
        γ * (Real.Gamma lam / Real.upperIncompleteGamma lam (α * τ * x)) ^ (1 / ν)
      else γ := by
  rfl

@[simp, grind =]
theorem gammaAccel_of_nonneg (α lam γ ν τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    gammaAccel α lam γ ν τ x =
      γ * (Real.Gamma lam / Real.upperIncompleteGamma lam (α * τ * x)) ^ (1 / ν) := by
  simp [gammaAccel, hx]

@[simp, grind =]
theorem gammaAccel_of_neg (α lam γ ν τ : ℝ) {x : ℝ} (hx : x < 0) :
    gammaAccel α lam γ ν τ x = γ := by
  simp [gammaAccel, not_le.mpr hx]

theorem gammaAccel_zero (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (γ ν τ : ℝ) :
    gammaAccel α lam γ ν τ 0 = γ := by
  rw [gammaAccel_of_nonneg α lam γ ν τ le_rfl, mul_zero,
    Real.upperIncompleteGamma_zero_right hlam, div_self (Real.Gamma_pos_of_pos hlam).ne',
    Real.one_rpow, mul_one]

/-- Derivative function of `gammaAccel α lam γ ν τ` on `(0, ∞)` for `τ ≥ 0`. -/
def gammaAccelDeriv (α lam γ ν τ x : ℝ) : ℝ :=
  (1 / ν) * τ *
    (gammaDensity α lam (τ * x) / gammaSurvival α lam (τ * x)) *
    gammaAccel α lam γ ν τ x

theorem gammaAccelDeriv_def (α lam γ ν τ x : ℝ) :
    gammaAccelDeriv α lam γ ν τ x =
      (1 / ν) * τ *
        (gammaDensity α lam (τ * x) / gammaSurvival α lam (τ * x)) *
        gammaAccel α lam γ ν τ x := by
  rfl

/-- Agreement of `gammaAccel` with `afcAccel` at `c* = 1 / ν` for `lam > 0` and `τ ≥ 0`. -/
theorem gammaAccel_eq_afcAccel (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (γ ν : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (x : ℝ) :
    gammaAccel α lam γ ν τ x = afcAccel γ (1 / ν) (gammaSurvival α lam) τ x := by
  by_cases hx : 0 ≤ x
  · have hG : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
    have hU : 0 < Real.upperIncompleteGamma lam (α * τ * x) :=
      Real.upperIncompleteGamma_pos hlam (α * τ * x)
    rw [gammaAccel_of_nonneg α lam γ ν τ hx,
      afcAccel_of_nonneg γ (1 / ν) (gammaSurvival α lam) τ hx,
      gammaSurvival_of_nonneg α lam (mul_nonneg hτ hx),
      show α * (τ * x) = α * τ * x by ring,
      Real.div_rpow hU.le hG.le, Real.div_rpow hG.le hU.le]
    field_simp [(Real.rpow_pos_of_pos hU (1 / ν)).ne', (Real.rpow_pos_of_pos hG (1 / ν)).ne']
  · rw [gammaAccel_of_neg α lam γ ν τ (not_le.mp hx),
      afcAccel_of_neg γ (1 / ν) (gammaSurvival α lam) τ (not_le.mp hx)]

private lemma mul_rpow_sub_one_gamma {u : ℝ} (hu : 0 < u) (s : ℝ) :
    u * u ^ (s - 1) = u ^ s :=
  calc u * u ^ (s - 1) = u ^ (1 : ℝ) * u ^ (s - 1) := by rw [Real.rpow_one]
    _ = u ^ (1 + (s - 1)) := (Real.rpow_add hu 1 (s - 1)).symm
    _ = u ^ s := by ring_nf

/-- Closed-form joint survival identity `\label{eq: Gamma joint survival}` (`main.tex:588`). -/
theorem gamma_jointSurvival_formula (α : ℝ) {lam : ℝ} (hlam : 0 < lam) {γ : ℝ} (hγ : 0 ≤ γ)
    (ν τ : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gammaSurvival α lam x * gammaSurvival 1 ν (gammaAccel α lam γ ν τ x * y) =
      Real.upperIncompleteGamma lam (α * x) *
        Real.upperIncompleteGamma ν (gammaAccel α lam γ ν τ x * y) /
        (Real.Gamma lam * Real.Gamma ν) := by
  have hG : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hU : 0 < Real.upperIncompleteGamma lam (α * τ * x) :=
    Real.upperIncompleteGamma_pos hlam (α * τ * x)
  have hβ_nn : 0 ≤ gammaAccel α lam γ ν τ x := by
    rw [gammaAccel_of_nonneg α lam γ ν τ hx]
    exact mul_nonneg hγ (Real.rpow_nonneg (div_pos hG hU).le _)
  rw [gammaSurvival_of_nonneg α lam hx, gammaSurvival_of_nonneg 1 ν (mul_nonneg hβ_nn hy),
    one_mul, div_mul_div_comm]

/-- For `α, lam > 0`, `(gammaSurvival α lam, gammaDensity α lam)` is a smooth lifetime pair. -/
theorem isSmoothLifetimePair_gamma {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    IsSmoothLifetimePair (gammaSurvival α lam) (gammaDensity α lam) := by
  rw [isSmoothLifetimePair_iff]
  refine ⟨gammaSurvival_zero α hlam, ?_, ?_, ?_, fun x hx ↦ gammaDensity_pos hα hlam hx,
    Measurable.ite measurableSet_Ioi
      ((measurable_const.mul (measurable_id.pow_const _)).mul
        ((measurable_const.mul measurable_id).exp)) measurable_const⟩
  · have hc : ContinuousWithinAt
        (fun x : ℝ ↦ Real.upperIncompleteGamma lam (α * x) / Real.Gamma lam) (Ici 0) 0 :=
      ((Real.continuous_upperIncompleteGamma hlam).comp
        (continuous_const.mul continuous_id)).continuousWithinAt.div_const _
    exact hc.congr (fun x hx ↦ gammaSurvival_of_nonneg α lam hx)
      (gammaSurvival_of_nonneg α lam le_rfl)
  · have hmul : Tendsto (fun x : ℝ ↦ α * x) atTop atTop :=
      Tendsto.const_mul_atTop hα tendsto_id
    have hlim :=
      ((Real.tendsto_upperIncompleteGamma_atTop lam).comp hmul).div_const (Real.Gamma lam)
    rw [zero_div] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (gammaSurvival_of_nonneg α lam hx).symm
  · intro x hx
    have hax : 0 < α * x := mul_pos hα hx
    have hlin : HasDerivAt (fun u : ℝ ↦ α * u) α x := by
      simpa using (hasDerivAt_id' x).const_mul α
    have hd_up : HasDerivAt (fun u : ℝ ↦ Real.upperIncompleteGamma lam (α * u))
        (-((α * x) ^ (lam - 1) * Real.exp (-(α * x))) * α) x :=
      (Real.hasDerivAt_upperIncompleteGamma lam hax).comp x hlin
    have hd := hd_up.div_const (Real.Gamma lam)
    have heq : (fun u : ℝ ↦ Real.upperIncompleteGamma lam (α * u) / Real.Gamma lam) =ᶠ[𝓝 x]
        gammaSurvival α lam := by
      filter_upwards [Ioi_mem_nhds hx] with u hu
      exact (gammaSurvival_of_nonneg α lam (mem_Ioi.mp hu).le).symm
    refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    rw [gammaDensity_of_pos α lam hx, Real.mul_rpow hα.le hx.le,
      show -α * x = -(α * x) by ring, ← mul_rpow_sub_one_gamma hα lam]
    ring

/-! ### Scale-score bounds, exact acceleration ODE, and `main.tex:596` erratum counterexample -/

/-- Derivative `[t f₁(t)]' = t ^ (ν - 1) * (ν - t) * exp (-t) / Γ(ν)` for unit-rate Gamma density
`f₁ = gammaDensity 1 ν` on `(0, ∞)` (`main.tex:592`). -/
theorem deriv_mul_gammaDensity_one {ν t : ℝ} (ht : 0 < t) :
    deriv (fun u : ℝ ↦ u * gammaDensity 1 ν u) t =
      t ^ (ν - 1) * (ν - t) * Real.exp (-t) / Real.Gamma ν := by
  have heq : (fun u : ℝ ↦ u * gammaDensity 1 ν u) =ᶠ[𝓝 t]
      fun u : ℝ ↦ (u ^ ν * Real.exp (-u)) / Real.Gamma ν := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hu' : 0 < u := mem_Ioi.mp hu
    rw [gammaDensity_of_pos 1 ν hu', Real.one_rpow, neg_one_mul, ← mul_rpow_sub_one_gamma hu' ν]
    ring
  have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ ν) (ν * t ^ (ν - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hd := ((hd_pow.mul hd_exp).div_const (Real.Gamma ν)).congr_of_eventuallyEq heq
  rw [hd.deriv, ← mul_rpow_sub_one_gamma ht ν]
  ring

/-- Sign of `[t f₁(t)]'` across `t = ν` for `f₁ = gammaDensity 1 ν`. -/
theorem deriv_mul_gammaDensity_one_sign {ν : ℝ} (hν : 0 < ν) :
    (∀ t ∈ Ioo 0 ν, 0 < deriv (fun u : ℝ ↦ u * gammaDensity 1 ν u) t) ∧
      deriv (fun u : ℝ ↦ u * gammaDensity 1 ν u) ν = 0 ∧
      (∀ t > ν, deriv (fun u : ℝ ↦ u * gammaDensity 1 ν u) t < 0) := by
  have hG : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  refine ⟨fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · rw [deriv_mul_gammaDensity_one ht.1]
    have hsub : 0 < ν - t := sub_pos.mpr ht.2
    have hpow : 0 < t ^ (ν - 1) := Real.rpow_pos_of_pos ht.1 _
    positivity
  · rw [deriv_mul_gammaDensity_one hν, sub_self, mul_zero, zero_mul, zero_div]
  · have ht0 : 0 < t := hν.trans ht
    rw [deriv_mul_gammaDensity_one ht0]
    have hsub : ν - t < 0 := sub_neg.mpr ht
    have hpow : 0 < t ^ (ν - 1) := Real.rpow_pos_of_pos ht0 _
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpow hsub) (Real.exp_pos _)) hG

/-- Closed-form scale-score `S(t) = 1 / (ν - t)` for `gammaDensity 1 ν` away from `t = ν`
(`main.tex:592`). -/
theorem afcScaleScore_gammaDensity_one {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (htν : t ≠ ν) :
    afcScaleScore (gammaDensity 1 ν) t = 1 / (ν - t) := by
  rw [afcScaleScore_apply, gammaDensity_of_pos 1 ν ht, deriv_mul_gammaDensity_one ht,
    Real.one_rpow, neg_one_mul]
  have hG : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
  have hp : t ^ (ν - 1) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have he : Real.exp (-t) ≠ 0 := Real.exp_ne_zero _
  have hsub : ν - t ≠ 0 := sub_ne_zero.mpr htν.symm
  field_simp [hG, hp, he, hsub]

/-- Strict monotonicity of `afcScaleScore (gammaDensity 1 ν)` on `(0, ν)`. -/
theorem strictMonoOn_afcScaleScore_gammaDensity_one_Ioo {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (afcScaleScore (gammaDensity 1 ν)) (Ioo 0 ν) := fun a ha b hb hab ↦ by
  rw [afcScaleScore_gammaDensity_one hν ha.1 ha.2.ne,
    afcScaleScore_gammaDensity_one hν hb.1 hb.2.ne]
  exact one_div_lt_one_div_of_lt (by linarith [hb.2]) (by linarith)

/-- Strict monotonicity of `afcScaleScore (gammaDensity 1 ν)` on `(ν, ∞)`. -/
theorem strictMonoOn_afcScaleScore_gammaDensity_one_Ioi {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (afcScaleScore (gammaDensity 1 ν)) (Ioi ν) := fun a ha b hb hab ↦ by
  rw [afcScaleScore_gammaDensity_one hν (hν.trans ha) (ne_of_gt ha),
    afcScaleScore_gammaDensity_one hν (hν.trans hb) (ne_of_gt hb)]
  have hlt : 1 / (b - ν) < 1 / (a - ν) :=
    one_div_lt_one_div_of_lt (by linarith [mem_Ioi.mp ha]) (by linarith)
  rw [← neg_sub a ν, div_neg, ← neg_sub b ν, div_neg]
  exact neg_lt_neg hlt

/-- Right-hand limit `lim_{t → 0⁺} S(t) = 1 / ν` for `f₁ = gammaDensity 1 ν`. -/
theorem tendsto_afcScaleScore_gammaDensity_one_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (afcScaleScore (gammaDensity 1 ν)) (𝓝[>] 0) (𝓝 (1 / ν)) := by
  have hc : ContinuousAt (fun t : ℝ ↦ 1 / (ν - t)) 0 :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by linarith)
  have hlim : Tendsto (fun t : ℝ ↦ 1 / (ν - t)) (𝓝[>] 0) (𝓝 (1 / ν)) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hν] with t ht
  exact (afcScaleScore_gammaDensity_one hν ht.1 ht.2.ne).symm

/-- Exact lower scale-score bound `inf_{0 < t < ν} S(t) = 1 / ν` (`c* = 1 / ν`). -/
theorem sInf_afcScaleScore_gammaDensity_one_Ioo {ν : ℝ} (hν : 0 < ν) :
    sInf (afcScaleScore (gammaDensity 1 ν) '' Ioo 0 ν) = 1 / ν := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ⟨_, ⟨ν / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    rw [afcScaleScore_gammaDensity_one hν ht.1 ht.2.ne]
    exact one_div_le_one_div_of_le (by linarith [ht.2]) (by linarith [ht.1])
  · intro w hw
    have hw_pos : 0 < w := (one_div_pos.mpr hν).trans hw
    have hwnu : 1 < w * ν := (div_lt_iff₀ hν).mp hw
    let t := (w * ν - 1) / (2 * w)
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    have ht_lt : t < ν := by
      dsimp [t]; rw [div_lt_iff₀ (by linarith)]; linarith
    refine ⟨_, ⟨t, ⟨ht_pos, ht_lt⟩, rfl⟩, ?_⟩
    rw [afcScaleScore_gammaDensity_one hν ht_pos ht_lt.ne]
    have hsub : ν - t = (w * ν + 1) / (2 * w) := by
      dsimp [t]; field_simp [hw_pos.ne']; ring
    rw [hsub, one_div_div, div_lt_iff₀ (by linarith)]
    nlinarith

/-- Asymptotic limit `lim_{t → ∞} S(t) = 0` for `f₁ = gammaDensity 1 ν`. -/
theorem tendsto_afcScaleScore_gammaDensity_one_atTop {ν : ℝ} (hν : 0 < ν) :
    Tendsto (afcScaleScore (gammaDensity 1 ν)) atTop (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ ↦ t - ν) atTop atTop :=
    tendsto_id.atTop_add (tendsto_const_nhds (x := -ν))
  have hlim : Tendsto (fun t : ℝ ↦ -((t - ν)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hsub).neg
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop ν] with t ht
  rw [afcScaleScore_gammaDensity_one hν (hν.trans ht) (ne_of_gt ht), one_div, ← neg_sub t ν,
    inv_neg]

/-- Exact upper scale-score bound `sup_{t > ν} S(t) = 0`. -/
theorem sSup_afcScaleScore_gammaDensity_one_Ioi {ν : ℝ} (hν : 0 < ν) :
    sSup (afcScaleScore (gammaDensity 1 ν) '' Ioi ν) = 0 := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨_, ⟨ν + 1, mem_Ioi.mpr (by linarith), rfl⟩⟩ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    rw [afcScaleScore_gammaDensity_one hν (hν.trans ht) (ne_of_gt ht)]
    exact div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith [mem_Ioi.mp ht])
  · intro w hw
    let t := ν - 2 / w
    have hpos : 0 < -2 / w := div_pos_of_neg_of_neg (by norm_num) hw
    have ht : ν < t := by dsimp [t]; linarith [neg_div w 2]
    refine ⟨_, ⟨t, mem_Ioi.mpr ht, rfl⟩, ?_⟩
    rw [afcScaleScore_gammaDensity_one hν (hν.trans ht) (ne_of_gt ht)]
    have hsub : ν - t = 2 / w := by dsimp [t]; ring
    rw [hsub, one_div_div]; linarith

/-- Exact derivative of `gammaAccel α lam γ ν 1` at `x > 0`, carrying the factor `β(x)` on the
right-hand side (`main.tex:594, 596`). -/
theorem hasDerivAt_gammaAccel_one {α lam γ ν x : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hx : 0 < x) :
    HasDerivAt (gammaAccel α lam γ ν 1)
      ((1 / ν) *
        (α ^ lam / Real.upperIncompleteGamma lam (α * x) * x ^ (lam - 1) * Real.exp (-α * x)) *
        gammaAccel α lam γ ν 1 x) x ∧
      deriv (gammaAccel α lam γ ν 1) x =
        (1 / ν) *
          (α ^ lam / Real.upperIncompleteGamma lam (α * x) * x ^ (lam - 1) * Real.exp (-α * x)) *
          gammaAccel α lam γ ν 1 x := by
  have hd_afc := hasDerivAt_afcAccel_pos γ (1 / ν) (S₀ := gammaSurvival α lam)
    (f₀ := gammaDensity α lam) hx zero_lt_one (gammaSurvival_pos α hlam (1 * x))
    ((isSmoothLifetimePair_iff.mp (isSmoothLifetimePair_gamma hα hlam)).2.2.2.1
      (1 * x) (by linarith))
  rw [← funext (gammaAccel_eq_afcAccel α hlam γ ν zero_le_one)] at hd_afc
  have hrew : (1 / ν) * 1 * (gammaDensity α lam (1 * x) / gammaSurvival α lam (1 * x)) *
      gammaAccel α lam γ ν 1 x =
      (1 / ν) *
        (α ^ lam / Real.upperIncompleteGamma lam (α * x) * x ^ (lam - 1) * Real.exp (-α * x)) *
        gammaAccel α lam γ ν 1 x := by
    rw [mul_one, one_mul, gammaDensity_of_pos α lam hx, gammaSurvival_of_nonneg α lam hx.le]
    have hG : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
    have hU : Real.upperIncompleteGamma lam (α * x) ≠ 0 :=
      (Real.upperIncompleteGamma_pos hlam (α * x)).ne'
    field_simp [hG, hU]
  have hd := hd_afc.congr_deriv hrew
  exact ⟨hd, hd.deriv⟩

/-- Erratum counterexample for `main.tex:596`: at `(α, lam, γ, ν, x) = (1, 1, 2, 1, 1)`,
`deriv (gammaAccel 1 1 2 1 1) 1 = 2 * exp 1`, whereas the printed RHS omitting `β(x)` equals `1`.
-/
theorem gamma_printed_ode_missing_beta_counterexample :
    deriv (gammaAccel 1 1 2 1 1) 1 = 2 * Real.exp 1 ∧
      (1 / (1 : ℝ)) * ((1 : ℝ) ^ (1 : ℝ) / Real.upperIncompleteGamma 1 (1 * 1) *
        (1 : ℝ) ^ ((1 : ℝ) - 1) * Real.exp (-1 * 1)) = 1 ∧
      deriv (gammaAccel 1 1 2 1 1) 1 ≠
        (1 / (1 : ℝ)) * ((1 : ℝ) ^ (1 : ℝ) / Real.upperIncompleteGamma 1 (1 * 1) *
          (1 : ℝ) ^ ((1 : ℝ) - 1) * Real.exp (-1 * 1)) := by
  have hd := (hasDerivAt_gammaAccel_one (γ := 2) (ν := 1) zero_lt_one zero_lt_one zero_lt_one).2
  have hval : deriv (gammaAccel 1 1 2 1 1) 1 = 2 * Real.exp 1 := by
    rw [hd, gammaAccel_of_nonneg 1 1 2 1 1 zero_le_one]
    simp only [one_mul, mul_one, one_div_one, sub_self, Real.rpow_zero, Real.rpow_one,
      Real.Gamma_one, Real.upperIncompleteGamma_one_left zero_le_one]
    rw [div_mul_cancel₀ 1 (Real.exp_ne_zero (-1 : ℝ)), one_mul, one_div, ← Real.exp_neg, neg_neg]
  have hprint : (1 / (1 : ℝ)) * ((1 : ℝ) ^ (1 : ℝ) / Real.upperIncompleteGamma 1 (1 * 1) *
      (1 : ℝ) ^ ((1 : ℝ) - 1) * Real.exp (-1 * 1)) = 1 := by
    simp only [one_div_one, one_mul, mul_one, Real.one_rpow, sub_self, Real.rpow_zero,
      Real.upperIncompleteGamma_one_left zero_le_one]
    exact div_mul_cancel₀ 1 (Real.exp_ne_zero (-1 : ℝ))
  refine ⟨hval, hprint, ?_⟩
  rw [hval, hprint]
  have he : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  linarith

/-! ### Theorem 6 and hazard-ratio admissibility -/

private lemma upperIncompleteGamma_add_one_sub_mul_pos {lam z : ℝ} (hlam : 0 < lam) (hz : 0 < z) :
    0 < Real.upperIncompleteGamma (lam + 1) z - z * Real.upperIncompleteGamma lam z := by
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (lam + 1 - 1) * Real.exp (-t)) (Ioi z) :=
    Real.integrableOn_rpow_mul_exp_neg_Ioi hz
  have hint0 : IntegrableOn (fun t : ℝ ↦ z * (t ^ (lam - 1) * Real.exp (-t))) (Ioi z) :=
    (Real.integrableOn_rpow_mul_exp_neg_Ioi hz).const_mul z
  rw [Real.upperIncompleteGamma_eq_integral hz.le, Real.upperIncompleteGamma_eq_integral hz.le,
    ← integral_const_mul, ← integral_sub hint1 hint0]
  have hcongr : EqOn
      (fun t : ℝ ↦ t ^ (lam + 1 - 1) * Real.exp (-t) - z * (t ^ (lam - 1) * Real.exp (-t)))
      (fun t : ℝ ↦ (t - z) * t ^ (lam - 1) * Real.exp (-t)) (Ioi z) := fun t ht ↦ by
    have ht_pos : 0 < t := hz.trans ht
    dsimp only
    rw [add_sub_cancel_right, ← mul_rpow_sub_one_gamma ht_pos lam]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint_diff : IntegrableOn (fun t : ℝ ↦ (t - z) * t ^ (lam - 1) * Real.exp (-t)) (Ioi z) :=
    (hint1.sub hint0).congr_fun hcongr measurableSet_Ioi
  have hnn : ∀ᵐ t ∂volume.restrict (Ioi z),
      0 ≤ (t - z) * t ^ (lam - 1) * Real.exp (-t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htz : 0 ≤ t - z := sub_nonneg.mpr (mem_Ioi.mp ht).le
    have htp : 0 ≤ t ^ (lam - 1) := Real.rpow_nonneg (hz.trans ht).le _
    positivity
  have hsub_set : Ioi (z + 1) ⊆ Ioi z := Ioi_subset_Ioi (by linarith)
  have hle1 : ∫ t in Ioi (z + 1), (t - z) * t ^ (lam - 1) * Real.exp (-t) ≤
      ∫ t in Ioi z, (t - z) * t ^ (lam - 1) * Real.exp (-t) :=
    setIntegral_mono_set hint_diff hnn hsub_set.eventuallySubset
  have hle2 : Real.upperIncompleteGamma lam (z + 1) ≤
      ∫ t in Ioi (z + 1), (t - z) * t ^ (lam - 1) * Real.exp (-t) := by
    rw [Real.upperIncompleteGamma_eq_integral (by linarith : 0 ≤ z + 1)]
    refine setIntegral_mono_on (Real.integrableOn_rpow_mul_exp_neg_Ioi (by linarith))
      (hint_diff.mono_set hsub_set) measurableSet_Ioi fun t ht ↦ ?_
    have htz : 1 ≤ t - z := by linarith [mem_Ioi.mp ht]
    have hker : 0 ≤ t ^ (lam - 1) * Real.exp (-t) :=
      mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _) (Real.exp_nonneg _)
    calc t ^ (lam - 1) * Real.exp (-t)
        = 1 * (t ^ (lam - 1) * Real.exp (-t)) := (one_mul _).symm
      _ ≤ (t - z) * (t ^ (lam - 1) * Real.exp (-t)) := mul_le_mul_of_nonneg_right htz hker
      _ = (t - z) * t ^ (lam - 1) * Real.exp (-t) := by ring
  exact (Real.upperIncompleteGamma_pos hlam (z + 1)).trans_le (hle2.trans hle1)

/-- Theorem 6 (`\label{thm: gamma}`, `main.tex:1413-1464`): for `α > 0` and `lam > 0`, the Gamma
scaled hazard function `ϕ(x) = x h₀(x)` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_scaledHazard_gamma {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    StrictMonoOn
      (fun x ↦ x *
        (α * (α * x) ^ (lam - 1) * Real.exp (-α * x) / Real.upperIncompleteGamma lam (α * x)))
      (Ioi 0) := by
  let ψ : ℝ → ℝ := fun z ↦ z ^ lam * Real.exp (-z) / Real.upperIncompleteGamma lam z
  have hψ_mono : StrictMonoOn ψ (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · intro z hz
      have hz' : 0 < z := mem_Ioi.mp hz
      exact (((Real.continuousAt_rpow_const z lam (Or.inl hz'.ne')).mul
        (Real.continuous_exp.comp continuous_neg).continuousAt).div
        (Real.continuous_upperIncompleteGamma hlam).continuousAt
        (Real.upperIncompleteGamma_pos hlam z).ne').continuousWithinAt
    · intro z hz
      rw [interior_Ioi] at hz
      have hU_pos : 0 < Real.upperIncompleteGamma lam z := Real.upperIncompleteGamma_pos hlam z
      have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ lam) (lam * z ^ (lam - 1)) z :=
        Real.hasDerivAt_rpow_const (Or.inl hz.ne')
      have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-z)) z := by
        simpa using (hasDerivAt_neg z).exp
      have hd_num : HasDerivAt (fun u : ℝ ↦ u ^ lam * Real.exp (-u))
          (z ^ (lam - 1) * (lam - z) * Real.exp (-z)) z := by
        refine (hd_pow.mul hd_exp).congr_deriv ?_
        rw [← mul_rpow_sub_one_gamma hz lam]; ring
      have hd_den := Real.hasDerivAt_upperIncompleteGamma lam hz
      have hd_ψ : HasDerivAt ψ
          (z ^ (lam - 1) * Real.exp (-2 * z) / Real.upperIncompleteGamma lam z ^ 2 *
            (z ^ lam + (lam - z) * Real.exp z * Real.upperIncompleteGamma lam z)) z := by
        refine (hd_num.div hd_den hU_pos.ne').congr_deriv ?_
        have hexp2 : Real.exp (-2 * z) = Real.exp (-z) * Real.exp (-z) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp0 : Real.exp (-z) * Real.exp z = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        rw [div_mul_eq_mul_div, hexp2]
        congr 1
        calc z ^ (lam - 1) * (lam - z) * Real.exp (-z) * Real.upperIncompleteGamma lam z -
              z ^ lam * Real.exp (-z) * -(z ^ (lam - 1) * Real.exp (-z))
            = z ^ (lam - 1) * Real.exp (-z) * (Real.exp (-z) * Real.exp z) *
                (lam - z) * Real.upperIncompleteGamma lam z +
              z ^ (lam - 1) * z ^ lam * (Real.exp (-z) * Real.exp (-z)) := by
              rw [hexp0]; ring
          _ = z ^ (lam - 1) * (Real.exp (-z) * Real.exp (-z)) *
                (z ^ lam + (lam - z) * Real.exp z * Real.upperIncompleteGamma lam z) := by ring
      rw [hd_ψ.deriv]
      have hB_eq : z ^ lam + (lam - z) * Real.exp z * Real.upperIncompleteGamma lam z =
          Real.exp z *
            (Real.upperIncompleteGamma (lam + 1) z - z * Real.upperIncompleteGamma lam z) := by
        rw [Real.upperIncompleteGamma_add_one hlam hz.le]
        have hexp0 : Real.exp z * Real.exp (-z) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc z ^ lam + (lam - z) * Real.exp z * Real.upperIncompleteGamma lam z
            = z ^ lam * (Real.exp z * Real.exp (-z)) +
                (lam - z) * Real.exp z * Real.upperIncompleteGamma lam z := by rw [hexp0, mul_one]
          _ = Real.exp z *
                (lam * Real.upperIncompleteGamma lam z + z ^ lam * Real.exp (-z) -
                  z * Real.upperIncompleteGamma lam z) := by ring
      have hB_pos : 0 < z ^ lam + (lam - z) * Real.exp z * Real.upperIncompleteGamma lam z := by
        rw [hB_eq]
        exact mul_pos (Real.exp_pos z) (upperIncompleteGamma_add_one_sub_mul_pos hlam hz)
      have hpre_pos :
          0 < z ^ (lam - 1) * Real.exp (-2 * z) / Real.upperIncompleteGamma lam z ^ 2 := by
        have hp : 0 < z ^ (lam - 1) := Real.rpow_pos_of_pos hz _
        positivity
      exact mul_pos hpre_pos hB_pos
  intro x hx y hy hxy
  have hax : 0 < α * x := mul_pos hα hx
  have hay : 0 < α * y := mul_pos hα hy
  have hlt := hψ_mono hax hay (mul_lt_mul_of_pos_left hxy hα)
  have heq : ∀ u > 0, u * (α * (α * u) ^ (lam - 1) * Real.exp (-α * u) /
      Real.upperIncompleteGamma lam (α * u)) = ψ (α * u) := fun u hu ↦ by
    dsimp [ψ]
    have hau : 0 < α * u := mul_pos hα hu
    rw [← mul_rpow_sub_one_gamma hau lam, neg_mul]
    ring
  rwa [← heq x hx, ← heq y hy] at hlt

/-- Equivalence between `gammaDensity α lam x / gammaSurvival α lam x` and the explicit Gamma
hazard function on `(0, ∞)`. -/
theorem gammaHazard_eq {α lam x : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hx : 0 < x) :
    gammaDensity α lam x / gammaSurvival α lam x =
      α * (α * x) ^ (lam - 1) * Real.exp (-α * x) / Real.upperIncompleteGamma lam (α * x) := by
  rw [gammaDensity_of_pos α lam hx, gammaSurvival_of_nonneg α lam hx.le,
    Real.mul_rpow hα.le hx.le, ← mul_rpow_sub_one_gamma hα lam]
  have hG : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
  have hU : Real.upperIncompleteGamma lam (α * x) ≠ 0 :=
    (Real.upperIncompleteGamma_pos hlam (α * x)).ne'
  field_simp [hG, hU]

/-- Hazard-ratio admissibility characterization (`main.tex:596-600`): for `α, lam > 0` and
`τ ≥ 0` (so `τ * x ≥ 0` remains in the nonnegative lifetime domain), `0 ≤ r(x, τ) ≤ 1` for all
`x > 0` iff `τ ∈ [0, 1]`. -/
theorem gamma_hazardRatio_bounds_iff {α lam τ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hτ : 0 ≤ τ) :
    (∀ x > 0,
        0 ≤ hazardRatio
          (fun u ↦ α * (α * u) ^ (lam - 1) * Real.exp (-α * u) /
            Real.upperIncompleteGamma lam (α * u)) x τ ∧
        hazardRatio
          (fun u ↦ α * (α * u) ^ (lam - 1) * Real.exp (-α * u) /
            Real.upperIncompleteGamma lam (α * u)) x τ ≤ 1) ↔
      τ ∈ Icc 0 1 := by
  let h₀ : ℝ → ℝ := fun u ↦
    α * (α * u) ^ (lam - 1) * Real.exp (-α * u) / Real.upperIncompleteGamma lam (α * u)
  have hh₀_pos : ∀ u > 0, 0 < h₀ u := fun u hu ↦ by
    dsimp [h₀]
    have hau : 0 < α * u := mul_pos hα hu
    have hp : 0 < (α * u) ^ (lam - 1) := Real.rpow_pos_of_pos hau _
    have hU : 0 < Real.upperIncompleteGamma lam (α * u) :=
      Real.upperIncompleteGamma_pos hlam (α * u)
    positivity
  have hs : StrictMonoOn (scaledHazard h₀) (Ioi 0) :=
    (strictMonoOn_scaledHazard_gamma hα hlam).congr fun x _ ↦ (scaledHazard_apply h₀ x).symm
  refine ⟨fun hA ↦ ?_, fun hB x hx ↦
    hazardRatio_mem_Icc_of_scaledHazard_monotoneOn hh₀_pos hs.monotoneOn hB hx⟩
  rcases tau_mem_Icc_or_scaledHazard_const hh₀_pos hτ hs.monotoneOn hA with
    hmem | ⟨K, _, hK⟩
  · exact hmem
  · exfalso
    have h12 := hs zero_lt_one (by norm_num : (0 : ℝ) < 2) one_lt_two
    rw [hK 1 zero_lt_one, hK 2 (by norm_num)] at h12
    exact lt_irrefl K h12

/-! ### Appendix A.6 bivariate Gamma density, positivity, log-likelihood, and joint measure -/

/-- Exact bivariate Gamma AFC density on `(0, ∞)²`, vanishing outside `(0, ∞)²`
(`main.tex:1216-1237`). -/
def gammaJointDensity (α lam ν γ τ x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then
    (α ^ lam * γ ^ ν * x ^ (lam - 1) * y ^ ν) /
        (lam ^ (1 + 1 / ν) * y * Real.Gamma lam * Real.Gamma (ν + 1) *
          Real.upperIncompleteGamma lam (α * τ * x) ^ 2) *
      Real.exp (-α * x - α * τ * x -
        γ * lam ^ (-(1 / ν)) * y *
          Real.upperIncompleteGamma lam (α * τ * x) ^ (-(1 / ν)) *
          Real.Gamma (lam + 1) ^ (1 / ν)) *
      (γ * τ ^ lam * y * Real.upperIncompleteGamma lam (α * τ * x) ^ (-(1 / ν)) *
          Real.exp (α * x) * Real.Gamma (lam + 1) ^ (1 + 1 / ν) *
          Real.upperIncompleteGamma lam (α * x) -
        lam ^ (1 / ν) * ν * τ ^ lam * Real.exp (α * x) *
          Real.Gamma lam * Real.Gamma (lam + 1) +
        lam ^ (1 + 1 / ν) * ν * τ ^ lam * Real.exp (α * x) *
          Real.Gamma lam * TauCeti.lowerIncompleteGamma lam (α * x) +
        lam ^ (1 + 1 / ν) * ν * Real.exp (α * τ * x) *
          Real.Gamma lam * Real.upperIncompleteGamma lam (α * τ * x))
  else 0

theorem gammaJointDensity_def (α lam ν γ τ x y : ℝ) :
    gammaJointDensity α lam ν γ τ x y =
      if 0 < x ∧ 0 < y then
        (α ^ lam * γ ^ ν * x ^ (lam - 1) * y ^ ν) /
            (lam ^ (1 + 1 / ν) * y * Real.Gamma lam * Real.Gamma (ν + 1) *
              Real.upperIncompleteGamma lam (α * τ * x) ^ 2) *
          Real.exp (-α * x - α * τ * x -
            γ * lam ^ (-(1 / ν)) * y *
              Real.upperIncompleteGamma lam (α * τ * x) ^ (-(1 / ν)) *
              Real.Gamma (lam + 1) ^ (1 / ν)) *
          (γ * τ ^ lam * y * Real.upperIncompleteGamma lam (α * τ * x) ^ (-(1 / ν)) *
              Real.exp (α * x) * Real.Gamma (lam + 1) ^ (1 + 1 / ν) *
              Real.upperIncompleteGamma lam (α * x) -
            lam ^ (1 / ν) * ν * τ ^ lam * Real.exp (α * x) *
              Real.Gamma lam * Real.Gamma (lam + 1) +
            lam ^ (1 + 1 / ν) * ν * τ ^ lam * Real.exp (α * x) *
              Real.Gamma lam * TauCeti.lowerIncompleteGamma lam (α * x) +
            lam ^ (1 + 1 / ν) * ν * Real.exp (α * τ * x) *
              Real.Gamma lam * Real.upperIncompleteGamma lam (α * τ * x))
      else 0 := by
  rfl

@[simp, grind =]
theorem gammaJointDensity_of_pos (α lam ν γ τ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gammaJointDensity α lam ν γ τ x y =
      (α ^ lam * γ ^ ν * x ^ (lam - 1) * y ^ ν) /
          (lam ^ (1 + 1 / ν) * y * Real.Gamma lam * Real.Gamma (ν + 1) *
            Real.upperIncompleteGamma lam (α * τ * x) ^ 2) *
        Real.exp (-α * x - α * τ * x -
          γ * lam ^ (-(1 / ν)) * y *
            Real.upperIncompleteGamma lam (α * τ * x) ^ (-(1 / ν)) *
            Real.Gamma (lam + 1) ^ (1 / ν)) *
        (γ * τ ^ lam * y * Real.upperIncompleteGamma lam (α * τ * x) ^ (-(1 / ν)) *
            Real.exp (α * x) * Real.Gamma (lam + 1) ^ (1 + 1 / ν) *
            Real.upperIncompleteGamma lam (α * x) -
          lam ^ (1 / ν) * ν * τ ^ lam * Real.exp (α * x) *
            Real.Gamma lam * Real.Gamma (lam + 1) +
          lam ^ (1 + 1 / ν) * ν * τ ^ lam * Real.exp (α * x) *
            Real.Gamma lam * TauCeti.lowerIncompleteGamma lam (α * x) +
          lam ^ (1 + 1 / ν) * ν * Real.exp (α * τ * x) *
            Real.Gamma lam * Real.upperIncompleteGamma lam (α * τ * x)) := by
  rw [gammaJointDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hy⟩ h]

@[simp, grind =]
theorem gammaJointDensity_of_nonpos_left (α lam ν γ τ : ℝ) {x : ℝ} (hx : x ≤ 0) (y : ℝ) :
    gammaJointDensity α lam ν γ τ x y = 0 := by
  rw [gammaJointDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt.mpr hx)]

@[simp, grind =]
theorem gammaJointDensity_of_nonpos_right (α lam ν γ τ x : ℝ) {y : ℝ} (hy : y ≤ 0) :
    gammaJointDensity α lam ν γ τ x y = 0 := by
  rw [gammaJointDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr hy)]

private lemma gammaJointBracket_simplify {α lam ν γ τ x y : ℝ} (hlam : 0 < lam) :
    γ * τ ^ lam * y * Real.upperIncompleteGamma lam (α * τ * x) ^ (-(1 / ν)) *
        Real.exp (α * x) * Real.Gamma (lam + 1) ^ (1 + 1 / ν) *
        Real.upperIncompleteGamma lam (α * x) -
      lam ^ (1 / ν) * ν * τ ^ lam * Real.exp (α * x) *
        Real.Gamma lam * Real.Gamma (lam + 1) +
      lam ^ (1 + 1 / ν) * ν * τ ^ lam * Real.exp (α * x) *
        Real.Gamma lam * TauCeti.lowerIncompleteGamma lam (α * x) +
      lam ^ (1 + 1 / ν) * ν * Real.exp (α * τ * x) *
        Real.Gamma lam * Real.upperIncompleteGamma lam (α * τ * x) =
    lam ^ (1 + 1 / ν) * Real.Gamma lam *
      (γ * y * (Real.Gamma lam / Real.upperIncompleteGamma lam (α * τ * x)) ^ (1 / ν) *
          τ ^ lam * Real.exp (α * x) * Real.upperIncompleteGamma lam (α * x) +
        ν * (Real.exp (α * τ * x) * Real.upperIncompleteGamma lam (α * τ * x) -
          τ ^ lam * Real.exp (α * x) * Real.upperIncompleteGamma lam (α * x))) := by
  have hG : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hU : 0 < Real.upperIncompleteGamma lam (α * τ * x) :=
    Real.upperIncompleteGamma_pos hlam (α * τ * x)
  have hGl1 : Real.Gamma (lam + 1) = lam * Real.Gamma lam := Real.Gamma_add_one hlam.ne'
  have hlow : TauCeti.lowerIncompleteGamma lam (α * x) =
      Real.Gamma lam - Real.upperIncompleteGamma lam (α * x) :=
    eq_sub_of_add_eq (Real.lowerIncompleteGamma_add_upperIncompleteGamma hlam (α * x))
  have hpow_l : lam ^ (1 + 1 / ν) = lam * lam ^ (1 / ν) := by
    rw [Real.rpow_add hlam, Real.rpow_one]
  have hpow_G1 : (lam * Real.Gamma lam) ^ (1 + 1 / ν) =
      lam ^ (1 + 1 / ν) * (Real.Gamma lam * Real.Gamma lam ^ (1 / ν)) := by
    rw [Real.mul_rpow hlam.le hG.le, Real.rpow_add hG, Real.rpow_one]
  have hdiv_rpow : (Real.Gamma lam / Real.upperIncompleteGamma lam (α * τ * x)) ^ (1 / ν) =
      Real.upperIncompleteGamma lam (α * τ * x) ^ (-(1 / ν)) * Real.Gamma lam ^ (1 / ν) := by
    rw [Real.div_rpow hG.le hU.le, Real.rpow_neg hU.le, div_eq_mul_inv, mul_comm]
  rw [hGl1, hlow, hpow_G1, hdiv_rpow, hpow_l]
  ring

/-- Agreement between `afcJointDensity` and `gammaJointDensity` for `α, lam, ν, γ > 0` and
`τ ≥ 0`. -/
theorem afcJointDensity_gamma_eq {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : 0 ≤ τ) (x y : ℝ) :
    afcJointDensity (gammaSurvival α lam) (gammaDensity α lam) (gammaDensity 1 ν)
        (gammaAccel α lam γ ν τ) (gammaAccelDeriv α lam γ ν τ) x y =
      gammaJointDensity α lam ν γ τ x y := by
  by_cases hxy : 0 < x ∧ 0 < y
  · rcases hxy with ⟨hx, hy⟩
    have hG : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
    have hGν : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
    have hU : 0 < Real.upperIncompleteGamma lam (α * τ * x) :=
      Real.upperIncompleteGamma_pos hlam (α * τ * x)
    have hUx : 0 < Real.upperIncompleteGamma lam (α * x) :=
      Real.upperIncompleteGamma_pos hlam (α * x)
    set βx := gammaAccel α lam γ ν τ x
    have hβx_eq :
        βx = γ * (Real.Gamma lam / Real.upperIncompleteGamma lam (α * τ * x)) ^ (1 / ν) :=
      gammaAccel_of_nonneg α lam γ ν τ hx.le
    have hβx_pos : 0 < βx := by rw [hβx_eq]; positivity
    have hβy_pos : 0 < βx * y := mul_pos hβx_pos hy
    rw [afcJointDensity_of_pos _ _ _ _ _ hx hy, gammaJointDensity_of_pos α lam ν γ τ hx hy,
      gammaJointBracket_simplify hlam, gammaDensity_of_pos α lam hx,
      gammaSurvival_of_nonneg α lam hx.le, gammaDensity_of_pos 1 ν hβy_pos,
      deriv_mul_gammaDensity_one hβy_pos, gammaAccelDeriv_def]
    have hGν1 : Real.Gamma (ν + 1) = ν * Real.Gamma ν := Real.Gamma_add_one hν.ne'
    have hGl1_rpow : Real.Gamma (lam + 1) ^ (1 / ν) =
        lam ^ (1 / ν) * Real.Gamma lam ^ (1 / ν) := by
      rw [Real.Gamma_add_one hlam.ne', Real.mul_rpow hlam.le hG.le]
    have hexp_term : γ * lam ^ (-(1 / ν)) * y *
        Real.upperIncompleteGamma lam (α * τ * x) ^ (-(1 / ν)) *
        Real.Gamma (lam + 1) ^ (1 / ν) = βx * y := by
      rw [hGl1_rpow, hβx_eq, Real.div_rpow hG.le hU.le, Real.rpow_neg hU.le,
        Real.rpow_neg hlam.le]
      have hlp : lam ^ (1 / ν) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
      field_simp [hlp]
    have hexp_split : Real.exp (-α * x - α * τ * x - βx * y) =
        Real.exp (-α * x) * Real.exp (-α * τ * x) * Real.exp (-(βx * y)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hβy_rpow : (βx * y) ^ (ν - 1) * βx = γ ^ ν * y ^ ν / y *
        (Real.Gamma lam / Real.upperIncompleteGamma lam (α * τ * x)) := by
      have h1 : (βx * y) ^ (ν - 1) * βx = (βx * y) ^ ν / y := by
        have hmul : (βx * y) * (βx * y) ^ (ν - 1) = (βx * y) ^ ν :=
          mul_rpow_sub_one_gamma hβy_pos ν
        field_simp [hy.ne']
        linarith
      have h2 : βx ^ ν =
          γ ^ ν * (Real.Gamma lam / Real.upperIncompleteGamma lam (α * τ * x)) := by
        rw [hβx_eq, Real.mul_rpow hγ.le (Real.rpow_nonneg (div_pos hG hU).le _),
          ← Real.rpow_mul (div_pos hG hU).le, one_div_mul_cancel hν.ne', Real.rpow_one]
      rw [h1, Real.mul_rpow hβx_pos.le hy.le, h2]
      ring
    have hd_tau : τ * (gammaDensity α lam (τ * x) / gammaSurvival α lam (τ * x)) =
        α ^ lam * x ^ (lam - 1) * τ ^ lam * Real.exp (-α * τ * x) /
          Real.upperIncompleteGamma lam (α * τ * x) := by
      rcases eq_or_lt_of_le hτ with rfl | hτ_pos
      · simp [Real.zero_rpow hlam.ne']
      · have htx : 0 < τ * x := mul_pos hτ_pos hx
        rw [gammaDensity_of_pos α lam htx, gammaSurvival_of_nonneg α lam htx.le,
          Real.mul_rpow hτ_pos.le hx.le, show -α * (τ * x) = -α * τ * x by ring,
          show α * (τ * x) = α * τ * x by ring, ← mul_rpow_sub_one_gamma hτ_pos lam]
        field_simp [hG.ne', hU.ne']
    rw [hexp_term, hexp_split, hGν1, Real.one_rpow, neg_one_mul,
      mul_assoc (1 / ν) τ _, hd_tau, show gammaAccel α lam γ ν τ x = βx from rfl]
    have hβ_sub : γ * y * (Real.Gamma lam / Real.upperIncompleteGamma lam (α * τ * x)) ^ (1 / ν) =
        βx * y := by rw [hβx_eq]; ring
    have hβy_lhs : (βx * y) ^ (ν - 1) =
        γ ^ ν * y ^ ν / (y * βx) *
          (Real.Gamma lam / Real.upperIncompleteGamma lam (α * τ * x)) := by
      field_simp [hy.ne', hβx_pos.ne', hU.ne'] at hβy_rpow ⊢
      linarith
    have hexp_ax : Real.exp (-α * x) = (Real.exp (α * x))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hexp_atx : Real.exp (-α * τ * x) = (Real.exp (α * τ * x))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hlam_p : lam ^ (1 + 1 / ν) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    rw [hβ_sub, hβy_lhs, hexp_ax, hexp_atx]
    field_simp [hlam_p, hy.ne', hβx_pos.ne', hG.ne', hGν.ne', hν.ne', hU.ne',
      hUx.ne', Real.exp_ne_zero (α * x), Real.exp_ne_zero (α * τ * x)]
    ring
  · by_cases hx : 0 < x
    · have hy : y ≤ 0 := not_lt.mp fun hy ↦ hxy ⟨hx, hy⟩
      rw [afcJointDensity_of_nonpos_right _ _ _ _ _ x hy,
        gammaJointDensity_of_nonpos_right α lam ν γ τ x hy]
    · have hxle : x ≤ 0 := not_lt.mp hx
      rw [afcJointDensity_of_nonpos_left _ _ _ _ _ hxle y,
        gammaJointDensity_of_nonpos_left α lam ν γ τ hxle y]

private lemma gammaJointBracket_pos {α lam ν γ τ x y : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    (hx : 0 < x) (hy : 0 < y) :
    0 < γ * τ ^ lam * y * Real.upperIncompleteGamma lam (α * τ * x) ^ (-(1 / ν)) *
          Real.exp (α * x) * Real.Gamma (lam + 1) ^ (1 + 1 / ν) *
          Real.upperIncompleteGamma lam (α * x) -
        lam ^ (1 / ν) * ν * τ ^ lam * Real.exp (α * x) *
          Real.Gamma lam * Real.Gamma (lam + 1) +
        lam ^ (1 + 1 / ν) * ν * τ ^ lam * Real.exp (α * x) *
          Real.Gamma lam * TauCeti.lowerIncompleteGamma lam (α * x) +
        lam ^ (1 + 1 / ν) * ν * Real.exp (α * τ * x) *
          Real.Gamma lam * Real.upperIncompleteGamma lam (α * τ * x) := by
  rw [gammaJointBracket_simplify hlam]
  have hG : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hU : 0 < Real.upperIncompleteGamma lam (α * τ * x) :=
    Real.upperIncompleteGamma_pos hlam (α * τ * x)
  have hUx : 0 < Real.upperIncompleteGamma lam (α * x) :=
    Real.upperIncompleteGamma_pos hlam (α * x)
  have hpre : 0 < lam ^ (1 + 1 / ν) * Real.Gamma lam :=
    mul_pos (Real.rpow_pos_of_pos hlam _) hG
  refine mul_pos hpre ?_
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · rw [Real.zero_rpow hlam.ne']
    simp only [mul_zero, zero_mul, sub_zero, zero_add]
    exact mul_pos hν (mul_pos (Real.exp_pos _) (Real.upperIncompleteGamma_pos hlam _))
  · have hterm1 : 0 < γ * y *
        (Real.Gamma lam / Real.upperIncompleteGamma lam (α * τ * x)) ^ (1 / ν) *
        τ ^ lam * Real.exp (α * x) * Real.upperIncompleteGamma lam (α * x) := by
      have htp : 0 < τ ^ lam := Real.rpow_pos_of_pos hτ_pos _
      positivity
    have hmono := (strictMonoOn_scaledHazard_gamma hα hlam).monotoneOn
      (mem_Ioi.mpr (mul_pos hτ_pos hx)) (mem_Ioi.mpr hx) (by nlinarith [hτ.2])
    have hlhs : (τ * x) * (α * (α * (τ * x)) ^ (lam - 1) * Real.exp (-α * (τ * x)) /
        Real.upperIncompleteGamma lam (α * (τ * x))) =
        (α * x) ^ lam * τ ^ lam /
          (Real.exp (α * τ * x) * Real.upperIncompleteGamma lam (α * τ * x)) := by
      have hatx : 0 < α * (τ * x) := mul_pos hα (mul_pos hτ_pos hx)
      have hax : 0 < α * x := mul_pos hα hx
      have h1 : (τ * x) * (α * (α * (τ * x)) ^ (lam - 1)) = (α * (τ * x)) ^ lam := by
        calc (τ * x) * (α * (α * (τ * x)) ^ (lam - 1))
            = (α * (τ * x)) * (α * (τ * x)) ^ (lam - 1) := by ring
          _ = (α * (τ * x)) ^ lam := mul_rpow_sub_one_gamma hatx lam
      have h2 : (α * (τ * x)) ^ lam = (α * x) ^ lam * τ ^ lam := by
        rw [show α * (τ * x) = (α * x) * τ by ring, Real.mul_rpow hax.le hτ_pos.le]
      have hexp : Real.exp (-α * (τ * x)) = (Real.exp (α * τ * x))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [← mul_div_assoc, ← mul_assoc (τ * x), h1, h2, hexp,
        show α * (τ * x) = α * τ * x by ring]
      field_simp [hU.ne', Real.exp_ne_zero (α * τ * x)]
    have hrhs : x * (α * (α * x) ^ (lam - 1) * Real.exp (-α * x) /
        Real.upperIncompleteGamma lam (α * x)) =
        (α * x) ^ lam / (Real.exp (α * x) * Real.upperIncompleteGamma lam (α * x)) := by
      have hax : 0 < α * x := mul_pos hα hx
      have h1 : x * (α * (α * x) ^ (lam - 1)) = (α * x) ^ lam := by
        calc x * (α * (α * x) ^ (lam - 1)) = (α * x) * (α * x) ^ (lam - 1) := by ring
          _ = (α * x) ^ lam := mul_rpow_sub_one_gamma hax lam
      have hexp : Real.exp (-α * x) = (Real.exp (α * x))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [← mul_div_assoc, ← mul_assoc x, h1, hexp]
      field_simp [hUx.ne', Real.exp_ne_zero (α * x)]
    rw [hlhs, hrhs] at hmono
    have hd1 : 0 < Real.exp (α * τ * x) * Real.upperIncompleteGamma lam (α * τ * x) := by
      positivity
    have hd2 : 0 < Real.exp (α * x) * Real.upperIncompleteGamma lam (α * x) := by positivity
    rw [div_le_div_iff₀ hd1 hd2] at hmono
    have hax_p : 0 < (α * x) ^ lam := Real.rpow_pos_of_pos (mul_pos hα hx) _
    have hsub_nn : 0 ≤ Real.exp (α * τ * x) * Real.upperIncompleteGamma lam (α * τ * x) -
        τ ^ lam * Real.exp (α * x) * Real.upperIncompleteGamma lam (α * x) := by
      have hle : τ ^ lam * (Real.exp (α * x) * Real.upperIncompleteGamma lam (α * x)) ≤
          Real.exp (α * τ * x) * Real.upperIncompleteGamma lam (α * τ * x) :=
        le_of_mul_le_mul_left (by linarith) hax_p
      linarith
    linarith [mul_nonneg hν.le hsub_nn]

/-- Strict positivity of `gammaJointDensity` on `(0, ∞)²` for `α, lam, ν, γ > 0` and `τ ∈ [0, 1]`.
-/
theorem gammaJointDensity_pos {α lam ν γ τ x y : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    (hx : 0 < x) (hy : 0 < y) :
    0 < gammaJointDensity α lam ν γ τ x y := by
  rw [gammaJointDensity_of_pos α lam ν γ τ hx hy]
  have hG : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hGν1 : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hU : 0 < Real.upperIncompleteGamma lam (α * τ * x) :=
    Real.upperIncompleteGamma_pos hlam (α * τ * x)
  have hbr := gammaJointBracket_pos hα hlam hν hγ hτ hx hy
  have hnum : 0 < α ^ lam * γ ^ ν * x ^ (lam - 1) * y ^ ν := by positivity
  have hden : 0 < lam ^ (1 + 1 / ν) * y * Real.Gamma lam * Real.Gamma (ν + 1) *
      Real.upperIncompleteGamma lam (α * τ * x) ^ 2 := by positivity
  exact mul_pos (mul_pos (div_pos hnum hden) (Real.exp_pos _)) hbr

/-- Sample log-likelihood `ℓ(α, γ, lam, ν, τ)` for the Gamma AFC model (`main.tex:1243-1267`). -/
def gammaLogLikelihood {n : ℕ} (obs : Fin n → ℝ × ℝ) (α γ lam ν τ : ℝ) : ℝ :=
  ∑ i, (lam * Real.log α + ν * Real.log γ +
    (lam - 1) * Real.log (obs i).1 + (ν - 1) * Real.log (obs i).2 -
    (1 + 1 / ν) * Real.log lam -
    Real.log (Real.Gamma lam) - Real.log (Real.Gamma (ν + 1)) -
    2 * Real.log (Real.upperIncompleteGamma lam (α * τ * (obs i).1)) -
    α * (obs i).1 - α * τ * (obs i).1 -
    γ * lam ^ (-(1 / ν)) * (obs i).2 *
      Real.upperIncompleteGamma lam (α * τ * (obs i).1) ^ (-(1 / ν)) *
      Real.Gamma (lam + 1) ^ (1 / ν) +
    Real.log
      (γ * τ ^ lam * (obs i).2 *
          Real.upperIncompleteGamma lam (α * τ * (obs i).1) ^ (-(1 / ν)) *
          Real.exp (α * (obs i).1) * Real.Gamma (lam + 1) ^ (1 + 1 / ν) *
          Real.upperIncompleteGamma lam (α * (obs i).1) -
        lam ^ (1 / ν) * ν * τ ^ lam * Real.exp (α * (obs i).1) *
          Real.Gamma lam * Real.Gamma (lam + 1) +
        lam ^ (1 + 1 / ν) * ν * τ ^ lam * Real.exp (α * (obs i).1) *
          Real.Gamma lam * TauCeti.lowerIncompleteGamma lam (α * (obs i).1) +
        lam ^ (1 + 1 / ν) * ν * Real.exp (α * τ * (obs i).1) *
          Real.Gamma lam * Real.upperIncompleteGamma lam (α * τ * (obs i).1)))

theorem gammaLogLikelihood_def {n : ℕ} (obs : Fin n → ℝ × ℝ) (α γ lam ν τ : ℝ) :
    gammaLogLikelihood obs α γ lam ν τ =
      ∑ i, (lam * Real.log α + ν * Real.log γ +
        (lam - 1) * Real.log (obs i).1 + (ν - 1) * Real.log (obs i).2 -
        (1 + 1 / ν) * Real.log lam -
        Real.log (Real.Gamma lam) - Real.log (Real.Gamma (ν + 1)) -
        2 * Real.log (Real.upperIncompleteGamma lam (α * τ * (obs i).1)) -
        α * (obs i).1 - α * τ * (obs i).1 -
        γ * lam ^ (-(1 / ν)) * (obs i).2 *
          Real.upperIncompleteGamma lam (α * τ * (obs i).1) ^ (-(1 / ν)) *
          Real.Gamma (lam + 1) ^ (1 / ν) +
        Real.log
          (γ * τ ^ lam * (obs i).2 *
              Real.upperIncompleteGamma lam (α * τ * (obs i).1) ^ (-(1 / ν)) *
              Real.exp (α * (obs i).1) * Real.Gamma (lam + 1) ^ (1 + 1 / ν) *
              Real.upperIncompleteGamma lam (α * (obs i).1) -
            lam ^ (1 / ν) * ν * τ ^ lam * Real.exp (α * (obs i).1) *
              Real.Gamma lam * Real.Gamma (lam + 1) +
            lam ^ (1 + 1 / ν) * ν * τ ^ lam * Real.exp (α * (obs i).1) *
              Real.Gamma lam * TauCeti.lowerIncompleteGamma lam (α * (obs i).1) +
            lam ^ (1 + 1 / ν) * ν * Real.exp (α * τ * (obs i).1) *
              Real.Gamma lam * Real.upperIncompleteGamma lam (α * τ * (obs i).1))) := by
  rfl

/-- Sum of `log (gammaJointDensity α lam ν γ τ xᵢ yᵢ)` equals `gammaLogLikelihood`. -/
theorem sum_log_gammaJointDensity_eq_gammaLogLikelihood {n : ℕ}
    {obs : Fin n → ℝ × ℝ} {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    (hobs : ∀ i, 0 < (obs i).1 ∧ 0 < (obs i).2) :
    (∑ i, Real.log (gammaJointDensity α lam ν γ τ (obs i).1 (obs i).2)) =
      gammaLogLikelihood obs α γ lam ν τ := by
  rw [gammaLogLikelihood_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hx, hy⟩ := hobs i
  rw [gammaJointDensity_of_pos α lam ν γ τ hx hy]
  set x := (obs i).1
  set y := (obs i).2
  have hG : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hGν1 : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hU : 0 < Real.upperIncompleteGamma lam (α * τ * x) :=
    Real.upperIncompleteGamma_pos hlam (α * τ * x)
  have hbr := gammaJointBracket_pos hα hlam hν hγ hτ hx hy
  have hpα : 0 < α ^ lam := Real.rpow_pos_of_pos hα _
  have hpγ : 0 < γ ^ ν := Real.rpow_pos_of_pos hγ _
  have hpx : 0 < x ^ (lam - 1) := Real.rpow_pos_of_pos hx _
  have hpy : 0 < y ^ ν := Real.rpow_pos_of_pos hy _
  have hpl : 0 < lam ^ (1 + 1 / ν) := Real.rpow_pos_of_pos hlam _
  have hnum : 0 < α ^ lam * γ ^ ν * x ^ (lam - 1) * y ^ ν := by positivity
  have hden : 0 < lam ^ (1 + 1 / ν) * y * Real.Gamma lam * Real.Gamma (ν + 1) *
      Real.upperIncompleteGamma lam (α * τ * x) ^ 2 := by positivity
  rw [Real.log_mul (mul_pos (div_pos hnum hden) (Real.exp_pos _)).ne' hbr.ne',
    Real.log_mul (div_pos hnum hden).ne' (Real.exp_ne_zero _),
    Real.log_exp, Real.log_div hnum.ne' hden.ne',
    Real.log_mul (mul_pos (mul_pos hpα hpγ) hpx).ne' hpy.ne',
    Real.log_mul (mul_pos hpα hpγ).ne' hpx.ne',
    Real.log_mul hpα.ne' hpγ.ne',
    Real.log_mul (mul_pos (mul_pos (mul_pos hpl hy) hG) hGν1).ne' (pow_pos hU 2).ne',
    Real.log_mul (mul_pos (mul_pos hpl hy) hG).ne' hGν1.ne',
    Real.log_mul (mul_pos hpl hy).ne' hG.ne',
    Real.log_mul hpl.ne' hy.ne',
    Real.log_rpow hα, Real.log_rpow hγ, Real.log_rpow hx, Real.log_rpow hy,
    Real.log_rpow hlam, Real.log_pow, Nat.cast_ofNat]
  ring

/-- Canonical bivariate probability measure on `ℝ × ℝ` for the Gamma AFC model. -/
def gammaJointMeasure (α lam ν γ τ : ℝ) : Measure (ℝ × ℝ) :=
  afcJointMeasure (gammaSurvival α lam) (gammaDensity α lam) (gammaDensity 1 ν)
    (gammaAccel α lam γ ν τ) (gammaAccelDeriv α lam γ ν τ)

theorem gammaJointMeasure_def (α lam ν γ τ : ℝ) :
    gammaJointMeasure α lam ν γ τ =
      afcJointMeasure (gammaSurvival α lam) (gammaDensity α lam) (gammaDensity 1 ν)
        (gammaAccel α lam γ ν τ) (gammaAccelDeriv α lam γ ν τ) := by
  rfl

private lemma gamma_afc_side_conditions {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    Tendsto (fun t : ℝ ↦ t * gammaDensity 1 ν t) atTop (𝓝 0) ∧
      (∀ t > 0, DifferentiableAt ℝ (gammaDensity 1 ν) t) ∧
      ContinuousWithinAt (fun t : ℝ ↦ t * gammaDensity 1 ν t) (Ici 0) 0 ∧
      Measurable (gammaSurvival α lam) ∧
      ContinuousWithinAt (gammaAccel α lam γ ν τ) (Ici 0) 0 ∧
      (∀ x ≥ 0, 0 < gammaAccel α lam γ ν τ x) ∧
      (∀ x > 0, HasDerivAt (gammaAccel α lam γ ν τ) (gammaAccelDeriv α lam γ ν τ x) x) ∧
      Measurable (gammaAccel α lam γ ν τ) ∧
      Measurable (gammaAccelDeriv α lam γ ν τ) ∧
      (∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity (gammaSurvival α lam) (gammaDensity α lam)
        (gammaDensity 1 ν) (gammaAccel α lam γ ν τ) (gammaAccelDeriv α lam γ ν τ) x y) := by
  have hG : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hm_surv : Measurable (gammaSurvival α lam) :=
    Measurable.ite measurableSet_Ici
      (((Real.continuous_upperIncompleteGamma hlam).measurable.comp
        (measurable_const.mul measurable_id)).div_const _)
      measurable_const
  have hm_dens : Measurable (gammaDensity α lam) :=
    (isSmoothLifetimePair_iff.mp (isSmoothLifetimePair_gamma hα hlam)).2.2.2.2.2
  have hm_acc : Measurable (gammaAccel α lam γ ν τ) :=
    Measurable.ite measurableSet_Ici
      (measurable_const.mul
        ((measurable_const.div
          ((Real.continuous_upperIncompleteGamma hlam).measurable.comp
            (measurable_const.mul measurable_id))).pow_const _))
      measurable_const
  refine ⟨?_, ?_, ?_, hm_surv, ?_, fun x hx ↦ ?_, ?_, hm_acc, ?_, fun x hx y hy ↦ ?_⟩
  · have hlim : Tendsto (fun t : ℝ ↦ (t ^ ν * Real.exp (-t)) / Real.Gamma ν) atTop (𝓝 0) := by
      have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ν 1 zero_lt_one
      simpa only [one_mul, neg_mul, zero_div] using h0.div_const (Real.Gamma ν)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [gammaDensity_of_pos 1 ν ht, Real.one_rpow, neg_one_mul, ← mul_rpow_sub_one_gamma ht ν]
    ring
  · intro t ht
    have hd_pow : DifferentiableAt ℝ (fun u : ℝ ↦ u ^ (ν - 1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).differentiableAt
    have hd : DifferentiableAt ℝ
        (fun u : ℝ ↦ (1 : ℝ) ^ ν / Real.Gamma ν * u ^ (ν - 1) * Real.exp (-1 * u)) t :=
      ((differentiableAt_const _).mul hd_pow).mul
        (((differentiableAt_const _).mul differentiableAt_id).exp)
    exact hd.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with u hu using gammaDensity_of_pos 1 ν hu)
  · have hc0 : ContinuousWithinAt (fun t : ℝ ↦ (t ^ ν * Real.exp (-t)) / Real.Gamma ν)
        (Ici 0) 0 := by
      have hc : Continuous (fun t : ℝ ↦ (t ^ ν * Real.exp (-t)) / Real.Gamma ν) :=
        ((Real.continuous_rpow_const hν.le).mul
          (Real.continuous_exp.comp continuous_neg)).div_const _
      simpa [Real.zero_rpow hν.ne'] using hc.continuousWithinAt (s := Ici 0) (x := 0)
    refine hc0.congr (fun t ht ↦ ?_) (by simp [Real.zero_rpow hν.ne'])
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · simp [Real.zero_rpow hν.ne']
    · rw [gammaDensity_of_pos 1 ν ht_pos, Real.one_rpow, neg_one_mul,
        ← mul_rpow_sub_one_gamma ht_pos ν]
      ring
  · rw [funext (gammaAccel_eq_afcAccel α hlam γ ν hτ.1)]
    exact continuousWithinAt_afcAccel_zero γ (1 / ν) (gammaSurvival_zero α hlam)
      (isSmoothLifetimePair_iff.mp (isSmoothLifetimePair_gamma hα hlam)).2.1 hτ.1
  · rw [gammaAccel_of_nonneg α lam γ ν τ hx]
    exact mul_pos hγ (Real.rpow_pos_of_pos
      (div_pos hG (Real.upperIncompleteGamma_pos hlam _)) _)
  · intro x hx
    have hd := hasDerivAt_afcAccel γ (1 / ν) (S₀ := gammaSurvival α lam)
      (f₀ := gammaDensity α lam) hx hτ.1 (gammaSurvival_zero α hlam) fun hτ_pos ↦
      ⟨gammaSurvival_pos α hlam (τ * x),
        (isSmoothLifetimePair_iff.mp (isSmoothLifetimePair_gamma hα hlam)).2.2.2.1
          (τ * x) (mul_pos hτ_pos hx)⟩
    rw [← funext (gammaAccel_eq_afcAccel α hlam γ ν hτ.1)] at hd
    exact hd.congr_deriv (gammaAccelDeriv_def α lam γ ν τ x).symm
  · rw [funext (gammaAccelDeriv_def α lam γ ν τ)]
    exact (measurable_const.mul
      ((hm_dens.comp (measurable_const.mul measurable_id)).div
        (hm_surv.comp (measurable_const.mul measurable_id)))).mul hm_acc
  · rw [afcJointDensity_gamma_eq hα hlam hν hγ hτ.1 x y]
    exact (gammaJointDensity_pos hα hlam hν hγ hτ hx hy).le

/-- For `α, lam, ν, γ > 0` and `τ ∈ [0, 1]`, `gammaJointMeasure` is a probability measure. -/
theorem isProbabilityMeasure_gammaJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    IsProbabilityMeasure (gammaJointMeasure α lam ν γ τ) := by
  obtain ⟨htf, hfd, hfc, hSm, _, hβp, _, hβm, hβ'm, hnn⟩ :=
    gamma_afc_side_conditions hα hlam hν hγ hτ
  exact isProbabilityMeasure_afcJointMeasure (isSmoothLifetimePair_gamma hα hlam)
    (isSmoothLifetimePair_gamma zero_lt_one hν) htf hfd hfc hSm hβp hβm hβ'm hnn

/-- `(Prod.fst, Prod.snd)` under `gammaJointMeasure` has PDF `gammaJointDensity`. -/
theorem hasBivariatePDF_gammaJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    HasBivariatePDF Prod.fst Prod.snd (gammaJointMeasure α lam ν γ τ)
      (gammaJointDensity α lam ν γ τ) := by
  obtain ⟨_, _, _, hSm, _, _, _, hβm, hβ'm, hnn⟩ :=
    gamma_afc_side_conditions hα hlam hν hγ hτ
  have hpdf := hasBivariatePDF_afcJointMeasure hSm
    (isSmoothLifetimePair_iff.mp (isSmoothLifetimePair_gamma hα hlam)).2.2.2.2.2
    (isSmoothLifetimePair_iff.mp (isSmoothLifetimePair_gamma zero_lt_one hν)).2.2.2.2.2
    hβm hβ'm hnn
  have heq : afcJointDensity (gammaSurvival α lam) (gammaDensity α lam) (gammaDensity 1 ν)
      (gammaAccel α lam γ ν τ) (gammaAccelDeriv α lam γ ν τ) =
      gammaJointDensity α lam ν γ τ := by
    ext x y; exact afcJointDensity_gamma_eq hα hlam hν hγ hτ.1 x y
  rwa [← gammaJointMeasure_def, heq] at hpdf

/-- Joint survival formula for `gammaJointMeasure` on `[0, ∞)²` (`main.tex:588`). -/
theorem jointSurvival_gammaJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    jointSurvival (gammaJointMeasure α lam ν γ τ) x y =
      Real.upperIncompleteGamma lam (α * x) *
        Real.upperIncompleteGamma ν (gammaAccel α lam γ ν τ x * y) /
        (Real.Gamma lam * Real.Gamma ν) := by
  obtain ⟨htf, hfd, hfc, hSm, hβc, hβp, hβd, hβm, hβ'm, hnn⟩ :=
    gamma_afc_side_conditions hα hlam hν hγ hτ
  rw [gammaJointMeasure_def, jointSurvival_afcJointMeasure
    (isSmoothLifetimePair_gamma hα hlam) (isSmoothLifetimePair_gamma zero_lt_one hν)
    htf hfd hfc hSm hβc hβp hβd hβm hβ'm hnn hx hy]
  exact gamma_jointSurvival_formula α hlam hγ.le ν τ hx hy

/-- `(Prod.fst, Prod.snd)` on `gammaJointMeasure` satisfies
`HasAcceleratedFailureConditionals`. -/
theorem hasAcceleratedFailureConditionals_gammaJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    HasAcceleratedFailureConditionals Prod.fst Prod.snd
      (gammaJointMeasure α lam ν γ τ) (gammaSurvival α lam) (gammaSurvival 1 ν)
      (gammaAccel α lam γ ν τ) := by
  obtain ⟨htf, hfd, hfc, hSm, hβc, hβp, hβd, hβm, hβ'm, hnn⟩ :=
    gamma_afc_side_conditions hα hlam hν hγ hτ
  exact hasAcceleratedFailureConditionals_afcJointMeasure
    (isSmoothLifetimePair_gamma hα hlam) (isSmoothLifetimePair_gamma zero_lt_one hν)
    htf hfd hfc hSm hβc hβp hβd hβm hβ'm hnn

private lemma survivalFun_gammaMeasure_eq {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (t : ℝ) :
    survivalFun (ProbabilityTheory.gammaMeasure a r) t =
      if 0 < t then gammaSurvival r a t else 1 := by
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure a r) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hr
  rw [survivalFun_eq_measureReal_Ioi, TauCeti.Probability.measureReal_Ioi_gammaMeasure ha hr]
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte]
    rw [TauCeti.regularizedGamma_eq_div, gammaSurvival_eq_one_sub_lower r ha ht.le]
  · simp only [ht, ↓reduceIte]
    rw [TauCeti.regularizedGamma_eq_zero_of_nonpos_right a
      (mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.mp ht)), sub_zero]

/-- First marginal law `(gammaJointMeasure α lam ν γ τ).fst = gammaMeasure lam α`. -/
theorem fst_gammaJointMeasure_eq {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (gammaJointMeasure α lam ν γ τ).fst = ProbabilityTheory.gammaMeasure lam α := by
  have : IsProbabilityMeasure (gammaJointMeasure α lam ν γ τ) :=
    isProbabilityMeasure_gammaJointMeasure hα hlam hν hγ hτ
  have : IsProbabilityMeasure (gammaJointMeasure α lam ν γ τ).fst :=
    ⟨by rw [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
          measure_univ]⟩
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure lam α) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hlam hα
  obtain ⟨htf, hfd, hfc, hSm, hβc, hβp, hβd, hβm, hβ'm, hnn⟩ :=
    gamma_afc_side_conditions hα hlam hν hγ hτ
  rw [← survivalFun_eq_iff]
  intro x
  rw [gammaJointMeasure_def, survivalFun_fst_afcJointMeasure
    (isSmoothLifetimePair_gamma hα hlam) (isSmoothLifetimePair_gamma zero_lt_one hν)
    htf hfd hfc hSm hβc hβp hβd hβm hβ'm hnn x, survivalFun_gammaMeasure_eq hα hlam x]

/-- `HasLaw` form of the first marginal of `gammaJointMeasure`. -/
theorem hasLaw_fst_gammaJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    HasLaw Prod.fst (ProbabilityTheory.gammaMeasure lam α)
      (gammaJointMeasure α lam ν γ τ) := by
  rw [← fst_gammaJointMeasure_eq hα hlam hν hγ hτ, Measure.fst]
  exact hasLaw_map measurable_fst.aemeasurable

/-- Second marginal law `(gammaJointMeasure α lam ν γ τ).snd = gammaMeasure ν γ`. -/
theorem snd_gammaJointMeasure_eq {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (gammaJointMeasure α lam ν γ τ).snd = ProbabilityTheory.gammaMeasure ν γ := by
  have : IsProbabilityMeasure (gammaJointMeasure α lam ν γ τ) :=
    isProbabilityMeasure_gammaJointMeasure hα hlam hν hγ hτ
  have : IsProbabilityMeasure (gammaJointMeasure α lam ν γ τ).snd :=
    ⟨by rw [Measure.snd, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
          measure_univ]⟩
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure ν γ) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hν hγ
  obtain ⟨htf, hfd, hfc, hSm, hβc, hβp, hβd, hβm, hβ'm, hnn⟩ :=
    gamma_afc_side_conditions hα hlam hν hγ hτ
  rw [← survivalFun_eq_iff]
  intro y
  rw [gammaJointMeasure_def, survivalFun_snd_afcJointMeasure
    (isSmoothLifetimePair_gamma hα hlam) (isSmoothLifetimePair_gamma zero_lt_one hν)
    htf hfd hfc hSm hβc hβp hβd hβm hβ'm hnn y, survivalFun_gammaMeasure_eq hγ hν y]
  by_cases hy : 0 < y
  · simp only [hy, ↓reduceIte, gammaAccel_zero α hlam γ ν τ]
    rw [gammaSurvival_of_nonneg 1 ν (mul_pos hγ hy).le, gammaSurvival_of_nonneg γ ν hy.le,
      one_mul]
  · simp [hy]

/-- `HasLaw` form of the second marginal of `gammaJointMeasure`. -/
theorem hasLaw_snd_gammaJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    HasLaw Prod.snd (ProbabilityTheory.gammaMeasure ν γ)
      (gammaJointMeasure α lam ν γ τ) := by
  rw [← snd_gammaJointMeasure_eq hα hlam hν hγ hτ, Measure.snd]
  exact hasLaw_map measurable_snd.aemeasurable

/-! ### Marginal moments, quadrant dependence, covariance sign, and independence at `τ = 0` -/

/-- First marginal expectation `E[X] = lam / α` under `gammaJointMeasure`. -/
theorem integral_fst_gammaJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (∫ p, p.1 ∂gammaJointMeasure α lam ν γ τ) = lam / α := by
  rw [(hasLaw_fst_gammaJointMeasure hα hlam hν hγ hτ).integral_eq,
    TauCeti.Probability.integral_id_gammaMeasure hlam hα]

/-- Second marginal expectation `E[Y] = ν / γ` under `gammaJointMeasure`. -/
theorem integral_snd_gammaJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (∫ p, p.2 ∂gammaJointMeasure α lam ν γ τ) = ν / γ := by
  rw [(hasLaw_snd_gammaJointMeasure hα hlam hν hγ hτ).integral_eq,
    TauCeti.Probability.integral_id_gammaMeasure hν hγ]

/-- First marginal variance `Var(X) = lam / α ^ 2` under `gammaJointMeasure`. -/
theorem variance_fst_gammaJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    Var[Prod.fst; gammaJointMeasure α lam ν γ τ] = lam / α ^ 2 := by
  rw [(hasLaw_fst_gammaJointMeasure hα hlam hν hγ hτ).variance_eq,
    TauCeti.Probability.variance_id_gammaMeasure hlam hα]

/-- Second marginal variance `Var(Y) = ν / γ ^ 2` under `gammaJointMeasure`. -/
theorem variance_snd_gammaJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    Var[Prod.snd; gammaJointMeasure α lam ν γ τ] = ν / γ ^ 2 := by
  rw [(hasLaw_snd_gammaJointMeasure hα hlam hν hγ hτ).variance_eq,
    TauCeti.Probability.variance_id_gammaMeasure hν hγ]

private lemma tendsto_gammaSurvival_nhdsGT_zero {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Tendsto (gammaSurvival α lam) (𝓝[>] 0) (𝓝 1) := by
  have hS0 := isSmoothLifetimePair_gamma hα hlam
  rw [← gammaSurvival_zero α hlam]
  exact (hS0.continuousOn_Ici 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)

private lemma monotoneOn_gammaAccel {α lam γ ν τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hγ : 0 < γ) (hν : 0 < ν) (hτ : 0 ≤ τ) :
    MonotoneOn (gammaAccel α lam γ ν τ) (Ici 0) := by
  rw [funext (gammaAccel_eq_afcAccel α hlam γ ν hτ)]
  exact monotoneOn_afcAccel hγ.le (by positivity) hτ
    (fun u _ ↦ gammaSurvival_pos α hlam u)
    (isSmoothLifetimePair_gamma hα hlam).strictAntiOn_Ici.antitoneOn

/-- Negative quadrant dependence of `(Prod.fst, Prod.snd)` under `gammaJointMeasure`. -/
theorem isNegQuadrantDepFun_gammaJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    IsNegQuadrantDepFun Prod.fst Prod.snd (gammaJointMeasure α lam ν γ τ) := by
  have : IsProbabilityMeasure (gammaJointMeasure α lam ν γ τ) :=
    isProbabilityMeasure_gammaJointMeasure hα hlam hν hγ hτ
  obtain ⟨_, _, _, _, hβc, _, _, _, _, _⟩ :=
    gamma_afc_side_conditions hα hlam hν hγ hτ
  have hS1 := isSmoothLifetimePair_gamma zero_lt_one hν
  exact isNegQuadrantDepFun_of_afc_monotone
    (hasAcceleratedFailureConditionals_gammaJointMeasure hα hlam hν hγ hτ)
    (tendsto_gammaSurvival_nhdsGT_zero hα hlam)
    (hβc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    (by rw [gammaAccel_zero α hlam]; exact hγ)
    (hS1.strictAntiOn_Ici.antitoneOn.mono Ioi_subset_Ici_self)
    (hS1.continuousOn_Ici.mono Ioi_subset_Ici_self)
    (monotoneOn_gammaAccel hα hlam hγ hν hτ.1)

/-- Nonpositivity of `cov[X, Y]` under `gammaJointMeasure` for `τ ∈ [0, 1]`. -/
theorem covariance_gammaJointMeasure_nonpos {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    cov[Prod.fst, Prod.snd; gammaJointMeasure α lam ν γ τ] ≤ 0 := by
  have : IsProbabilityMeasure (gammaJointMeasure α lam ν γ τ) :=
    isProbabilityMeasure_gammaJointMeasure hα hlam hν hγ hτ
  have hX := (hasLaw_fst_gammaJointMeasure hα hlam hν hγ hτ).memLp
    (TauCeti.Probability.memLp_id_gammaMeasure hlam hα)
  have hY := (hasLaw_snd_gammaJointMeasure hα hlam hν hγ hτ).memLp
    (TauCeti.Probability.memLp_id_gammaMeasure hν hγ)
  exact (isNegQuadrantDepFun_gammaJointMeasure hα hlam hν hγ hτ).covariance_nonpos hX hY

/-- Independence and zero covariance of `(Prod.fst, Prod.snd)` under `gammaJointMeasure` at
`τ = 0`. -/
theorem indepFun_gammaJointMeasure_zero {α lam ν γ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) :
    Prod.fst ⟂ᵢ[gammaJointMeasure α lam ν γ 0] Prod.snd ∧
      cov[Prod.fst, Prod.snd; gammaJointMeasure α lam ν γ 0] = 0 := by
  have hτ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have : IsProbabilityMeasure (gammaJointMeasure α lam ν γ 0) :=
    isProbabilityMeasure_gammaJointMeasure hα hlam hν hγ hτ
  have hX := (hasLaw_fst_gammaJointMeasure hα hlam hν hγ hτ).memLp
    (TauCeti.Probability.memLp_id_gammaMeasure hlam hα)
  have hY := (hasLaw_snd_gammaJointMeasure hα hlam hν hγ hτ).memLp
    (TauCeti.Probability.memLp_id_gammaMeasure hν hγ)
  have hS1 := isSmoothLifetimePair_gamma zero_lt_one hν
  have hconst : ∀ x ≥ 0, gammaAccel α lam γ ν 0 x = γ := fun x hx ↦ by
    rw [gammaAccel_eq_afcAccel α hlam γ ν le_rfl x,
      afcAccel_tau_zero γ (1 / ν) (gammaSurvival_zero α hlam) x]
  exact indepFun_and_covariance_eq_zero_of_afc_const
    (hasAcceleratedFailureConditionals_gammaJointMeasure hα hlam hν hγ hτ)
    hX hY (tendsto_gammaSurvival_nhdsGT_zero hα hlam) hγ hconst
    (hS1.strictAntiOn_Ici.antitoneOn.mono Ioi_subset_Ici_self)
    (hS1.continuousOn_Ici.mono Ioi_subset_Ici_self)

/-! ### Counterexample for non-increasing densities (`main.tex:147-149`) -/

/-- For `ν = 1 / 2`, `gammaDensity 1 (1 / 2)` has strictly negative derivative everywhere on
`(0, ∞)` and is strictly decreasing on `(0, ∞)`. -/
theorem gammaDensity_one_half_deriv_neg :
    (∀ t > 0,
      HasDerivAt (gammaDensity 1 (1 / 2))
        (-(gammaDensity 1 (1 / 2) t) * (1 / (2 * t) + 1)) t ∧
      -(gammaDensity 1 (1 / 2) t) * (1 / (2 * t) + 1) < 0) ∧
    StrictAntiOn (gammaDensity 1 (1 / 2)) (Ioi 0) := by
  have hG_ne : Real.Gamma (1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have hd : ∀ t > 0,
      HasDerivAt (gammaDensity 1 (1 / 2))
        (-(gammaDensity 1 (1 / 2) t) * (1 / (2 * t) + 1)) t ∧
      -(gammaDensity 1 (1 / 2) t) * (1 / (2 * t) + 1) < 0 := by
    intro t ht
    have heq : gammaDensity 1 (1 / 2) =ᶠ[𝓝 t]
        fun u : ℝ ↦ (1 / Real.Gamma (1 / 2)) * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      have hu' : 0 < u := mem_Ioi.mp hu
      rw [gammaDensity_of_pos 1 (1 / 2) hu', Real.one_rpow, neg_one_mul,
        show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, mul_assoc]
    have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hd_mul :=
      ((hd_pow.mul hd_exp).const_mul (1 / Real.Gamma (1 / 2))).congr_of_eventuallyEq heq
    have hderiv : HasDerivAt (gammaDensity 1 (1 / 2))
        (-(gammaDensity 1 (1 / 2) t) * (1 / (2 * t) + 1)) t := by
      refine hd_mul.congr_deriv ?_
      rw [gammaDensity_of_pos 1 (1 / 2) ht, Real.one_rpow, neg_one_mul,
        show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        ← mul_rpow_sub_one_gamma ht (-(1 / 2 : ℝ))]
      field_simp [ht.ne', hG_ne]
      ring
    have hpos : 0 < gammaDensity 1 (1 / 2) t := gammaDensity_pos zero_lt_one (by norm_num) ht
    exact ⟨hderiv, mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) (by positivity)⟩
  refine ⟨hd, strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_⟩
  · exact fun t ht ↦ (hd t (mem_Ioi.mp ht)).1.continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(hd t ht).1.deriv]
    exact (hd t ht).2

/-- Genuine-carrier counterexample refuting the necessity of `β'(x) ≤ h₀(x) β(x)` for
non-increasing densities (`main.tex:147-149`): with unit-exponential baseline
`(gammaSurvival 1 1, gammaDensity 1 1)` and `f₁ = gammaDensity 1 (1 / 2)`, `f₁' < 0` and `f₁` is
strictly decreasing on `(0, ∞)`, yet `c* = 2`, `gammaJointDensity 1 1 (1 / 2) 1 1 x y > 0`
everywhere on `(0, ∞)²`, and `β'(x) = 2 h₀(x) β(x) > h₀(x) β(x)` for all `x > 0`. -/
theorem gamma_half_deriv_neg_exceeds_one_mul_hazard :
    (∀ t > 0, deriv (gammaDensity 1 (1 / 2)) t < 0) ∧
      StrictAntiOn (gammaDensity 1 (1 / 2)) (Ioi 0) ∧
      {t : ℝ | 0 < t ∧ 0 < deriv (fun u : ℝ ↦ u * gammaDensity 1 (1 / 2) u) t} = Ioo 0 (1 / 2) ∧
      sInf (afcScaleScore (gammaDensity 1 (1 / 2)) '' Ioo 0 (1 / 2)) = 2 ∧
      (∀ x > 0, ∀ y > 0, 0 < gammaJointDensity 1 1 (1 / 2) 1 1 x y) ∧
      (∀ x > 0,
        deriv (gammaAccel 1 1 1 (1 / 2) 1) x =
          2 * (gammaDensity 1 1 x / gammaSurvival 1 1 x) * gammaAccel 1 1 1 (1 / 2) 1 x ∧
        (gammaDensity 1 1 x / gammaSurvival 1 1 x) * gammaAccel 1 1 1 (1 / 2) 1 x <
          deriv (gammaAccel 1 1 1 (1 / 2) 1) x) := by
  have hsign := deriv_mul_gammaDensity_one_sign (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨fun t ht ↦ ?_, gammaDensity_one_half_deriv_neg.2, ?_, ?_, fun x hx y hy ↦ ?_,
    fun x hx ↦ ?_⟩
  · have h := gammaDensity_one_half_deriv_neg.1 t ht
    rw [h.1.deriv]
    exact h.2
  · ext t
    simp only [mem_ofPred_eq, mem_Ioo]
    refine ⟨fun ⟨ht0, hdt⟩ ↦ ⟨ht0, ?_⟩, fun ht ↦ ⟨ht.1, hsign.1 t ht⟩⟩
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hgt
    · rw [hsign.2.1] at hdt; exact lt_irrefl 0 hdt
    · exact absurd hdt (not_lt.mpr (hsign.2.2 t hgt).le)
  · exact (sInf_afcScaleScore_gammaDensity_one_Ioo (by norm_num : (0 : ℝ) < 1 / 2)).trans
      (by norm_num)
  · exact gammaJointDensity_pos zero_lt_one zero_lt_one (by norm_num) zero_lt_one
      ⟨zero_le_one, le_rfl⟩ hx hy
  · have hder := (hasDerivAt_gammaAccel_one (α := 1) (lam := 1) (γ := 1) (ν := 1 / 2)
      zero_lt_one zero_lt_one hx).2
    have hhaz := gammaHazard_eq (α := 1) (lam := 1) zero_lt_one zero_lt_one hx
    have hode : deriv (gammaAccel 1 1 1 (1 / 2) 1) x =
        2 * (gammaDensity 1 1 x / gammaSurvival 1 1 x) * gammaAccel 1 1 1 (1 / 2) 1 x := by
      rw [hder, hhaz]
      simp only [one_mul, mul_one, sub_self, Real.rpow_zero, Real.rpow_one, one_div_div]
      ring
    have hβpos : 0 < gammaAccel 1 1 1 (1 / 2) 1 x := by
      rw [gammaAccel_of_nonneg 1 1 1 (1 / 2) 1 hx.le]
      have hG : 0 < Real.Gamma 1 := Real.Gamma_pos_of_pos zero_lt_one
      have hU : 0 < Real.upperIncompleteGamma 1 (1 * 1 * x) :=
        Real.upperIncompleteGamma_pos zero_lt_one (1 * 1 * x)
      positivity
    have hhpos : 0 < gammaDensity 1 1 x / gammaSurvival 1 1 x :=
      div_pos (gammaDensity_pos zero_lt_one zero_lt_one hx) (gammaSurvival_pos 1 zero_lt_one x)
    have hprod : 0 < (gammaDensity 1 1 x / gammaSurvival 1 1 x) * gammaAccel 1 1 1 (1 / 2) 1 x :=
      mul_pos hhpos hβpos
    exact ⟨hode, by linarith⟩

end Papers.arxiv_2511_15769
