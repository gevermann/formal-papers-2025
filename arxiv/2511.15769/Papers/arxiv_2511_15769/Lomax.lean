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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
public import PaperLib.Statistics.Dependence.Correlation
public import Papers.arxiv_2511_15769.DependenceSimulation
public import Papers.arxiv_2511_15769.JointMeasure
public import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf
public import TauCeti.Probability.Distributions.GeneralizedPareto.Moments

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# The Lomax Accelerated Failure Conditionals Model

This module formalizes the bivariate Lomax accelerated failure conditionals model, its scale-score
bounds, hazard-ratio admissibility characterization $\tau \in [0, 1]$, bivariate density and
log-likelihood, `TauCeti.Probability.generalizedParetoMeasure` marginal laws and moments, Gauss
hypergeometric ${}_2F_1$ covariance and Pearson correlation formulas, sharp correlation range
$[-1/2, 0]$, method-of-moments parameter recovery, and compiled-source discrepancy
counterexamples under
standard Lean axioms (`arXiv:2511.15769v1`).

## Main declarations

* `Papers.arxiv_2511_15769.lomaxSurvival`, `Papers.arxiv_2511_15769.lomaxDensity`,
  `Papers.arxiv_2511_15769.lomaxAccel`, `Papers.arxiv_2511_15769.isSmoothLifetimePair_lomax`
* `Papers.arxiv_2511_15769.deriv_mul_lomaxDensity_one`,
  `Papers.arxiv_2511_15769.afcScaleScore_lomaxDensity_one`,
  `Papers.arxiv_2511_15769.lomax_hazardRatio_bounds_iff`
* `Papers.arxiv_2511_15769.lomaxJointDensity`, `Papers.arxiv_2511_15769.lomaxLogLikelihood`,
  `Papers.arxiv_2511_15769.lomaxJointMeasure`,
  `Papers.arxiv_2511_15769.afcJointDensity_lomax_eq`,
  `Papers.arxiv_2511_15769.lomaxJointDensity_pos`,
  `Papers.arxiv_2511_15769.sum_log_lomaxJointDensity_eq_lomaxLogLikelihood`
* `Papers.arxiv_2511_15769.fst_lomaxJointMeasure_eq`,
  `Papers.arxiv_2511_15769.snd_lomaxJointMeasure_eq`,
  `Papers.arxiv_2511_15769.integral_fst_lomaxJointMeasure`,
  `Papers.arxiv_2511_15769.integral_snd_lomaxJointMeasure`,
  `Papers.arxiv_2511_15769.variance_fst_lomaxJointMeasure`,
  `Papers.arxiv_2511_15769.variance_snd_lomaxJointMeasure`
* `Papers.arxiv_2511_15769.integral_Ioi_lomax_product`,
  `Papers.arxiv_2511_15769.covariance_lomaxJointMeasure`,
  `Papers.arxiv_2511_15769.pearsonCorr_lomaxJointMeasure`,
  `Papers.arxiv_2511_15769.lomaxRhoMin`,
  `Papers.arxiv_2511_15769.pearsonCorr_lomaxJointMeasure_mem_Icc`
* `Papers.arxiv_2511_15769.lomaxMMELambda`, `Papers.arxiv_2511_15769.lomaxMMEAlpha`,
  `Papers.arxiv_2511_15769.lomaxMMENu`, `Papers.arxiv_2511_15769.lomaxMMEGamma`,
  `Papers.arxiv_2511_15769.lomaxMME_recovery`,
  `Papers.arxiv_2511_15769.lomax_pos_mean_infinite_var_counterexample`

## Source correspondence

Source file: `main.tex` (`arXiv:2511.15769v1`):
* Eq. (15) and Lomax specification (`main.tex:337-361`):
  `lomaxSurvival`, `lomaxDensity`, `lomaxAccel`, `isSmoothLifetimePair_lomax`,
  `deriv_mul_lomaxDensity_one`, `afcScaleScore_lomaxDensity_one`,
  `sInf_afcScaleScore_lomaxDensity_one_Ioo`, `sSup_afcScaleScore_lomaxDensity_one_Ioi`,
  `lomax_hazardRatio_bounds_iff`, `jointSurvival_lomaxJointMeasure`,
  `hasAcceleratedFailureConditionals_lomaxJointMeasure`, `fst_lomaxJointMeasure_eq`,
  `snd_lomaxJointMeasure_eq`.
* Eq. (16)–Eq. (21) and $[-1/2, 0]$ range (`main.tex:363-409`):
  `integral_fst_lomaxJointMeasure`, `integral_snd_lomaxJointMeasure`,
  `variance_fst_lomaxJointMeasure`, `variance_snd_lomaxJointMeasure`,
  `integral_Ioi_lomax_product`, `iteratedIntegral_lomax_survivalDiff`,
  `covariance_lomaxJointMeasure`, `pearsonCorr_lomaxJointMeasure`,
  `strictMonoOn_ordinaryHypergeometric_lomax`, `strictAntiOn_pearsonCorr_lomaxJointMeasure`,
  `lomaxRhoMin`, `iInf_lomaxRhoMin`, `pearsonCorr_lomaxJointMeasure_mem_Icc`.
* Appendix A.2 bivariate Lomax density and log-likelihood (`main.tex:1059-1095`):
  `lomaxJointDensity`, `lomaxLogLikelihood`, `afcJointDensity_lomax_eq`,
  `lomaxJointDensity_pos`, `sum_log_lomaxJointDensity_eq_lomaxLogLikelihood`.
* Appendix B.2 Lomax method-of-moments estimators (`main.tex:1272, 1292-1303`):
  `lomaxMMELambda`, `lomaxMMEAlpha`, `lomaxMMENu`, `lomaxMMEGamma`,
  `lomaxMME_population_recovery`, `lomaxMME_recovery`,
  `lomax_pos_mean_infinite_var_counterexample`.

## Formalization Notes

Four discrepancies in `arXiv:2511.15769v1` are verified and repaired:
1. In `main.tex:350`, $f_X(x)$ is printed with exponent $-(\alpha + 1)$ instead of $-(\lambda + 1)$
   (`lomax_printed_fst_density_not_unit_integral`).
2. In `main.tex:357`, $g(x) = (\alpha x + 1)^{-1}$ is described as non-decreasing on $(0, \infty)$;
   `lomax_factor_g_strictAntiOn` proves $g$ is strictly decreasing while
   `lomax_hazardRatio_bounds_iff` proves $\tau \in [0, 1]$ directly via `scaledHazard`.
3. In `main.tex:1278, 1295`, $S_1$ is printed as $S_2$
   (`printed_sampleVarFst_mismatch_counterexample`).
4. In `main.tex:1272`, $M_1, M_2 > 0$ is claimed to yield consistent asymptotically normal
   method-of-moments estimates; `lomax_pos_mean_infinite_var_counterexample` exhibits
   `lomaxJointMeasure 1 (3 / 2) (3 / 2) 1 (1 / 2)` with positive means $E[X] = E[Y] = 2$ yet
   infinite variances (`¬ MemLp Prod.fst 2 P` and `¬ MemLp Prod.snd 2 P`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_15769

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Lomax survival, density, acceleration, and smoothness -/

/-- The Lomax survival function `(1 + α * x) ^ (-lam)` on `[0, ∞)`, equal to `1` for `x < 0`. -/
def lomaxSurvival (α lam x : ℝ) : ℝ :=
  if 0 ≤ x then (1 + α * x) ^ (-lam) else 1

theorem lomaxSurvival_def (α lam x : ℝ) :
    lomaxSurvival α lam x = if 0 ≤ x then (1 + α * x) ^ (-lam) else 1 := by rfl

@[simp, grind =]
theorem lomaxSurvival_of_nonneg (α lam : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    lomaxSurvival α lam x = (1 + α * x) ^ (-lam) := by simp [lomaxSurvival, hx]

@[simp, grind =]
theorem lomaxSurvival_of_neg (α lam : ℝ) {x : ℝ} (hx : x < 0) :
    lomaxSurvival α lam x = 1 := by simp [lomaxSurvival, not_le.mpr hx]

theorem lomaxSurvival_zero (α lam : ℝ) : lomaxSurvival α lam 0 = 1 := by simp [lomaxSurvival]

/-- The Lomax probability density `α * lam * (1 + α * x) ^ (-(lam + 1))` on `(0, ∞)`, vanishing
on `(-∞, 0]`. -/
def lomaxDensity (α lam x : ℝ) : ℝ :=
  if 0 < x then α * lam * (1 + α * x) ^ (-(lam + 1)) else 0

theorem lomaxDensity_def (α lam x : ℝ) :
    lomaxDensity α lam x = if 0 < x then α * lam * (1 + α * x) ^ (-(lam + 1)) else 0 := by rfl

@[simp, grind =]
theorem lomaxDensity_of_pos (α lam : ℝ) {x : ℝ} (hx : 0 < x) :
    lomaxDensity α lam x = α * lam * (1 + α * x) ^ (-(lam + 1)) := by simp [lomaxDensity, hx]

@[simp, grind =]
theorem lomaxDensity_of_nonpos (α lam : ℝ) {x : ℝ} (hx : x ≤ 0) :
    lomaxDensity α lam x = 0 := by simp [lomaxDensity, not_lt.mpr hx]

/-- The Lomax upper-bound acceleration function `β(x) = γ * (1 + α * τ * x) ^ lam` on `[0, ∞)`,
equal to `γ` on `(-∞, 0)`. -/
def lomaxAccel (α lam γ τ x : ℝ) : ℝ :=
  if 0 ≤ x then γ * (1 + α * τ * x) ^ lam else γ

theorem lomaxAccel_def (α lam γ τ x : ℝ) :
    lomaxAccel α lam γ τ x = if 0 ≤ x then γ * (1 + α * τ * x) ^ lam else γ := by rfl

@[simp, grind =]
theorem lomaxAccel_of_nonneg (α lam γ τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    lomaxAccel α lam γ τ x = γ * (1 + α * τ * x) ^ lam := by simp [lomaxAccel, hx]

@[simp, grind =]
theorem lomaxAccel_of_neg (α lam γ τ : ℝ) {x : ℝ} (hx : x < 0) :
    lomaxAccel α lam γ τ x = γ := by simp [lomaxAccel, not_le.mpr hx]

theorem lomaxAccel_zero (α lam γ τ : ℝ) : lomaxAccel α lam γ τ 0 = γ := by simp [lomaxAccel]

/-- Agreement of `lomaxAccel` with the extreme-bound acceleration `afcAccel` at `c* = 1`. -/
theorem lomaxAccel_eq_afcAccel {α : ℝ} (hα : 0 < α) (lam γ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) :
    lomaxAccel α lam γ τ x = afcAccel γ 1 (lomaxSurvival α lam) τ x := by
  by_cases hx : 0 ≤ x
  · have hbase : 0 < 1 + α * τ * x := by positivity
    rw [lomaxAccel_of_nonneg _ _ _ _ hx, afcAccel_of_nonneg _ _ _ _ hx,
      lomaxSurvival_of_nonneg _ _ (mul_nonneg hτ hx), Real.rpow_one,
      show α * (τ * x) = α * τ * x by ring, Real.rpow_neg hbase.le, div_inv_eq_mul]
  · rw [lomaxAccel_of_neg _ _ _ _ (not_le.mp hx), afcAccel_of_neg _ _ _ _ (not_le.mp hx)]

/-- For `α > 0` and `lam > 0`, `(lomaxSurvival α lam, lomaxDensity α lam)` is a smooth lifetime
pair. -/
theorem isSmoothLifetimePair_lomax {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    IsSmoothLifetimePair (lomaxSurvival α lam) (lomaxDensity α lam) := by
  rw [isSmoothLifetimePair_iff]
  refine ⟨lomaxSurvival_zero α lam, ?_, ?_, ?_, fun x hx ↦ ?_,
    Measurable.ite measurableSet_Ioi (measurable_const.mul
      ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _)) measurable_const⟩
  · exact ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
      (Or.inl (by simp))).continuousWithinAt.congr
      (fun x hx ↦ lomaxSurvival_of_nonneg α lam hx) (by simp)
  · refine ((tendsto_rpow_neg_atTop hlam).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
        (Tendsto.const_mul_atTop hα tendsto_id))).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (lomaxSurvival_of_nonneg α lam hx).symm
  · intro x hx
    have hbase : 0 < 1 + α * x := by positivity
    have hd_lin : HasDerivAt (fun u : ℝ ↦ 1 + α * u) α x := by
      simpa using ((hasDerivAt_id x).const_mul α).const_add 1
    have hd_pow := hd_lin.rpow_const (p := -lam) (Or.inl hbase.ne')
    have heq : (fun u : ℝ ↦ (1 + α * u) ^ (-lam)) =ᶠ[𝓝 x] lomaxSurvival α lam := by
      filter_upwards [Ioi_mem_nhds hx] with u hu
      exact (lomaxSurvival_of_nonneg α lam (mem_Ioi.mp hu).le).symm
    refine (hd_pow.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    rw [lomaxDensity_of_pos α lam hx, show -(lam + 1) = -lam - 1 by ring]; ring
  · rw [lomaxDensity_of_pos α lam hx]; positivity

private lemma measurable_lomaxSurvival (α lam : ℝ) : Measurable (lomaxSurvival α lam) :=
  Measurable.ite measurableSet_Ici
    ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _) measurable_const

/-! ### Scale-score `S(t)` and direct `τ ∈ [0, 1]` hazard-ratio characterization -/

/-- Derivative of `t ↦ t * f₁(t)` for unit-scale Lomax density `f₁ = lomaxDensity 1 ν` on
`(0, ∞)`. -/
theorem deriv_mul_lomaxDensity_one (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun u : ℝ ↦ u * lomaxDensity 1 ν u) t =
      ν * (t + 1) ^ (-ν) * (1 - ν * t) / (t ^ 2 + 2 * t + 1) := by
  have ht1 : 0 < t + 1 := by linarith
  have heq : (fun u : ℝ ↦ u * lomaxDensity 1 ν u) =ᶠ[𝓝 t]
      fun u : ℝ ↦ (ν * u) * (u + 1) ^ (-(ν + 1)) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [lomaxDensity_of_pos 1 ν hu, one_mul, one_mul, add_comm 1 u]; ring
  have hd_u : HasDerivAt (fun u : ℝ ↦ ν * u) ν t := by simpa using (hasDerivAt_id t).const_mul ν
  have hd_pow : HasDerivAt (fun u : ℝ ↦ (u + 1) ^ (-(ν + 1)))
      (1 * -(ν + 1) * (t + 1) ^ (-(ν + 1) - 1)) t :=
    ((hasDerivAt_id' t).add_const (1 : ℝ)).rpow_const (p := -(ν + 1)) (Or.inl ht1.ne')
  have hd_prod : HasDerivAt (fun u : ℝ ↦ (ν * u) * (u + 1) ^ (-(ν + 1)))
      (ν * (t + 1) ^ (-(ν + 1)) + ν * t * (1 * -(ν + 1) * (t + 1) ^ (-(ν + 1) - 1))) t :=
    hd_u.mul hd_pow
  rw [(hd_prod.congr_of_eventuallyEq heq).deriv]
  have hr1 : (t + 1) ^ (-(ν + 1)) = (t + 1) ^ (-(ν + 1) - 1) * (t + 1) := by
    rw [← Real.rpow_add_one ht1.ne', show -(ν + 1) - 1 + 1 = -(ν + 1) by ring]
  have hr2 : (t + 1) ^ (-ν) = (t + 1) ^ (-(ν + 1) - 1) * (t + 1) ^ 2 := by
    rw [← Real.rpow_natCast (t + 1) 2, ← Real.rpow_add ht1]; congr 1; push_cast; ring
  rw [hr1, hr2, show t ^ 2 + 2 * t + 1 = (t + 1) ^ 2 by ring]
  have : (t + 1) ^ 2 ≠ 0 := pow_ne_zero 2 ht1.ne'
  rw [eq_div_iff this]; ring

/-- Sign of `[t f₁(t)]'` across the critical point `1 / ν` for `f₁ = lomaxDensity 1 ν`. -/
theorem deriv_mul_lomaxDensity_one_sign {ν : ℝ} (hν : 0 < ν) :
    (∀ t ∈ Ioo 0 (1 / ν), 0 < deriv (fun u : ℝ ↦ u * lomaxDensity 1 ν u) t) ∧
      deriv (fun u : ℝ ↦ u * lomaxDensity 1 ν u) (1 / ν) = 0 ∧
      (∀ t > 1 / ν, deriv (fun u : ℝ ↦ u * lomaxDensity 1 ν u) t < 0) := by
  refine ⟨fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · rw [deriv_mul_lomaxDensity_one ν ht.1]
    have h1 : 0 < 1 - ν * t := by linarith [(lt_div_iff₀' hν).mp ht.2]
    exact div_pos (mul_pos (mul_pos hν (Real.rpow_pos_of_pos (by linarith [ht.1]) _)) h1)
      (by nlinarith [ht.1])
  · rw [deriv_mul_lomaxDensity_one ν (by positivity),
      show 1 - ν * (1 / ν) = 0 by field_simp [hν.ne']; ring, mul_zero, zero_div]
  · rw [deriv_mul_lomaxDensity_one ν ((div_pos zero_lt_one hν).trans ht)]
    have h1 : 1 - ν * t < 0 := by linarith [(div_lt_iff₀' hν).mp ht]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos hν (Real.rpow_pos_of_pos (by linarith [div_pos zero_lt_one hν]) _)) h1)
      (by nlinarith [div_pos zero_lt_one hν])

/-- Closed form `S(t) = -(t + 1) / (ν * t - 1)` of the Lomax scale-score function away from
`1 / ν`. -/
theorem afcScaleScore_lomaxDensity_one {ν : ℝ} (hν : 0 < ν) {t : ℝ} (ht : 0 < t)
    (htν : t ≠ 1 / ν) :
    afcScaleScore (lomaxDensity 1 ν) t = -(t + 1) / (ν * t - 1) := by
  have ht1 : 0 < t + 1 := by linarith
  have hsub : ν * t - 1 ≠ 0 := fun h0 ↦ htν <| by
    have : ν * t = 1 := sub_eq_zero.mp h0
    exact (eq_div_iff hν.ne').mpr (by linarith)
  rw [afcScaleScore_apply, lomaxDensity_of_pos 1 ν ht, deriv_mul_lomaxDensity_one ν ht,
    show 1 + 1 * t = t + 1 by ring, show -(ν + 1) = -ν - 1 by ring,
    Real.rpow_sub_one ht1.ne' (-ν), show t ^ 2 + 2 * t + 1 = (t + 1) ^ 2 by ring]
  have hp : (t + 1) ^ (-ν) ≠ 0 := (Real.rpow_pos_of_pos ht1 _).ne'
  have h1 : 1 - ν * t ≠ 0 := fun h0 ↦ hsub (by linarith)
  field_simp; ring

/-- Strict monotonicity of the Lomax scale-score function on `(0, 1 / ν)` and on `(1 / ν, ∞)`. -/
theorem strictMonoOn_afcScaleScore_lomaxDensity_one {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (afcScaleScore (lomaxDensity 1 ν)) (Ioo 0 (1 / ν)) ∧
      StrictMonoOn (afcScaleScore (lomaxDensity 1 ν)) (Ioi (1 / ν)) := by
  have hdiff : ∀ {x y : ℝ}, ν * x - 1 ≠ 0 → ν * y - 1 ≠ 0 →
      -(y + 1) / (ν * y - 1) - -(x + 1) / (ν * x - 1) =
        (1 + ν) * (y - x) / ((ν * x - 1) * (ν * y - 1)) := fun {x y} hx hy ↦ by
    rw [div_sub_div _ _ hy hx]; congr 1 <;> ring
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rw [afcScaleScore_lomaxDensity_one hν hx.1 hx.2.ne,
      afcScaleScore_lomaxDensity_one hν hy.1 hy.2.ne, ← sub_pos]
    have ⟨hx', hy'⟩ : ν * x - 1 < 0 ∧ ν * y - 1 < 0 :=
      ⟨by linarith [(lt_div_iff₀' hν).mp hx.2], by linarith [(lt_div_iff₀' hν).mp hy.2]⟩
    rw [hdiff hx'.ne hy'.ne]
    exact div_pos (mul_pos (by positivity) (sub_pos.mpr hxy)) (mul_pos_of_neg_of_neg hx' hy')
  · have hx0 : 0 < x := (div_pos zero_lt_one hν).trans hx
    have hy0 : 0 < y := (div_pos zero_lt_one hν).trans hy
    rw [afcScaleScore_lomaxDensity_one hν hx0 (ne_of_gt hx),
      afcScaleScore_lomaxDensity_one hν hy0 (ne_of_gt hy), ← sub_pos]
    have ⟨hx', hy'⟩ : 0 < ν * x - 1 ∧ 0 < ν * y - 1 :=
      ⟨by linarith [(div_lt_iff₀' hν).mp hx], by linarith [(div_lt_iff₀' hν).mp hy]⟩
    rw [hdiff hx'.ne' hy'.ne']
    exact div_pos (mul_pos (by positivity) (sub_pos.mpr hxy)) (mul_pos hx' hy')

/-- Sharp lower bound `c* = inf_{0 < t < 1/ν} S(t) = 1` for the Lomax scale-score function. -/
theorem sInf_afcScaleScore_lomaxDensity_one_Ioo {ν : ℝ} (hν : 0 < ν) :
    sInf (afcScaleScore (lomaxDensity 1 ν) '' Ioo 0 (1 / ν)) = 1 := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ⟨_, ⟨1 / (2 * ν), ⟨by positivity, (one_div_lt_one_div (by positivity) hν).mpr (by linarith)⟩,
      rfl⟩⟩ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    rw [afcScaleScore_lomaxDensity_one hν ht.1 ht.2.ne]
    have h1 : 0 < 1 - ν * t := by linarith [(lt_div_iff₀' hν).mp ht.2]
    have hrw : -(t + 1) / (ν * t - 1) = (t + 1) / (1 - ν * t) := by
      rw [div_eq_div_iff (by linarith) h1.ne']; ring
    rw [hrw, le_div_iff₀ h1]; nlinarith [ht.1]
  · intro w hw
    have hw1 : 0 < w - 1 := sub_pos.mpr hw
    have hden : 0 < 1 + w * ν := by positivity
    let t := min (1 / (2 * ν)) ((w - 1) / (2 * (1 + w * ν)))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_lt : t < 1 / ν := (min_le_left _ _).trans_lt
      ((one_div_lt_one_div (by positivity) hν).mpr (by linarith))
    refine ⟨_, ⟨t, ⟨ht_pos, ht_lt⟩, rfl⟩, ?_⟩
    rw [afcScaleScore_lomaxDensity_one hν ht_pos ht_lt.ne]
    have h1 : 0 < 1 - ν * t := by linarith [(lt_div_iff₀' hν).mp ht_lt]
    have hrw : -(t + 1) / (ν * t - 1) = (t + 1) / (1 - ν * t) := by
      rw [div_eq_div_iff (by linarith) h1.ne']; ring
    rw [hrw, div_lt_iff₀ h1]
    have ht_le : t * (1 + w * ν) ≤ (w - 1) / 2 := by
      calc t * (1 + w * ν) ≤ (w - 1) / (2 * (1 + w * ν)) * (1 + w * ν) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le
        _ = (w - 1) / 2 := by rw [div_mul_eq_div_mul_one_div]; field_simp
    linarith

/-- Sharp upper bound `sup_{t > 1/ν} S(t) = -1 / ν` for the Lomax scale-score function. -/
theorem sSup_afcScaleScore_lomaxDensity_one_Ioi {ν : ℝ} (hν : 0 < ν) :
    sSup (afcScaleScore (lomaxDensity 1 ν) '' Ioi (1 / ν)) = -1 / ν := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨_, ⟨1 / ν + 1, by simp, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 < t := (div_pos zero_lt_one hν).trans ht
    rw [afcScaleScore_lomaxDensity_one hν ht0 (ne_of_gt ht)]
    have h1 : 0 < ν * t - 1 := by linarith [(div_lt_iff₀' hν).mp ht]
    rw [div_le_div_iff₀ h1 hν]; nlinarith
  · intro w hw
    have hδ : 0 < -1 / ν - w := sub_pos.mpr hw
    let t := 1 / ν + 1 + (1 + ν) / (ν ^ 2 * (-1 / ν - w))
    have ht : 1 / ν < t := by
      dsimp [t]; linarith [div_pos (by positivity : 0 < 1 + ν) (mul_pos (pow_pos hν 2) hδ)]
    have ht0 : 0 < t := (div_pos zero_lt_one hν).trans ht
    refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
    rw [afcScaleScore_lomaxDensity_one hν ht0 (ne_of_gt ht)]
    have h1 : 0 < ν * t - 1 := by linarith [(div_lt_iff₀' hν).mp ht]
    rw [lt_div_iff₀ h1]
    have hnt : ν * t - 1 = ν + (1 + ν) / (ν * (-1 / ν - w)) := by
      dsimp [t]; field_simp [hν.ne', hδ.ne']; ring
    have hgt : (1 + ν) / (ν * (-1 / ν - w)) < ν * t - 1 := by linarith
    have hmul := mul_lt_mul_of_pos_left hgt (mul_pos hν hδ)
    rw [mul_div_cancel₀ _ (mul_pos hν hδ).ne'] at hmul
    have hrel : ν * (-1 / ν - w) * (ν * t - 1) = -(ν * t - 1) - ν * (w * (ν * t - 1)) := by
      field_simp [hν.ne']
    have hid_t : ν * (-(t + 1)) = -(ν * t - 1) - (1 + ν) := by ring
    exact lt_of_mul_lt_mul_left
      (by linarith : ν * (w * (ν * t - 1)) < ν * (-(t + 1))) hν.le

/-- Strict monotonicity of the Lomax scaled hazard `ϕ(x) = x * α * lam / (α * x + 1)` on `(0, ∞)`.
-/
theorem strictMonoOn_scaledHazard_lomax {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    StrictMonoOn (scaledHazard (fun x ↦ α * lam / (α * x + 1))) (Ioi 0) := by
  intro x hx y hy hxy
  rw [scaledHazard_apply, scaledHazard_apply, ← sub_pos]
  have hx1 : 0 < α * x + 1 := by nlinarith [mem_Ioi.mp hx]
  have hy1 : 0 < α * y + 1 := by nlinarith [mem_Ioi.mp hy]
  have heq : y * (α * lam / (α * y + 1)) - x * (α * lam / (α * x + 1)) =
      α * lam * (y - x) / ((α * x + 1) * (α * y + 1)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_sub_div _ _ hy1.ne' hx1.ne']; congr 1 <;> ring
  rw [heq]
  exact div_pos (mul_pos (mul_pos hα hlam) (sub_pos.mpr hxy)) (mul_pos hx1 hy1)

/-- Direct characterization of the Lomax hazard-ratio bounds `0 ≤ r(x, τ) ≤ 1` (`∀ x > 0`) as
`τ ∈ [0, 1]`. -/
theorem lomax_hazardRatio_bounds_iff {α lam τ : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    (∀ x > 0, 0 ≤ hazardRatio (fun u ↦ α * lam / (α * u + 1)) x τ ∧
        hazardRatio (fun u ↦ α * lam / (α * u + 1)) x τ ≤ 1) ↔
      τ ∈ Icc 0 1 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hτ_neg
      push Not at hτ_neg
      let x := 1 / (-2 * α * τ)
      have hx : 0 < x := div_pos zero_lt_one (by nlinarith)
      have h0 := (h x hx).1
      have htx : α * (τ * x) + 1 = 1 / 2 := by
        dsimp [x]; have : τ ≠ 0 := hτ_neg.ne; field_simp; ring
      rw [hazardRatio_of_ne_zero _ _ hτ_neg.ne, htx, mul_div_assoc] at h0
      have hx1 : 0 < α * x + 1 := by positivity
      linarith [mul_neg_of_neg_of_pos hτ_neg (by positivity :
        0 < (α * lam / (1 / 2)) / (α * lam / (α * x + 1)))]
    · by_contra hτ_gt
      push Not at hτ_gt
      have h1 := (h 1 zero_lt_one).2
      have hτ_pos : 0 < τ := zero_lt_one.trans hτ_gt
      rw [hazardRatio_of_ne_zero _ _ hτ_pos.ne', mul_one] at h1
      have hd1 : 0 < α * τ + 1 := by positivity
      have hrw : τ * (α * lam / (α * τ + 1)) / (α * lam / (α * 1 + 1)) =
          τ * (α + 1) / (α * τ + 1) := by field_simp
      rw [hrw, div_le_one hd1] at h1
      linarith
  · rintro ⟨hτ0, hτ1⟩ x hx
    rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
    · simp
    · rw [hazardRatio_of_ne_zero _ _ hτ_pos.ne']
      have hrw : τ * (α * lam / (α * (τ * x) + 1)) / (α * lam / (α * x + 1)) =
          τ * (α * x + 1) / (α * τ * x + 1) := by field_simp
      rw [hrw]
      exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

/-! ### Bivariate Lomax density, positivity, log-likelihood, and marginals -/

/-- Exact bivariate Lomax density expression on `(0, ∞)²`, vanishing outside `(0, ∞)²`. -/
def lomaxJointDensity (α lam ν γ τ x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then
    ν * (1 + α * x) ^ (-3 * lam - 1) *
      (1 + γ * y * (1 + α * τ * x) ^ lam) ^ (-3 * ν - 4) *
      (α * γ ^ 2 * lam * τ * y * (ν + 1) * (1 + α * x) ^ (2 * lam + 1) *
          (1 + α * τ * x) ^ (2 * lam) *
          (1 + γ * y * (1 + α * τ * x) ^ lam) ^ (2 * ν + 2) / (1 + α * τ * x) -
        α * γ * lam * τ * (1 + α * x) ^ (2 * lam + 1) * (1 + α * τ * x) ^ lam *
          (1 + γ * y * (1 + α * τ * x) ^ lam) ^ (2 * ν + 3) / (1 + α * τ * x) +
        α * γ * lam * ((1 + α * x) ^ 2 * (1 + α * τ * x)) ^ lam *
          (1 + γ * y * (1 + α * τ * x) ^ lam) ^ (2 * ν + 3))
  else 0

theorem lomaxJointDensity_def (α lam ν γ τ x y : ℝ) :
    lomaxJointDensity α lam ν γ τ x y =
      if 0 < x ∧ 0 < y then
        ν * (1 + α * x) ^ (-3 * lam - 1) *
          (1 + γ * y * (1 + α * τ * x) ^ lam) ^ (-3 * ν - 4) *
          (α * γ ^ 2 * lam * τ * y * (ν + 1) * (1 + α * x) ^ (2 * lam + 1) *
              (1 + α * τ * x) ^ (2 * lam) *
              (1 + γ * y * (1 + α * τ * x) ^ lam) ^ (2 * ν + 2) / (1 + α * τ * x) -
            α * γ * lam * τ * (1 + α * x) ^ (2 * lam + 1) * (1 + α * τ * x) ^ lam *
              (1 + γ * y * (1 + α * τ * x) ^ lam) ^ (2 * ν + 3) / (1 + α * τ * x) +
            α * γ * lam * ((1 + α * x) ^ 2 * (1 + α * τ * x)) ^ lam *
              (1 + γ * y * (1 + α * τ * x) ^ lam) ^ (2 * ν + 3))
      else 0 := by rfl

/-- Exact Lomax log-likelihood functional `ℓ(α, lam, ν, γ, τ)` for a bivariate sample `obs`. -/
def lomaxLogLikelihood {n : ℕ} (obs : Fin n → ℝ × ℝ) (α lam ν γ τ : ℝ) : ℝ :=
  (n : ℝ) * Real.log ν -
    (3 * lam + 1) * ∑ i, Real.log (1 + α * (obs i).1) -
    (3 * ν + 4) * ∑ i, Real.log (1 + γ * (obs i).2 * (1 + α * τ * (obs i).1) ^ lam) +
    ∑ i, Real.log
      (α * γ ^ 2 * lam * τ * (obs i).2 * (ν + 1) *
          (1 + α * (obs i).1) ^ (2 * lam + 1) * (1 + α * τ * (obs i).1) ^ (2 * lam) /
          (1 + α * τ * (obs i).1) *
          (1 + γ * (obs i).2 * (1 + α * τ * (obs i).1) ^ lam) ^ (2 * ν + 2) -
        α * γ * lam * τ * (1 + α * (obs i).1) ^ (2 * lam + 1) *
          (1 + α * τ * (obs i).1) ^ lam / (1 + α * τ * (obs i).1) *
          (1 + γ * (obs i).2 * (1 + α * τ * (obs i).1) ^ lam) ^ (2 * ν + 3) +
        α * γ * lam * ((1 + α * (obs i).1) ^ 2 * (1 + α * τ * (obs i).1)) ^ lam *
          (1 + γ * (obs i).2 * (1 + α * τ * (obs i).1) ^ lam) ^ (2 * ν + 3))

theorem lomaxLogLikelihood_def {n : ℕ} (obs : Fin n → ℝ × ℝ) (α lam ν γ τ : ℝ) :
    lomaxLogLikelihood obs α lam ν γ τ =
      (n : ℝ) * Real.log ν -
        (3 * lam + 1) * ∑ i, Real.log (1 + α * (obs i).1) -
        (3 * ν + 4) * ∑ i, Real.log (1 + γ * (obs i).2 * (1 + α * τ * (obs i).1) ^ lam) +
        ∑ i, Real.log
          (α * γ ^ 2 * lam * τ * (obs i).2 * (ν + 1) *
              (1 + α * (obs i).1) ^ (2 * lam + 1) * (1 + α * τ * (obs i).1) ^ (2 * lam) /
              (1 + α * τ * (obs i).1) *
              (1 + γ * (obs i).2 * (1 + α * τ * (obs i).1) ^ lam) ^ (2 * ν + 2) -
            α * γ * lam * τ * (1 + α * (obs i).1) ^ (2 * lam + 1) *
              (1 + α * τ * (obs i).1) ^ lam / (1 + α * τ * (obs i).1) *
              (1 + γ * (obs i).2 * (1 + α * τ * (obs i).1) ^ lam) ^ (2 * ν + 3) +
            α * γ * lam * ((1 + α * (obs i).1) ^ 2 * (1 + α * τ * (obs i).1)) ^ lam *
              (1 + γ * (obs i).2 * (1 + α * τ * (obs i).1) ^ lam) ^ (2 * ν + 3)) := by rfl

/-- Canonical planar probability measure on `ℝ × ℝ` for the bivariate Lomax AFC model. -/
def lomaxJointMeasure (α lam ν γ τ : ℝ) : Measure (ℝ × ℝ) :=
  afcJointMeasure (lomaxSurvival α lam) (lomaxDensity α lam) (lomaxDensity 1 ν)
    (lomaxAccel α lam γ τ) (fun x ↦ α * lam * τ * γ * (1 + α * τ * x) ^ (lam - 1))

theorem lomaxJointMeasure_def (α lam ν γ τ : ℝ) :
    lomaxJointMeasure α lam ν γ τ =
      afcJointMeasure (lomaxSurvival α lam) (lomaxDensity α lam) (lomaxDensity 1 ν)
        (lomaxAccel α lam γ τ) (fun x ↦ α * lam * τ * γ * (1 + α * τ * x) ^ (lam - 1)) := by rfl

private lemma lomaxBracket_factor {α lam ν γ τ x y : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : 0 ≤ τ) (hx : 0 < x) (hy : 0 < y) :
    α * γ ^ 2 * lam * τ * y * (ν + 1) * (1 + α * x) ^ (2 * lam + 1) *
          (1 + α * τ * x) ^ (2 * lam) *
          (1 + γ * y * (1 + α * τ * x) ^ lam) ^ (2 * ν + 2) / (1 + α * τ * x) -
        α * γ * lam * τ * (1 + α * x) ^ (2 * lam + 1) * (1 + α * τ * x) ^ lam *
          (1 + γ * y * (1 + α * τ * x) ^ lam) ^ (2 * ν + 3) / (1 + α * τ * x) +
        α * γ * lam * ((1 + α * x) ^ 2 * (1 + α * τ * x)) ^ lam *
          (1 + γ * y * (1 + α * τ * x) ^ lam) ^ (2 * ν + 3) =
      α * γ * lam * (1 + α * x) ^ (2 * lam) * (1 + α * τ * x) ^ (lam - 1) *
        (1 + γ * y * (1 + α * τ * x) ^ lam) ^ (2 * ν + 2) *
        (γ * (1 + α * τ * x) ^ lam * y * (τ * ν * (1 + α * x) + (1 + α * τ * x)) +
          (1 - τ)) := by
  set A := 1 + α * x
  set T := 1 + α * τ * x
  set C := 1 + γ * y * T ^ lam
  have ⟨hA, hT, hC⟩ : 0 < A ∧ 0 < T ∧ 0 < C := ⟨by positivity, by positivity, by positivity⟩
  have hA1 : A ^ (2 * lam + 1) = A ^ (2 * lam) * A := Real.rpow_add_one hA.ne' (2 * lam)
  have hA2 : (A ^ 2 * T) ^ lam = A ^ (2 * lam) * (T ^ (lam - 1) * T) := by
    rw [Real.mul_rpow (sq_nonneg A) hT.le, ← Real.rpow_natCast A 2, ← Real.rpow_mul hA.le,
      show (2 : ℕ) * lam = 2 * lam by push_cast; ring,
      show T ^ lam = T ^ (lam - 1 + 1) by congr 1; ring, Real.rpow_add_one hT.ne']
  have hT1 : T ^ (2 * lam) = T ^ (lam - 1) * T ^ lam * T := by
    rw [← Real.rpow_add hT, ← Real.rpow_add_one hT.ne']; congr 1; ring
  have hT2 : T ^ lam / T = T ^ (lam - 1) := (Real.rpow_sub_one hT.ne' lam).symm
  have hC1 : C ^ (2 * ν + 3) = C ^ (2 * ν + 2) * C := by
    rw [show 2 * ν + 3 = (2 * ν + 2) + 1 by ring, Real.rpow_add_one hC.ne']
  rw [hA1, hA2, hC1, hT1]
  have hdiv1 : α * γ ^ 2 * lam * τ * y * (ν + 1) * (A ^ (2 * lam) * A) *
      (T ^ (lam - 1) * T ^ lam * T) * C ^ (2 * ν + 2) / T =
      α * γ ^ 2 * lam * τ * y * (ν + 1) * (A ^ (2 * lam) * A) *
      (T ^ (lam - 1) * T ^ lam) * C ^ (2 * ν + 2) := by field_simp
  have hdiv2 : α * γ * lam * τ * (A ^ (2 * lam) * A) * T ^ lam * (C ^ (2 * ν + 2) * C) / T =
      α * γ * lam * τ * (A ^ (2 * lam) * A) * (T ^ lam / T) * (C ^ (2 * ν + 2) * C) := by ring
  rw [hdiv1, hdiv2, hT2]; dsimp [A, T, C]; ring

/-- Identity between `afcJointDensity` and `lomaxJointDensity`. -/
theorem afcJointDensity_lomax_eq {α γ τ : ℝ} (lam ν : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) (hτ : 0 ≤ τ) (x y : ℝ) :
    afcJointDensity (lomaxSurvival α lam) (lomaxDensity α lam) (lomaxDensity 1 ν)
      (lomaxAccel α lam γ τ) (fun u ↦ α * lam * τ * γ * (1 + α * τ * u) ^ (lam - 1)) x y =
      lomaxJointDensity α lam ν γ τ x y := by
  by_cases hxy : 0 < x ∧ 0 < y
  · rcases hxy with ⟨hx, hy⟩
    rw [afcJointDensity_of_pos _ _ _ _ _ hx hy, lomaxJointDensity_def]
    simp only [hx, hy, and_self, ↓reduceIte]
    rw [lomaxBracket_factor (lam := lam) (ν := ν) hα hγ hτ hx hy,
      lomaxSurvival_of_nonneg _ _ hx.le, lomaxDensity_of_pos _ _ hx,
      lomaxAccel_of_nonneg _ _ _ _ hx.le]
    set A := 1 + α * x; set T := 1 + α * τ * x
    have ⟨hA, hT, hBy⟩ : 0 < A ∧ 0 < T ∧ 0 < γ * T ^ lam * y :=
      ⟨by positivity, by positivity, by positivity⟩
    rw [lomaxDensity_of_pos 1 ν hBy, deriv_mul_lomaxDensity_one ν hBy]
    set C := 1 + γ * y * T ^ lam
    have hC : 0 < C := by positivity
    rw [show 1 + 1 * (γ * T ^ lam * y) = C by dsimp [C]; ring,
      show γ * T ^ lam * y + 1 = C by dsimp [C]; ring,
      show (γ * T ^ lam * y) ^ 2 + 2 * (γ * T ^ lam * y) + 1 = C ^ 2 by dsimp [C]; ring]
    have hAr1 : A ^ (-3 * lam - 1) * A ^ (2 * lam) = A ^ (-(lam + 1)) := by
      rw [← Real.rpow_add hA]; congr 1; ring
    have hAr2 : A ^ (-lam) = A ^ (-(lam + 1)) * A := by
      rw [← Real.rpow_add_one hA.ne']; congr 1; ring
    have hCr1 : C ^ (-3 * ν - 4) * C ^ (2 * ν + 2) = C ^ (-ν - 2) := by
      rw [← Real.rpow_add hC]; congr 1; ring
    have hCr2 : C ^ (-(ν + 1)) = C ^ (-ν - 2) * C := by
      rw [← Real.rpow_add_one hC.ne']; congr 1; ring
    have hCr3 : C ^ (-ν) / C ^ 2 = C ^ (-ν - 2) := by
      rw [← Real.rpow_natCast C 2, ← Real.rpow_sub hC]; congr 1
    have hTr : T ^ lam = T ^ (lam - 1) * T := by rw [← Real.rpow_add_one hT.ne']; congr 1; ring
    rw [show ν * C ^ (-ν) * (1 - ν * (γ * T ^ lam * y)) / C ^ 2 =
        ν * (C ^ (-ν) / C ^ 2) * (1 - ν * (γ * T ^ lam * y)) by ring, hCr3, hCr2, hAr2]
    have hrhs : ν * A ^ (-3 * lam - 1) * C ^ (-3 * ν - 4) *
        (α * γ * lam * A ^ (2 * lam) * T ^ (lam - 1) * C ^ (2 * ν + 2) *
          (γ * T ^ lam * y * (τ * ν * A + T) + (1 - τ))) =
        α * γ * lam * ν * (A ^ (-3 * lam - 1) * A ^ (2 * lam)) * T ^ (lam - 1) *
          (C ^ (-3 * ν - 4) * C ^ (2 * ν + 2)) *
          (γ * T ^ lam * y * (τ * ν * A + T) + (1 - τ)) := by ring
    rw [hrhs, hAr1, hCr1]; conv_lhs => arg 1; arg 2; rw [hTr]
    dsimp [A, T, C]; ring
  · simp [afcJointDensity_def, lomaxJointDensity_def, hxy]

/-- Strict positivity of `lomaxJointDensity` on `(0, ∞)²` for all `τ ∈ [0, 1]`. -/
theorem lomaxJointDensity_pos {α lam ν γ τ x y : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    (hx : 0 < x) (hy : 0 < y) :
    0 < lomaxJointDensity α lam ν γ τ x y := by
  rcases hτ with ⟨hτ0, hτ1⟩
  rw [lomaxJointDensity_def]
  simp only [hx, hy, and_self, ↓reduceIte]
  rw [lomaxBracket_factor (lam := lam) (ν := ν) hα hγ hτ0 hx hy]
  have : 0 ≤ 1 - τ := sub_nonneg.mpr hτ1
  positivity

/-- Sum of log-densities equals `lomaxLogLikelihood` for positive sample observations. -/
theorem sum_log_lomaxJointDensity_eq_lomaxLogLikelihood {n : ℕ} {obs : Fin n → ℝ × ℝ}
    {α lam ν γ τ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ)
    (hτ : τ ∈ Icc 0 1) (hobs : ∀ i, 0 < (obs i).1 ∧ 0 < (obs i).2) :
    (∑ i, Real.log (lomaxJointDensity α lam ν γ τ (obs i).1 (obs i).2)) =
      lomaxLogLikelihood obs α lam ν γ τ := by
  have hterm : ∀ i : Fin n, Real.log (lomaxJointDensity α lam ν γ τ (obs i).1 (obs i).2) =
      Real.log ν - (3 * lam + 1) * Real.log (1 + α * (obs i).1) -
        (3 * ν + 4) * Real.log (1 + γ * (obs i).2 * (1 + α * τ * (obs i).1) ^ lam) +
        Real.log (α * γ ^ 2 * lam * τ * (obs i).2 * (ν + 1) *
            (1 + α * (obs i).1) ^ (2 * lam + 1) * (1 + α * τ * (obs i).1) ^ (2 * lam) /
            (1 + α * τ * (obs i).1) *
            (1 + γ * (obs i).2 * (1 + α * τ * (obs i).1) ^ lam) ^ (2 * ν + 2) -
          α * γ * lam * τ * (1 + α * (obs i).1) ^ (2 * lam + 1) *
            (1 + α * τ * (obs i).1) ^ lam / (1 + α * τ * (obs i).1) *
            (1 + γ * (obs i).2 * (1 + α * τ * (obs i).1) ^ lam) ^ (2 * ν + 3) +
          α * γ * lam * ((1 + α * (obs i).1) ^ 2 * (1 + α * τ * (obs i).1)) ^ lam *
            (1 + γ * (obs i).2 * (1 + α * τ * (obs i).1) ^ lam) ^ (2 * ν + 3)) := by
    intro i
    obtain ⟨hx, hy⟩ := hobs i
    have hfpos := lomaxJointDensity_pos hα hlam hν hγ hτ hx hy
    rw [lomaxJointDensity_def] at hfpos ⊢
    simp only [hx, hy, and_self, ↓reduceIte] at hfpos ⊢
    have hτ0 : 0 ≤ τ := hτ.1
    have hA : 0 < 1 + α * (obs i).1 := by positivity
    have hC : 0 < 1 + γ * (obs i).2 * (1 + α * τ * (obs i).1) ^ lam := by positivity
    have hp1 : 0 < ν * (1 + α * (obs i).1) ^ (-3 * lam - 1) := by positivity
    have hp2 : 0 < ν * (1 + α * (obs i).1) ^ (-3 * lam - 1) *
        (1 + γ * (obs i).2 * (1 + α * τ * (obs i).1) ^ lam) ^ (-3 * ν - 4) := by positivity
    have hbr := pos_of_mul_pos_right hfpos hp2.le
    rw [Real.log_mul hp2.ne' hbr.ne', Real.log_mul hp1.ne' (Real.rpow_pos_of_pos hC _).ne',
      Real.log_mul hν.ne' (Real.rpow_pos_of_pos hA _).ne', Real.log_rpow hA, Real.log_rpow hC]
    congr 1
    · ring
    · congr 1; ring
  simp_rw [hterm]
  rw [lomaxLogLikelihood_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum]

private lemma lomax_afc_side_conditions {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    Tendsto (fun t : ℝ ↦ t * lomaxDensity 1 ν t) atTop (𝓝 0) ∧
      (∀ t > 0, DifferentiableAt ℝ (lomaxDensity 1 ν) t) ∧
      ContinuousWithinAt (fun t : ℝ ↦ t * lomaxDensity 1 ν t) (Ici 0) 0 ∧
      ContinuousWithinAt (lomaxAccel α lam γ τ) (Ici 0) 0 ∧
      (∀ x ≥ 0, 0 < lomaxAccel α lam γ τ x) ∧
      (∀ x > 0, HasDerivAt (lomaxAccel α lam γ τ)
        (α * lam * τ * γ * (1 + α * τ * x) ^ (lam - 1)) x) ∧
      Measurable (lomaxAccel α lam γ τ) ∧
      Measurable (fun x : ℝ ↦ α * lam * τ * γ * (1 + α * τ * x) ^ (lam - 1)) ∧
      (∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity (lomaxSurvival α lam) (lomaxDensity α lam)
        (lomaxDensity 1 ν) (lomaxAccel α lam γ τ)
        (fun x ↦ α * lam * τ * γ * (1 + α * τ * x) ^ (lam - 1)) x y) := by
  rcases hτ with ⟨hτ0, hτ1⟩
  refine ⟨?_, ?_, ?_, ?_, fun x hx ↦ ?_, ?_, ?_,
    measurable_const.mul ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _),
    fun x hx y hy ↦ ?_⟩
  · have hup := ((tendsto_rpow_neg_atTop hν).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)).const_mul ν
    rw [mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [lomaxDensity_of_pos 1 ν ht]; positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [lomaxDensity_of_pos 1 ν ht, one_mul, one_mul]
      have h1t : 0 < 1 + t := by linarith
      have hr : (1 + t) * (1 + t) ^ (-(ν + 1)) = (1 + t) ^ (-ν) := by
        rw [mul_comm, ← Real.rpow_add_one h1t.ne']; congr 1; ring
      calc t * (ν * (1 + t) ^ (-(ν + 1))) ≤ (1 + t) * (ν * (1 + t) ^ (-(ν + 1))) := by
            gcongr; linarith
        _ = ν * (1 + t) ^ (-ν) := by rw [← hr]; ring
  · intro t ht
    have hd : HasDerivAt (fun u : ℝ ↦ ν * (1 + u) ^ (-(ν + 1)))
        (ν * (1 * -(ν + 1) * (1 + t) ^ (-(ν + 1) - 1))) t :=
      (((hasDerivAt_id' t).const_add (1 : ℝ)).rpow_const (p := -(ν + 1))
        (Or.inl (by linarith))).const_mul ν
    refine hd.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [lomaxDensity_of_pos 1 ν hu, one_mul, one_mul]
  · have hc0 : ContinuousAt (fun t : ℝ ↦ t * (ν * (1 + t) ^ (-(ν + 1)))) 0 :=
      continuousAt_id.mul (continuousAt_const.mul
        ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))))
    refine hc0.continuousWithinAt.congr (fun t ht ↦ ?_) (by simp)
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · simp
    · rw [lomaxDensity_of_pos 1 ν ht_pos, one_mul, one_mul]
  · exact (continuousAt_const.mul
      ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
        (Or.inl (by simp)))).continuousWithinAt.congr
      (fun x hx ↦ lomaxAccel_of_nonneg _ _ _ _ hx) (by simp)
  · rw [lomaxAccel_of_nonneg _ _ _ _ hx]; positivity
  · intro x hx
    have hbase : 0 < 1 + α * τ * x := by positivity
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + α * τ * u) (α * τ) x := by
      simpa using ((hasDerivAt_id x).const_mul (α * τ)).const_add 1
    have hd := (hlin.rpow_const (p := lam) (Or.inl hbase.ne')).const_mul γ
    have heq : (fun u : ℝ ↦ γ * (1 + α * τ * u) ^ lam) =ᶠ[𝓝 x] lomaxAccel α lam γ τ := by
      filter_upwards [Ioi_mem_nhds hx] with u hu
      exact (lomaxAccel_of_nonneg _ _ _ _ (mem_Ioi.mp hu).le).symm
    exact (hd.congr_of_eventuallyEq heq.symm).congr_deriv (by ring)
  · exact Measurable.ite measurableSet_Ici (measurable_const.mul
      ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _)) measurable_const
  · rw [afcJointDensity_lomax_eq lam ν hα hγ hτ0]
    exact (lomaxJointDensity_pos hα hlam hν hγ ⟨hτ0, hτ1⟩ hx hy).le

/-- For `α, lam, ν, γ > 0` and `τ ∈ [0, 1]`, `lomaxJointMeasure` is a probability measure. -/
theorem isProbabilityMeasure_lomaxJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    IsProbabilityMeasure (lomaxJointMeasure α lam ν γ τ) := by
  obtain ⟨htf, hfd, hfc, _, hβp, _, hβm, hβ'm, hnn⟩ :=
    lomax_afc_side_conditions hα hlam hν hγ hτ
  exact isProbabilityMeasure_afcJointMeasure (isSmoothLifetimePair_lomax hα hlam)
    (isSmoothLifetimePair_lomax zero_lt_one hν) htf hfd hfc (measurable_lomaxSurvival α lam)
    hβp hβm hβ'm hnn

/-- Joint survival formula `P(X > x, Y > y) = (1 + α x)^{-lam} (1 + γ (1 + α τ x)^lam y)^{-ν}`
for `lomaxJointMeasure` on `[0, ∞)²`. -/
theorem jointSurvival_lomaxJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    jointSurvival (lomaxJointMeasure α lam ν γ τ) x y =
      (1 + α * x) ^ (-lam) * (1 + γ * (1 + α * τ * x) ^ lam * y) ^ (-ν) := by
  obtain ⟨htf, hfd, hfc, hβc, hβp, hβd, hβm, hβ'm, hnn⟩ :=
    lomax_afc_side_conditions hα hlam hν hγ hτ
  have hnn_y : 0 ≤ γ * (1 + α * τ * x) ^ lam * y := by have := hτ.1; positivity
  rw [lomaxJointMeasure_def, jointSurvival_afcJointMeasure (isSmoothLifetimePair_lomax hα hlam)
    (isSmoothLifetimePair_lomax zero_lt_one hν) htf hfd hfc (measurable_lomaxSurvival α lam)
    hβc hβp hβd hβm hβ'm hnn hx hy, lomaxSurvival_of_nonneg _ _ hx,
    lomaxAccel_of_nonneg _ _ _ _ hx, lomaxSurvival_of_nonneg 1 ν hnn_y, one_mul]

/-- The coordinate projections `(Prod.fst, Prod.snd)` on `lomaxJointMeasure` satisfy
`HasAcceleratedFailureConditionals`. -/
theorem hasAcceleratedFailureConditionals_lomaxJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    HasAcceleratedFailureConditionals Prod.fst Prod.snd
      (lomaxJointMeasure α lam ν γ τ) (lomaxSurvival α lam) (lomaxSurvival 1 ν)
      (lomaxAccel α lam γ τ) := by
  obtain ⟨htf, hfd, hfc, hβc, hβp, hβd, hβm, hβ'm, hnn⟩ :=
    lomax_afc_side_conditions hα hlam hν hγ hτ
  exact hasAcceleratedFailureConditionals_afcJointMeasure (isSmoothLifetimePair_lomax hα hlam)
    (isSmoothLifetimePair_lomax zero_lt_one hν) htf hfd hfc (measurable_lomaxSurvival α lam)
    hβc hβp hβd hβm hβ'm hnn

private lemma survivalFun_generalizedParetoMeasure_lomax {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (t : ℝ) :
    survivalFun (TauCeti.Probability.generalizedParetoMeasure (1 / (c * m)) (1 / m)) t =
      if 0 < t then (1 + c * t) ^ (-m) else 1 := by
  have hs : 0 < 1 / (c * m) := by positivity
  rw [survivalFun_def]
  by_cases ht : 0 < t
  · have harg : 1 + 1 / m * t / (1 / (c * m)) = 1 + c * t := by field_simp
    have hexp : -1 / (1 / m) = -m := by field_simp
    simp only [ht, ↓reduceIte]
    rw [TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero hs
      (one_div_ne_zero hm.ne') ht.le (by rw [harg]; positivity), harg, hexp, sub_sub_cancel]
  · simp only [ht, ↓reduceIte]
    rw [TauCeti.Probability.cdf_generalizedParetoMeasure_of_nonpos hs _ (not_lt.mp ht), sub_zero]

/-- First marginal law of `lomaxJointMeasure` as
`generalizedParetoMeasure (1 / (α * lam)) (1 / lam)`. -/
theorem fst_lomaxJointMeasure_eq {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (lomaxJointMeasure α lam ν γ τ).fst =
      TauCeti.Probability.generalizedParetoMeasure (1 / (α * lam)) (1 / lam) := by
  have : IsProbabilityMeasure (lomaxJointMeasure α lam ν γ τ) :=
    isProbabilityMeasure_lomaxJointMeasure hα hlam hν hγ hτ
  have : IsProbabilityMeasure (lomaxJointMeasure α lam ν γ τ).fst := ⟨by
    rw [Measure.fst, Measure.map_apply measurable_fst .univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure
      (TauCeti.Probability.generalizedParetoMeasure (1 / (α * lam)) (1 / lam)) :=
    TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure (by positivity) _
  obtain ⟨htf, hfd, hfc, hβc, hβp, hβd, hβm, hβ'm, hnn⟩ :=
    lomax_afc_side_conditions hα hlam hν hγ hτ
  refine (survivalFun_eq_iff _ _).mp fun x ↦ ?_
  rw [lomaxJointMeasure_def, survivalFun_fst_afcJointMeasure
    (isSmoothLifetimePair_lomax hα hlam) (isSmoothLifetimePair_lomax zero_lt_one hν) htf hfd
    hfc (measurable_lomaxSurvival α lam) hβc hβp hβd hβm hβ'm hnn x,
    survivalFun_generalizedParetoMeasure_lomax hα hlam x]
  by_cases hx : 0 < x <;> [simp [hx, hx.le]; simp [hx]]

/-- `HasLaw` form of the first marginal of `lomaxJointMeasure`. -/
theorem hasLaw_fst_lomaxJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    HasLaw Prod.fst (TauCeti.Probability.generalizedParetoMeasure (1 / (α * lam)) (1 / lam))
      (lomaxJointMeasure α lam ν γ τ) := by
  rw [← fst_lomaxJointMeasure_eq hα hlam hν hγ hτ, Measure.fst]
  exact hasLaw_map measurable_fst.aemeasurable

/-- Second marginal law of `lomaxJointMeasure` as
`generalizedParetoMeasure (1 / (γ * ν)) (1 / ν)`. -/
theorem snd_lomaxJointMeasure_eq {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (lomaxJointMeasure α lam ν γ τ).snd =
      TauCeti.Probability.generalizedParetoMeasure (1 / (γ * ν)) (1 / ν) := by
  have : IsProbabilityMeasure (lomaxJointMeasure α lam ν γ τ) :=
    isProbabilityMeasure_lomaxJointMeasure hα hlam hν hγ hτ
  have : IsProbabilityMeasure (lomaxJointMeasure α lam ν γ τ).snd := ⟨by
    rw [Measure.snd, Measure.map_apply measurable_snd .univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure
      (TauCeti.Probability.generalizedParetoMeasure (1 / (γ * ν)) (1 / ν)) :=
    TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure (by positivity) _
  obtain ⟨htf, hfd, hfc, hβc, hβp, hβd, hβm, hβ'm, hnn⟩ :=
    lomax_afc_side_conditions hα hlam hν hγ hτ
  refine (survivalFun_eq_iff _ _).mp fun y ↦ ?_
  rw [lomaxJointMeasure_def, survivalFun_snd_afcJointMeasure
    (isSmoothLifetimePair_lomax hα hlam) (isSmoothLifetimePair_lomax zero_lt_one hν) htf hfd
    hfc (measurable_lomaxSurvival α lam) hβc hβp hβd hβm hβ'm hnn y,
    survivalFun_generalizedParetoMeasure_lomax hγ hν y]
  by_cases hy : 0 < y <;> [simp [hy, (mul_pos hγ hy).le]; simp [hy]]

/-- `HasLaw` form of the second marginal of `lomaxJointMeasure`. -/
theorem hasLaw_snd_lomaxJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    HasLaw Prod.snd (TauCeti.Probability.generalizedParetoMeasure (1 / (γ * ν)) (1 / ν))
      (lomaxJointMeasure α lam ν γ τ) := by
  rw [← snd_lomaxJointMeasure_eq hα hlam hν hγ hτ, Measure.snd]
  exact hasLaw_map measurable_snd.aemeasurable

/-! ### Marginal moments, `${}_2F_1` covariance & correlation, and `[-1/2, 0]` range -/

/-- First marginal expectation `E[X] = 1 / (α * (lam - 1))` for `lam > 1`. -/
theorem integral_fst_lomaxJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 1 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (∫ p, p.1 ∂lomaxJointMeasure α lam ν γ τ) = 1 / (α * (lam - 1)) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  rw [(hasLaw_fst_lomaxJointMeasure hα hlam0 hν hγ hτ).integral_eq,
    TauCeti.Probability.integral_id_generalizedParetoMeasure (by positivity)
      ((div_lt_one hlam0).mpr hlam)]
  have : 0 < lam - 1 := by linarith
  field_simp

/-- Second marginal expectation `E[Y] = 1 / (γ * (ν - 1))` for `ν > 1`. -/
theorem integral_snd_lomaxJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 1 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (∫ p, p.2 ∂lomaxJointMeasure α lam ν γ τ) = 1 / (γ * (ν - 1)) := by
  have hν0 : 0 < ν := zero_lt_one.trans hν
  rw [(hasLaw_snd_lomaxJointMeasure hα hlam hν0 hγ hτ).integral_eq,
    TauCeti.Probability.integral_id_generalizedParetoMeasure (by positivity)
      ((div_lt_one hν0).mpr hν)]
  have : 0 < ν - 1 := by linarith
  field_simp

/-- First marginal variance `Var(X) = lam / (α ^ 2 * (lam - 1) ^ 2 * (lam - 2))` for `lam > 2`. -/
theorem variance_fst_lomaxJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 2 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    Var[Prod.fst; lomaxJointMeasure α lam ν γ τ] =
      lam / (α ^ 2 * (lam - 1) ^ 2 * (lam - 2)) := by
  have hlam0 : 0 < lam := by linarith
  have hξ : 2 * (1 / lam) < 1 := by rw [mul_one_div, div_lt_one hlam0]; exact hlam
  rw [(hasLaw_fst_lomaxJointMeasure hα hlam0 hν hγ hτ).variance_eq,
    TauCeti.Probability.variance_id_generalizedParetoMeasure (by positivity) hξ]
  have ⟨_, _⟩ : 0 < lam - 1 ∧ 0 < lam - 2 := ⟨by linarith, by linarith⟩
  field_simp

/-- Second marginal variance `Var(Y) = ν / (γ ^ 2 * (ν - 1) ^ 2 * (ν - 2))` for `ν > 2`. -/
theorem variance_snd_lomaxJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 2 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    Var[Prod.snd; lomaxJointMeasure α lam ν γ τ] =
      ν / (γ ^ 2 * (ν - 1) ^ 2 * (ν - 2)) := by
  have hν0 : 0 < ν := by linarith
  have hξ : 2 * (1 / ν) < 1 := by rw [mul_one_div, div_lt_one hν0]; exact hν
  rw [(hasLaw_snd_lomaxJointMeasure hα hlam hν0 hγ hτ).variance_eq,
    TauCeti.Probability.variance_id_generalizedParetoMeasure (by positivity) hξ]
  have ⟨_, _⟩ : 0 < ν - 1 ∧ 0 < ν - 2 := ⟨by linarith, by linarith⟩
  field_simp

private lemma integrableOn_and_integral_Ioi_lomax_tail {β m : ℝ} (hβ : 0 < β) (hm : 1 < m) :
    IntegrableOn (fun y : ℝ ↦ (1 + β * y) ^ (-m)) (Ioi 0) ∧
      (∫ y in Ioi 0, (1 + β * y) ^ (-m)) = 1 / (β * (m - 1)) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  let F : ℝ → ℝ := fun y ↦ -(1 + β * y) ^ (-(m - 1)) / (β * (m - 1))
  have hF_cont : ContinuousWithinAt F (Ici 0) 0 :=
    (((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
      (Or.inl (by simp))).neg.div_const _).continuousWithinAt
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have hr := (((tendsto_rpow_neg_atTop hm1).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
        (Tendsto.const_mul_atTop hβ tendsto_id))).neg).div_const (β * (m - 1))
    rw [neg_zero, zero_div] at hr; exact hr
  have hF_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt F ((1 + β * y) ^ (-m)) y := by
    intro y hy
    have hbase : 0 < 1 + β * y := by nlinarith [mem_Ioi.mp hy]
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + β * u) β y := by
      simpa using ((hasDerivAt_id y).const_mul β).const_add 1
    refine (((hlin.rpow_const (p := -(m - 1)) (Or.inl hbase.ne')).neg).div_const
      (β * (m - 1))).congr_deriv ?_
    rw [show -(m - 1) - 1 = -m by ring]; field_simp
  have hnn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ (1 + β * y) ^ (-m) := fun y hy ↦ by
    have : 0 < 1 + β * y := by nlinarith [mem_Ioi.mp hy]
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hF_cont hF_deriv hnn hF_top, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hF_cont hF_deriv hnn hF_top]
  dsimp [F]; rw [mul_zero, add_zero, Real.one_rpow]; ring

private lemma ordinaryHypergeometric_lomax_at_one {lam : ℝ} (hlam : 1 < lam) :
    ordinaryHypergeometric lam 1 (2 * lam) (1 : ℝ) = (2 * lam - 1) / (lam - 1) := by
  have hc : ∀ n : ℕ, 2 * lam + n ≠ 0 := fun n ↦ by positivity
  have hcab : 0 < 2 * lam - lam - 1 := by linarith
  have htsum : ordinaryHypergeometric lam 1 (2 * lam) (1 : ℝ) =
      ∑' n : ℕ, ordinaryHypergeometricCoefficient lam 1 (2 * lam) n := by
    rw [congr_fun (ordinaryHypergeometric_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ) (a := lam) (b := 1)
      (c := 2 * lam)) 1]
    exact tsum_congr fun n ↦ by simp [ordinaryHypergeometricCoefficient]
  rw [htsum, Real.tsum_ordinaryHypergeometricCoefficient hc hcab,
    show 2 * lam - lam - 1 = lam - 1 by ring, show 2 * lam - lam = lam by ring]
  have hG1 : 0 < Real.Gamma (lam - 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (2 * lam - 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG2_step : Real.Gamma (2 * lam) = (2 * lam - 1) * Real.Gamma (2 * lam - 1) := by
    conv_lhs => rw [show 2 * lam = (2 * lam - 1) + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  have hG1_step : Real.Gamma lam = (lam - 1) * Real.Gamma (lam - 1) := by
    conv_lhs => rw [show lam = (lam - 1) + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  rw [hG2_step, hG1_step]
  have : 0 < lam - 1 := by linarith
  field_simp

/-- Gauss hypergeometric evaluation of the Lomax product tail integral on `(0, ∞)`. -/
theorem integral_Ioi_lomax_product {α lam τ : ℝ}
    (hα : 0 < α) (hlam : 1 < lam) (hτ : τ ∈ Icc 0 1) :
    (∫ x in Ioi 0, ((1 + α * x) ^ lam * (1 + α * τ * x) ^ lam)⁻¹) =
      1 / (α * (2 * lam - 1)) * ordinaryHypergeometric lam 1 (2 * lam) (1 - τ) := by
  rcases hτ with ⟨hτ0, hτ1⟩
  rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
  · have hcongr : EqOn (fun x : ℝ ↦ ((1 + α * x) ^ lam * (1 + α * 0 * x) ^ lam)⁻¹)
        (fun x : ℝ ↦ (1 + α * x) ^ (-lam)) (Ioi 0) := fun x hx ↦ by
      have hb : 0 < 1 + α * x := by nlinarith [mem_Ioi.mp hx]
      simp [Real.rpow_neg hb.le]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      (integrableOn_and_integral_Ioi_lomax_tail hα hlam).2, sub_zero,
      ordinaryHypergeometric_lomax_at_one hlam]
    have h2l : 2 * lam - 1 ≠ 0 := by linarith
    rw [div_mul_div_comm, one_mul, show (α * (2 * lam - 1)) * (lam - 1) =
      (2 * lam - 1) * (α * (lam - 1)) by ring, ← mul_div_mul_left 1 (α * (lam - 1)) h2l,
      mul_one]
  · have hz : |1 - τ| < 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    rw [ordinaryHypergeometric_symm,
      Real.ordinaryHypergeometric_eq_euler_integral lam zero_lt_one (by linarith) hz]
    have hG : 0 < Real.Gamma (2 * lam - 1) := Real.Gamma_pos_of_pos (by linarith)
    have hpre : Real.Gamma (2 * lam) / (Real.Gamma 1 * Real.Gamma (2 * lam - 1)) = 2 * lam - 1 := by
      have hstep : Real.Gamma (2 * lam) = (2 * lam - 1) * Real.Gamma (2 * lam - 1) := by
        conv_lhs => rw [show 2 * lam = (2 * lam - 1) + 1 by ring]
        exact Real.Gamma_add_one (by linarith)
      rw [Real.Gamma_one, one_mul, hstep, mul_div_cancel_right₀ _ hG.ne']
    rw [hpre, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    let g : ℝ → ℝ := fun u ↦ (1 - u) ^ (2 * lam - 2) * (1 - (1 - τ) * u) ^ (-lam)
    have hg_eq : EqOn (fun u : ℝ ↦ u ^ ((1 : ℝ) - 1) * (1 - u) ^ (2 * lam - 1 - 1) *
        (1 - (1 - τ) * u) ^ (-lam)) g (Ioo 0 1) := fun u _ ↦ by
      dsimp [g]; rw [sub_self, Real.rpow_zero, one_mul, show 2 * lam - 1 - 1 = 2 * lam - 2 by ring]
    rw [setIntegral_congr_fun measurableSet_Ioo hg_eq]
    let φ : ℝ → ℝ := fun x ↦ α * x / (1 + α * x)
    let φ' : ℝ → ℝ := fun x ↦ α / (1 + α * x) ^ 2
    have hφ_img : φ '' Ioi 0 = Ioo 0 1 := by
      ext u; simp only [mem_image, mem_Ioi, mem_Ioo]
      refine ⟨?_, fun ⟨hu0, hu1⟩ ↦ ?_⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
      · have h1u : 0 < 1 - u := sub_pos.mpr hu1
        exact ⟨u / (α * (1 - u)), by positivity, by dsimp [φ]; field_simp; ring⟩
    have hφ_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' x) (Ioi 0) x := by
      intro x hx
      have hd : 0 < 1 + α * x := by nlinarith [mem_Ioi.mp hx]
      have hn : HasDerivAt (fun v : ℝ ↦ α * v) α x := by simpa using (hasDerivAt_id x).const_mul α
      have hden : HasDerivAt (fun v : ℝ ↦ 1 + α * v) α x := by
        simpa using ((hasDerivAt_id x).const_mul α).const_add 1
      exact ((hn.div hden hd.ne').congr_deriv (by dsimp [φ']; congr 1; ring)).hasDerivWithinAt
    have hφ_mono : MonotoneOn φ (Ioi 0) := fun x hx y hy hxy ↦ by
      have hdx : 0 < 1 + α * x := by nlinarith [mem_Ioi.mp hx]
      have hdy : 0 < 1 + α * y := by nlinarith [mem_Ioi.mp hy]
      rw [← sub_nonneg]
      have heq : φ y - φ x = α * (y - x) / ((1 + α * x) * (1 + α * y)) := by
        dsimp [φ]; rw [div_sub_div _ _ hdy.ne' hdx.ne']; congr 1 <;> ring
      rw [heq]; exact div_nonneg (mul_nonneg hα.le (sub_nonneg.mpr hxy)) (by positivity)
    rw [← hφ_img, MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
      measurableSet_Ioi hφ_deriv hφ_mono g]
    have hpoint : EqOn (fun x : ℝ ↦ φ' x • g (φ x))
        (fun x : ℝ ↦ α * ((1 + α * x) ^ lam * (1 + α * τ * x) ^ lam)⁻¹) (Ioi 0) := by
      intro x hx
      have hx' : 0 < x := mem_Ioi.mp hx
      have hA : 0 < 1 + α * x := by positivity
      have hT : 0 < 1 + α * τ * x := by positivity
      change α / (1 + α * x) ^ 2 *
          ((1 - α * x / (1 + α * x)) ^ (2 * lam - 2) *
            (1 - (1 - τ) * (α * x / (1 + α * x))) ^ (-lam)) =
        α * ((1 + α * x) ^ lam * (1 + α * τ * x) ^ lam)⁻¹
      rw [show 1 - α * x / (1 + α * x) = (1 + α * x)⁻¹ by field_simp; ring,
        show 1 - (1 - τ) * (α * x / (1 + α * x)) = (1 + α * τ * x) / (1 + α * x) by
          field_simp; ring,
        Real.inv_rpow hA.le, Real.div_rpow hT.le hA.le, Real.rpow_neg hT.le, Real.rpow_neg hA.le,
        div_inv_eq_mul, ← Real.rpow_neg hA.le, show -(2 * lam - 2) = 2 - 2 * lam by ring,
        ← Real.rpow_natCast (1 + α * x) 2, div_eq_mul_inv, ← Real.rpow_neg hA.le]
      have hexp : (1 + α * x) ^ (-2 : ℝ) * (1 + α * x) ^ (2 - 2 * lam) * (1 + α * x) ^ lam =
          ((1 + α * x) ^ lam)⁻¹ := by
        rw [← Real.rpow_add hA, ← Real.rpow_add hA, ← Real.rpow_neg hA.le]; congr 1; ring
      calc α * (1 + α * x) ^ (-2 : ℝ) * ((1 + α * x) ^ (2 - 2 * lam) *
            (((1 + α * τ * x) ^ lam)⁻¹ * (1 + α * x) ^ lam))
          = α * ((1 + α * x) ^ (-2 : ℝ) * (1 + α * x) ^ (2 - 2 * lam) * (1 + α * x) ^ lam) *
              ((1 + α * τ * x) ^ lam)⁻¹ := by ring
        _ = α * ((1 + α * x) ^ lam * (1 + α * τ * x) ^ lam)⁻¹ := by rw [hexp, mul_inv, mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul]
    have hl2 : 0 < 2 * lam - 1 := by linarith
    set I := ∫ x in Ioi (0 : ℝ), ((1 + α * x) ^ lam * (1 + α * τ * x) ^ lam)⁻¹
    field_simp [hα.ne', hl2.ne']

private lemma integrableOn_Ioi_lomax_product {α lam τ : ℝ}
    (hα : 0 < α) (hlam : 1 < lam) (hτ : 0 ≤ τ) :
    IntegrableOn (fun x : ℝ ↦ ((1 + α * x) ^ lam * (1 + α * τ * x) ^ lam)⁻¹) (Ioi 0) := by
  refine (integrableOn_and_integral_Ioi_lomax_tail hα hlam).1.mono'
    ((((measurable_const.add (measurable_const.mul measurable_id)).pow_const _).mul
      ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _)).inv
      |>.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := mem_Ioi.mp hx
  have hA : 0 < 1 + α * x := by positivity
  have h1le : 1 ≤ 1 + α * τ * x := by linarith [mul_nonneg (mul_nonneg hα.le hτ) hx'.le]
  have hTl : 1 ≤ (1 + α * τ * x) ^ lam := Real.one_le_rpow h1le (by linarith)
  rw [Real.norm_of_nonneg (by positivity), mul_inv, Real.rpow_neg hA.le]
  exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hTl)

/-- Iterated survival integral formula for the bivariate Lomax model (`lam > 1`, `ν > 1`,
`τ ∈ [0, 1]`). -/
theorem iteratedIntegral_lomax_survivalDiff {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hlam : 1 < lam) (hν : 1 < ν) (hτ : τ ∈ Icc 0 1) :
    (∫ x in Ioi 0, ∫ y in Ioi 0, lomaxSurvival α lam x *
        (lomaxSurvival 1 ν (lomaxAccel α lam γ τ x * y) -
          lomaxSurvival 1 ν (lomaxAccel α lam γ τ 0 * y))) =
      1 / (α * γ * (ν - 1)) *
        (1 / (2 * lam - 1) * ordinaryHypergeometric lam 1 (2 * lam) (1 - τ) -
          1 / (lam - 1)) := by
  have hinner : EqOn (fun x : ℝ ↦ ∫ y in Ioi 0, lomaxSurvival α lam x *
        (lomaxSurvival 1 ν (lomaxAccel α lam γ τ x * y) -
          lomaxSurvival 1 ν (lomaxAccel α lam γ τ 0 * y)))
      (fun x : ℝ ↦ 1 / (γ * (ν - 1)) *
        (((1 + α * x) ^ lam * (1 + α * τ * x) ^ lam)⁻¹ - (1 + α * x) ^ (-lam))) (Ioi 0) := by
    intro x hx
    dsimp only
    have hx' : 0 < x := mem_Ioi.mp hx
    have hA : 0 < 1 + α * x := by positivity
    have hβx : 0 < lomaxAccel α lam γ τ x := by
      rw [lomaxAccel_of_nonneg _ _ _ _ hx'.le]; have := hτ.1; positivity
    have hy_eq : EqOn (fun y : ℝ ↦ lomaxSurvival α lam x *
          (lomaxSurvival 1 ν (lomaxAccel α lam γ τ x * y) -
            lomaxSurvival 1 ν (lomaxAccel α lam γ τ 0 * y)))
        (fun y : ℝ ↦ (1 + α * x) ^ (-lam) *
          ((1 + lomaxAccel α lam γ τ x * y) ^ (-ν) - (1 + γ * y) ^ (-ν))) (Ioi 0) := by
      intro y hy
      dsimp only
      have hy' : 0 < y := mem_Ioi.mp hy
      rw [lomaxSurvival_of_nonneg _ _ hx'.le, lomaxAccel_zero,
        lomaxSurvival_of_nonneg 1 ν (mul_pos hβx hy').le,
        lomaxSurvival_of_nonneg 1 ν (mul_pos hγ hy').le, one_mul, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hy_eq, integral_const_mul,
      integral_sub (integrableOn_and_integral_Ioi_lomax_tail hβx hν).1
        (integrableOn_and_integral_Ioi_lomax_tail hγ hν).1,
      (integrableOn_and_integral_Ioi_lomax_tail hβx hν).2,
      (integrableOn_and_integral_Ioi_lomax_tail hγ hν).2,
      lomaxAccel_of_nonneg _ _ _ _ hx'.le, Real.rpow_neg hA.le]
    have ⟨_, _⟩ : 0 < ν - 1 ∧ 0 < (1 + α * τ * x) ^ lam :=
      ⟨by linarith, by have := hτ.1; positivity⟩
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
    integral_sub (integrableOn_Ioi_lomax_product hα hlam hτ.1)
      (integrableOn_and_integral_Ioi_lomax_tail hα hlam).1,
    integral_Ioi_lomax_product hα hlam hτ, (integrableOn_and_integral_Ioi_lomax_tail hα hlam).2]
  have ⟨_, _, _⟩ : 0 < ν - 1 ∧ 0 < lam - 1 ∧ 0 < 2 * lam - 1 :=
    ⟨by linarith, by linarith, by linarith⟩
  field_simp

/-- Exact covariance formula for `lomaxJointMeasure` when `lam > 1` and `ν > 1`
(`main.tex:385-390`). -/
theorem covariance_lomaxJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hlam : 1 < lam) (hν : 1 < ν) (hτ : τ ∈ Icc 0 1) :
    cov[Prod.fst, Prod.snd; lomaxJointMeasure α lam ν γ τ] =
      1 / (α * γ * (ν - 1)) *
        (1 / (2 * lam - 1) * ordinaryHypergeometric lam 1 (2 * lam) (1 - τ) -
          1 / (lam - 1)) := by
  have ⟨hlam0, hν0⟩ : 0 < lam ∧ 0 < ν := ⟨one_pos.trans hlam, one_pos.trans hν⟩
  have := isProbabilityMeasure_lomaxJointMeasure hα hlam0 hν0 hγ hτ
  have hmX : Integrable Prod.fst (lomaxJointMeasure α lam ν γ τ) :=
    ((hasLaw_fst_lomaxJointMeasure hα hlam0 hν0 hγ hτ).memLp (p := (1 : ℝ≥0)) (by
      rw [TauCeti.Probability.memLp_id_generalizedParetoMeasure_iff (by positivity)]
      push_cast; rwa [one_mul, one_div, inv_lt_one₀])).integrable le_rfl
  have hmY : Integrable Prod.snd (lomaxJointMeasure α lam ν γ τ) :=
    ((hasLaw_snd_lomaxJointMeasure hα hlam0 hν0 hγ hτ).memLp (p := (1 : ℝ≥0)) (by
      rw [TauCeti.Probability.memLp_id_generalizedParetoMeasure_iff (by positivity)]
      push_cast; rwa [one_mul, one_div, inv_lt_one₀])).integrable le_rfl
  obtain ⟨_, _, _, hβc, hβp, _, _, _, _⟩ := lomax_afc_side_conditions hα hlam0 hν0 hγ hτ
  have hS0 := isSmoothLifetimePair_lomax hα hlam0
  have hS1 := isSmoothLifetimePair_lomax one_pos hν0
  have hS0_0 : Tendsto (lomaxSurvival α lam) (𝓝[>] 0) (𝓝 1) := by
    rw [← lomaxSurvival_zero α lam]
    exact (hS0.continuousOn_Ici 0 (le_refl 0)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hafc := hasAcceleratedFailureConditionals_lomaxJointMeasure hα hlam0 hν0 hγ hτ
  have hnqd := isNegQuadrantDepFun_of_afc_monotone hafc hS0_0
    (hβc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)) (hβp 0 (le_refl 0))
    (hS1.strictAntiOn_Ici.antitoneOn.mono Ioi_subset_Ici_self)
    (hS1.continuousOn_Ici.mono Ioi_subset_Ici_self) fun x hx y hy hxy ↦ by
      rw [lomaxAccel_of_nonneg _ _ _ _ hx, lomaxAccel_of_nonneg _ _ _ _ hy]
      have hτ0 := hτ.1; have hx0 : 0 ≤ x := hx; gcongr
  rw [covariance_eq_iteratedIntegral_afc_of_nqd hafc hmX hmY hnqd hS0_0
    (hβc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)) (hβp 0 (le_refl 0))
    (hS1.continuousOn_Ici.mono Ioi_subset_Ici_self)]
  exact iteratedIntegral_lomax_survivalDiff hα hγ hlam hν hτ

/-- Exact Pearson correlation formula for `lomaxJointMeasure` when `lam > 2` and `ν > 2`. -/
theorem pearsonCorr_lomaxJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hlam : 2 < lam) (hν : 2 < ν) (hτ : τ ∈ Icc 0 1) :
    pearsonCorr Prod.fst Prod.snd (lomaxJointMeasure α lam ν γ τ) =
      (lam - 1) *
        (ordinaryHypergeometric lam 1 (2 * lam) (1 - τ) / (2 * lam - 1) - 1 / (lam - 1)) *
        Real.sqrt ((lam - 2) * (ν - 2) / (lam * ν)) := by
  have ⟨hlam0, hν0, hl1, hn1, hl2, hn2⟩ :
      0 < lam ∧ 0 < ν ∧ 0 < lam - 1 ∧ 0 < ν - 1 ∧ 0 < lam - 2 ∧ 0 < ν - 2 :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  rw [pearsonCorr_def, covariance_lomaxJointMeasure hα hγ (one_lt_two.trans hlam)
    (one_lt_two.trans hν) hτ,
    variance_fst_lomaxJointMeasure hα hlam hν0 hγ hτ,
    variance_snd_lomaxJointMeasure hα hlam0 hν hγ hτ, ← Real.sqrt_mul (by positivity)]
  have hprod : lam / (α ^ 2 * (lam - 1) ^ 2 * (lam - 2)) *
      (ν / (γ ^ 2 * (ν - 1) ^ 2 * (ν - 2))) =
      (1 / (α * γ * (lam - 1) * (ν - 1))) ^ 2 * (((lam - 2) * (ν - 2) / (lam * ν))⁻¹) := by
    field_simp
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_inv]
  have ⟨_, _⟩ : 0 < Real.sqrt ((lam - 2) * (ν - 2) / (lam * ν)) ∧ 0 < 2 * lam - 1 :=
    ⟨Real.sqrt_pos.mpr (by positivity), by linarith⟩
  field_simp

private lemma ascPochhammer_eval_pos {n : ℕ} {x : ℝ} (hx : 0 < x) :
    0 < (ascPochhammer ℝ n).eval x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h1 : (Polynomial.X + 1 : Polynomial ℝ) =
        (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℝ) := by simp
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
      ascPochhammer_eval_comp]
    exact mul_pos hx (by simpa using ih (by linarith : 0 < x + 1))

private lemma hasSum_ordinaryHypergeometric_lomax {lam z : ℝ} (hlam : 1 < lam) (hz : z ∈ Icc 0 1) :
    HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient lam 1 (2 * lam) n * z ^ n)
      (ordinaryHypergeometric lam 1 (2 * lam) z) := by
  rcases eq_or_lt_of_le hz.2 with rfl | hz1
  · have hc : ∀ n : ℕ, 2 * lam + n ≠ 0 := fun n ↦ by positivity
    have hcab : 0 < 2 * lam - lam - 1 := by linarith
    have hs := Real.hasSum_ordinaryHypergeometricCoefficient (a := lam) (b := 1) (c := 2 * lam)
      hc hcab
    have heq : ordinaryHypergeometric lam 1 (2 * lam) (1 : ℝ) =
        Real.Gamma (2 * lam) * Real.Gamma (2 * lam - lam - 1) /
          (Real.Gamma (2 * lam - lam) * Real.Gamma (2 * lam - 1)) := by
      rw [← Real.tsum_ordinaryHypergeometricCoefficient hc hcab,
        congr_fun (ordinaryHypergeometric_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ) (a := lam) (b := 1)
          (c := 2 * lam)) 1]
      exact tsum_congr fun n ↦ by simp [ordinaryHypergeometricCoefficient]
    rw [heq]; simpa using hs
  · exact hasSum_ordinaryHypergeometric lam 1 (2 * lam)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hz.1]; exact hz1)

/-- Strict monotonicity of `z ↦ ₂F₁(lam, 1; 2 * lam; z)` on `[0, 1]` for `lam > 1`. -/
theorem strictMonoOn_ordinaryHypergeometric_lomax {lam : ℝ} (hlam : 1 < lam) :
    StrictMonoOn (fun z : ℝ ↦ ordinaryHypergeometric lam 1 (2 * lam) z) (Icc 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hz₁₂
  have hd_pos : ∀ n : ℕ, 0 < ordinaryHypergeometricCoefficient lam 1 (2 * lam) n := fun n ↦ by
    unfold ordinaryHypergeometricCoefficient
    have hn : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
    exact mul_pos (mul_pos (mul_pos (inv_pos.mpr hn) (ascPochhammer_eval_pos (by linarith)))
      (ascPochhammer_eval_pos zero_lt_one)) (inv_pos.mpr (ascPochhammer_eval_pos (by linarith)))
  have hdiff := (hasSum_ordinaryHypergeometric_lomax hlam hz₂).sub
    (hasSum_ordinaryHypergeometric_lomax hlam hz₁)
  have hnn : ∀ n : ℕ, 0 ≤ ordinaryHypergeometricCoefficient lam 1 (2 * lam) n * z₂ ^ n -
      ordinaryHypergeometricCoefficient lam 1 (2 * lam) n * z₁ ^ n := fun n ↦ by
    rw [← mul_sub]
    exact mul_nonneg (hd_pos n).le (sub_nonneg.mpr (pow_le_pow_left₀ hz₁.1 hz₁₂.le n))
  have hle := sum_le_hasSum ({1} : Finset ℕ) (fun n _ ↦ hnn n) hdiff
  rw [Finset.sum_singleton, pow_one, pow_one, ← mul_sub] at hle
  dsimp only; linarith [mul_pos (hd_pos 1) (sub_pos.mpr hz₁₂)]

/-- The minimum Lomax Pearson correlation function
`ρ_min(lam, ν) = -(lam / (2 * lam - 1)) * √((lam - 2) / lam) * √((ν - 2) / ν)`. -/
def lomaxRhoMin (lam ν : ℝ) : ℝ :=
  -(lam / (2 * lam - 1)) * Real.sqrt ((lam - 2) / lam) * Real.sqrt ((ν - 2) / ν)

theorem lomaxRhoMin_def (lam ν : ℝ) :
    lomaxRhoMin lam ν =
      -(lam / (2 * lam - 1)) * Real.sqrt ((lam - 2) / lam) * Real.sqrt ((ν - 2) / ν) := by rfl

@[simp, grind =]
theorem lomaxRhoMin_apply (lam ν : ℝ) :
    lomaxRhoMin lam ν =
      -(lam / (2 * lam - 1)) * Real.sqrt ((lam - 2) / lam) * Real.sqrt ((ν - 2) / ν) := by rfl

/-- Strict decrease of Pearson correlation in `τ ∈ [0, 1]` and endpoint evaluations `0` (at
`τ = 0`) and `lomaxRhoMin lam ν` (at `τ = 1`). -/
theorem strictAntiOn_pearsonCorr_lomaxJointMeasure {α lam ν γ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hlam : 2 < lam) (hν : 2 < ν) :
    StrictAntiOn (fun τ ↦ pearsonCorr Prod.fst Prod.snd (lomaxJointMeasure α lam ν γ τ))
        (Icc 0 1) ∧
      pearsonCorr Prod.fst Prod.snd (lomaxJointMeasure α lam ν γ 0) = 0 ∧
      pearsonCorr Prod.fst Prod.snd (lomaxJointMeasure α lam ν γ 1) = lomaxRhoMin lam ν := by
  have ⟨hl1, hl2, hn2, h2l⟩ : 0 < lam - 1 ∧ 0 < lam - 2 ∧ 0 < ν - 2 ∧ 0 < 2 * lam - 1 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hrad_pos : 0 < Real.sqrt ((lam - 2) * (ν - 2) / (lam * ν)) :=
    Real.sqrt_pos.mpr (by positivity)
  refine ⟨fun τ₁ hτ₁ τ₂ hτ₂ h12 ↦ ?_, ?_, ?_⟩
  · dsimp only
    rw [pearsonCorr_lomaxJointMeasure hα hγ hlam hν hτ₁,
      pearsonCorr_lomaxJointMeasure hα hγ hlam hν hτ₂]
    have hF : ordinaryHypergeometric lam 1 (2 * lam) (1 - τ₂) <
        ordinaryHypergeometric lam 1 (2 * lam) (1 - τ₁) :=
      strictMonoOn_ordinaryHypergeometric_lomax (by linarith)
        ⟨by linarith [hτ₂.2], by linarith [hτ₂.1]⟩
        ⟨by linarith [hτ₁.2], by linarith [hτ₁.1]⟩ (by linarith)
    have hdiv : ordinaryHypergeometric lam 1 (2 * lam) (1 - τ₂) / (2 * lam - 1) - 1 / (lam - 1) <
        ordinaryHypergeometric lam 1 (2 * lam) (1 - τ₁) / (2 * lam - 1) - 1 / (lam - 1) := by
      linarith [(div_lt_div_iff_of_pos_right h2l).mpr hF]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdiv hl1) hrad_pos
  · rw [pearsonCorr_lomaxJointMeasure hα hγ hlam hν ⟨le_refl 0, zero_le_one⟩, sub_zero,
      ordinaryHypergeometric_lomax_at_one (by linarith)]
    have h0 : (2 * lam - 1) / (lam - 1) / (2 * lam - 1) - 1 / (lam - 1) = 0 := by
      field_simp [hl1.ne', h2l.ne']; ring
    rw [h0, mul_zero, zero_mul]
  · rw [pearsonCorr_lomaxJointMeasure hα hγ hlam hν ⟨zero_le_one, le_refl 1⟩, sub_self,
      ordinaryHypergeometric_zero, lomaxRhoMin_apply,
      show (lam - 2) * (ν - 2) / (lam * ν) = ((lam - 2) / lam) * ((ν - 2) / ν) by ring,
      Real.sqrt_mul (by positivity)]
    have hcoef : (lam - 1) * (1 / (2 * lam - 1) - 1 / (lam - 1)) = -(lam / (2 * lam - 1)) := by
      apply mul_right_cancel₀ h2l.ne'
      have hlhs : (lam - 1) * (1 / (2 * lam - 1) - 1 / (lam - 1)) * (2 * lam - 1) =
          (lam - 1) * ((2 * lam - 1) / (2 * lam - 1)) -
            ((lam - 1) / (lam - 1)) * (2 * lam - 1) := by ring
      have hrhs : -(lam / (2 * lam - 1)) * (2 * lam - 1) =
          -lam * ((2 * lam - 1) / (2 * lam - 1)) := by ring
      rw [hlhs, hrhs, div_self h2l.ne', div_self hl1.ne']; ring
    rw [hcoef, mul_assoc]

/-- Strict decrease of `lomaxRhoMin` in each shape parameter on `(2, ∞)` and strict bounds
`-1 / 2 < lomaxRhoMin lam ν < 0`. -/
theorem lomaxRhoMin_strictAntiOn_and_bounds :
    (∀ ν > 2, StrictAntiOn (fun lam ↦ lomaxRhoMin lam ν) (Ioi 2)) ∧
      (∀ lam > 2, StrictAntiOn (fun ν ↦ lomaxRhoMin lam ν) (Ioi 2)) ∧
      (∀ lam > 2, ∀ ν > 2, -1 / 2 < lomaxRhoMin lam ν ∧ lomaxRhoMin lam ν < 0) := by
  have hfactor_sq : ∀ x > 2,
      (x / (2 * x - 1) * Real.sqrt ((x - 2) / x)) ^ 2 = x * (x - 2) / (2 * x - 1) ^ 2 := by
    intro x hx; rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
    have : 0 < 2 * x - 1 := by linarith
    field_simp
  refine ⟨fun ν hν x hx y hy hxy ↦ ?_, fun lam hlam u hu v hv huv ↦ ?_,
    fun lam hlam ν hν ↦ ?_⟩
  · have hx' : 2 < x := mem_Ioi.mp hx; have hy' : 2 < y := mem_Ioi.mp hy
    have ⟨hdx, hdy⟩ : 0 < (2 * x - 1) ^ 2 ∧ 0 < (2 * y - 1) ^ 2 :=
      ⟨pow_pos (by linarith) 2, pow_pos (by linarith) 2⟩
    have hsq_lt : (x / (2 * x - 1) * Real.sqrt ((x - 2) / x)) ^ 2 <
        (y / (2 * y - 1) * Real.sqrt ((y - 2) / y)) ^ 2 := by
      rw [hfactor_sq x hx', hfactor_sq y hy', div_lt_div_iff₀ hdx hdy]
      have hid : y * (y - 2) * (2 * x - 1) ^ 2 - x * (x - 2) * (2 * y - 1) ^ 2 =
          (y - x) * (4 * x * y + x + y - 2) := by ring
      linarith [mul_pos (sub_pos.mpr hxy) (by nlinarith : 0 < 4 * x * y + x + y - 2)]
    have hfx_nn : 0 ≤ x / (2 * x - 1) * Real.sqrt ((x - 2) / x) :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.sqrt_nonneg _)
    have hfy_nn : 0 ≤ y / (2 * y - 1) * Real.sqrt ((y - 2) / y) :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.sqrt_nonneg _)
    have hflt : x / (2 * x - 1) * Real.sqrt ((x - 2) / x) <
        y / (2 * y - 1) * Real.sqrt ((y - 2) / y) := by nlinarith
    simp only [lomaxRhoMin_apply, neg_mul]
    exact neg_lt_neg (mul_lt_mul_of_pos_right hflt
      (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))))
  · have hu' : 2 < u := mem_Ioi.mp hu; have hv' : 2 < v := mem_Ioi.mp hv
    have hdiv_lt : (u - 2) / u < (v - 2) / v := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hsq_lt := Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith)) hdiv_lt
    have hcoef_pos : 0 < lam / (2 * lam - 1) * Real.sqrt ((lam - 2) / lam) :=
      mul_pos (div_pos (by linarith) (by linarith))
        (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith)))
    simp only [lomaxRhoMin_apply, neg_mul]
    exact neg_lt_neg (mul_lt_mul_of_pos_left hsq_lt hcoef_pos)
  · have h1_pos : 0 < lam / (2 * lam - 1) * Real.sqrt ((lam - 2) / lam) :=
      mul_pos (div_pos (by linarith) (by linarith))
        (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith)))
    have h2_pos : 0 < Real.sqrt ((ν - 2) / ν) :=
      Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
    have h1_lt : lam / (2 * lam - 1) * Real.sqrt ((lam - 2) / lam) < 1 / 2 := by
      have hsq : (lam / (2 * lam - 1) * Real.sqrt ((lam - 2) / lam)) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        rw [hfactor_sq lam hlam, div_lt_iff₀ (pow_pos (by linarith) 2)]; nlinarith
      nlinarith
    have h2_lt : Real.sqrt ((ν - 2) / ν) < 1 := Real.sqrt_one ▸
      Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith))
        ((div_lt_one (by linarith)).mpr (by linarith))
    rw [lomaxRhoMin_apply, neg_mul, neg_mul]
    exact ⟨by nlinarith, neg_lt_zero.mpr (mul_pos h1_pos h2_pos)⟩

/-- Diagonal limit `lim_{t → ∞} ρ_min(t, t) = -1 / 2` and sharp global infimum
`inf_{lam > 2, ν > 2} ρ_min(lam, ν) = -1 / 2`. -/
theorem iInf_lomaxRhoMin :
    Tendsto (fun t : ℝ ↦ lomaxRhoMin t t) atTop (𝓝 (-1 / 2)) ∧
      (⨅ p : {p : ℝ × ℝ // 2 < p.1 ∧ 2 < p.2}, lomaxRhoMin p.1.1 p.1.2) = -1 / 2 := by
  have hdiag : ∀ t > 2, lomaxRhoMin t t = -1 / 2 + 3 / (4 * t - 2) := by
    intro t ht
    rw [lomaxRhoMin_apply, mul_assoc, Real.mul_self_sqrt (div_nonneg (by linarith) (by linarith))]
    have ⟨h1, h2, ht0⟩ : 0 < 2 * t - 1 ∧ 0 < 4 * t - 2 ∧ 0 < t :=
      ⟨by linarith, by linarith, by linarith⟩
    apply mul_right_cancel₀ h2.ne'
    have hlhs : -(t / (2 * t - 1)) * ((t - 2) / t) * (4 * t - 2) =
        -(t / t) * ((2 * t - 1) / (2 * t - 1)) * (2 * (t - 2)) := by ring
    have hrhs : (-1 / 2 + 3 / (4 * t - 2)) * (4 * t - 2) =
        -(2 * t - 1) + 3 * ((4 * t - 2) / (4 * t - 2)) := by ring
    rw [hlhs, hrhs, div_self ht0.ne', div_self h1.ne', div_self h2.ne']; ring
  refine ⟨?_, ?_⟩
  · have hbot : Tendsto (fun t : ℝ ↦ 4 * t - 2) atTop atTop := by
      simpa only [id_eq, sub_eq_add_neg] using
        ((Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) tendsto_id).atTop_add
          (tendsto_const_nhds (x := (-2 : ℝ))))
    have h3 : Tendsto (fun t : ℝ ↦ 3 / (4 * t - 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp hbot).const_mul 3
    refine ((by simpa only [add_zero] using
      (tendsto_const_nhds (x := (-1 / 2 : ℝ))).add h3) :
        Tendsto (fun t : ℝ ↦ -1 / 2 + 3 / (4 * t - 2)) atTop (𝓝 (-1 / 2))).congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with t ht using (hdiag t ht).symm
  · have : Nonempty {p : ℝ × ℝ // 2 < p.1 ∧ 2 < p.2} := ⟨⟨(3, 3), by norm_num⟩⟩
    refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
      (fun p ↦ (lomaxRhoMin_strictAntiOn_and_bounds.2.2 p.1.1 p.2.1 p.1.2 p.2.2).1.le)
      fun w hw ↦ ?_
    have hδ : 0 < w + 1 / 2 := by linarith
    let t := max 3 (1 + 3 / (4 * (w + 1 / 2)))
    have ht2 : 2 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    refine ⟨⟨(t, t), ht2, ht2⟩, ?_⟩
    dsimp only; rw [hdiag t ht2]
    have ht_gt : 3 / (w + 1 / 2) < 4 * t - 2 := by
      have hle : 1 + 3 / (4 * (w + 1 / 2)) ≤ t := le_max_right _ _
      have h1 : 4 * (1 + 3 / (4 * (w + 1 / 2))) - 2 = 2 + 3 / (w + 1 / 2) := by field_simp; ring
      linarith
    have hdiv : 3 / (4 * t - 2) < w + 1 / 2 := (div_lt_iff₀ (by linarith)).mpr (by
      have hmul := mul_lt_mul_of_pos_right ht_gt hδ
      rw [div_mul_cancel₀ 3 hδ.ne'] at hmul; linarith)
    linarith

/-- For all `α, γ > 0`, `lam, ν > 2`, and `τ ∈ [0, 1]`, the Lomax Pearson correlation lies in
`[-1 / 2, 0]`. -/
theorem pearsonCorr_lomaxJointMeasure_mem_Icc {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hlam : 2 < lam) (hν : 2 < ν) (hτ : τ ∈ Icc 0 1) :
    pearsonCorr Prod.fst Prod.snd (lomaxJointMeasure α lam ν γ τ) ∈ Icc (-1 / 2) 0 := by
  obtain ⟨hanti, h0, h1⟩ := strictAntiOn_pearsonCorr_lomaxJointMeasure hα hγ hlam hν
  refine ⟨(lomaxRhoMin_strictAntiOn_and_bounds.2.2 lam hlam ν hν).1.le.trans ?_, ?_⟩
  · rw [← h1]; exact hanti.antitoneOn hτ ⟨zero_le_one, le_refl 1⟩ hτ.2
  · rw [← h0]; exact hanti.antitoneOn ⟨le_refl 0, zero_le_one⟩ hτ hτ.1

/-! ### Method-of-moments estimators and compiled-source discrepancy counterexamples -/

/-- Method-of-moments estimator `λ̃ = 2 S₁ / (S₁ - M₁²)` for the first Lomax shape parameter. -/
def lomaxMMELambda {n : ℕ} (obs : Fin n → ℝ × ℝ) : ℝ :=
  2 * sampleVarFst obs / (sampleVarFst obs - sampleMeanFst obs ^ 2)

theorem lomaxMMELambda_def {n : ℕ} (obs : Fin n → ℝ × ℝ) :
    lomaxMMELambda obs = 2 * sampleVarFst obs / (sampleVarFst obs - sampleMeanFst obs ^ 2) := by
  rfl

/-- Method-of-moments estimator `α̃ = 1 / (M₁ (λ̃ - 1))` for the first Lomax scale parameter. -/
def lomaxMMEAlpha {n : ℕ} (obs : Fin n → ℝ × ℝ) : ℝ :=
  1 / (sampleMeanFst obs * (lomaxMMELambda obs - 1))

theorem lomaxMMEAlpha_def {n : ℕ} (obs : Fin n → ℝ × ℝ) :
    lomaxMMEAlpha obs = 1 / (sampleMeanFst obs * (lomaxMMELambda obs - 1)) := by rfl

/-- Method-of-moments estimator `ν̃ = 2 S₂ / (S₂ - M₂²)` for the second Lomax shape parameter. -/
def lomaxMMENu {n : ℕ} (obs : Fin n → ℝ × ℝ) : ℝ :=
  2 * sampleVarSnd obs / (sampleVarSnd obs - sampleMeanSnd obs ^ 2)

theorem lomaxMMENu_def {n : ℕ} (obs : Fin n → ℝ × ℝ) :
    lomaxMMENu obs = 2 * sampleVarSnd obs / (sampleVarSnd obs - sampleMeanSnd obs ^ 2) := by rfl

/-- Method-of-moments estimator `γ̃ = 1 / (M₂ (ν̃ - 1))` for the second Lomax scale parameter. -/
def lomaxMMEGamma {n : ℕ} (obs : Fin n → ℝ × ℝ) : ℝ :=
  1 / (sampleMeanSnd obs * (lomaxMMENu obs - 1))

theorem lomaxMMEGamma_def {n : ℕ} (obs : Fin n → ℝ × ℝ) :
    lomaxMMEGamma obs = 1 / (sampleMeanSnd obs * (lomaxMMENu obs - 1)) := by rfl

/-- Population moment inequalities `E[X]² < Var(X)`, `E[Y]² < Var(Y)` and exact inversion of the
Lomax method-of-moments formulas for `lam, ν > 2` and `α, γ > 0`. -/
theorem lomaxMME_population_recovery {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hlam : 2 < lam) (hν : 2 < ν) (hτ : τ ∈ Icc 0 1) :
    let P := lomaxJointMeasure α lam ν γ τ
    let M₁ := ∫ p, p.1 ∂P
    let M₂ := ∫ p, p.2 ∂P
    let S₁ := Var[Prod.fst; P]
    let S₂ := Var[Prod.snd; P]
    M₁ ^ 2 < S₁ ∧ M₂ ^ 2 < S₂ ∧
      2 * S₁ / (S₁ - M₁ ^ 2) = lam ∧
      1 / (M₁ * (2 * S₁ / (S₁ - M₁ ^ 2) - 1)) = α ∧
      2 * S₂ / (S₂ - M₂ ^ 2) = ν ∧
      1 / (M₂ * (2 * S₂ / (S₂ - M₂ ^ 2) - 1)) = γ := by
  intro P M₁ M₂ S₁ S₂
  have ⟨hl1, hl2, hn1, hn2⟩ : 0 < lam - 1 ∧ 0 < lam - 2 ∧ 0 < ν - 1 ∧ 0 < ν - 2 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hM1 : M₁ = 1 / (α * (lam - 1)) :=
    integral_fst_lomaxJointMeasure hα (by linarith) (by linarith) hγ hτ
  have hM2 : M₂ = 1 / (γ * (ν - 1)) :=
    integral_snd_lomaxJointMeasure hα (by linarith) (by linarith) hγ hτ
  have hS1 : S₁ = lam / (α ^ 2 * (lam - 1) ^ 2 * (lam - 2)) :=
    variance_fst_lomaxJointMeasure hα hlam (by linarith) hγ hτ
  have hS2 : S₂ = ν / (γ ^ 2 * (ν - 1) ^ 2 * (ν - 2)) :=
    variance_snd_lomaxJointMeasure hα (by linarith) hν hγ hτ
  have hd1 : S₁ - M₁ ^ 2 = 2 / (α ^ 2 * (lam - 1) ^ 2 * (lam - 2)) := by
    rw [hS1, hM1]; field_simp; ring
  have hd2 : S₂ - M₂ ^ 2 = 2 / (γ ^ 2 * (ν - 1) ^ 2 * (ν - 2)) := by
    rw [hS2, hM2]; field_simp; ring
  have ⟨hp1, hp2⟩ : 0 < S₁ - M₁ ^ 2 ∧ 0 < S₂ - M₂ ^ 2 :=
    ⟨by rw [hd1]; positivity, by rw [hd2]; positivity⟩
  have hrec_lam : 2 * S₁ / (S₁ - M₁ ^ 2) = lam := by rw [hd1, hS1]; field_simp
  have hrec_nu : 2 * S₂ / (S₂ - M₂ ^ 2) = ν := by rw [hd2, hS2]; field_simp
  refine ⟨by linarith, by linarith, hrec_lam, ?_, hrec_nu, ?_⟩
  · rw [hrec_lam, hM1]; field_simp
  · rw [hrec_nu, hM2]; field_simp

/-- Exact parameter recovery for `lomaxMMELambda`, `lomaxMMEAlpha`, `lomaxMMENu`, and
`lomaxMMEGamma` whenever sample moments match the population moments of `lomaxJointMeasure`. -/
theorem lomaxMME_recovery {n : ℕ} {obs : Fin n → ℝ × ℝ} {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hlam : 2 < lam) (hν : 2 < ν) (hτ : τ ∈ Icc 0 1)
    (hM₁ : sampleMeanFst obs = ∫ p, p.1 ∂lomaxJointMeasure α lam ν γ τ)
    (hS₁ : sampleVarFst obs = Var[Prod.fst; lomaxJointMeasure α lam ν γ τ])
    (hM₂ : sampleMeanSnd obs = ∫ p, p.2 ∂lomaxJointMeasure α lam ν γ τ)
    (hS₂ : sampleVarSnd obs = Var[Prod.snd; lomaxJointMeasure α lam ν γ τ]) :
    sampleMeanFst obs ^ 2 < sampleVarFst obs ∧
      sampleMeanSnd obs ^ 2 < sampleVarSnd obs ∧
      lomaxMMELambda obs = lam ∧ lomaxMMEAlpha obs = α ∧
      lomaxMMENu obs = ν ∧ lomaxMMEGamma obs = γ := by
  obtain ⟨hi1, hi2, hl, ha, hn', hg⟩ := lomaxMME_population_recovery hα hγ hlam hν hτ
  rw [lomaxMMELambda_def, lomaxMMEAlpha_def, lomaxMMENu_def, lomaxMMEGamma_def,
    lomaxMMELambda_def, lomaxMMENu_def, hM₁, hS₁, hM₂, hS₂]
  exact ⟨hi1, hi2, hl, ha, hn', hg⟩

/-- Erratum counterexample for the printed first-marginal density exponent `-(α + 1)` at `α = 1`,
`lam = 2`: `-S₀'(1) = 1 / 4 ≠ 1 / 2` and the printed formula integrates to `2 ≠ 1` over `(0, ∞)`.
-/
theorem lomax_printed_fst_density_not_unit_integral :
    (-deriv (lomaxSurvival 1 2) 1 = 1 / 4 ∧
        -deriv (lomaxSurvival 1 2) 1 ≠ (1 : ℝ) * 2 * (1 * 1 + 1) ^ (-((1 : ℝ) + 1))) ∧
      (∫ x in Ioi (0 : ℝ), (1 : ℝ) * 2 * (1 * x + 1) ^ (-((1 : ℝ) + 1))) = 2 := by
  have hd := (isSmoothLifetimePair_iff.mp
    (isSmoothLifetimePair_lomax zero_lt_one zero_lt_two)).2.2.2.1 1 zero_lt_one
  have hval : -deriv (lomaxSurvival 1 2) 1 = 1 / 4 := by
    rw [hd.deriv, neg_neg, lomaxDensity_of_pos 1 2 zero_lt_one]; norm_num
  refine ⟨⟨hval, by rw [hval]; norm_num⟩, ?_⟩
  have hcongr : EqOn (fun x : ℝ ↦ (1 : ℝ) * 2 * (1 * x + 1) ^ (-((1 : ℝ) + 1)))
      (fun x : ℝ ↦ 2 * (1 + 1 * x) ^ (-(2 : ℝ))) (Ioi 0) := fun x _ ↦ by ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    (integrableOn_and_integral_Ioi_lomax_tail zero_lt_one one_lt_two).2]; norm_num

/-- Erratum counterexample for the hazard-factorization remark: for every `α > 0`,
`g(x) = 1 / (α * x + 1)` is strictly decreasing (hence not non-decreasing) on `(0, ∞)`. -/
theorem lomax_factor_g_strictAntiOn {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (fun x : ℝ ↦ 1 / (α * x + 1)) (Ioi 0) ∧
      ¬ MonotoneOn (fun x : ℝ ↦ 1 / (α * x + 1)) (Ioi 0) := by
  have hanti : StrictAntiOn (fun x : ℝ ↦ 1 / (α * x + 1)) (Ioi 0) := fun x hx y _ hxy ↦
    one_div_lt_one_div_of_lt (by nlinarith [mem_Ioi.mp hx]) (by nlinarith)
  refine ⟨hanti, fun hmono ↦ ?_⟩
  linarith [hanti (zero_lt_one : (1 : ℝ) ∈ Ioi 0) (zero_lt_two : (2 : ℝ) ∈ Ioi 0) one_lt_two,
    hmono (zero_lt_one : (1 : ℝ) ∈ Ioi 0) (zero_lt_two : (2 : ℝ) ∈ Ioi 0) (by norm_num)]

/-- Erratum counterexamples (both finite-sample and population-moment) showing that replacing
`sampleVarFst` by `sampleVarSnd` in `λ̃ = 2 S₁ / (S₁ - M₁²)` fails to recover `lam`. -/
theorem printed_sampleVarFst_mismatch_counterexample :
    (∃ obs : Fin 3 → ℝ × ℝ,
        (∀ i, 0 < (obs i).1 ∧ 0 < (obs i).2) ∧
          sampleMeanFst obs ^ 2 < sampleVarFst obs ∧
          sampleMeanFst obs ^ 2 < sampleVarSnd obs ∧
          2 * sampleVarSnd obs / (sampleVarSnd obs - sampleMeanFst obs ^ 2) ≠
            lomaxMMELambda obs) ∧
      let P := lomaxJointMeasure 2 3 4 1 0
      let M₁ := ∫ p, p.1 ∂P
      let S₂ := Var[Prod.snd; P]
      M₁ ^ 2 < S₂ ∧ 2 * S₂ / (S₂ - M₁ ^ 2) = 64 / 23 ∧ 2 * S₂ / (S₂ - M₁ ^ 2) ≠ 3 := by
  refine ⟨⟨![(1, 1), (1, 1), (10, 16)], ?_⟩, ?_⟩
  · refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_, ?_, ?_⟩ <;>
      simp [lomaxMMELambda_def, sampleMeanFst_def, sampleMeanSnd_def, sampleVarFst_def,
        sampleVarSnd_def, Fin.sum_univ_three] <;>
      norm_num
  · dsimp only
    have hτ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_refl 0, zero_le_one⟩
    rw [integral_fst_lomaxJointMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num) hτ,
      variance_snd_lomaxJointMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num) hτ]
    norm_num

/-- Erratum counterexample for `main.tex:1272`: `lomaxJointMeasure 1 (3 / 2) (3 / 2) 1 (1 / 2)`
has finite strictly positive marginal means `E[X] = E[Y] = 2` (`M₁, M₂ > 0`), yet both
coordinate projections fail to be square-integrable (`¬ MemLp Prod.fst 2 P` and
`¬ MemLp Prod.snd 2 P`). -/
theorem lomax_pos_mean_infinite_var_counterexample :
    let P := lomaxJointMeasure 1 (3 / 2) (3 / 2) 1 (1 / 2)
    IsProbabilityMeasure P ∧
      (∫ p, p.1 ∂P) = 2 ∧ (∫ p, p.2 ∂P) = 2 ∧
      ¬ MemLp Prod.fst 2 P ∧ ¬ MemLp Prod.snd 2 P := by
  intro P
  have hτ : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  refine ⟨isProbabilityMeasure_lomaxJointMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hτ,
    by rw [integral_fst_lomaxJointMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hτ]; norm_num,
    by rw [integral_snd_lomaxJointMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hτ]; norm_num, fun hmem ↦ ?_, fun hmem ↦ ?_⟩ <;>
  · have hm : MemLp id ((2 : ℝ≥0) : ℝ≥0∞)
        (TauCeti.Probability.generalizedParetoMeasure (1 / (1 * (3 / 2 : ℝ))) (1 / (3 / 2))) := by
      first
      | (rw [← (hasLaw_fst_lomaxJointMeasure (α := 1) (lam := 3 / 2) (ν := 3 / 2) (γ := 1)
          (τ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hτ).map_eq]
         exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hmem)
      | (rw [← (hasLaw_snd_lomaxJointMeasure (α := 1) (lam := 3 / 2) (ν := 3 / 2) (γ := 1)
          (τ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hτ).map_eq]
         exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mpr hmem)
    rw [TauCeti.Probability.memLp_id_generalizedParetoMeasure_iff (by positivity)] at hm
    norm_num at hm

end Papers.arxiv_2511_15769
