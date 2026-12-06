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
public import Papers.arxiv_2511_15769.HazardBounds
public import Papers.arxiv_2511_15769.JointMeasure
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.LogLogistic.Moments

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# The Log-Logistic Accelerated Failure Conditionals Model

Formalization of the bivariate log-logistic AFC model, scale-score bounds, hazard-ratio
admissibility $\tau \in [0, 1]$, bivariate density and log-likelihood, marginal
`TauCeti.Probability.logLogisticMeasure` laws and trigonometric moments, ${}_2F_1$ covariance
and Pearson correlation, $\nu \to \infty$ correlation limit, method-of-moments recovery, and
the compiled-source decreasing-factor counterexample under standard Lean axioms
(`arXiv:2511.15769v1`).

## Source correspondence (`main.tex`, `arXiv:2511.15769v1`)

* Section 5 (`main.tex:478-550`), Appendix A.4 (`main.tex:1118-1160`), Appendix B.4
  (`main.tex:1306-1307`).
* Erratum (`main.tex:498-499`): `logLogistic_factor_g_strictAntiOn` proves
  $g(x) = ((\alpha x)^\lambda + 1)^{-1}$ is strictly decreasing for $\alpha, \lambda > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_15769

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Log-logistic survival, density, acceleration, and smoothness -/

/-- Log-logistic survival `1 / (1 + (α * x) ^ lam)` on `[0, ∞)` and `1` on `(-∞, 0)`. -/
def logLogisticSurvival (α lam x : ℝ) : ℝ :=
  if 0 ≤ x then 1 / (1 + (α * x) ^ lam) else 1

theorem logLogisticSurvival_def (α lam x : ℝ) :
    logLogisticSurvival α lam x = if 0 ≤ x then 1 / (1 + (α * x) ^ lam) else 1 := by
  rw [logLogisticSurvival]

@[simp, grind =]
theorem logLogisticSurvival_of_nonneg (α lam : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    logLogisticSurvival α lam x = 1 / (1 + (α * x) ^ lam) := by simp [logLogisticSurvival, hx]

@[simp, grind =]
theorem logLogisticSurvival_of_neg (α lam : ℝ) {x : ℝ} (hx : x < 0) :
    logLogisticSurvival α lam x = 1 := by simp [logLogisticSurvival, not_le.mpr hx]

theorem logLogisticSurvival_zero (α lam : ℝ) :
    logLogisticSurvival α lam 0 = if lam = 0 then 1 / 2 else 1 := by
  by_cases hlam : lam = 0 <;> simp [logLogisticSurvival, hlam]; norm_num

theorem logLogisticSurvival_zero_of_ne_zero (α : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    logLogisticSurvival α lam 0 = 1 := by simp [logLogisticSurvival, Real.zero_rpow hlam]

/-- Equivalence `1 - 1 / (1 + (α * x) ^ (-lam)) = logLogisticSurvival α lam x` for `α, x > 0`. -/
theorem logLogisticSurvival_eq_one_sub {α x : ℝ} (hα : 0 < α) (lam : ℝ) (hx : 0 < x) :
    1 - 1 / (1 + (α * x) ^ (-lam)) = logLogisticSurvival α lam x := by
  have hp := Real.rpow_pos_of_pos (mul_pos hα hx) lam
  rw [logLogisticSurvival_of_nonneg α lam hx.le, Real.rpow_neg (mul_pos hα hx).le]
  field_simp; ring

/-- Log-logistic density `α * lam * (α * x) ^ (lam - 1) / ((α * x) ^ lam + 1) ^ 2` on `(0, ∞)`. -/
def logLogisticDensity (α lam x : ℝ) : ℝ :=
  if 0 < x then α * lam * (α * x) ^ (lam - 1) / ((α * x) ^ lam + 1) ^ 2 else 0

theorem logLogisticDensity_def (α lam x : ℝ) : logLogisticDensity α lam x =
    if 0 < x then α * lam * (α * x) ^ (lam - 1) / ((α * x) ^ lam + 1) ^ 2 else 0 := by
  rw [logLogisticDensity]

@[simp, grind =]
theorem logLogisticDensity_of_pos (α lam : ℝ) {x : ℝ} (hx : 0 < x) :
    logLogisticDensity α lam x = α * lam * (α * x) ^ (lam - 1) / ((α * x) ^ lam + 1) ^ 2 := by
  simp [logLogisticDensity, hx]

@[simp, grind =]
theorem logLogisticDensity_of_nonpos (α lam : ℝ) {x : ℝ} (hx : x ≤ 0) :
    logLogisticDensity α lam x = 0 := by simp [logLogisticDensity, not_lt.mpr hx]

/-- Log-logistic acceleration `γ * (1 + (α * τ * x) ^ lam) ^ (1 / ν)` on `[0, ∞)`, `γ` else. -/
def logLogisticAccel (α lam γ ν τ x : ℝ) : ℝ :=
  if 0 ≤ x then γ * (1 + (α * τ * x) ^ lam) ^ (1 / ν) else γ

theorem logLogisticAccel_def (α lam γ ν τ x : ℝ) : logLogisticAccel α lam γ ν τ x =
    if 0 ≤ x then γ * (1 + (α * τ * x) ^ lam) ^ (1 / ν) else γ := by rw [logLogisticAccel]

@[simp, grind =]
theorem logLogisticAccel_of_nonneg (α lam γ ν τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    logLogisticAccel α lam γ ν τ x = γ * (1 + (α * τ * x) ^ lam) ^ (1 / ν) := by
  simp [logLogisticAccel, hx]

@[simp, grind =]
theorem logLogisticAccel_of_neg (α lam γ ν τ : ℝ) {x : ℝ} (hx : x < 0) :
    logLogisticAccel α lam γ ν τ x = γ := by simp [logLogisticAccel, not_le.mpr hx]

theorem logLogisticAccel_zero_of_ne_zero (α : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (γ ν τ : ℝ) :
    logLogisticAccel α lam γ ν τ 0 = γ := by simp [logLogisticAccel, Real.zero_rpow hlam]

/-- Agreement of `logLogisticAccel` with `afcAccel` at `c* = 1 / ν`. -/
theorem logLogisticAccel_eq_afcAccel {α : ℝ} (hα : 0 < α) (lam γ ν : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (x : ℝ) :
    logLogisticAccel α lam γ ν τ x = afcAccel γ (1 / ν) (logLogisticSurvival α lam) τ x := by
  by_cases hx : 0 ≤ x
  · have hb : 0 < 1 + (α * τ * x) ^ lam :=
      add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (by positivity) lam)
    rw [logLogisticAccel_of_nonneg _ _ _ _ _ hx, afcAccel_of_nonneg _ _ _ _ hx,
      logLogisticSurvival_of_nonneg _ _ (mul_nonneg hτ hx), show α * (τ * x) = α * τ * x by ring,
      one_div (1 + (α * τ * x) ^ lam), Real.inv_rpow hb.le, div_inv_eq_mul]
  · rw [logLogisticAccel_of_neg _ _ _ _ _ (not_le.mp hx), afcAccel_of_neg _ _ _ _ (not_le.mp hx)]

/-- For `α, lam > 0`, `(logLogisticSurvival α lam, logLogisticDensity α lam)` is a smooth
lifetime pair. -/
theorem isSmoothLifetimePair_logLogistic {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    IsSmoothLifetimePair (logLogisticSurvival α lam) (logLogisticDensity α lam) := by
  rw [isSmoothLifetimePair_iff]
  refine ⟨logLogisticSurvival_zero_of_ne_zero α hlam.ne', (continuousAt_const.div
      (continuousAt_const.add ((continuousAt_const.mul continuousAt_id).rpow_const
        (Or.inr hlam.le))) (by simp [Real.zero_rpow hlam.ne'])).continuousWithinAt.congr
      (fun x hx ↦ logLogisticSurvival_of_nonneg α lam hx)
      (logLogisticSurvival_of_nonneg α lam le_rfl),
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1
      ((tendsto_rpow_atTop hlam).comp (Tendsto.const_mul_atTop hα tendsto_id)))).congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; simp [hx, one_div, add_comm]),
    fun x hx ↦ ?_, fun x hx ↦ by
      rw [logLogisticDensity_of_pos α lam hx]; have := mul_pos hα hx; positivity,
    Measurable.ite measurableSet_Ioi ((measurable_const.mul ((measurable_const.mul
      measurable_id).pow_const _)).div (((measurable_const.mul measurable_id).pow_const _).add
        measurable_const |>.pow_const 2)) measurable_const⟩
  have hd : HasDerivAt (fun u : ℝ ↦ (α * u) ^ lam) (α * lam * (α * x) ^ (lam - 1)) x :=
    (((hasDerivAt_id' x).const_mul α).rpow_const (p := lam)
      (Or.inl (mul_pos hα hx).ne')).congr_deriv (by ring)
  exact (((hd.const_add 1).inv (by positivity : 1 + (α * x) ^ lam ≠ 0)).congr_deriv
    (by rw [logLogisticDensity_of_pos α lam hx]; ring)).congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioi_mem_nhds hx) fun _ hu ↦ by
      rw [logLogisticSurvival_of_nonneg α lam (mem_Ioi.mp hu).le, one_div, Pi.inv_apply])

private lemma measurable_logLogisticSurvival (α lam : ℝ) :
    Measurable (logLogisticSurvival α lam) := Measurable.ite measurableSet_Ici
  (measurable_const.div (measurable_const.add ((measurable_const.mul measurable_id).pow_const _)))
  measurable_const

/-! ### Scale-score `S(t)`, hazard-ratio admissibility, and decreasing-`g` counterexample -/

private lemma mul_rpow_sub_one {x : ℝ} (hx : 0 < x) (p : ℝ) : x * x ^ (p - 1) = x ^ p := by
  simpa using (Real.rpow_add hx 1 (p - 1)).symm

private lemma rpow_cubic_eq {x : ℝ} (hx : 0 ≤ x) (ν : ℝ) :
    x ^ (3 * ν) + 3 * x ^ (2 * ν) + 3 * x ^ ν + 1 = (x ^ ν + 1) ^ 3 := by
  rw [show x ^ (2 * ν) = (x ^ ν) ^ 2 by rw [mul_comm, Real.rpow_mul hx, Real.rpow_two],
    show x ^ (3 * ν) = (x ^ ν) ^ 3 by
      rw [show 3 * ν = ν * (3 : ℕ) by norm_num; ring, Real.rpow_mul hx, Real.rpow_natCast]]; ring

/-- Derivative of `t ↦ t * f₁(t)` for unit-rate log-logistic density `f₁ = logLogisticDensity 1 ν`
on `(0, ∞)`. -/
theorem deriv_mul_logLogisticDensity_one (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun u : ℝ ↦ u * logLogisticDensity 1 ν u) t =
      ν ^ 2 * t ^ (ν - 1) * (1 - t ^ ν) / (t ^ (3 * ν) + 3 * t ^ (2 * ν) + 3 * t ^ ν + 1) := by
  have hden : 0 < t ^ ν + 1 := by positivity
  have heq : (fun u : ℝ ↦ u * logLogisticDensity 1 ν u) =ᶠ[𝓝 t]
      fun u : ℝ ↦ (ν * u ^ ν) / (u ^ ν + 1) ^ 2 :=
    Filter.Eventually.mono (Ioi_mem_nhds ht) fun u hu ↦ by
      dsimp only
      rw [logLogisticDensity_of_pos 1 ν hu, one_mul, one_mul, mul_div_assoc',
        show u * (ν * u ^ (ν - 1)) = ν * (u * u ^ (ν - 1)) by ring, mul_rpow_sub_one hu ν]
  have hd_u : HasDerivAt (fun u : ℝ ↦ u ^ ν) (ν * t ^ (ν - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hd_sq : HasDerivAt (fun u : ℝ ↦ (u ^ ν + 1) ^ 2)
      (2 * (t ^ ν + 1) * (ν * t ^ (ν - 1))) t :=
    ((hd_u.add_const 1).pow 2).congr_deriv (by ring)
  have hd_div : HasDerivAt (fun u : ℝ ↦ (ν * u ^ ν) / (u ^ ν + 1) ^ 2)
      (((ν * (ν * t ^ (ν - 1))) * (t ^ ν + 1) ^ 2 -
        (ν * t ^ ν) * (2 * (t ^ ν + 1) * (ν * t ^ (ν - 1)))) / ((t ^ ν + 1) ^ 2) ^ 2) t :=
    (hd_u.const_mul ν).div hd_sq (pow_ne_zero 2 hden.ne')
  rw [(hd_div.congr_of_eventuallyEq heq).deriv, rpow_cubic_eq ht.le ν]
  field_simp [hden.ne']; ring

/-- Sign of `[t f₁(t)]'` across the critical point `1` for `f₁ = logLogisticDensity 1 ν`. -/
theorem deriv_mul_logLogisticDensity_one_sign {ν : ℝ} (hν : 0 < ν) :
    (∀ t ∈ Ioo 0 1, 0 < deriv (fun u : ℝ ↦ u * logLogisticDensity 1 ν u) t) ∧
      deriv (fun u : ℝ ↦ u * logLogisticDensity 1 ν u) 1 = 0 ∧
      (∀ t > 1, deriv (fun u : ℝ ↦ u * logLogisticDensity 1 ν u) t < 0) := by
  refine ⟨fun t ht ↦ ?_, by simp [deriv_mul_logLogisticDensity_one ν one_pos], fun t ht ↦ ?_⟩
  · rw [deriv_mul_logLogisticDensity_one ν ht.1, rpow_cubic_eq ht.1.le ν]
    exact div_pos (mul_pos (mul_pos (pow_pos hν 2) (Real.rpow_pos_of_pos ht.1 _))
      (sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 hν)))
      (pow_pos (add_pos (Real.rpow_pos_of_pos ht.1 _) one_pos) 3)
  · have ht0 := one_pos.trans ht
    rw [deriv_mul_logLogisticDensity_one ν ht0, rpow_cubic_eq ht0.le ν]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (pow_pos hν 2)
      (Real.rpow_pos_of_pos ht0 _)) (sub_neg.mpr (Real.one_lt_rpow ht hν)))
      (pow_pos (add_pos (Real.rpow_pos_of_pos ht0 _) one_pos) 3)

/-- Closed form `S(t) = -(t ^ ν + 1) / (ν * (t ^ ν - 1))` of the log-logistic scale-score
function away from `1`. -/
theorem afcScaleScore_logLogisticDensity_one {ν : ℝ} (hν : 0 < ν) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≠ 1) :
    afcScaleScore (logLogisticDensity 1 ν) t = -(t ^ ν + 1) / (ν * (t ^ ν - 1)) := by
  have htn_ne : t ^ ν ≠ 1 := (lt_or_gt_of_ne ht1).elim
    (fun hlt ↦ (Real.rpow_lt_one ht.le hlt hν).ne) fun hgt ↦ (Real.one_lt_rpow hgt hν).ne'
  rw [afcScaleScore_apply, logLogisticDensity_of_pos 1 ν ht,
    deriv_mul_logLogisticDensity_one ν ht, one_mul, one_mul, rpow_cubic_eq ht.le ν]
  field_simp [hν.ne', (Real.rpow_pos_of_pos ht _).ne', (by positivity : 0 < t ^ ν + 1).ne',
    sub_ne_zero.mpr htn_ne, sub_ne_zero.mpr htn_ne.symm]; ring

/-- Strict monotonicity of the log-logistic scale-score function on `(0, 1)` and on `(1, ∞)`. -/
theorem strictMonoOn_afcScaleScore_logLogisticDensity_one {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (afcScaleScore (logLogisticDensity 1 ν)) (Ioo 0 1) ∧
      StrictMonoOn (afcScaleScore (logLogisticDensity 1 ν)) (Ioi 1) := by
  have hdiff : ∀ {a b : ℝ}, a - 1 ≠ 0 → b - 1 ≠ 0 → -(b + 1) / (ν * (b - 1)) -
      -(a + 1) / (ν * (a - 1)) = 2 * (b - a) / (ν * (a - 1) * (b - 1)) := fun {a b} ha hb ↦ by
    field_simp [hν.ne', ha, hb]; ring
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rw [afcScaleScore_logLogisticDensity_one hν hx.1 hx.2.ne,
      afcScaleScore_logLogisticDensity_one hν hy.1 hy.2.ne, ← sub_pos,
      hdiff (sub_ne_zero.mpr (Real.rpow_lt_one hx.1.le hx.2 hν).ne)
        (sub_ne_zero.mpr (Real.rpow_lt_one hy.1.le hy.2 hν).ne)]
    exact div_pos (mul_pos two_pos (sub_pos.mpr (Real.rpow_lt_rpow hx.1.le hxy hν)))
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hν (sub_neg.mpr (Real.rpow_lt_one hx.1.le
        hx.2 hν))) (sub_neg.mpr (Real.rpow_lt_one hy.1.le hy.2 hν)))
  · have hx0 := one_pos.trans hx
    rw [afcScaleScore_logLogisticDensity_one hν hx0 hx.ne',
      afcScaleScore_logLogisticDensity_one hν (one_pos.trans hy) hy.ne', ← sub_pos,
      hdiff (sub_ne_zero.mpr (Real.one_lt_rpow hx hν).ne')
        (sub_ne_zero.mpr (Real.one_lt_rpow hy hν).ne')]
    exact div_pos (mul_pos two_pos (sub_pos.mpr (Real.rpow_lt_rpow hx0.le hxy hν)))
      (mul_pos (mul_pos hν (sub_pos.mpr (Real.one_lt_rpow hx hν)))
        (sub_pos.mpr (Real.one_lt_rpow hy hν)))

/-- Sharp lower bound `c* = inf_{0 < t < 1} S(t) = 1 / ν` for `S`. -/
theorem sInf_afcScaleScore_logLogisticDensity_one_Ioo {ν : ℝ} (hν : 0 < ν) :
    sInf (afcScaleScore (logLogisticDensity 1 ν) '' Ioo 0 1) = 1 / ν := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
    rfl⟩⟩ (fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_) (fun w hw ↦ ?_)
  · have h1 : 0 < 1 - t ^ ν := sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 hν)
    have h1' : t ^ ν - 1 ≠ 0 := by linarith
    rw [afcScaleScore_logLogisticDensity_one hν ht.1 ht.2.ne,
      show -(t ^ ν + 1) / (ν * (t ^ ν - 1)) = (t ^ ν + 1) / (ν * (1 - t ^ ν)) by
        field_simp [hν.ne', h1', h1.ne']; ring, div_le_div_iff₀ hν (mul_pos hν h1)]
    have := Real.rpow_pos_of_pos ht.1 ν; nlinarith
  · let u := min (1 / 2) ((w * ν - 1) / (2 * (w * ν + 1)))
    have hδ : 0 < w * ν - 1 := by linarith [(div_lt_iff₀ hν).mp hw]
    have hden : 0 < w * ν + 1 := by linarith
    have hu_pos : 0 < u := lt_min (by norm_num) (div_pos hδ (by linarith))
    have ht_pos := Real.rpow_pos_of_pos hu_pos (1 / ν)
    have ht_lt : u ^ (1 / ν) < 1 :=
      Real.rpow_lt_one hu_pos.le ((min_le_left _ _).trans_lt (by norm_num)) (by positivity)
    refine ⟨_, ⟨u ^ (1 / ν), ⟨ht_pos, ht_lt⟩, rfl⟩, ?_⟩
    have h1 : 0 < 1 - u := by linarith [min_le_left (1 / 2) ((w * ν - 1) / (2 * (w * ν + 1)))]
    have h1' : u - 1 ≠ 0 := by linarith
    rw [afcScaleScore_logLogisticDensity_one hν ht_pos ht_lt.ne, ← Real.rpow_mul hu_pos.le,
      one_div_mul_cancel hν.ne', Real.rpow_one, show -(u + 1) / (ν * (u - 1)) =
        (u + 1) / (ν * (1 - u)) by field_simp [hν.ne', h1', h1.ne']; ring,
      div_lt_iff₀ (mul_pos hν h1)]
    have hmul := mul_le_mul_of_nonneg_left
      (min_le_right (1 / 2) ((w * ν - 1) / (2 * (w * ν + 1))))
      (by positivity : 0 ≤ 2 * (w * ν + 1))
    rw [mul_div_cancel₀ _ (by positivity : 2 * (w * ν + 1) ≠ 0)] at hmul; linarith

/-- Sharp upper bound `sup_{t > 1} S(t) = -1 / ν` for `S`. -/
theorem sSup_afcScaleScore_logLogisticDensity_one_Ioi {ν : ℝ} (hν : 0 < ν) :
    sSup (afcScaleScore (logLogisticDensity 1 ν) '' Ioi 1) = -1 / ν := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨2, one_lt_two, rfl⟩⟩
    (fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_) (fun w hw ↦ ?_)
  · rw [afcScaleScore_logLogisticDensity_one hν (one_pos.trans ht) ht.ne',
      div_le_div_iff₀ (mul_pos hν (sub_pos.mpr (Real.one_lt_rpow ht hν))) hν]; nlinarith
  · have hδ : 0 < -1 - w * ν := by linarith [(lt_div_iff₀ hν).mp hw]
    let u := 2 + 2 / (-1 - w * ν)
    have hu_gt : 1 < u := by dsimp [u]; linarith [div_pos two_pos hδ]
    have ht_gt : 1 < u ^ (1 / ν) := Real.one_lt_rpow hu_gt (by positivity)
    refine ⟨_, ⟨u ^ (1 / ν), ht_gt, rfl⟩, ?_⟩
    rw [afcScaleScore_logLogisticDensity_one hν (one_pos.trans ht_gt) ht_gt.ne',
      ← Real.rpow_mul (one_pos.trans hu_gt).le, one_div_mul_cancel hν.ne', Real.rpow_one,
      lt_div_iff₀ (mul_pos hν (by linarith : 0 < u - 1))]
    have hmul := mul_lt_mul_of_pos_left (by dsimp [u]; linarith : 2 / (-1 - w * ν) < u - 1) hδ
    rw [mul_div_cancel₀ _ hδ.ne'] at hmul; nlinarith

/-- Strict monotonicity of the log-logistic scaled hazard on `(0, ∞)`. -/
theorem strictMonoOn_scaledHazard_logLogistic {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    StrictMonoOn
      (scaledHazard (fun u ↦ α * lam * (α * u) ^ (lam - 1) / ((α * u) ^ lam + 1))) (Ioi 0) := by
  have hphi : ∀ x > 0, scaledHazard (fun u ↦ α * lam * (α * u) ^ (lam - 1) / ((α * u) ^ lam + 1))
      x = lam * (α * x) ^ lam / ((α * x) ^ lam + 1) := fun x hx ↦ by
    rw [scaledHazard_apply, show x * (α * lam * (α * x) ^ (lam - 1) / ((α * x) ^ lam + 1)) =
        lam * ((α * x) * (α * x) ^ (lam - 1)) / ((α * x) ^ lam + 1) by ring,
      mul_rpow_sub_one (mul_pos hα hx) lam]
  intro x hx y hy hxy; rw [hphi x hx, hphi y hy, ← sub_pos]
  have hdx : 0 < (α * x) ^ lam + 1 := add_pos (Real.rpow_pos_of_pos (mul_pos hα hx) _) one_pos
  have hdy : 0 < (α * y) ^ lam + 1 := add_pos (Real.rpow_pos_of_pos (mul_pos hα hy) _) one_pos
  rw [show lam * (α * y) ^ lam / ((α * y) ^ lam + 1) - lam * (α * x) ^ lam / ((α * x) ^ lam + 1)
      = lam * ((α * y) ^ lam - (α * x) ^ lam) / (((α * x) ^ lam + 1) * ((α * y) ^ lam + 1)) by
    field_simp [hdx.ne', hdy.ne']; ring]
  exact div_pos (mul_pos hlam (sub_pos.mpr (Real.rpow_lt_rpow (mul_pos hα hx).le
    (mul_lt_mul_of_pos_left hxy hα) hlam))) (mul_pos hdx hdy)

/-- Direct characterization of `0 ≤ r(x, τ) ≤ 1` (`∀ x > 0`) as `τ ∈ [0, 1]` for `τ ≥ 0`. -/
theorem logLogistic_hazardRatio_bounds_iff {α lam τ : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hτ : 0 ≤ τ) : (∀ x > 0,
        0 ≤ hazardRatio (fun u ↦ α * lam * (α * u) ^ (lam - 1) / ((α * u) ^ lam + 1)) x τ ∧
          hazardRatio (fun u ↦ α * lam * (α * u) ^ (lam - 1) / ((α * u) ^ lam + 1)) x τ ≤ 1) ↔
      τ ∈ Icc 0 1 := by
  let h₀ : ℝ → ℝ := fun u ↦ α * lam * (α * u) ^ (lam - 1) / ((α * u) ^ lam + 1)
  have hh₀_pos : ∀ x > 0, 0 < h₀ x := fun x hx ↦ div_pos (mul_pos (mul_pos hα hlam)
    (Real.rpow_pos_of_pos (mul_pos hα hx) _))
    (add_pos (Real.rpow_pos_of_pos (mul_pos hα hx) _) one_pos)
  have hs := strictMonoOn_scaledHazard_logLogistic hα hlam
  refine ⟨fun hA ↦ ?_, fun hB x hx ↦
    hazardRatio_mem_Icc_of_scaledHazard_monotoneOn hh₀_pos hs.monotoneOn hB hx⟩
  rcases tau_mem_Icc_or_scaledHazard_const hh₀_pos hτ hs.monotoneOn hA with hmem | ⟨K, _, hK⟩
  · exact hmem
  · exfalso; have h12 := hs one_pos (by norm_num : (0 : ℝ) < 2) one_lt_two
    rw [hK 1 one_pos, hK 2 (by norm_num)] at h12; exact lt_irrefl K h12

/-- Erratum counterexample (`main.tex:498-499`): `g(x) = 1 / ((α * x) ^ lam + 1)` is strictly
decreasing (hence not non-decreasing) on `(0, ∞)` for all `α, lam > 0`. -/
theorem logLogistic_factor_g_strictAntiOn {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    StrictAntiOn (fun x : ℝ ↦ 1 / ((α * x) ^ lam + 1)) (Ioi 0) ∧
      ¬ MonotoneOn (fun x : ℝ ↦ 1 / ((α * x) ^ lam + 1)) (Ioi 0) := by
  have hanti : StrictAntiOn (fun x : ℝ ↦ 1 / ((α * x) ^ lam + 1)) (Ioi 0) := fun x hx y _ hxy ↦
    one_div_lt_one_div_of_lt (add_pos (Real.rpow_pos_of_pos (mul_pos hα hx) _) one_pos)
      (add_lt_add_left (Real.rpow_lt_rpow (mul_pos hα hx).le (mul_lt_mul_of_pos_left hxy hα) hlam)
        1)
  refine ⟨hanti, fun hmono ↦ ?_⟩
  linarith [hanti (one_pos : (1 : ℝ) ∈ Ioi 0) (two_pos : (2 : ℝ) ∈ Ioi 0) one_lt_two,
    hmono (one_pos : (1 : ℝ) ∈ Ioi 0) (two_pos : (2 : ℝ) ∈ Ioi 0) (by norm_num)]

/-! ### Bivariate log-logistic density, positivity, log-likelihood, and marginals -/

/-- Exact bivariate log-logistic density expression on `(0, ∞)²` (`main.tex:1122-1139`),
vanishing outside `(0, ∞)²`. -/
def logLogisticJointDensity (α lam ν γ τ x y : ℝ) : ℝ := if 0 < x ∧ 0 < y then
    (lam * ν * (γ * y) ^ ν / (x * y * ((α * x) ^ lam + 1) ^ 2 *
        ((γ * y) ^ ν * ((α * τ * x) ^ lam + 1) + 1) ^ 3)) *
      ((α * x) ^ lam * ((α * τ * x) ^ lam + 1) * ((γ * y) ^ ν * ((α * τ * x) ^ lam + 1) + 1) +
        (α * τ * x) ^ lam * ((α * x) ^ lam + 1) * ((γ * y) ^ ν * ((α * τ * x) ^ lam + 1) + 1) -
        2 * (α * τ * x) ^ lam * ((α * x) ^ lam + 1)) else 0

theorem logLogisticJointDensity_def (α lam ν γ τ x y : ℝ) :
    logLogisticJointDensity α lam ν γ τ x y = if 0 < x ∧ 0 < y then
        (lam * ν * (γ * y) ^ ν / (x * y * ((α * x) ^ lam + 1) ^ 2 *
            ((γ * y) ^ ν * ((α * τ * x) ^ lam + 1) + 1) ^ 3)) *
          ((α * x) ^ lam * ((α * τ * x) ^ lam + 1) * ((γ * y) ^ ν * ((α * τ * x) ^ lam + 1) + 1) +
            (α * τ * x) ^ lam * ((α * x) ^ lam + 1) *
              ((γ * y) ^ ν * ((α * τ * x) ^ lam + 1) + 1) -
            2 * (α * τ * x) ^ lam * ((α * x) ^ lam + 1)) else 0 := by rw [logLogisticJointDensity]

/-- Exact log-logistic log-likelihood functional `ℓ(α, lam, ν, γ, τ)` for a bivariate sample
`obs` (`main.tex:1145-1159`). -/
def logLogisticLogLikelihood {n : ℕ} (obs : Fin n → ℝ × ℝ) (α lam ν γ τ : ℝ) : ℝ :=
  (n : ℝ) * Real.log lam + (n : ℝ) * Real.log ν + (n : ℝ) * ν * Real.log γ +
    (ν - 1) * ∑ i, Real.log (obs i).2 - ∑ i, Real.log (obs i).1 -
    2 * ∑ i, Real.log ((α * (obs i).1) ^ lam + 1) -
    3 * ∑ i, Real.log ((γ * (obs i).2) ^ ν * ((α * τ * (obs i).1) ^ lam + 1) + 1) +
    ∑ i, Real.log ((α * (obs i).1) ^ lam * ((α * τ * (obs i).1) ^ lam + 1) *
        ((γ * (obs i).2) ^ ν * ((α * τ * (obs i).1) ^ lam + 1) + 1) +
      (α * τ * (obs i).1) ^ lam * ((α * (obs i).1) ^ lam + 1) *
        ((γ * (obs i).2) ^ ν * ((α * τ * (obs i).1) ^ lam + 1) + 1) -
      2 * (α * τ * (obs i).1) ^ lam * ((α * (obs i).1) ^ lam + 1))

theorem logLogisticLogLikelihood_def {n : ℕ} (obs : Fin n → ℝ × ℝ) (α lam ν γ τ : ℝ) :
    logLogisticLogLikelihood obs α lam ν γ τ =
      (n : ℝ) * Real.log lam + (n : ℝ) * Real.log ν + (n : ℝ) * ν * Real.log γ +
        (ν - 1) * ∑ i, Real.log (obs i).2 - ∑ i, Real.log (obs i).1 -
        2 * ∑ i, Real.log ((α * (obs i).1) ^ lam + 1) -
        3 * ∑ i, Real.log ((γ * (obs i).2) ^ ν * ((α * τ * (obs i).1) ^ lam + 1) + 1) +
        ∑ i, Real.log ((α * (obs i).1) ^ lam * ((α * τ * (obs i).1) ^ lam + 1) *
            ((γ * (obs i).2) ^ ν * ((α * τ * (obs i).1) ^ lam + 1) + 1) +
          (α * τ * (obs i).1) ^ lam * ((α * (obs i).1) ^ lam + 1) *
            ((γ * (obs i).2) ^ ν * ((α * τ * (obs i).1) ^ lam + 1) + 1) -
          2 * (α * τ * (obs i).1) ^ lam * ((α * (obs i).1) ^ lam + 1)) := by
  rw [logLogisticLogLikelihood]

private def logLogisticBetaDeriv (α lam ν γ τ x : ℝ) : ℝ :=
  if τ = 0 then 0 else
    (lam / ν) * α * τ * (α * τ * x) ^ (lam - 1) * γ * (1 + (α * τ * x) ^ lam) ^ (1 / ν - 1)

/-- Canonical planar probability measure on `ℝ × ℝ` for the bivariate log-logistic AFC model. -/
def logLogisticJointMeasure (α lam ν γ τ : ℝ) : Measure (ℝ × ℝ) :=
  afcJointMeasure (logLogisticSurvival α lam) (logLogisticDensity α lam)
    (logLogisticDensity 1 ν) (logLogisticAccel α lam γ ν τ) (logLogisticBetaDeriv α lam ν γ τ)

theorem logLogisticJointMeasure_def (α lam ν γ τ : ℝ) :
    logLogisticJointMeasure α lam ν γ τ =
      afcJointMeasure (logLogisticSurvival α lam) (logLogisticDensity α lam)
        (logLogisticDensity 1 ν) (logLogisticAccel α lam γ ν τ) (fun x ↦ if τ = 0 then 0 else
          (lam / ν) * α * τ * (α * τ * x) ^ (lam - 1) * γ *
            (1 + (α * τ * x) ^ lam) ^ (1 / ν - 1)) := by rw [logLogisticJointMeasure]; rfl

private lemma logLogisticJointMeasure_eq_betaDeriv (α lam ν γ τ : ℝ) :
    logLogisticJointMeasure α lam ν γ τ = afcJointMeasure (logLogisticSurvival α lam)
      (logLogisticDensity α lam) (logLogisticDensity 1 ν) (logLogisticAccel α lam γ ν τ)
      (logLogisticBetaDeriv α lam ν γ τ) := by rw [logLogisticJointMeasure]

/-- Identity between `afcJointDensity` and `logLogisticJointDensity`. -/
theorem afcJointDensity_logLogistic_eq {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : 0 ≤ τ) (x y : ℝ) :
    afcJointDensity (logLogisticSurvival α lam) (logLogisticDensity α lam)
      (logLogisticDensity 1 ν) (logLogisticAccel α lam γ ν τ)
      (fun u ↦ if τ = 0 then 0 else (lam / ν) * α * τ * (α * τ * u) ^ (lam - 1) * γ *
        (1 + (α * τ * u) ^ lam) ^ (1 / ν - 1)) x y =
      logLogisticJointDensity α lam ν γ τ x y := by
  by_cases hxy : 0 < x ∧ 0 < y
  · rcases hxy with ⟨hx, hy⟩; have hax := mul_pos hα hx; have hgy := mul_pos hγ hy
    set u := (α * x) ^ lam; set v := (α * τ * x) ^ lam; set w := (γ * y) ^ ν
    have hv1 : 0 < 1 + v := add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (by positivity) _)
    set βx := γ * (1 + v) ^ (1 / ν); have hβx : 0 < βx := mul_pos hγ (Real.rpow_pos_of_pos hv1 _)
    have hBy := mul_pos hβx hy
    have hBy_pow : (βx * y) ^ ν = w * (v + 1) := by
      have hr : ((1 + v) ^ (1 / ν)) ^ ν = 1 + v := by
        rw [← Real.rpow_mul hv1.le, one_div_mul_cancel hν.ne', Real.rpow_one]
      rw [show βx * y = (γ * y) * (1 + v) ^ (1 / ν) by dsimp [βx]; ring,
        Real.mul_rpow hgy.le (Real.rpow_nonneg hv1.le _), hr]; dsimp [w]; ring
    have hBy_m1 : (βx * y) ^ (ν - 1) * (βx * y) = w * (v + 1) := by
      rw [← hBy_pow, mul_comm, mul_rpow_sub_one hBy ν]
    have hax_pow : x * (α * (α * x) ^ (lam - 1)) = u := by
      rw [show x * (α * (α * x) ^ (lam - 1)) = (α * x) * (α * x) ^ (lam - 1) by ring,
        mul_rpow_sub_one hax lam]
    set β'x : ℝ := logLogisticBetaDeriv α lam ν γ τ x
    have hβ_deriv : x * y * β'x * (βx * y) ^ (ν - 1) = (lam / ν) * v * w := by
      dsimp only [β'x, logLogisticBetaDeriv]; rcases eq_or_lt_of_le hτ with rfl | hτ_pos
      · simp [v, Real.zero_rpow hlam.ne']
      · have hatx : x * (α * τ * (α * τ * x) ^ (lam - 1)) = v := by
          rw [show x * (α * τ * (α * τ * x) ^ (lam - 1)) =
            (α * τ * x) * (α * τ * x) ^ (lam - 1) by ring, mul_rpow_sub_one (by positivity) lam]
        have hv_sub : (1 + v) ^ (1 / ν - 1) * (v + 1) = (1 + v) ^ (1 / ν) := by
          rw [add_comm v 1, mul_comm, mul_rpow_sub_one hv1 (1 / ν)]
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hτ_pos.ne']; apply mul_right_cancel₀ hβx.ne'
        calc x * y * ((lam / ν) * α * τ * (α * τ * x) ^ (lam - 1) * γ * (1 + v) ^ (1 / ν - 1))
              * (βx * y) ^ (ν - 1) * βx
          = (lam / ν) * (x * (α * τ * (α * τ * x) ^ (lam - 1))) * ((βx * y) ^ (ν - 1) *
              (βx * y)) * γ * (1 + v) ^ (1 / ν - 1) := by ring
        _ = (lam / ν) * v * w * βx := by rw [hatx, hBy_m1]; dsimp [βx]; rw [← hv_sub]; ring
    have hu_pos := Real.rpow_pos_of_pos hax lam; have hw_pos := Real.rpow_pos_of_pos hgy ν
    have hu1 : u + 1 ≠ 0 := by positivity
    have hw1 : w * (v + 1) + 1 ≠ 0 := by positivity
    set D := x * y * (u + 1) ^ 2 * (w * (v + 1) + 1) ^ 3
    have hD : D ≠ 0 := by dsimp [D]; positivity
    rw [afcJointDensity_of_pos _ _ _ _ _ hx hy, logLogisticJointDensity_def]
    simp only [hx, hy, and_self, ↓reduceIte]
    rw [logLogisticSurvival_of_nonneg _ _ hx.le, logLogisticDensity_of_pos _ _ hx,
      logLogisticAccel_of_nonneg _ _ _ _ _ hx.le, logLogisticDensity_of_pos 1 ν hBy,
      deriv_mul_logLogisticDensity_one ν hBy, one_mul, one_mul, rpow_cubic_eq hBy.le ν, hBy_pow]
    change α * lam * (α * x) ^ (lam - 1) / (u + 1) ^ 2 *
        (ν * (βx * y) ^ (ν - 1) / (w * (v + 1) + 1) ^ 2) * βx - β'x * (1 / (1 + u)) *
        (ν ^ 2 * (βx * y) ^ (ν - 1) * (1 - w * (v + 1)) / (w * (v + 1) + 1) ^ 3) =
      lam * ν * w / D * (u * (v + 1) * (w * (v + 1) + 1) + v * (u + 1) * (w * (v + 1) + 1) -
        2 * v * (u + 1))
    rw [div_mul_eq_mul_div (lam * ν * w) D, eq_div_iff hD, sub_mul]
    have hT1 : α * lam * (α * x) ^ (lam - 1) / (u + 1) ^ 2 * (ν * (βx * y) ^ (ν - 1) /
        (w * (v + 1) + 1) ^ 2) * βx * D = lam * ν * u * w * (v + 1) * (w * (v + 1) + 1) := by
      have : α * lam * (α * x) ^ (lam - 1) / (u + 1) ^ 2 * (ν * (βx * y) ^ (ν - 1) /
          (w * (v + 1) + 1) ^ 2) * βx * D = lam * ν * (x * (α * (α * x) ^ (lam - 1))) *
          ((βx * y) ^ (ν - 1) * (βx * y)) * ((u + 1) ^ 2 / (u + 1) ^ 2) *
          ((w * (v + 1) + 1) ^ 2 / (w * (v + 1) + 1) ^ 2) * (w * (v + 1) + 1) := by
        dsimp [D]; ring
      rw [this, hax_pow, hBy_m1, div_self (pow_ne_zero 2 hu1), div_self (pow_ne_zero 2 hw1)]; ring
    have hT2 : β'x * (1 / (1 + u)) * (ν ^ 2 * (βx * y) ^ (ν - 1) * (1 - w * (v + 1)) /
        (w * (v + 1) + 1) ^ 3) * D = lam * ν * v * w * (1 - w * (v + 1)) * (u + 1) := by
      have : β'x * (1 / (1 + u)) * (ν ^ 2 * (βx * y) ^ (ν - 1) * (1 - w * (v + 1)) /
          (w * (v + 1) + 1) ^ 3) * D = ((u + 1) / (u + 1)) * ((w * (v + 1) + 1) ^ 3 /
          (w * (v + 1) + 1) ^ 3) * ν ^ 2 * (x * y * β'x * (βx * y) ^ (ν - 1)) *
          (1 - w * (v + 1)) * (u + 1) := by dsimp [D]; rw [add_comm 1 u]; ring
      rw [this, div_self hu1, div_self (pow_ne_zero 3 hw1), hβ_deriv]; field_simp [hν.ne']
    rw [hT1, hT2]; ring
  · simp [afcJointDensity_def, logLogisticJointDensity_def, hxy]

/-- Strict positivity of `logLogisticJointDensity` on `(0, ∞)²` for all `τ ∈ [0, 1]`. -/
theorem logLogisticJointDensity_pos {α lam ν γ τ x y : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < logLogisticJointDensity α lam ν γ τ x y := by
  rw [logLogisticJointDensity_def]; simp only [hx, hy, and_self, ↓reduceIte]
  have hax := mul_pos hα hx; have hgy := mul_pos hγ hy
  set u := (α * x) ^ lam; set v := (α * τ * x) ^ lam; set w := (γ * y) ^ ν
  have hu_pos := Real.rpow_pos_of_pos hax lam; have hw_pos := Real.rpow_pos_of_pos hgy ν
  have hv_nn : 0 ≤ v := Real.rpow_nonneg (by have := hτ.1; positivity) lam
  have huv_nn : 0 ≤ u - v := by
    rw [show v = τ ^ lam * u by
      dsimp [u, v]; rw [show α * τ * x = τ * (α * x) by ring, Real.mul_rpow hτ.1 hax.le]]
    nlinarith [Real.rpow_le_one hτ.1 hτ.2 hlam.le]
  rw [show u * (v + 1) * (w * (v + 1) + 1) + v * (u + 1) * (w * (v + 1) + 1) - 2 * v * (u + 1) =
    w * (v + 1) * (2 * u * v + u + v) + (u - v) by ring]
  have hpos1 : 0 < w * (v + 1) * (2 * u * v + u + v) := by positivity
  exact mul_pos (by positivity) (by linarith)

/-- Sum of log-densities equals `logLogisticLogLikelihood` for positive sample observations. -/
theorem sum_log_logLogisticJointDensity_eq_logLogisticLogLikelihood
    {n : ℕ} {obs : Fin n → ℝ × ℝ} {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    (hobs : ∀ i, 0 < (obs i).1 ∧ 0 < (obs i).2) :
    (∑ i, Real.log (logLogisticJointDensity α lam ν γ τ (obs i).1 (obs i).2)) =
      logLogisticLogLikelihood obs α lam ν γ τ := by
  have hterm : ∀ i : Fin n, Real.log (logLogisticJointDensity α lam ν γ τ (obs i).1 (obs i).2) =
      Real.log lam + Real.log ν + ν * Real.log γ + (ν - 1) * Real.log (obs i).2 -
        Real.log (obs i).1 - 2 * Real.log ((α * (obs i).1) ^ lam + 1) -
        3 * Real.log ((γ * (obs i).2) ^ ν * ((α * τ * (obs i).1) ^ lam + 1) + 1) +
        Real.log ((α * (obs i).1) ^ lam * ((α * τ * (obs i).1) ^ lam + 1) *
            ((γ * (obs i).2) ^ ν * ((α * τ * (obs i).1) ^ lam + 1) + 1) +
          (α * τ * (obs i).1) ^ lam * ((α * (obs i).1) ^ lam + 1) *
            ((γ * (obs i).2) ^ ν * ((α * τ * (obs i).1) ^ lam + 1) + 1) -
          2 * (α * τ * (obs i).1) ^ lam * ((α * (obs i).1) ^ lam + 1)) := fun i ↦ by
    obtain ⟨hx, hy⟩ := hobs i; have hfpos := logLogisticJointDensity_pos hα hlam hν hγ hτ hx hy
    rw [logLogisticJointDensity_def] at hfpos ⊢
    simp only [hx, hy, and_self, ↓reduceIte] at hfpos ⊢
    have hτ0 := hτ.1; have hgy := mul_pos hγ hy
    have hA : 0 < (α * (obs i).1) ^ lam + 1 :=
      add_pos (Real.rpow_pos_of_pos (mul_pos hα hx) _) one_pos
    have hC : 0 < (γ * (obs i).2) ^ ν * ((α * τ * (obs i).1) ^ lam + 1) + 1 := by positivity
    have hnum : 0 < lam * ν * (γ * (obs i).2) ^ ν := by positivity
    have hden : 0 < (obs i).1 * (obs i).2 * ((α * (obs i).1) ^ lam + 1) ^ 2 *
        (((γ * (obs i).2) ^ ν * ((α * τ * (obs i).1) ^ lam + 1) + 1) ^ 3) := by positivity
    have hbr := pos_of_mul_pos_right hfpos (div_pos hnum hden).le
    rw [Real.log_mul (div_pos hnum hden).ne' hbr.ne', Real.log_div hnum.ne' hden.ne',
      Real.log_mul (mul_pos hlam hν).ne' (Real.rpow_pos_of_pos hgy ν).ne', Real.log_mul hlam.ne'
      hν.ne', Real.log_rpow hgy, Real.log_mul hγ.ne' hy.ne', Real.log_mul (by positivity)
      (pow_pos hC 3).ne', Real.log_mul (mul_pos hx hy).ne' (pow_pos hA 2).ne',
      Real.log_mul hx.ne' hy.ne', Real.log_pow, Real.log_pow]; push_cast; ring
  rw [logLogisticLogLikelihood_def]; simp only [hterm, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]; ring

private lemma logLogistic_afc_conds {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    Tendsto (fun t : ℝ ↦ t * logLogisticDensity 1 ν t) atTop (𝓝 0) ∧
      (∀ t > 0, DifferentiableAt ℝ (logLogisticDensity 1 ν) t) ∧
      ContinuousWithinAt (fun t : ℝ ↦ t * logLogisticDensity 1 ν t) (Ici 0) 0 ∧
      ContinuousWithinAt (logLogisticAccel α lam γ ν τ) (Ici 0) 0 ∧
      (∀ x ≥ 0, 0 < logLogisticAccel α lam γ ν τ x) ∧
      (∀ x > 0, HasDerivAt (logLogisticAccel α lam γ ν τ)
        (logLogisticBetaDeriv α lam ν γ τ x) x) ∧
      Measurable (logLogisticAccel α lam γ ν τ) ∧ Measurable (logLogisticBetaDeriv α lam ν γ τ) ∧
      (∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity (logLogisticSurvival α lam)
        (logLogisticDensity α lam) (logLogisticDensity 1 ν) (logLogisticAccel α lam γ ν τ)
        (logLogisticBetaDeriv α lam ν γ τ) x y) := by
  have hden0 : ((0 : ℝ) ^ ν + 1) ^ 2 ≠ 0 := by simp [Real.zero_rpow hν.ne']
  have hzero : logLogisticBetaDeriv α lam ν γ τ = fun x ↦ if τ = 0 then 0 else
      (lam / ν) * α * τ * (α * τ * x) ^ (lam - 1) * γ * (1 + (α * τ * x) ^ lam) ^ (1 / ν - 1) :=
    rfl
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_rpow_neg_atTop hν).const_mul ν)
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        rw [logLogisticDensity_of_pos 1 ν ht]; positivity)
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        have htn := Real.rpow_pos_of_pos ht ν
        rw [logLogisticDensity_of_pos 1 ν ht, one_mul, one_mul, mul_div_assoc',
          show t * (ν * t ^ (ν - 1)) = ν * (t * t ^ (ν - 1)) by ring, mul_rpow_sub_one ht ν,
          Real.rpow_neg ht.le]
        exact (div_le_div_of_nonneg_left (by positivity) (pow_pos htn 2)
          (by nlinarith)).trans_eq (by field_simp [htn.ne'])),
    fun t ht ↦ ((((Real.hasDerivAt_rpow_const (p := ν - 1) (Or.inl ht.ne')).const_mul ν).div
      (((Real.hasDerivAt_rpow_const (p := ν) (Or.inl ht.ne')).add_const 1).pow 2)
      (pow_ne_zero 2 (by positivity))).differentiableAt).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds ht) fun u hu ↦ by
        rw [logLogisticDensity_of_pos 1 ν hu, one_mul, one_mul, Pi.div_apply]; rfl),
    (((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ ν) 0).mul
      (continuousAt_id.rpow_const (Or.inr hν.le))).div
      (((continuousAt_id.rpow_const (Or.inr hν.le)).add continuousAt_const).pow 2)
      hden0).continuousWithinAt.congr (fun t ht ↦ by
        rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
        · simp [Real.zero_rpow hν.ne']
        · change _ = ν * t ^ ν / (t ^ ν + 1) ^ 2
          rw [logLogisticDensity_of_pos 1 ν ht_pos, one_mul, one_mul, mul_div_assoc',
            show t * (ν * t ^ (ν - 1)) = ν * (t * t ^ (ν - 1)) by ring,
            mul_rpow_sub_one ht_pos ν]) (by simp [Real.zero_rpow hν.ne']),
    (continuousAt_const.mul ((continuousAt_const.add ((continuousAt_const.mul
      continuousAt_id).rpow_const (Or.inr hlam.le))).rpow_const
        (Or.inl (by simp [Real.zero_rpow hlam.ne'])))).continuousWithinAt.congr
      (fun x hx ↦ logLogisticAccel_of_nonneg _ _ _ _ _ hx)
      (logLogisticAccel_of_nonneg _ _ _ _ _ le_rfl),
    fun x hx ↦ by
      have hτ0 := hτ.1; rw [logLogisticAccel_of_nonneg _ _ _ _ _ hx]
      exact mul_pos hγ (Real.rpow_pos_of_pos
        (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (by positivity) lam)) _),
    fun x hx ↦ ?_, Measurable.ite measurableSet_Ici (measurable_const.mul ((measurable_const.add
      ((measurable_const.mul measurable_id).pow_const _)).pow_const _)) measurable_const, ?_,
    fun x hx y hy ↦ by
      rw [hzero, afcJointDensity_logLogistic_eq hα hlam hν hγ hτ.1]
      exact (logLogisticJointDensity_pos hα hlam hν hγ hτ hx hy).le⟩
  · have heq : logLogisticAccel α lam γ ν τ =ᶠ[𝓝 x]
        fun u : ℝ ↦ γ * (1 + (α * τ * u) ^ lam) ^ (1 / ν) :=
      Filter.Eventually.mono (Ioi_mem_nhds hx) fun _ hu ↦
        logLogisticAccel_of_nonneg _ _ _ _ _ (mem_Ioi.mp hu).le
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · simpa [logLogisticBetaDeriv] using (hasDerivAt_const x γ).congr_of_eventuallyEq
        (heq.mono fun u hu ↦ by simpa [Real.zero_rpow hlam.ne'] using hu)
    · have hd_in := (((hasDerivAt_id' x).const_mul (α * τ)).rpow_const (p := lam)
        (Or.inl (by positivity))).const_add 1
      refine (((hd_in.rpow_const (p := 1 / ν) (Or.inl (by positivity))).const_mul
        γ).congr_of_eventuallyEq heq).congr_deriv ?_
      rw [logLogisticBetaDeriv, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hτ_pos.ne']; ring
  · rw [hzero]; by_cases hτz : τ = 0 <;> simp only [hτz, ↓reduceIte]
    · exact measurable_const
    · exact ((measurable_const.mul ((measurable_const.mul measurable_id).pow_const _)).mul
        measurable_const).mul
        ((measurable_const.add ((measurable_const.mul measurable_id).pow_const _)).pow_const _)

private lemma survivalFun_logLogisticMeasure_inv {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (t : ℝ) :
    survivalFun (TauCeti.Probability.logLogisticMeasure c⁻¹ m) t =
      if 0 < t then 1 / (1 + (c * t) ^ m) else 1 := by
  rw [survivalFun_def]; by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte,
      TauCeti.Probability.one_sub_cdf_logLogisticMeasure (inv_pos.mpr hc) hm ht.le,
      div_inv_eq_mul, mul_comm t c, one_div]
  · simp only [ht, ↓reduceIte, TauCeti.Probability.cdf_logLogisticMeasure_eq (inv_pos.mpr hc) hm,
      not_lt.mp ht, sub_zero]

private lemma hasAcceleratedFailureConditionals_logLogisticJointMeasure_aux {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    IsProbabilityMeasure (logLogisticJointMeasure α lam ν γ τ) ∧ (∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
        jointSurvival (logLogisticJointMeasure α lam ν γ τ) x y =
          1 / ((1 + (α * x) ^ lam) * (1 + (logLogisticAccel α lam γ ν τ x * y) ^ ν))) ∧
      HasAcceleratedFailureConditionals Prod.fst Prod.snd (logLogisticJointMeasure α lam ν γ τ)
        (logLogisticSurvival α lam) (logLogisticSurvival 1 ν) (logLogisticAccel α lam γ ν τ) ∧
      (∀ x : ℝ, survivalFun (logLogisticJointMeasure α lam ν γ τ).fst x =
        if 0 < x then logLogisticSurvival α lam x else 1) ∧
      (∀ y : ℝ, survivalFun (logLogisticJointMeasure α lam ν γ τ).snd y =
        if 0 < y then logLogisticSurvival 1 ν (logLogisticAccel α lam γ ν τ 0 * y) else 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := logLogistic_afc_conds hα hlam hν hγ hτ
  have hS0 := isSmoothLifetimePair_logLogistic hα hlam
  have hS1 := isSmoothLifetimePair_logLogistic one_pos hν
  have hm := measurable_logLogisticSurvival α lam
  refine ⟨isProbabilityMeasure_afcJointMeasure hS0 hS1 h1 h2 h3 hm h5 h7 h8 h9, fun {x y} hx hy ↦
      by rw [logLogisticJointMeasure_eq_betaDeriv, jointSurvival_afcJointMeasure hS0 hS1 h1 h2 h3
          hm h4 h5 h6 h7 h8 h9 hx hy, logLogisticSurvival_of_nonneg α lam hx,
          logLogisticSurvival_of_nonneg 1 ν (mul_nonneg (h5 x hx).le hy), one_mul,
          one_div_mul_one_div],
    hasAcceleratedFailureConditionals_afcJointMeasure hS0 hS1 h1 h2 h3 hm h4 h5 h6 h7 h8 h9,
    fun x ↦ by rw [logLogisticJointMeasure_eq_betaDeriv,
      survivalFun_fst_afcJointMeasure hS0 hS1 h1 h2 h3 hm h4 h5 h6 h7 h8 h9 x],
    fun y ↦ by rw [logLogisticJointMeasure_eq_betaDeriv,
      survivalFun_snd_afcJointMeasure hS0 hS1 h1 h2 h3 hm h4 h5 h6 h7 h8 h9 y]⟩

/-- For `α, lam, ν, γ > 0` and `τ ∈ [0, 1]`, `logLogisticJointMeasure` is a probability
measure. -/
theorem isProbabilityMeasure_logLogisticJointMeasure {α lam ν γ τ : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    IsProbabilityMeasure (logLogisticJointMeasure α lam ν γ τ) :=
  (hasAcceleratedFailureConditionals_logLogisticJointMeasure_aux hα hlam hν hγ hτ).1

/-- Joint survival formula `P(X > x, Y > y)` for `logLogisticJointMeasure` on `[0, ∞)²`. -/
theorem jointSurvival_logLogisticJointMeasure {α lam ν γ τ : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    jointSurvival (logLogisticJointMeasure α lam ν γ τ) x y =
      1 / ((1 + (α * x) ^ lam) * (1 + (logLogisticAccel α lam γ ν τ x * y) ^ ν)) :=
  (hasAcceleratedFailureConditionals_logLogisticJointMeasure_aux hα hlam hν hγ hτ).2.1 hx hy

/-- `(Prod.fst, Prod.snd)` on `logLogisticJointMeasure` has accelerated failure conditionals. -/
theorem hasAcceleratedFailureConditionals_logLogisticJointMeasure {α lam ν γ τ : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    HasAcceleratedFailureConditionals Prod.fst Prod.snd (logLogisticJointMeasure α lam ν γ τ)
      (logLogisticSurvival α lam) (logLogisticSurvival 1 ν) (logLogisticAccel α lam γ ν τ) :=
  (hasAcceleratedFailureConditionals_logLogisticJointMeasure_aux hα hlam hν hγ hτ).2.2.1

/-- First marginal law of `logLogisticJointMeasure` (`logLogisticMeasure α⁻¹ lam`). -/
theorem fst_logLogisticJointMeasure_eq {α lam ν γ τ : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) : (logLogisticJointMeasure α lam ν γ τ).fst =
    TauCeti.Probability.logLogisticMeasure α⁻¹ lam := by
  have := isProbabilityMeasure_logLogisticJointMeasure hα hlam hν hγ hτ
  have : IsProbabilityMeasure (logLogisticJointMeasure α lam ν γ τ).fst :=
    Measure.fst.instIsProbabilityMeasure
  have := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure (inv_pos.mpr hα) hlam
  rw [← survivalFun_eq_iff]; intro x
  rw [(hasAcceleratedFailureConditionals_logLogisticJointMeasure_aux hα hlam hν hγ hτ).2.2.2.1 x,
    survivalFun_logLogisticMeasure_inv hα hlam x]; by_cases hx : 0 < x <;> simp [hx, le_of_lt]

/-- `HasLaw` form of the first marginal of `logLogisticJointMeasure`. -/
theorem hasLaw_fst_logLogisticJointMeasure {α lam ν γ τ : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) : HasLaw Prod.fst
    (TauCeti.Probability.logLogisticMeasure α⁻¹ lam) (logLogisticJointMeasure α lam ν γ τ) :=
  (fst_logLogisticJointMeasure_eq hα hlam hν hγ hτ) ▸ hasLaw_map measurable_fst.aemeasurable

/-- Second marginal law of `logLogisticJointMeasure` (`logLogisticMeasure γ⁻¹ ν`). -/
theorem snd_logLogisticJointMeasure_eq {α lam ν γ τ : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) : (logLogisticJointMeasure α lam ν γ τ).snd =
    TauCeti.Probability.logLogisticMeasure γ⁻¹ ν := by
  have := isProbabilityMeasure_logLogisticJointMeasure hα hlam hν hγ hτ
  have : IsProbabilityMeasure (logLogisticJointMeasure α lam ν γ τ).snd :=
    Measure.snd.instIsProbabilityMeasure
  have := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure (inv_pos.mpr hγ) hν
  rw [← survivalFun_eq_iff]; intro y
  rw [(hasAcceleratedFailureConditionals_logLogisticJointMeasure_aux hα hlam hν hγ hτ).2.2.2.2 y,
    survivalFun_logLogisticMeasure_inv hγ hν y, logLogisticAccel_zero_of_ne_zero α hlam.ne' γ ν τ]
  by_cases hy : 0 < y <;> simp [hy, fun h : 0 < y ↦ (mul_pos hγ h).le]

/-- `HasLaw` form of the second marginal of `logLogisticJointMeasure`. -/
theorem hasLaw_snd_logLogisticJointMeasure {α lam ν γ τ : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) : HasLaw Prod.snd
    (TauCeti.Probability.logLogisticMeasure γ⁻¹ ν) (logLogisticJointMeasure α lam ν γ τ) :=
  (snd_logLogisticJointMeasure_eq hα hlam hν hγ hτ) ▸ hasLaw_map measurable_snd.aemeasurable

/-! ### Trigonometric moments, `${}_2F_1` covariance & correlation, `ν → ∞` limit, and MME -/

private lemma sin_pi_div_pos {k m : ℝ} (hk : 0 < k) (hkm : k < m) :
    0 < Real.sin (k * Real.pi / m) :=
  Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hk Real.pi_pos) (hk.trans hkm))
    (by rw [div_lt_iff₀ (hk.trans hkm)]; nlinarith [Real.pi_pos])

private lemma sin_pi_div_ne_zero {k m : ℝ} (hk : 0 < k) (hkm : k < m) :
    Real.sin (k * Real.pi / m) ≠ 0 := (sin_pi_div_pos hk hkm).ne'

private lemma gamma_reflection_step {p : ℝ} (hp0 : 0 < p) :
    Real.Gamma (1 + p) * Real.Gamma (1 - p) = p * Real.pi / Real.sin (Real.pi * p) := by
  rw [add_comm 1 p, Real.Gamma_add_one hp0.ne', mul_assoc, Real.Gamma_mul_Gamma_one_sub p,
    mul_div_assoc]

private def logLogisticUnitVar (m : ℝ) : ℝ :=
  2 * Real.pi / (m * Real.sin (2 * Real.pi / m)) - (Real.pi / (m * Real.sin (Real.pi / m))) ^ 2

private lemma logLogistic_expectation_aux {c m : ℝ} (hc : 0 < c) (hm : 1 < m) :
    (∫ x, x ∂TauCeti.Probability.logLogisticMeasure c⁻¹ m) =
      Real.pi / (c * m * Real.sin (Real.pi / m)) := by
  have hm0 := one_pos.trans hm; have hsin := sin_pi_div_ne_zero one_pos hm; rw [one_mul] at hsin
  rw [TauCeti.Probability.integral_id_logLogisticMeasure (inv_pos.mpr hc) hm, mul_assoc,
    gamma_reflection_step (div_pos one_pos hm0), show Real.pi * (1 / m) = Real.pi / m by ring]
  field_simp [hc.ne', hm0.ne', hsin]

private lemma logLogistic_variance_aux {c m : ℝ} (hc : 0 < c) (hm : 2 < m) :
    Var[id; TauCeti.Probability.logLogisticMeasure c⁻¹ m] = 1 / c ^ 2 * logLogisticUnitVar m := by
  have hm0 := two_pos.trans hm
  have hsin1 := sin_pi_div_ne_zero one_pos (one_lt_two.trans hm); rw [one_mul] at hsin1
  have hsin2 := sin_pi_div_ne_zero two_pos hm
  rw [TauCeti.Probability.variance_id_logLogisticMeasure (inv_pos.mpr hc) hm,
    gamma_reflection_step (div_pos two_pos hm0), gamma_reflection_step (div_pos one_pos hm0),
    show Real.pi * (2 / m) = 2 * Real.pi / m by ring,
    show Real.pi * (1 / m) = Real.pi / m by ring, logLogisticUnitVar]
  field_simp [hc.ne', hm0.ne', hsin1, hsin2]

/-- First marginal expectation `E[X] = π / (α * lam * sin (π / lam))` for `lam > 1`
(`main.tex:508`). -/
theorem integral_fst_logLogisticJointMeasure {α lam ν γ τ : ℝ} (hα : 0 < α) (hlam : 1 < lam)
    (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (∫ p, p.1 ∂logLogisticJointMeasure α lam ν γ τ) =
      Real.pi / (α * lam * Real.sin (Real.pi / lam)) :=
  (hasLaw_fst_logLogisticJointMeasure hα (one_pos.trans hlam) hν hγ hτ).integral_eq.trans
    (logLogistic_expectation_aux hα hlam)

/-- Second marginal expectation `E[Y] = π / (γ * ν * sin (π / ν))` for `ν > 1`
(`main.tex:509`). -/
theorem integral_snd_logLogisticJointMeasure {α lam ν γ τ : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hν : 1 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (∫ p, p.2 ∂logLogisticJointMeasure α lam ν γ τ) =
      Real.pi / (γ * ν * Real.sin (Real.pi / ν)) :=
  (hasLaw_snd_logLogisticJointMeasure hα hlam (one_pos.trans hν) hγ hτ).integral_eq.trans
    (logLogistic_expectation_aux hγ hν)

/-- First marginal variance for `lam > 2` (`main.tex:510-511`). -/
theorem variance_fst_logLogisticJointMeasure {α lam ν γ τ : ℝ} (hα : 0 < α) (hlam : 2 < lam)
    (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    Var[Prod.fst; logLogisticJointMeasure α lam ν γ τ] = 1 / α ^ 2 *
      (2 * Real.pi / (lam * Real.sin (2 * Real.pi / lam)) -
        (Real.pi / (lam * Real.sin (Real.pi / lam))) ^ 2) :=
  (hasLaw_fst_logLogisticJointMeasure hα (by linarith) hν hγ hτ).variance_eq.trans
    (logLogistic_variance_aux hα hlam)

/-- Second marginal variance for `ν > 2` (`main.tex:513-514`). -/
theorem variance_snd_logLogisticJointMeasure {α lam ν γ τ : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hν : 2 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    Var[Prod.snd; logLogisticJointMeasure α lam ν γ τ] = 1 / γ ^ 2 *
      (2 * Real.pi / (ν * Real.sin (2 * Real.pi / ν)) -
        (Real.pi / (ν * Real.sin (Real.pi / ν))) ^ 2) :=
  (hasLaw_snd_logLogisticJointMeasure hα hlam (by linarith) hγ hτ).variance_eq.trans
    (logLogistic_variance_aux hγ hν)

private lemma memLp_two_logLogisticJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 2 < lam) (hν : 2 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    MemLp Prod.fst 2 (logLogisticJointMeasure α lam ν γ τ) ∧
      MemLp Prod.snd 2 (logLogisticJointMeasure α lam ν γ τ) :=
  ⟨(hasLaw_fst_logLogisticJointMeasure hα (by linarith) (by linarith) hγ hτ).memLp
      (p := (2 : ℝ≥0)) ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
        ((TauCeti.Probability.integrable_pow_logLogisticMeasure_iff (inv_pos.mpr hα)
          (by linarith) 2).mpr (by simpa))),
    (hasLaw_snd_logLogisticJointMeasure hα (by linarith) (by linarith) hγ hτ).memLp
      (p := (2 : ℝ≥0)) ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
        ((TauCeti.Probability.integrable_pow_logLogisticMeasure_iff (inv_pos.mpr hγ)
          (by linarith) 2).mpr (by simpa)))⟩

private lemma integrableOn_and_integral_Ioi_logLogistic_tail {β m : ℝ} (hβ : 0 < β) (hm : 1 < m) :
    IntegrableOn (fun y : ℝ ↦ 1 / (1 + (β * y) ^ m)) (Ioi 0) ∧
      (∫ y in Ioi 0, 1 / (1 + (β * y) ^ m)) = Real.pi / (β * m * Real.sin (Real.pi / m)) := by
  have hm0 := one_pos.trans hm; let μ := TauCeti.Probability.logLogisticMeasure β⁻¹ m
  have := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure (inv_pos.mpr hβ) hm0
  have hint :=
    (TauCeti.Probability.integrable_id_logLogisticMeasure_iff (inv_pos.mpr hβ) hm0).mpr hm
  have hcongr : EqOn (fun y : ℝ ↦ 1 / (1 + (β * y) ^ m)) (survivalFun μ) (Ioi 0) := fun y hy ↦ by
    dsimp [μ]; rw [survivalFun_logLogisticMeasure_inv hβ hm0 y,
      ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hy) h]
  refine ⟨(integrableOn_survivalFun_Ioi_zero hint).congr_fun hcongr.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_survivalFun_Ioi_zero_eq_integral
    (measure_mono_null Iio_subset_Iic_self
      (TauCeti.Probability.logLogisticMeasure_Iic_zero β⁻¹ m)) hint]
  exact logLogistic_expectation_aux hβ hm

private lemma ordinaryHypergeometric_logLogistic_at_one {lam ν : ℝ}
    (hlam : 1 < lam) (hν : 0 < ν) :
    ordinaryHypergeometric (1 / ν) (1 / lam) (1 + 1 / ν) (1 : ℝ) =
      Real.Gamma (1 + 1 / ν) * Real.pi /
        (Real.Gamma (1 / lam) * Real.Gamma (1 + 1 / ν - 1 / lam) * Real.sin (Real.pi / lam)) := by
  have hlam0 := one_pos.trans hlam; have hcab : 0 < (1 + 1 / ν) - 1 / ν - 1 / lam := by
    linarith [(div_lt_one hlam0).mpr hlam]
  have htsum : ordinaryHypergeometric (1 / ν) (1 / lam) (1 + 1 / ν) (1 : ℝ) =
      ∑' n : ℕ, ordinaryHypergeometricCoefficient (1 / ν) (1 / lam) (1 + 1 / ν) n := by
    rw [congr_fun (ordinaryHypergeometric_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ) (a := 1 / ν) (b := 1 / lam)
      (c := 1 + 1 / ν)) 1]; exact tsum_congr fun n ↦ by simp [ordinaryHypergeometricCoefficient]
  rw [htsum, Real.tsum_ordinaryHypergeometricCoefficient (fun n ↦ by positivity) hcab,
    show (1 + 1 / ν) - 1 / ν - 1 / lam = 1 - 1 / lam by ring,
    show (1 + 1 / ν) - 1 / ν = 1 by ring, Real.Gamma_one, one_mul]
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / lam)
  rw [show Real.pi * (1 / lam) = Real.pi / lam by ring] at hrefl
  have hG1 := Real.Gamma_pos_of_pos (by positivity : 0 < 1 / lam)
  have hG3 := Real.Gamma_pos_of_pos (by linarith [div_pos one_pos hν] : 0 < 1 + 1 / ν - 1 / lam)
  have hsin := sin_pi_div_ne_zero one_pos hlam; rw [one_mul] at hsin
  have hG1sub : Real.Gamma (1 - 1 / lam) =
      Real.pi / (Real.Gamma (1 / lam) * Real.sin (Real.pi / lam)) := by
    rw [eq_div_iff (mul_ne_zero hG1.ne' hsin),
      show Real.Gamma (1 - 1 / lam) * (Real.Gamma (1 / lam) * Real.sin (Real.pi / lam)) =
        (Real.Gamma (1 / lam) * Real.Gamma (1 - 1 / lam)) * Real.sin (Real.pi / lam) by ring,
      hrefl, div_mul_cancel₀ _ hsin]
  rw [hG1sub]; field_simp [hG1.ne', hG3.ne', hsin]

private lemma logLogistic_beta_gamma_pos {lam ν : ℝ} (hlam : 1 < lam) (hν : 0 < ν) :
    0 < Real.Gamma (1 / lam) * Real.Gamma (1 + 1 / ν - 1 / lam) / Real.Gamma (1 + 1 / ν) :=
  div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos
    (by linarith [(div_lt_one (one_pos.trans hlam)).mpr hlam, div_pos one_pos hν])))
    (Real.Gamma_pos_of_pos (by positivity))

private lemma one_sub_rpow_mem_Icc {lam τ : ℝ} (hlam : 0 < lam) (hτ : τ ∈ Icc 0 1) :
    1 - τ ^ lam ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (Real.rpow_le_one hτ.1 hτ.2 hlam.le), by linarith [Real.rpow_nonneg hτ.1 lam]⟩

/-- Gauss hypergeometric evaluation of the log-logistic product tail integral on `(0, ∞)`
(`main.tex:530-532`). -/
theorem integral_Ioi_logLogistic_product {α lam ν τ : ℝ}
    (hα : 0 < α) (hlam : 1 < lam) (hν : 0 < ν) (hτ : τ ∈ Icc 0 1) :
    (∫ x in Ioi 0, ((1 + (α * x) ^ lam) * (1 + (α * τ * x) ^ lam) ^ (1 / ν))⁻¹) =
      (1 / (α * lam)) *
        (Real.Gamma (1 / lam) * Real.Gamma (1 + 1 / ν - 1 / lam) / Real.Gamma (1 + 1 / ν)) *
        ordinaryHypergeometric (1 / ν) (1 / lam) (1 + 1 / ν) (1 - τ ^ lam) := by
  have hlam0 := one_pos.trans hlam; have ha : 0 < 1 / lam := div_pos one_pos hlam0
  have hac : 1 / lam < 1 + 1 / ν := by linarith [(div_lt_one hlam0).mpr hlam, div_pos one_pos hν]
  set G1 := Real.Gamma (1 / lam); set G2 := Real.Gamma (1 + 1 / ν - 1 / lam)
  set G3 := Real.Gamma (1 + 1 / ν); have hG1 : 0 < G1 := Real.Gamma_pos_of_pos ha
  have hG2 : 0 < G2 := Real.Gamma_pos_of_pos (sub_pos.mpr hac)
  have hG3 : 0 < G3 := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + 1 / ν)
  rcases hτ with ⟨hτ0, hτ1⟩; rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
  · have hcongr : EqOn (fun x : ℝ ↦ ((1 + (α * x) ^ lam) * (1 + (α * 0 * x) ^ lam) ^ (1 / ν))⁻¹)
        (fun x : ℝ ↦ 1 / (1 + (α * x) ^ lam)) (Ioi 0) :=
      fun x _ ↦ by simp [Real.zero_rpow hlam0.ne', one_div]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      (integrableOn_and_integral_Ioi_logLogistic_tail hα hlam).2, Real.zero_rpow hlam0.ne',
      sub_zero, ordinaryHypergeometric_logLogistic_at_one hlam hν]
    have hsin := sin_pi_div_ne_zero one_pos hlam; rw [one_mul] at hsin
    change Real.pi / (α * lam * Real.sin (Real.pi / lam)) =
      1 / (α * lam) * (G1 * G2 / G3) * (G3 * Real.pi / (G1 * G2 * Real.sin (Real.pi / lam)))
    field_simp [hα.ne', hlam0.ne', hG1.ne', hG2.ne', hG3.ne', hsin]
  · have hz : |1 - τ ^ lam| < 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_one hτ_pos.le hτ1 hlam0.le))]
      linarith [Real.rpow_pos_of_pos hτ_pos lam]
    rw [ordinaryHypergeometric_symm,
      Real.ordinaryHypergeometric_eq_euler_integral (1 / ν) ha hac hz]
    change _ = (1 / (α * lam)) * (G1 * G2 / G3) * ((G3 / (G1 * G2)) * _)
    rw [← mul_assoc, show (1 / (α * lam)) * (G1 * G2 / G3) * (G3 / (G1 * G2)) = 1 / (α * lam) by
        field_simp [hα.ne', hlam0.ne', hG1.ne', hG2.ne', hG3.ne'],
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [show 1 + 1 / ν - 1 / lam - 1 = 1 / ν - 1 / lam by ring],
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    let g : ℝ → ℝ := fun u ↦
      u ^ (1 / lam - 1) * (1 - u) ^ (1 / ν - 1 / lam) * (1 - (1 - τ ^ lam) * u) ^ (-(1 / ν))
    let φ : ℝ → ℝ := fun x ↦ (α * x) ^ lam / (1 + (α * x) ^ lam)
    let φ' : ℝ → ℝ := fun x ↦ α * lam * (α * x) ^ (lam - 1) / (1 + (α * x) ^ lam) ^ 2
    have hφ_img : φ '' Ioi 0 = Ioo 0 1 := by
      ext u; simp only [mem_image, mem_Ioi, mem_Ioo]
      refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨by dsimp [φ]; positivity, (div_lt_one (by positivity)).mpr
        (by linarith [Real.rpow_pos_of_pos (mul_pos hα hx) lam])⟩, fun ⟨hu0, hu1⟩ ↦ ?_⟩
      have hq := div_pos hu0 (sub_pos.mpr hu1)
      refine ⟨(u / (1 - u)) ^ (1 / lam) / α, div_pos (Real.rpow_pos_of_pos hq _) hα, ?_⟩
      dsimp [φ]; rw [mul_div_cancel₀ _ hα.ne', ← Real.rpow_mul hq.le,
        one_div_mul_cancel hlam0.ne', Real.rpow_one]; field_simp [(sub_pos.mpr hu1).ne']; ring
    have hφ_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' x) (Ioi 0) x := fun x hx ↦ by
      have hn : HasDerivAt (fun v : ℝ ↦ (α * v) ^ lam) (α * lam * (α * x) ^ (lam - 1)) x :=
        (((hasDerivAt_id' x).const_mul α).rpow_const (p := lam)
          (Or.inl (mul_pos hα (mem_Ioi.mp hx)).ne')).congr_deriv (by ring)
      exact ((hn.div (by simpa using hn.const_add 1) (add_pos one_pos
        (Real.rpow_pos_of_pos (mul_pos hα (mem_Ioi.mp hx)) lam)).ne').congr_deriv
        (by dsimp [φ']; congr 1; ring)).hasDerivWithinAt
    have hφ_mono : MonotoneOn φ (Ioi 0) := fun x hx y hy hxy ↦ by
      have hdx : 0 < 1 + (α * x) ^ lam :=
        add_pos one_pos (Real.rpow_pos_of_pos (mul_pos hα (mem_Ioi.mp hx)) lam)
      have hdy : 0 < 1 + (α * y) ^ lam :=
        add_pos one_pos (Real.rpow_pos_of_pos (mul_pos hα (mem_Ioi.mp hy)) lam)
      rw [← sub_nonneg, show φ y - φ x = ((α * y) ^ lam - (α * x) ^ lam) /
          ((1 + (α * x) ^ lam) * (1 + (α * y) ^ lam)) by
        dsimp [φ]; field_simp [hdx.ne', hdy.ne']; ring]
      exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (mul_pos hα (mem_Ioi.mp hx)).le
        (mul_le_mul_of_nonneg_left hxy hα.le) hlam0.le)) (by positivity)
    have hpoint : EqOn (fun x : ℝ ↦ φ' x • g (φ x)) (fun x : ℝ ↦
        α * lam * ((1 + (α * x) ^ lam) * (1 + (α * τ * x) ^ lam) ^ (1 / ν))⁻¹) (Ioi 0) := by
      intro x hx; have hax := mul_pos hα (mem_Ioi.mp hx); set u := (α * x) ^ lam
      have hu := Real.rpow_pos_of_pos hax lam; have hA : 0 < 1 + u := by linarith
      have hT : 0 < 1 + (α * τ * x) ^ lam :=
        add_pos one_pos (Real.rpow_pos_of_pos (mul_pos (mul_pos hα hτ_pos) hx) _)
      have hv_eq : (α * τ * x) ^ lam = τ ^ lam * u := by
        dsimp [u]; rw [show α * τ * x = τ * (α * x) by ring, Real.mul_rpow hτ_pos.le hax.le]
      have hu_pow : u ^ (1 / lam - 1) = α * x * u⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hu, Real.rpow_neg_one]; congr 1
        rw [← Real.rpow_mul hax.le, mul_one_div_cancel hlam0.ne', Real.rpow_one]
      have hexp : ((1 + u) ^ (1 / lam - 1))⁻¹ * (1 + u) ^ (-(1 / ν - 1 / lam)) *
          (1 + u) ^ (1 / ν) / (1 + u) ^ 2 = (1 + u)⁻¹ := by
        rw [← Real.rpow_neg hA.le, ← Real.rpow_add hA, ← Real.rpow_add hA,
          show -(1 / lam - 1) + -(1 / ν - 1 / lam) + 1 / ν = (1 : ℝ) by ring, Real.rpow_one]
        field_simp [hA.ne']
      dsimp only [φ', g, φ, smul_eq_mul]
      rw [show 1 - u / (1 + u) = (1 + u)⁻¹ by field_simp [hA.ne']; ring,
        show 1 - (1 - τ ^ lam) * (u / (1 + u)) = (1 + (α * τ * x) ^ lam) / (1 + u) by
          rw [hv_eq]; field_simp [hA.ne']; ring,
        show ((1 + (α * τ * x) ^ lam) / (1 + u)) ^ (-(1 / ν)) =
          ((1 + (α * τ * x) ^ lam) ^ (1 / ν))⁻¹ * (1 + u) ^ (1 / ν) by
          rw [Real.rpow_neg (div_nonneg hT.le hA.le), Real.div_rpow hT.le hA.le, inv_div,
            div_eq_mul_inv, mul_comm],
        Real.div_rpow hu.le hA.le, hu_pow, Real.inv_rpow hA.le, ← Real.rpow_neg hA.le]
      have hcalc : (α * lam * (α * x) ^ (lam - 1) / (1 + u) ^ 2) *
            ((α * x * u⁻¹ / (1 + u) ^ (1 / lam - 1)) * (1 + u) ^ (-(1 / ν - 1 / lam)) *
              (((1 + (α * τ * x) ^ lam) ^ (1 / ν))⁻¹ * (1 + u) ^ (1 / ν))) = α * lam *
            ((α * x * (α * x) ^ (lam - 1)) * u⁻¹) * (((1 + u) ^ (1 / lam - 1))⁻¹ *
              (1 + u) ^ (-(1 / ν - 1 / lam)) * (1 + u) ^ (1 / ν) / (1 + u) ^ 2) *
            ((1 + (α * τ * x) ^ lam) ^ (1 / ν))⁻¹ := by ring
      rw [hcalc, mul_rpow_sub_one hax lam, mul_inv_cancel₀ hu.ne', mul_one, hexp, mul_inv,
        mul_assoc]
    rw [← hφ_img, MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
      measurableSet_Ioi hφ_deriv hφ_mono g, setIntegral_congr_fun measurableSet_Ioi hpoint,
      integral_const_mul]
    set I := ∫ x in Ioi (0 : ℝ), ((1 + (α * x) ^ lam) * (1 + (α * τ * x) ^ lam) ^ (1 / ν))⁻¹
    field_simp [hα.ne', hlam0.ne']

private lemma integrableOn_Ioi_logLogistic_product {α lam ν τ : ℝ}
    (hα : 0 < α) (hlam : 1 < lam) (hν : 0 < ν) (hτ : 0 ≤ τ) : IntegrableOn
    (fun x : ℝ ↦ ((1 + (α * x) ^ lam) * (1 + (α * τ * x) ^ lam) ^ (1 / ν))⁻¹) (Ioi 0) := by
  refine (integrableOn_and_integral_Ioi_logLogistic_tail hα hlam).1.mono'
    (((measurable_const.add ((measurable_const.mul measurable_id).pow_const _)).mul
      ((measurable_const.add ((measurable_const.mul measurable_id).pow_const _)).pow_const
        _)).inv.aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
  have hA : 0 < 1 + (α * x) ^ lam :=
    add_pos one_pos (Real.rpow_pos_of_pos (mul_pos hα (mem_Ioi.mp hx)) lam)
  have h1le : 1 ≤ 1 + (α * τ * x) ^ lam := le_add_of_nonneg_right
    (Real.rpow_nonneg (mul_nonneg (mul_nonneg hα.le hτ) (mem_Ioi.mp hx).le) _)
  rw [Real.norm_of_nonneg (by positivity), mul_inv, ← one_div]
  exact mul_le_of_le_one_right (div_nonneg zero_le_one hA.le)
    (inv_le_one_of_one_le₀ (Real.one_le_rpow h1le (by positivity)))

/-- Iterated survival integral formula for the bivariate log-logistic model (`lam > 1`, `ν > 1`,
`τ ∈ [0, 1]`, `main.tex:523-532`). -/
theorem iteratedIntegral_logLogistic_survivalDiff {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hlam : 1 < lam) (hν : 1 < ν) (hτ : τ ∈ Icc 0 1) :
    (∫ x in Ioi 0, ∫ y in Ioi 0, logLogisticSurvival α lam x *
        (logLogisticSurvival 1 ν (logLogisticAccel α lam γ ν τ x * y) -
          logLogisticSurvival 1 ν (logLogisticAccel α lam γ ν τ 0 * y))) =
      Real.pi / (α * lam * ν * γ * Real.sin (Real.pi / ν)) *
        (Real.Gamma (1 / lam) * Real.Gamma (1 + 1 / ν - 1 / lam) / Real.Gamma (1 + 1 / ν) *
            ordinaryHypergeometric (1 / ν) (1 / lam) (1 + 1 / ν) (1 - τ ^ lam) -
          Real.pi / Real.sin (Real.pi / lam)) := by
  have hlam0 := one_pos.trans hlam; have hν0 := one_pos.trans hν
  have hsin_nu := sin_pi_div_ne_zero one_pos hν; rw [one_mul] at hsin_nu
  have hsin_lam := sin_pi_div_ne_zero one_pos hlam; rw [one_mul] at hsin_lam
  have hinner : EqOn (fun x : ℝ ↦ ∫ y in Ioi 0, logLogisticSurvival α lam x *
        (logLogisticSurvival 1 ν (logLogisticAccel α lam γ ν τ x * y) -
          logLogisticSurvival 1 ν (logLogisticAccel α lam γ ν τ 0 * y)))
      (fun x : ℝ ↦ Real.pi / (γ * ν * Real.sin (Real.pi / ν)) *
        (((1 + (α * x) ^ lam) * (1 + (α * τ * x) ^ lam) ^ (1 / ν))⁻¹ -
          1 / (1 + (α * x) ^ lam))) (Ioi 0) := fun x hx ↦ by
    dsimp only; have hx' : 0 < x := mem_Ioi.mp hx
    have hA : 0 < 1 + (α * x) ^ lam := add_pos one_pos (Real.rpow_pos_of_pos (mul_pos hα hx') _)
    have hT : 0 < 1 + (α * τ * x) ^ lam := add_pos_of_pos_of_nonneg one_pos
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg hα.le hτ.1) hx'.le) _)
    have hβx : 0 < logLogisticAccel α lam γ ν τ x := by
      rw [logLogisticAccel_of_nonneg _ _ _ _ _ hx'.le]; positivity
    have hin : EqOn (fun y : ℝ ↦ logLogisticSurvival α lam x *
          (logLogisticSurvival 1 ν (logLogisticAccel α lam γ ν τ x * y) -
            logLogisticSurvival 1 ν (logLogisticAccel α lam γ ν τ 0 * y)))
        (fun y : ℝ ↦ 1 / (1 + (α * x) ^ lam) *
          (1 / (1 + (logLogisticAccel α lam γ ν τ x * y) ^ ν) - 1 / (1 + (γ * y) ^ ν)))
        (Ioi 0) := fun y hy ↦ by
      dsimp only; rw [logLogisticSurvival_of_nonneg _ _ hx'.le,
        logLogisticAccel_zero_of_ne_zero α hlam0.ne' γ ν τ,
        logLogisticSurvival_of_nonneg 1 ν (mul_pos hβx (mem_Ioi.mp hy)).le,
        logLogisticSurvival_of_nonneg 1 ν (mul_pos hγ (mem_Ioi.mp hy)).le, one_mul, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hin, integral_const_mul,
      integral_sub (integrableOn_and_integral_Ioi_logLogistic_tail hβx hν).1
        (integrableOn_and_integral_Ioi_logLogistic_tail hγ hν).1,
      (integrableOn_and_integral_Ioi_logLogistic_tail hβx hν).2,
      (integrableOn_and_integral_Ioi_logLogistic_tail hγ hν).2,
      logLogisticAccel_of_nonneg _ _ _ _ _ hx'.le]
    have hTr := Real.rpow_pos_of_pos hT (1 / ν)
    field_simp [hA.ne', hTr.ne', hγ.ne', hν0.ne', hsin_nu]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
    integral_sub (integrableOn_Ioi_logLogistic_product hα hlam hν0 hτ.1)
      (integrableOn_and_integral_Ioi_logLogistic_tail hα hlam).1,
    integral_Ioi_logLogistic_product hα hlam hν0 hτ,
    (integrableOn_and_integral_Ioi_logLogistic_tail hα hlam).2]
  have hG := (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + 1 / ν)).ne'
  field_simp [hα.ne', hγ.ne', hlam0.ne', hν0.ne', hsin_nu, hsin_lam, hG]

/-- Exact covariance formula for `logLogisticJointMeasure` when `lam > 1` and `ν > 1`
(`main.tex:532-535`). -/
theorem covariance_logLogisticJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hlam : 1 < lam) (hν : 1 < ν) (hτ : τ ∈ Icc 0 1) :
    cov[Prod.fst, Prod.snd; logLogisticJointMeasure α lam ν γ τ] =
      Real.pi / (α * lam * ν * γ * Real.sin (Real.pi / ν)) *
        (Real.Gamma (1 / lam) * Real.Gamma (1 + 1 / ν - 1 / lam) / Real.Gamma (1 + 1 / ν) *
            ordinaryHypergeometric (1 / ν) (1 / lam) (1 + 1 / ν) (1 - τ ^ lam) -
          Real.pi / Real.sin (Real.pi / lam)) := by
  have hlam0 := one_pos.trans hlam; have hν0 := one_pos.trans hν
  have := isProbabilityMeasure_logLogisticJointMeasure hα hlam0 hν0 hγ hτ
  have hmX : Integrable Prod.fst (logLogisticJointMeasure α lam ν γ τ) :=
    ((hasLaw_fst_logLogisticJointMeasure hα hlam0 hν0 hγ hτ).memLp (p := (1 : ℝ≥0))
      (memLp_one_iff_integrable.mpr ((TauCeti.Probability.integrable_id_logLogisticMeasure_iff
        (inv_pos.mpr hα) hlam0).mpr hlam))).integrable le_rfl
  have hmY : Integrable Prod.snd (logLogisticJointMeasure α lam ν γ τ) :=
    ((hasLaw_snd_logLogisticJointMeasure hα hlam0 hν0 hγ hτ).memLp (p := (1 : ℝ≥0))
      (memLp_one_iff_integrable.mpr ((TauCeti.Probability.integrable_id_logLogisticMeasure_iff
        (inv_pos.mpr hγ) hν0).mpr hν))).integrable le_rfl
  obtain ⟨_, _, _, h4, h5, _, _, _, _⟩ := logLogistic_afc_conds hα hlam0 hν0 hγ hτ
  have hS1 := isSmoothLifetimePair_logLogistic one_pos hν0
  have hS0_0 : Tendsto (logLogisticSurvival α lam) (𝓝[>] 0) (𝓝 1) := by
    rw [← logLogisticSurvival_zero_of_ne_zero α hlam0.ne']
    exact ((isSmoothLifetimePair_logLogistic hα hlam0).continuousOn_Ici 0 le_rfl).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hafc := hasAcceleratedFailureConditionals_logLogisticJointMeasure hα hlam0 hν0 hγ hτ
  have h4' := h4.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hS1c := hS1.continuousOn_Ici.mono Ioi_subset_Ici_self
  have hnqd := isNegQuadrantDepFun_of_afc_monotone hafc hS0_0 h4' (h5 0 le_rfl)
    (hS1.strictAntiOn_Ici.antitoneOn.mono Ioi_subset_Ici_self) hS1c fun x hx y hy hxy ↦ by
      rw [logLogisticAccel_of_nonneg _ _ _ _ _ hx, logLogisticAccel_of_nonneg _ _ _ _ _ hy]
      have hτ0 := hτ.1; have hx0 : 0 ≤ x := hx; gcongr
  rw [covariance_eq_iteratedIntegral_afc_of_nqd hafc hmX hmY hnqd hS0_0 h4' (h5 0 le_rfl) hS1c,
    iteratedIntegral_logLogistic_survivalDiff hα hγ hlam hν hτ]

private lemma logLogistic_unit_variance_pos {m : ℝ} (hm : 2 < m) : 0 < logLogisticUnitVar m := by
  have hm0 := two_pos.trans hm; let μ := TauCeti.Probability.logLogisticMeasure 1 m
  have := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure one_pos hm0
  have hlp : MemLp id 2 μ := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
    ((TauCeti.Probability.integrable_pow_logLogisticMeasure_iff one_pos hm0 2).mpr (by simpa))
  have hv := logLogistic_variance_aux one_pos hm
  rw [inv_one, one_pow, one_div_one, one_mul] at hv; rw [← hv]
  by_contra hle; push Not at hle
  have hae := ae_eq_integral_of_variance_eq_zero hlp (le_antisymm hle (variance_nonneg id μ))
  let a := max 1 ((∫ x, x ∂μ) + 1)
  have hzero_Ioi : μ (Ioi a) = 0 := measure_mono_null
    (fun x hx ↦ ne_of_gt ((lt_of_lt_of_le (by linarith) (le_max_right _ _)).trans hx))
    (by rw [ae_iff] at hae; simpa using hae)
  have hpos_surv : 0 < μ.real (Ioi a) := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, TauCeti.Probability.one_sub_cdf_logLogisticMeasure
      one_pos hm0 (lt_of_lt_of_le one_pos (le_max_left _ _)).le]; positivity
  rw [Measure.real, hzero_Ioi, ENNReal.toReal_zero] at hpos_surv; exact lt_irrefl 0 hpos_surv

/-- Exact Pearson correlation formula for `logLogisticJointMeasure` when `lam > 2` and `ν > 2`
(`main.tex:539-542`). -/
theorem pearsonCorr_logLogisticJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hlam : 2 < lam) (hν : 2 < ν) (hτ : τ ∈ Icc 0 1) :
    pearsonCorr Prod.fst Prod.snd (logLogisticJointMeasure α lam ν γ τ) = Real.pi *
        (Real.Gamma (1 / lam) * Real.Gamma (1 + 1 / ν - 1 / lam) / Real.Gamma (1 + 1 / ν) *
            ordinaryHypergeometric (1 / ν) (1 / lam) (1 + 1 / ν) (1 - τ ^ lam) -
          Real.pi / Real.sin (Real.pi / lam)) /
        (lam * ν * Real.sin (Real.pi / ν) * Real.sqrt
          ((2 * Real.pi / (lam * Real.sin (2 * Real.pi / lam)) -
              (Real.pi / (lam * Real.sin (Real.pi / lam))) ^ 2) *
            (2 * Real.pi / (ν * Real.sin (2 * Real.pi / ν)) -
              (Real.pi / (ν * Real.sin (Real.pi / ν))) ^ 2))) := by
  have hlam0 := two_pos.trans hlam; have hν0 := two_pos.trans hν
  have hVlam := logLogistic_unit_variance_pos hlam; have hVnu := logLogistic_unit_variance_pos hν
  have hsin_nu := sin_pi_div_ne_zero one_pos (one_lt_two.trans hν); rw [one_mul] at hsin_nu
  rw [pearsonCorr_def,
    covariance_logLogisticJointMeasure hα hγ (one_lt_two.trans hlam) (one_lt_two.trans hν) hτ,
    variance_fst_logLogisticJointMeasure hα hlam hν0 hγ hτ,
    variance_snd_logLogisticJointMeasure hα hlam0 hν hγ hτ]
  change _ / (Real.sqrt (1 / α ^ 2 * logLogisticUnitVar lam) *
    Real.sqrt (1 / γ ^ 2 * logLogisticUnitVar ν)) = _
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one,
    Real.sqrt_one, Real.sqrt_sq hα.le, Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_sq hγ.le, show (1 / α * Real.sqrt (logLogisticUnitVar lam)) *
      (1 / γ * Real.sqrt (logLogisticUnitVar ν)) = 1 / (α * γ) *
      (Real.sqrt (logLogisticUnitVar lam) * Real.sqrt (logLogisticUnitVar ν)) by ring,
    ← Real.sqrt_mul hVlam.le]
  have hrad := (Real.sqrt_pos.mpr (mul_pos hVlam hVnu)).ne'
  change _ = Real.pi * _ / (lam * ν * Real.sin (Real.pi / ν) *
    Real.sqrt (logLogisticUnitVar lam * logLogisticUnitVar ν))
  field_simp [hα.ne', hγ.ne', hlam0.ne', hν0.ne', hsin_nu, hrad]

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

private lemma hasSum_ordinaryHypergeometric_logLogistic {lam ν z : ℝ}
    (hlam : 1 < lam) (hν : 0 < ν) (hz : z ∈ Icc 0 1) :
    HasSum (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient (1 / ν) (1 / lam) (1 + 1 / ν) n * z ^ n)
      (ordinaryHypergeometric (1 / ν) (1 / lam) (1 + 1 / ν) z) := by
  rcases eq_or_lt_of_le hz.2 with rfl | hz1
  · have hc : ∀ n : ℕ, (1 + 1 / ν) + n ≠ 0 := fun n ↦ by positivity
    have hcab : 0 < (1 + 1 / ν) - 1 / ν - 1 / lam := by
      linarith [(div_lt_one (one_pos.trans hlam)).mpr hlam]
    have heq : ordinaryHypergeometric (1 / ν) (1 / lam) (1 + 1 / ν) (1 : ℝ) =
        Real.Gamma (1 + 1 / ν) * Real.Gamma ((1 + 1 / ν) - 1 / ν - 1 / lam) /
          (Real.Gamma ((1 + 1 / ν) - 1 / ν) * Real.Gamma ((1 + 1 / ν) - 1 / lam)) := by
      rw [← Real.tsum_ordinaryHypergeometricCoefficient hc hcab, congr_fun
        (ordinaryHypergeometric_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ) (a := 1 / ν) (b := 1 / lam)
          (c := 1 + 1 / ν)) 1]
      exact tsum_congr fun n ↦ by simp [ordinaryHypergeometricCoefficient]
    rw [heq]; simpa using Real.hasSum_ordinaryHypergeometricCoefficient hc hcab
  · exact hasSum_ordinaryHypergeometric (1 / ν) (1 / lam) (1 + 1 / ν)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hz.1]; exact hz1)

/-- Strict monotonicity of `z ↦ ₂F₁(1 / ν, 1 / lam; 1 + 1 / ν; z)` on `[0, 1]` for `lam > 1`
and `ν > 0` (`main.tex:544`). -/
theorem strictMonoOn_ordinaryHypergeometric_logLogistic {lam ν : ℝ}
    (hlam : 1 < lam) (hν : 0 < ν) : StrictMonoOn
      (fun z : ℝ ↦ ordinaryHypergeometric (1 / ν) (1 / lam) (1 + 1 / ν) z) (Icc 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hz₁₂
  have hd_pos : ∀ n : ℕ, 0 < ordinaryHypergeometricCoefficient (1 / ν) (1 / lam) (1 + 1 / ν) n :=
    fun n ↦ by
      dsimp only [ordinaryHypergeometricCoefficient]
      exact mul_pos (mul_pos (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr n.factorial_pos))
        (ascPochhammer_eval_pos (by positivity))) (ascPochhammer_eval_pos (by positivity)))
        (inv_pos.mpr (ascPochhammer_eval_pos (by positivity)))
  have hle := sum_le_hasSum ({1} : Finset ℕ) (fun n _ ↦ by
    rw [← mul_sub]; exact mul_nonneg (hd_pos n).le
      (sub_nonneg.mpr (pow_le_pow_left₀ hz₁.1 hz₁₂.le n)))
    ((hasSum_ordinaryHypergeometric_logLogistic hlam hν hz₂).sub
      (hasSum_ordinaryHypergeometric_logLogistic hlam hν hz₁))
  rw [Finset.sum_singleton, pow_one, pow_one, ← mul_sub] at hle
  dsimp only; linarith [mul_pos (hd_pos 1) (sub_pos.mpr hz₁₂)]

/-- Independence of `(Prod.fst, Prod.snd)` under `logLogisticJointMeasure` at `τ = 0`. -/
theorem indepFun_logLogisticJointMeasure_zero {α lam ν γ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hlam : 2 < lam) (hν : 2 < ν) :
    Prod.fst ⟂ᵢ[logLogisticJointMeasure α lam ν γ 0] Prod.snd := by
  have hlam0 := two_pos.trans hlam; have hν0 := two_pos.trans hν
  have hτ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have := isProbabilityMeasure_logLogisticJointMeasure hα hlam0 hν0 hγ hτ
  obtain ⟨hmX, hmY⟩ := memLp_two_logLogisticJointMeasure hα hlam hν hγ hτ
  have hS0 := isSmoothLifetimePair_logLogistic hα hlam0
  have hS1 := isSmoothLifetimePair_logLogistic one_pos hν0
  have hS0_0 : Tendsto (logLogisticSurvival α lam) (𝓝[>] 0) (𝓝 1) := by
    rw [← logLogisticSurvival_zero_of_ne_zero α hlam0.ne']
    exact (hS0.continuousOn_Ici 0 (le_refl 0)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  exact (indepFun_and_covariance_eq_zero_of_afc_const
    (hasAcceleratedFailureConditionals_logLogisticJointMeasure hα hlam0 hν0 hγ hτ) hmX hmY hS0_0
    hγ (fun x hx ↦ by
      rw [logLogisticAccel_of_nonneg _ _ _ _ _ hx, mul_zero, zero_mul, Real.zero_rpow hlam0.ne',
        add_zero, Real.one_rpow, mul_one])
    (hS1.strictAntiOn_Ici.antitoneOn.mono Ioi_subset_Ici_self)
    (hS1.continuousOn_Ici.mono Ioi_subset_Ici_self)).1

/-- The minimum log-logistic Pearson correlation function `ρ_min(lam, ν)` (`main.tex:546-548`). -/
def logLogisticRhoMin (lam ν : ℝ) : ℝ :=
  Real.pi * (Real.Gamma (1 / lam) * Real.Gamma (1 + 1 / ν - 1 / lam) / Real.Gamma (1 + 1 / ν) -
      Real.pi / Real.sin (Real.pi / lam)) /
    (lam * ν * Real.sin (Real.pi / ν) * Real.sqrt
      ((2 * Real.pi / (lam * Real.sin (2 * Real.pi / lam)) -
          (Real.pi / (lam * Real.sin (Real.pi / lam))) ^ 2) *
        (2 * Real.pi / (ν * Real.sin (2 * Real.pi / ν)) -
          (Real.pi / (ν * Real.sin (Real.pi / ν))) ^ 2)))

theorem logLogisticRhoMin_def (lam ν : ℝ) : logLogisticRhoMin lam ν = Real.pi *
    (Real.Gamma (1 / lam) * Real.Gamma (1 + 1 / ν - 1 / lam) / Real.Gamma (1 + 1 / ν) -
      Real.pi / Real.sin (Real.pi / lam)) /
    (lam * ν * Real.sin (Real.pi / ν) * Real.sqrt
      ((2 * Real.pi / (lam * Real.sin (2 * Real.pi / lam)) -
          (Real.pi / (lam * Real.sin (Real.pi / lam))) ^ 2) *
        (2 * Real.pi / (ν * Real.sin (2 * Real.pi / ν)) -
          (Real.pi / (ν * Real.sin (Real.pi / ν))) ^ 2))) := by rw [logLogisticRhoMin]

/-- Strict decrease of Pearson correlation in `τ ∈ [0, 1]` and endpoint evaluations `0` (at
`τ = 0`) and `logLogisticRhoMin lam ν` (at `τ = 1`) (`main.tex:544-548`). -/
theorem strictAntiOn_pearsonCorr_logLogisticJointMeasure {α lam ν γ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hlam : 2 < lam) (hν : 2 < ν) :
    StrictAntiOn (fun τ ↦ pearsonCorr Prod.fst Prod.snd (logLogisticJointMeasure α lam ν γ τ))
        (Icc 0 1) ∧
      pearsonCorr Prod.fst Prod.snd (logLogisticJointMeasure α lam ν γ 0) = 0 ∧
      pearsonCorr Prod.fst Prod.snd (logLogisticJointMeasure α lam ν γ 1) =
        logLogisticRhoMin lam ν := by
  have hlam0 := two_pos.trans hlam; have hlam1 := one_lt_two.trans hlam
  have hν0 := two_pos.trans hν
  have hsin_nu : 0 < Real.sin (Real.pi / ν) := by
    simpa using sin_pi_div_pos one_pos (one_lt_two.trans hν)
  have hden_pos : 0 < lam * ν * Real.sin (Real.pi / ν) *
      Real.sqrt (logLogisticUnitVar lam * logLogisticUnitVar ν) :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr
      (mul_pos (logLogistic_unit_variance_pos hlam) (logLogistic_unit_variance_pos hν)))
  have hG_pos := logLogistic_beta_gamma_pos hlam1 hν0
  refine ⟨fun τ₁ hτ₁ τ₂ hτ₂ h12 ↦ ?_, ?_, ?_⟩
  · dsimp only; rw [pearsonCorr_logLogisticJointMeasure hα hγ hlam hν hτ₁,
      pearsonCorr_logLogisticJointMeasure hα hγ hlam hν hτ₂]
    have hF := strictMonoOn_ordinaryHypergeometric_logLogistic hlam1 hν0
      (one_sub_rpow_mem_Icc hlam0 hτ₂) (one_sub_rpow_mem_Icc hlam0 hτ₁)
      (by linarith [Real.rpow_lt_rpow hτ₁.1 h12 hlam0])
    change _ / (_ * _ * _ * Real.sqrt (logLogisticUnitVar lam * logLogisticUnitVar ν)) <
      _ / (_ * _ * _ * Real.sqrt (logLogisticUnitVar lam * logLogisticUnitVar ν))
    exact (div_lt_div_iff_of_pos_right hden_pos).mpr
      (mul_lt_mul_of_pos_left (sub_lt_sub_right (mul_lt_mul_of_pos_left hF hG_pos) _) Real.pi_pos)
  · obtain ⟨hmX, hmY⟩ := memLp_two_logLogisticJointMeasure hα hlam hν hγ ⟨le_rfl, zero_le_one⟩
    exact (indepFun_logLogisticJointMeasure_zero hα hγ hlam hν).pearsonCorr_eq_zero hmX hmY
  · rw [pearsonCorr_logLogisticJointMeasure hα hγ hlam hν ⟨zero_le_one, le_rfl⟩,
      Real.one_rpow, sub_self, ordinaryHypergeometric_zero, mul_one, logLogisticRhoMin_def]

/-- Sharp interval bounds `logLogisticRhoMin lam ν ≤ pearsonCorr ≤ 0` (`main.tex:546-548`). -/
theorem pearsonCorr_logLogisticJointMeasure_bounds {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hlam : 2 < lam) (hν : 2 < ν) (hτ : τ ∈ Icc 0 1) :
    logLogisticRhoMin lam ν ≤
        pearsonCorr Prod.fst Prod.snd (logLogisticJointMeasure α lam ν γ τ) ∧
      pearsonCorr Prod.fst Prod.snd (logLogisticJointMeasure α lam ν γ τ) ≤ 0 := by
  obtain ⟨hanti, h0, h1⟩ := strictAntiOn_pearsonCorr_logLogisticJointMeasure hα hγ hlam hν
  exact ⟨h1 ▸ hanti.antitoneOn hτ ⟨zero_le_one, le_rfl⟩ hτ.2,
    h0 ▸ hanti.antitoneOn ⟨le_rfl, zero_le_one⟩ hτ hτ.1⟩

/-- Universal lower bound `-1 ≤ logLogisticRhoMin lam ν` and negativity `< 0` for `lam, ν > 2`. -/
theorem logLogisticRhoMin_ge_neg_one {lam ν : ℝ} (hlam : 2 < lam) (hν : 2 < ν) :
    -1 ≤ logLogisticRhoMin lam ν ∧ logLogisticRhoMin lam ν < 0 := by
  have hτ1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have := isProbabilityMeasure_logLogisticJointMeasure one_pos (two_pos.trans hlam)
    (two_pos.trans hν) one_pos hτ1
  obtain ⟨hmX, hmY⟩ := memLp_two_logLogisticJointMeasure one_pos hlam hν one_pos hτ1
  obtain ⟨hanti, h0, h1⟩ :=
    strictAntiOn_pearsonCorr_logLogisticJointMeasure one_pos one_pos hlam hν
  rw [← h1]; exact ⟨(pearsonCorr_mem_Icc hmX hmY).1,
    by rw [← h0]; exact hanti ⟨le_rfl, zero_le_one⟩ hτ1 one_pos⟩

/-- The asymptotic `ν → ∞` limit of `logLogisticRhoMin lam ν` (`main.tex:550`):
`√3 * (ψ(1 - 1 / lam) - ψ(1)) / (lam * sin (π / lam) * √V(lam))`. -/
def logLogisticRhoLim (lam : ℝ) : ℝ :=
  Real.sqrt 3 * (Real.digamma (1 - 1 / lam) - Real.digamma 1) /
    (lam * Real.sin (Real.pi / lam) * Real.sqrt
      (2 * Real.pi / (lam * Real.sin (2 * Real.pi / lam)) -
        (Real.pi / (lam * Real.sin (Real.pi / lam))) ^ 2))

theorem logLogisticRhoLim_def (lam : ℝ) :
    logLogisticRhoLim lam = Real.sqrt 3 * (Real.digamma (1 - 1 / lam) - Real.digamma 1) /
        (lam * Real.sin (Real.pi / lam) * Real.sqrt
          (2 * Real.pi / (lam * Real.sin (2 * Real.pi / lam)) -
            (Real.pi / (lam * Real.sin (Real.pi / lam))) ^ 2)) := by rw [logLogisticRhoLim]

private lemma tendsto_const_div_atTop_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ν : ℝ ↦ c / ν) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
  ⟨by simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul c,
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hν ↦ div_pos hc hν⟩

private lemma tendsto_sin_second_moment_limit :
    Tendsto (fun u : ℝ ↦ (2 * u / Real.sin (2 * u) - (u / Real.sin u) ^ 2) / u ^ 2)
      (𝓝[>] 0) (𝓝 (1 / 3)) := by
  let g : ℝ → ℝ := fun u ↦ (Real.sin u - u) / u ^ 3
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 (-1 / 6)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    refine ⟨min 1 (100 * ε), lt_min one_pos (by positivity), fun {u} hu_pos hu ↦ ?_⟩
    have hua : |u| < min 1 (100 * ε) := by simpa [Real.dist_eq] using hu
    have hu_le : |u| ≤ 1 := hua.le.trans (min_le_left _ _)
    have hu3 : 0 < |u| ^ 3 := pow_pos (abs_pos.mpr hu_pos.ne') 3
    rw [Real.dist_eq, show g u - -1 / 6 = (Real.sin u - (u - u ^ 3 / 6)) / u ^ 3 by
      dsimp [g]; field_simp [hu_pos.ne']; ring, abs_div, abs_pow u 3]
    calc |Real.sin u - (u - u ^ 3 / 6)| / |u| ^ 3
        ≤ (|u| ^ 5 / 100) / |u| ^ 3 := div_le_div_of_nonneg_right (Real.sin_bound hu_le) hu3.le
      _ = |u| ^ 2 / 100 := by rw [show (5 : ℕ) = 2 + 3 by rfl, pow_add]; field_simp [hu3.ne']
      _ ≤ |u| / 100 := div_le_div_of_nonneg_right (sq_le (abs_nonneg u) hu_le) (by norm_num)
      _ < (100 * ε) / 100 :=
          div_lt_div_of_pos_right (hua.trans_le (min_le_right _ _)) (by norm_num)
      _ = ε := by ring
  have hg2_lim : Tendsto (fun u : ℝ ↦ g (2 * u)) (𝓝[>] 0) (𝓝 (-1 / 6)) := hg_lim.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.const_mul (2 : ℝ))).trans_eq (by simp : 𝓝 ((2 : ℝ) * 0) = 𝓝 0),
      Filter.Eventually.mono self_mem_nhdsWithin fun _ (hu : 0 < _) ↦ mul_pos two_pos hu⟩)
  let F : ℝ → ℝ := fun u ↦ (2 * g u - 4 * g (2 * u) + u ^ 2 * (g u) ^ 2) /
    ((1 + 4 * u ^ 2 * g (2 * u)) * (1 + u ^ 2 * g u) ^ 2)
  have hF_lim : Tendsto F (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have hu : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    convert (((hg_lim.const_mul 2).sub (hg2_lim.const_mul 4)).add
      ((hu.pow 2).mul (hg_lim.pow 2))).div (((tendsto_const_nhds (x := (1 : ℝ))).add
      (((hu.pow 2).const_mul 4).mul hg2_lim)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).add ((hu.pow 2).mul hg_lim)).pow 2))
      (by norm_num) using 2; norm_num
  refine hF_lim.congr' (Filter.Eventually.mono
    (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)) fun u hu ↦ ?_)
  have hu0 := hu.1.ne'
  have hs1 : Real.sin u = u * (1 + u ^ 2 * g u) := by
    dsimp [g]; field_simp [pow_ne_zero 3 hu0]; ring
  have hs2 : Real.sin (2 * u) = (2 * u) * (1 + 4 * u ^ 2 * g (2 * u)) := by
    dsimp [g]; field_simp [pow_ne_zero 3 hu0]; ring
  have hd1 : 1 + u ^ 2 * g u ≠ 0 := fun h0 ↦ (Real.sin_pos_of_pos_of_lt_pi hu.1
    (hu.2.trans (div_lt_self Real.pi_pos (by norm_num)))).ne' (by rw [hs1, h0, mul_zero])
  have hd2 : 1 + 4 * u ^ 2 * g (2 * u) ≠ 0 := fun h0 ↦ (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos two_pos hu.1) (by linarith [Real.pi_pos, hu.2])).ne' (by rw [hs2, h0, mul_zero])
  dsimp only [F]
  rw [show u / Real.sin u = 1 / (1 + u ^ 2 * g u) by rw [hs1]; field_simp [hu0, hd1],
    show 2 * u / Real.sin (2 * u) = 1 / (1 + 4 * u ^ 2 * g (2 * u)) by
      rw [hs2]; field_simp [hu0, hd2],
    one_div_pow, div_sub_div _ _ hd2 (pow_ne_zero 2 hd1), div_div]
  have hden_ne := mul_ne_zero hd2 (pow_ne_zero 2 hd1)
  rw [div_eq_div_iff hden_ne (mul_ne_zero hden_ne (pow_ne_zero 2 hu0))]; ring

/-- Asymptotic convergence `lim_{ν → ∞} logLogisticRhoMin lam ν = logLogisticRhoLim lam` for every
`lam > 2` (`main.tex:550`). -/
theorem tendsto_logLogisticRhoMin_atTop {lam : ℝ} (hlam : 2 < lam) :
    Tendsto (fun ν : ℝ ↦ logLogisticRhoMin lam ν) atTop (𝓝 (logLogisticRhoLim lam)) := by
  have hlam0 := two_pos.trans hlam; have hlam1 := one_lt_two.trans hlam; set p := 1 / lam
  have hp0 : 0 < p := div_pos one_pos hlam0
  have h1p : 0 < 1 - p := sub_pos.mpr ((div_lt_one hlam0).mpr hlam1)
  have hsin_lam : 0 < Real.sin (Real.pi / lam) := by simpa using sin_pi_div_pos one_pos hlam1
  have hVlam := logLogistic_unit_variance_pos hlam
  have hd_log : ∀ {x : ℝ}, 0 < x →
      HasDerivAt (fun h : ℝ ↦ Real.log (Real.Gamma (x + h))) (Real.digamma x) 0 := fun {x} hx ↦ by
    simpa [Function.comp_def] using (Real.hasDerivAt_log_Gamma (fun m h0 ↦ by
      simp only [id_eq, add_zero] at h0
      linarith [add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg m)])).comp
      (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add x)
  let Q : ℝ → ℝ := fun h ↦ Real.Gamma (1 - p + h) / Real.Gamma (1 + h)
  have hd_Q : HasDerivAt Q (Real.Gamma (1 - p) * (Real.digamma (1 - p) - Real.digamma 1)) 0 := by
    have hev : Q =ᶠ[𝓝 0] fun h : ℝ ↦
        Real.exp (Real.log (Real.Gamma (1 - p + h)) - Real.log (Real.Gamma (1 + h))) :=
      Filter.Eventually.mono (Ioo_mem_nhds (by linarith : -(1 - p) < 0) one_pos) fun h hh ↦ by
        dsimp [Q]; rw [Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos (by linarith [hh.1])),
          Real.exp_log (Real.Gamma_pos_of_pos (by linarith [hh.1, hp0]))]
    refine (((hd_log h1p).sub (hd_log one_pos)).exp.congr_of_eventuallyEq hev).congr_deriv ?_
    simp [Real.exp_log (Real.Gamma_pos_of_pos h1p)]
  have hrefl : Real.Gamma p * Real.Gamma (1 - p) = Real.pi / Real.sin (Real.pi / lam) := by
    rw [Real.Gamma_mul_Gamma_one_sub p, show Real.pi * p = Real.pi / lam by dsimp [p]; ring]
  have hslope_Q : Tendsto
      (fun h : ℝ ↦ (Real.Gamma p * Q h - Real.pi / Real.sin (Real.pi / lam)) / h) (𝓝[>] 0)
      (𝓝 (Real.pi / Real.sin (Real.pi / lam) * (Real.digamma (1 - p) - Real.digamma 1))) := by
    have hq0 : Real.Gamma p * Q 0 = Real.pi / Real.sin (Real.pi / lam) := by simpa [Q] using hrefl
    simpa [hq0, zero_add, smul_eq_mul, inv_mul_eq_div] using ((hd_Q.const_mul
      (Real.Gamma p)).congr_deriv (by rw [← mul_assoc, hrefl])).tendsto_slope_zero_right
  have hu_tendsto := tendsto_const_div_atTop_nhdsGT Real.pi_pos
  have hsin_ratio : Tendsto (fun ν : ℝ ↦ (Real.pi / ν) / Real.sin (Real.pi / ν)) atTop (𝓝 1) := by
    have hsl := (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
    simp only [Real.sin_zero, Real.cos_zero, sub_zero, smul_eq_mul] at hsl
    exact ((by simpa only [inv_one] using hsl.inv₀ one_ne_zero : Tendsto
        (fun t : ℝ ↦ (t⁻¹ * Real.sin (0 + t))⁻¹) (𝓝[>] 0) (𝓝 1)).comp hu_tendsto).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by simp [div_eq_mul_inv, mul_comm])
  have hsqrt_ν : Tendsto (fun ν : ℝ ↦ ν * Real.sqrt (logLogisticUnitVar ν)) atTop
      (𝓝 (Real.pi / Real.sqrt 3)) := by
    have hcomp : Tendsto (fun ν : ℝ ↦ Real.pi ^ 2 *
          ((2 * (Real.pi / ν) / Real.sin (2 * (Real.pi / ν)) -
            ((Real.pi / ν) / Real.sin (Real.pi / ν)) ^ 2) / (Real.pi / ν) ^ 2))
        atTop (𝓝 (Real.pi ^ 2 / 3)) := by
      rw [show Real.pi ^ 2 / 3 = Real.pi ^ 2 * (1 / 3) by ring]
      exact (tendsto_sin_second_moment_limit.comp hu_tendsto).const_mul (Real.pi ^ 2)
    have hsq := hcomp.sqrt; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le] at hsq
    refine hsq.congr' ((eventually_gt_atTop (2 : ℝ)).mono fun ν hν ↦ ?_)
    have hν0 := two_pos.trans hν
    have hpi_nu : (Real.pi / ν) ^ 2 ≠ 0 := pow_ne_zero 2 (div_pos Real.pi_pos hν0).ne'
    rw [show Real.pi ^ 2 * ((2 * (Real.pi / ν) / Real.sin (2 * (Real.pi / ν)) -
          ((Real.pi / ν) / Real.sin (Real.pi / ν)) ^ 2) / (Real.pi / ν) ^ 2) =
        ν ^ 2 * logLogisticUnitVar ν by
      dsimp [logLogisticUnitVar]; rw [show 2 * (Real.pi / ν) = 2 * Real.pi / ν by ring]
      field_simp [hν0.ne', Real.pi_pos.ne', hpi_nu],
      Real.sqrt_mul (sq_nonneg ν), Real.sqrt_sq hν0.le]
  have hden_ne : lam * (Real.pi / Real.sqrt 3) * Real.sqrt (logLogisticUnitVar lam) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlam0.ne'
      (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))).ne') (Real.sqrt_pos.mpr hVlam).ne'
  have hcomb := ((hslope_Q.comp (tendsto_const_div_atTop_nhdsGT one_pos)).mul hsin_ratio).div
    ((hsqrt_ν.const_mul lam).mul (tendsto_const_nhds (x := Real.sqrt (logLogisticUnitVar lam))))
    hden_ne
  rw [show (Real.pi / Real.sin (Real.pi / lam) * (Real.digamma (1 - p) - Real.digamma 1) * 1) /
      (lam * (Real.pi / Real.sqrt 3) * Real.sqrt (logLogisticUnitVar lam)) =
      logLogisticRhoLim lam by
    rw [logLogisticRhoLim_def]; change _ = _ / (lam * Real.sin (Real.pi / lam) *
      Real.sqrt (logLogisticUnitVar lam)); dsimp [p]
    have hs3 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    field_simp [Real.pi_pos.ne', hlam0.ne', hsin_lam.ne', hs3,
      (Real.sqrt_pos.mpr hVlam).ne']] at hcomb
  refine hcomb.congr' ((eventually_gt_atTop (2 : ℝ)).mono fun ν hν ↦ ?_)
  have hν0 := two_pos.trans hν; have hsin_nu := sin_pi_div_ne_zero one_pos (one_lt_two.trans hν)
  rw [one_mul] at hsin_nu; have hVnu := logLogistic_unit_variance_pos hν
  dsimp only [Function.comp_def, Q, p]
  rw [logLogisticRhoMin_def]; change _ = _ / (lam * ν * Real.sin (Real.pi / ν) *
    Real.sqrt (logLogisticUnitVar lam * logLogisticUnitVar ν))
  rw [Real.sqrt_mul hVlam.le, show 1 + 1 / ν - 1 / lam = 1 - 1 / lam + 1 / ν by ring]
  have hrad1 := (Real.sqrt_pos.mpr hVlam).ne'; have hrad2 := (Real.sqrt_pos.mpr hVnu).ne'
  have hGnu : Real.Gamma (1 + 1 / ν) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + 1 / ν)).ne'
  have hinv_nu : 1 / ν ≠ 0 := (div_pos one_pos hν0).ne'
  dsimp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
  field_simp [hlam0.ne', hν0.ne', Real.pi_pos.ne', hsin_nu, hsin_lam.ne', hrad1, hrad2, hGnu,
    hinv_nu]

/-- Strict negativity and `-1` lower bound for `logLogisticRhoLim lam` across all `lam > 2`. -/
theorem logLogisticRhoLim_mem_Ioo {lam : ℝ} (hlam : 2 < lam) :
    -1 ≤ logLogisticRhoLim lam ∧ logLogisticRhoLim lam < 0 := by
  refine ⟨ge_of_tendsto (tendsto_logLogisticRhoMin_atTop hlam)
    ((eventually_gt_atTop (2 : ℝ)).mono fun ν hν ↦ (logLogisticRhoMin_ge_neg_one hlam hν).1), ?_⟩
  have hlam0 := two_pos.trans hlam; set p := 1 / lam; have hp0 : 0 < p := div_pos one_pos hlam0
  have h1p : 0 < 1 - p := sub_pos.mpr ((div_lt_one hlam0).mpr (one_lt_two.trans hlam))
  let M : ℕ := Nat.ceil (2 / p); let N : ℕ := M + 1; have hN_pos : 0 < (N : ℝ) := by positivity
  have hN_gt : 2 / p < N := (Nat.le_ceil (2 / p)).trans_lt (by exact_mod_cast Nat.lt_succ_self M)
  have hrec_x := Real.digamma_apply_add_nat (x := 1 - p) (fun m _ ↦ by
    linarith [add_pos_of_pos_of_nonneg h1p (Nat.cast_nonneg m)]) N
  have hrec_1 := Real.digamma_apply_add_nat (x := 1) (fun m _ ↦ by
    linarith [add_pos_of_pos_of_nonneg one_pos (Nat.cast_nonneg (α := ℝ) m)]) N
  rw [add_comm (1 : ℝ) (N : ℝ)] at hrec_1
  have hlog_ub : Real.log (1 - p + N) - Real.log N ≤ (1 - p) / N := by
    rw [← Real.log_div (by linarith) hN_pos.ne']
    simpa [show (1 - p + N) / N - 1 = (1 - p) / N by field_simp [hN_pos.ne']; ring] using
      Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 - p + N) hN_pos)
  have hgap : (1 - p) / N < p / (1 - p) := by
    have h1 : (1 - p) / N < (1 - p) * (p / 2) := by
      rw [div_lt_iff₀ hN_pos]
      calc (1 - p) = (1 - p) * (2 / p) * (p / 2) := by field_simp [hp0.ne']
        _ < (1 - p) * N * (p / 2) := mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left hN_gt h1p) (by positivity)
        _ = (1 - p) * (p / 2) * N := by ring
    exact h1.trans (by rw [lt_div_iff₀ h1p]; nlinarith [show (1 - p) ^ 2 < 2 by nlinarith])
  have hsum_le : ∑ k ∈ Finset.range N, ((1 : ℝ) + k)⁻¹ ≤
      (1 : ℝ) + (∑ k ∈ Finset.range M, (1 - p + ((k : ℝ) + 1))⁻¹) := by
    dsimp [N]; rw [Finset.sum_range_succ', Nat.cast_zero, add_zero, inv_one, add_comm _ 1]
    exact add_le_add_right (Finset.sum_le_sum fun k _ ↦ by
      rw [Nat.cast_add, Nat.cast_one]; exact inv_anti₀ (by positivity) (by linarith)) 1
  have hsum_split : ∑ k ∈ Finset.range N, (1 - p + k)⁻¹ =
      (1 - p)⁻¹ + ∑ k ∈ Finset.range M, (1 - p + ((k : ℝ) + 1))⁻¹ := by
    dsimp [N]; rw [Finset.sum_range_succ', Nat.cast_zero, add_zero, add_comm _ ((1 - p)⁻¹)]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_add, Nat.cast_one]
  have hdiff_neg : Real.digamma (1 - p) - Real.digamma 1 < 0 := by
    rw [hsum_split] at hrec_x
    have hneg_rhs : (1 - p) / N + (1 - (1 - p)⁻¹) < 0 := by
      rw [show (1 : ℝ) - (1 - p)⁻¹ = -p / (1 - p) by field_simp [h1p.ne']; ring, neg_div,
        ← sub_eq_add_neg]; exact sub_neg.mpr hgap
    linarith [hrec_x, hrec_1, (Real.digamma_le_log_le (by linarith : 0 < 1 - p + N)).1,
      (Real.digamma_le_log_le hN_pos).2, hsum_le, hlog_ub, hneg_rhs]
  rw [logLogisticRhoLim_def]
  have hsin_lam : 0 < Real.sin (Real.pi / lam) := by
    simpa using sin_pi_div_pos one_pos (one_lt_two.trans hlam)
  change _ / (lam * Real.sin (Real.pi / lam) * Real.sqrt (logLogisticUnitVar lam)) < 0
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by norm_num)) hdiff_neg)
    (mul_pos (mul_pos hlam0 hsin_lam) (Real.sqrt_pos.mpr (logLogistic_unit_variance_pos hlam)))

/-- Method-of-moments scale recovery and `τ ∈ [0, 1]` covariance-equation uniqueness given
shape parameters `lam, ν > 2` (`main.tex:1306-1307`). -/
theorem logLogisticMME_scale_tau_recovery {α lam ν γ τ₁ τ₂ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hlam : 2 < lam) (hν : 2 < ν)
    (hτ₁ : τ₁ ∈ Icc 0 1) (hτ₂ : τ₂ ∈ Icc 0 1) :
    let P₁ := logLogisticJointMeasure α lam ν γ τ₁
    let P₂ := logLogisticJointMeasure α lam ν γ τ₂
    let M₁ := ∫ p, p.1 ∂P₁
    let M₂ := ∫ p, p.2 ∂P₁
    0 < M₁ ∧ 0 < M₂ ∧ Real.pi / (M₁ * lam * Real.sin (Real.pi / lam)) = α ∧
      Real.pi / (M₂ * ν * Real.sin (Real.pi / ν)) = γ ∧
      (cov[Prod.fst, Prod.snd; P₁] = cov[Prod.fst, Prod.snd; P₂] ↔ τ₁ = τ₂) := by
  intro P₁ P₂ M₁ M₂; have hlam0 := two_pos.trans hlam; have hlam1 := one_lt_two.trans hlam
  have hν0 := two_pos.trans hν; have hν1 := one_lt_two.trans hν
  have hsin_lam : 0 < Real.sin (Real.pi / lam) := by simpa using sin_pi_div_pos one_pos hlam1
  have hsin_nu : 0 < Real.sin (Real.pi / ν) := by simpa using sin_pi_div_pos one_pos hν1
  have hM₁ : M₁ = Real.pi / (α * lam * Real.sin (Real.pi / lam)) :=
    integral_fst_logLogisticJointMeasure hα hlam1 hν0 hγ hτ₁
  have hM₂ : M₂ = Real.pi / (γ * ν * Real.sin (Real.pi / ν)) :=
    integral_snd_logLogisticJointMeasure hα hlam0 hν1 hγ hτ₁
  refine ⟨by rw [hM₁]; positivity, by rw [hM₂]; positivity,
    by rw [hM₁]; field_simp [Real.pi_pos.ne', hα.ne', hlam0.ne', hsin_lam.ne'],
    by rw [hM₂]; field_simp [Real.pi_pos.ne', hγ.ne', hν0.ne', hsin_nu.ne'],
    ⟨fun hcov ↦ ?_, fun h ↦ by subst h; rfl⟩⟩
  dsimp [P₁, P₂] at hcov; rw [covariance_logLogisticJointMeasure hα hγ hlam1 hν1 hτ₁,
    covariance_logLogisticJointMeasure hα hγ hlam1 hν1 hτ₂] at hcov
  have hsub := mul_left_cancel₀
    (by positivity : Real.pi / (α * lam * ν * γ * Real.sin (Real.pi / ν)) ≠ 0) hcov
  have hF_eq := mul_left_cancel₀ (logLogistic_beta_gamma_pos hlam1 hν0).ne' (by
    linarith [hsub] : _ * ordinaryHypergeometric (1 / ν) (1 / lam) (1 + 1 / ν) (1 - τ₁ ^ lam) =
      _ * ordinaryHypergeometric (1 / ν) (1 / lam) (1 + 1 / ν) (1 - τ₂ ^ lam))
  have h1m_eq := (strictMonoOn_ordinaryHypergeometric_logLogistic hlam1 hν0).injOn
    (one_sub_rpow_mem_Icc hlam0 hτ₁) (one_sub_rpow_mem_Icc hlam0 hτ₂) hF_eq
  have hp_eq : τ₁ ^ lam = τ₂ ^ lam := by linarith
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd hp_eq (Real.rpow_lt_rpow hτ₁.1 hlt hlam0).ne
  · exact absurd hp_eq.symm (Real.rpow_lt_rpow hτ₂.1 hgt hlam0).ne

end Papers.arxiv_2511_15769
