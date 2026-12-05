module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22701.Defs
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.CDF
import Papers.arxiv_2510_22701.WeibullGreedyLaw
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Benchmark Edge-Cost Densities

Verification of the standing pseudo-dimension, near-zero CDF rate, and moment hypotheses under
standard Lean axioms for the benchmark edge-cost families discussed in Section 1 of
`arXiv:2510.22701v2`:

* The Weibull$(d)$ and rescaled Weibull$(d, a^{-1/d})$ distributions.
* The maximum $\max\{U_1, \dots, U_d\}$ of $d \ge 1$ independent $\mathrm{Unif}(0, 1)$ random
  variables.
* The $\chi^2_k$ distribution with $k > 0$ degrees of freedom, including the sharp failure of the
  CLT near-zero rate condition $\zeta > d / 2$ for $k \ge 4$.

## Main declarations

* `Papers.arxiv_2510_22701.map_mul_weibullMeasure_one`,
  `Papers.arxiv_2510_22701.hasScaledPseudoDim_weibullPDFReal`,
  `Papers.arxiv_2510_22701.integral_weibullPDFReal_zero_to`,
  `Papers.arxiv_2510_22701.hasScaledCdfRate_weibullPDFReal`,
  `Papers.arxiv_2510_22701.hasCdfRate_weibullPDFReal`,
  `Papers.arxiv_2510_22701.integrable_rpow_costMeasure_weibullPDFReal`: rescaled Weibull
  pushforward, pseudo-dimension, exact CDF formula, near-zero CDF rate $\zeta = d$, and moments.
* `Papers.arxiv_2510_22701.maxUniformPDFReal`,
  `Papers.arxiv_2510_22701.isNonnegProbDensity_maxUniformPDFReal`,
  `Papers.arxiv_2510_22701.cdf_costMeasure_maxUniformPDFReal`,
  `Papers.arxiv_2510_22701.uniformIooMeasure_eq_uniformMeasure`,
  `Papers.arxiv_2510_22701.map_sup_uniformMeasure_eq_costMeasure`,
  `Papers.arxiv_2510_22701.map_sup_uniformIooMeasure_eq_costMeasure`,
  `Papers.arxiv_2510_22701.hasPseudoDim_maxUniformPDFReal`,
  `Papers.arxiv_2510_22701.hasCdfRate_maxUniformPDFReal`,
  `Papers.arxiv_2510_22701.integrable_rpow_costMeasure_maxUniformPDFReal`: density, exact law
  identification for $\max\{U_1, \dots, U_d\}$, pseudo-dimension $d$, arbitrary CDF rate $\zeta$,
  and finite moments.
* `Papers.arxiv_2510_22701.costMeasure_chiSquaredPDFReal_eq`,
  `Papers.arxiv_2510_22701.isNonnegProbDensity_chiSquaredPDFReal`,
  `Papers.arxiv_2510_22701.chiSqScale`, `Papers.arxiv_2510_22701.chiSqScale_pos`,
  `Papers.arxiv_2510_22701.hasScaledPseudoDim_chiSquaredPDFReal`,
  `Papers.arxiv_2510_22701.hasScaledCdfRate_chiSquaredPDFReal`,
  `Papers.arxiv_2510_22701.not_hasScaledCdfRate_chiSquaredPDFReal_of_one_lt`,
  `Papers.arxiv_2510_22701.not_exists_hasScaledCdfRate_chiSquaredPDFReal`,
  `Papers.arxiv_2510_22701.integrable_rpow_costMeasure_chiSquaredPDFReal`: $\chi^2_k$ density,
  scaled pseudo-dimension $d = k / 2$, exact CDF rate $\zeta = 1$, sharpness for $\zeta > 1$ and
  failure of the CLT rate condition for $k \ge 4$, and finite moments.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`),
Section 1 (lines 350–355) and Subsections 1.1–1.2 (lines 422–433).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Private Elementary Helpers -/

private lemma exp_neg_le_one_sub_add_half_sq {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (-1 + t + Real.exp (-t)) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add (hsq.div_const (2 : ℝ))
    have h2 := (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)
    have hsub := h1.sub h2
    refine hsub.congr_deriv (by ring)
  have hmono : Monotone g := monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt)
    fun t ↦ by
      rw [(hderiv t).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have h0 : g 0 ≤ g u := hmono hu
  have hzero : 1 - (0 : ℝ) + (0 : ℝ) ^ 2 / 2 - Real.exp (-(0 : ℝ)) = 0 := by norm_num
  dsimp only [g] at h0
  linarith

private lemma isProbabilityMeasure_costMeasure {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) :
    IsProbabilityMeasure (costMeasure ρ) := by
  rw [isNonnegProbDensity_iff] at hρ
  rcases hρ with ⟨_, hnn, _, hint, htot⟩
  refine ⟨?_⟩
  rw [costMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn), htot,
    ENNReal.ofReal_one]

private lemma cdf_costMeasure_eq_setIntegral {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) (z : ℝ) :
    cdf (costMeasure ρ) z = ∫ x in Iic z, ρ x := by
  have : IsProbabilityMeasure (costMeasure ρ) := isProbabilityMeasure_costMeasure hρ
  rw [isNonnegProbDensity_iff] at hρ
  rcases hρ with ⟨_, hnn, _, hint, _⟩
  rw [cdf_eq_real, Measure.real, costMeasure_def, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (Filter.Eventually.of_forall hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

/-! ### Section 1: Weibull$(d)$ and Rescaled Weibull$(d, a^{-1/d})$ -/

/-- Rescaling a Weibull$(d)$ random variable by $a^{-1/d}$ ($d, a > 0$) yields the Weibull
distribution with shape $d$ and scale $a^{-1/d}$. -/
theorem map_mul_weibullMeasure_one {d a : ℝ} (hd : 0 < d) (ha : 0 < a) :
    (TauCeti.Probability.weibullMeasure d 1).map (fun x : ℝ ↦ a ^ (-(1 / d)) * x) =
      TauCeti.Probability.weibullMeasure d (a ^ (-(1 / d))) := by
  set lam : ℝ := a ^ (-(1 / d))
  have hlam : 0 < lam := Real.rpow_pos_of_pos ha _
  have : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd one_pos
  have : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d lam) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd hlam
  have hm : Measurable (fun x : ℝ ↦ lam * x) := measurable_const.mul measurable_id
  have : IsProbabilityMeasure ((TauCeti.Probability.weibullMeasure d 1).map (fun x ↦ lam * x)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf
  ext t
  rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic,
    TauCeti.Probability.cdf_weibullMeasure_eq hd hlam t]
  have hpre : (fun x : ℝ ↦ lam * x) ⁻¹' Iic t = Iic (t / lam) := by
    ext x
    simp only [mem_preimage, mem_Iic]
    exact ⟨fun h ↦ (le_div_iff₀ hlam).mpr (by linarith),
      fun h ↦ by linarith [(le_div_iff₀ hlam).mp h]⟩
  rw [hpre, ← cdf_eq_real, TauCeti.Probability.cdf_weibullMeasure_eq hd one_pos (t / lam), div_one]
  by_cases ht : t ≤ 0
  · have htl : t / lam ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hlam.le
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h htl),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
  · have htl : ¬ t / lam ≤ 0 := not_le.mpr (div_pos (lt_of_not_ge ht) hlam)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (htl h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (ht h)]

/-- Rescaled Weibull$(d, a^{-1/d})$ density satisfies the scaled pseudo-dimension condition with
pseudo-dimension $d > 0$ and scale factor $a > 0$. -/
theorem hasScaledPseudoDim_weibullPDFReal {d a : ℝ} (hd : 0 < d) (ha : 0 < a) :
    HasScaledPseudoDim (TauCeti.Probability.weibullPDFReal d (a ^ (-(1 / d)))) d a := by
  set lam : ℝ := a ^ (-(1 / d))
  have hlam : 0 < lam := Real.rpow_pos_of_pos ha _
  rw [hasScaledPseudoDim_iff]
  refine ⟨hd, ha, ?_⟩
  have hlam_d : lam ^ d = a⁻¹ := by
    dsimp only [lam]
    rw [← Real.rpow_mul ha.le, neg_mul, one_div_mul_cancel hd.ne', Real.rpow_neg_one]
  have hcont : ContinuousAt (fun x : ℝ ↦ a * Real.exp (-((x / lam) ^ d))) 0 := by
    have hdiv : ContinuousAt (fun x : ℝ ↦ x / lam) (0 : ℝ) := continuousAt_id.div_const lam
    have hrpow : ContinuousAt (fun x : ℝ ↦ (x / lam) ^ d) 0 :=
      ContinuousAt.comp (g := fun y : ℝ ↦ y ^ d) (f := fun x : ℝ ↦ x / lam)
        (by simpa [zero_div] using Real.continuousAt_rpow_const 0 d (Or.inr hd.le)) hdiv
    exact continuousAt_const.mul (Real.continuous_exp.continuousAt.comp hrpow.neg)
  have hval : a * Real.exp (-(((0 : ℝ) / lam) ^ d)) = a := by
    simp [Real.zero_rpow hd.ne']
  have htend : Tendsto (fun x : ℝ ↦ a * Real.exp (-((x / lam) ^ d))) (𝓝[>] 0) (𝓝 a) := by
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    rwa [hval] at ht
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [TauCeti.Probability.weibullPDFReal_of_pos hd hlam hx,
    Real.div_rpow hx.le hlam.le (d - 1)]
  have hpos : 0 < d * x ^ (d - 1) := mul_pos hd (Real.rpow_pos_of_pos hx _)
  have hlam_pow : lam * lam ^ (d - 1) = lam ^ d := by
    calc lam * lam ^ (d - 1) = lam ^ (1 : ℝ) * lam ^ (d - 1) := by rw [Real.rpow_one]
      _ = lam ^ (1 + (d - 1)) := (Real.rpow_add hlam 1 (d - 1)).symm
      _ = lam ^ d := by congr 1; ring
  have hcoeff : d / lam * (x ^ (d - 1) / lam ^ (d - 1)) = a * (d * x ^ (d - 1)) := by
    calc d / lam * (x ^ (d - 1) / lam ^ (d - 1))
        = (d * x ^ (d - 1)) / (lam * lam ^ (d - 1)) := by ring
      _ = (d * x ^ (d - 1)) / a⁻¹ := by rw [hlam_pow, hlam_d]
      _ = a * (d * x ^ (d - 1)) := by rw [div_inv_eq_mul, mul_comm]
  rw [hcoeff, mul_assoc, mul_comm (d * x ^ (d - 1)), ← mul_assoc,
    mul_div_cancel_right₀ _ hpos.ne']

/-- Exact cumulative distribution integral $\int_0^z \rho_{d,\lambda}(x)\,\mathrm{d}x =
1 - \exp(-(z / \lambda)^d)$ for the Weibull$(d, \lambda)$ density at $z \ge 0$. -/
theorem integral_weibullPDFReal_zero_to {d lam z : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hz : 0 ≤ z) :
    ∫ x in (0 : ℝ)..z, TauCeti.Probability.weibullPDFReal d lam x =
      1 - Real.exp (-((z / lam) ^ d)) := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · simp [Real.zero_rpow hd.ne']
  · rw [intervalIntegral.integral_of_le hz]
    have hint : Integrable (TauCeti.Probability.weibullPDFReal d lam) volume :=
      TauCeti.Probability.integrable_weibullPDFReal d lam
    have hunion : Ioi (0 : ℝ) = Ioc 0 z ∪ Ioi z := (Ioc_union_Ioi_eq_Ioi hz).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) z) (Ioi z) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1.2 hx2
    have hsplit : ∫ x in Ioi (0 : ℝ), TauCeti.Probability.weibullPDFReal d lam x =
        (∫ x in Ioc (0 : ℝ) z, TauCeti.Probability.weibullPDFReal d lam x) +
          ∫ x in Ioi z, TauCeti.Probability.weibullPDFReal d lam x := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
    have hIoi0 : ∫ x in Ioi (0 : ℝ), TauCeti.Probability.weibullPDFReal d lam x = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        TauCeti.Probability.weibullPDFReal_of_nonpos (not_lt.mp hx) d lam]
      exact TauCeti.Probability.integral_weibullPDFReal hd hlam
    have hIoiz : ∫ x in Ioi z, TauCeti.Probability.weibullPDFReal d lam x =
        Real.exp (-((z / lam) ^ d)) :=
      TauCeti.Probability.integral_weibullPDFReal_Ioi hd hlam hz_pos
    linarith

/-- Rescaled Weibull$(d, a^{-1/d})$ density satisfies the scaled near-zero CDF rate condition
with exponent $\zeta = d$. -/
theorem hasScaledCdfRate_weibullPDFReal {d a : ℝ} (hd : 0 < d) (ha : 0 < a) :
    HasScaledCdfRate (TauCeti.Probability.weibullPDFReal d (a ^ (-(1 / d)))) d a d := by
  set lam : ℝ := a ^ (-(1 / d))
  have hlam : 0 < lam := Real.rpow_pos_of_pos ha _
  have hlam_d : lam ^ d = a⁻¹ := by
    dsimp only [lam]
    rw [← Real.rpow_mul ha.le, neg_mul, one_div_mul_cancel hd.ne', Real.rpow_neg_one]
  rw [hasScaledCdfRate_iff]
  refine Asymptotics.IsBigO.of_bound (a ^ 2 / 2) ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  rw [integral_weibullPDFReal_zero_to hd hlam hz.le]
  have hu : (z / lam) ^ d = a * z ^ d := by
    rw [Real.div_rpow hz.le hlam.le d, hlam_d, div_inv_eq_mul, mul_comm]
  rw [hu]
  set u : ℝ := a * z ^ d
  have hu_nonneg : 0 ≤ u := mul_nonneg ha.le (Real.rpow_nonneg hz.le d)
  have hlo : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hhi : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := exp_neg_le_one_sub_add_half_sq hu_nonneg
  have hnorm : ‖(1 - Real.exp (-u)) - u‖ ≤ u ^ 2 / 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hsq : u ^ 2 / 2 = a ^ 2 / 2 * ‖z ^ (d + d)‖ := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hz.le (d + d)), Real.rpow_add hz]
    dsimp only [u]
    ring
  simpa [hsq] using hnorm

/-- Standard Weibull$(d)$ density satisfies the near-zero CDF rate condition with $\zeta = d$. -/
theorem hasCdfRate_weibullPDFReal {d : ℝ} (hd : 0 < d) :
    HasCdfRate (TauCeti.Probability.weibullPDFReal d 1) d d := by
  have h := hasScaledCdfRate_weibullPDFReal hd one_pos
  rw [hasScaledCdfRate_iff, Real.one_rpow] at h
  rw [hasCdfRate_iff]
  simpa [one_mul] using h

/-- Every non-negative $r$-th absolute moment is finite under the Weibull$(d, \lambda)$ edge-cost
measure. -/
theorem integrable_rpow_costMeasure_weibullPDFReal {d lam r : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : 0 ≤ r) :
    Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure (TauCeti.Probability.weibullPDFReal d lam)) := by
  rw [costMeasure_weibullPDFReal_eq]
  have hint : Integrable (fun x : ℝ ↦ x ^ r) (TauCeti.Probability.weibullMeasure d lam) :=
    (TauCeti.Probability.integrable_rpow_weibullMeasure_iff hd hlam r).mpr (by linarith)
  refine hint.congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_weibullMeasure d lam] with x hx
  rw [abs_of_pos hx]

/-! ### Section 2: Maximum of $d$ i.i.d. $\mathrm{Unif}(0, 1)$ Random Variables -/

/-- Probability density $\rho(x) = d x^{d-1} \mathbf{1}_{[0, 1]}(x)$ of
$\max\{U_1, \dots, U_d\}$ for $d \ge 1$ i.i.d. standard uniform random variables. -/
noncomputable def maxUniformPDFReal (d : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Icc (0 : ℝ) 1 then (d : ℝ) * x ^ (d - 1) else 0

theorem maxUniformPDFReal_def (d : ℕ) :
    maxUniformPDFReal d = fun x ↦ if x ∈ Icc (0 : ℝ) 1 then (d : ℝ) * x ^ (d - 1) else 0 := by
  rfl

@[simp]
theorem maxUniformPDFReal_apply (d : ℕ) (x : ℝ) :
    maxUniformPDFReal d x = if x ∈ Icc (0 : ℝ) 1 then (d : ℝ) * x ^ (d - 1) else 0 := by
  rfl

theorem maxUniformPDFReal_of_mem {d : ℕ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    maxUniformPDFReal d x = (d : ℝ) * x ^ (d - 1) := by
  simp [hx]

theorem maxUniformPDFReal_of_notMem {d : ℕ} {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    maxUniformPDFReal d x = 0 := by
  simp [hx]

theorem maxUniformPDFReal_nonneg (d : ℕ) (x : ℝ) : 0 ≤ maxUniformPDFReal d x := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [maxUniformPDFReal_of_mem hx]
    exact mul_nonneg (Nat.cast_nonneg d) (pow_nonneg hx.1 (d - 1))
  · rw [maxUniformPDFReal_of_notMem hx]

theorem measurable_maxUniformPDFReal (d : ℕ) : Measurable (maxUniformPDFReal d) := by
  rw [maxUniformPDFReal_def]
  exact Measurable.ite measurableSet_Icc
    (measurable_const.mul (measurable_id.pow_const (d - 1))) measurable_const

/-- Exact integral $\int_0^z d x^{d-1}\,\mathrm{d}x = z^d$ for $z \in [0, 1]$ and $d \ge 1$. -/
theorem integral_maxUniformPDFReal_zero_to {d : ℕ} (hd : 1 ≤ d) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∫ x in (0 : ℝ)..z, maxUniformPDFReal d x = z ^ d := by
  have hcongr : ∫ x in (0 : ℝ)..z, maxUniformPDFReal d x =
      ∫ x in (0 : ℝ)..z, (d : ℝ) * x ^ (d - 1) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hz0] at hx
    exact maxUniformPDFReal_of_mem ⟨hx.1, hx.2.trans hz1⟩
  rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
  have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hd_eq, zero_pow (by omega : d ≠ 0), sub_zero]
  have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
    rw [Nat.cast_sub hd, Nat.cast_one]
    ring
  rw [hcast, mul_div_cancel₀ _ hd_pos.ne']

/-- For $d \ge 1$, `maxUniformPDFReal d` is a measurable non-negative probability density supported
on $[0, \infty)$. -/
theorem isNonnegProbDensity_maxUniformPDFReal {d : ℕ} (hd : 1 ≤ d) :
    IsNonnegProbDensity (maxUniformPDFReal d) := by
  rw [isNonnegProbDensity_iff]
  have hind : maxUniformPDFReal d =
      Set.indicator (Icc (0 : ℝ) 1) (fun x : ℝ ↦ (d : ℝ) * x ^ (d - 1)) := by
    ext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]
  have hcont : ContinuousOn (fun x : ℝ ↦ (d : ℝ) * x ^ (d - 1)) (Icc (0 : ℝ) 1) :=
    (continuous_const.mul (continuous_pow (d - 1))).continuousOn
  have hint : Integrable (maxUniformPDFReal d) volume := by
    rw [hind, integrable_indicator_iff measurableSet_Icc]
    exact hcont.integrableOn_Icc
  have htot : ∫ x, maxUniformPDFReal d x = 1 := by
    calc ∫ x, maxUniformPDFReal d x
        = ∫ x in Icc (0 : ℝ) 1, maxUniformPDFReal d x :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
            maxUniformPDFReal_of_notMem hx).symm
      _ = ∫ x in Ioc (0 : ℝ) 1, maxUniformPDFReal d x := integral_Icc_eq_integral_Ioc
      _ = ∫ x in (0 : ℝ)..1, maxUniformPDFReal d x :=
          (intervalIntegral.integral_of_le zero_le_one).symm
      _ = (1 : ℝ) ^ d := integral_maxUniformPDFReal_zero_to hd (by norm_num) (by norm_num)
      _ = 1 := one_pow d
  refine ⟨measurable_maxUniformPDFReal d, maxUniformPDFReal_nonneg d, fun x hx ↦ ?_, hint, htot⟩
  exact maxUniformPDFReal_of_notMem fun h ↦ not_le.mpr hx h.1

/-- Exact cumulative distribution function of `costMeasure (maxUniformPDFReal d)`. -/
theorem cdf_costMeasure_maxUniformPDFReal {d : ℕ} (hd : 1 ≤ d) (z : ℝ) :
    cdf (costMeasure (maxUniformPDFReal d)) z =
      if z ≤ 0 then 0 else if 1 ≤ z then 1 else z ^ d := by
  have hρ := isNonnegProbDensity_maxUniformPDFReal hd
  rw [cdf_costMeasure_eq_setIntegral hρ z]
  by_cases hz0 : z ≤ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hz0)]
    rw [MeasureTheory.integral_Iic_eq_integral_Iio]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    refine maxUniformPDFReal_of_notMem fun h ↦ ?_
    have hxz : x < z := hx
    linarith [h.1]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hz0 h)]
    have hz_pos : 0 < z := lt_of_not_ge hz0
    by_cases hz1 : 1 ≤ z
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hz1)]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        maxUniformPDFReal_of_notMem fun h ↦ hx (h.2.trans hz1)]
      exact (isNonnegProbDensity_iff.mp hρ).2.2.2.2
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hz1 h)]
      have hz_lt1 : z < 1 := lt_of_not_ge hz1
      have hcongr : ∫ x in Iic z, maxUniformPDFReal d x =
          ∫ x in Ioc (0 : ℝ) z, maxUniformPDFReal d x := by
        have hunion : Iic z = Iic (0 : ℝ) ∪ Ioc 0 z := (Iic_union_Ioc_eq_Iic hz_pos.le).symm
        have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 z) :=
          Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1 hx2.1
        have hint : Integrable (maxUniformPDFReal d) volume :=
          (isNonnegProbDensity_iff.mp hρ).2.2.2.1
        rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn]
        have hzero : ∫ x in Iic (0 : ℝ), maxUniformPDFReal d x = 0 := by
          rw [MeasureTheory.integral_Iic_eq_integral_Iio]
          exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
            maxUniformPDFReal_of_notMem fun h ↦ not_lt.mpr h.1 hx
        rw [hzero, zero_add]
      rw [hcongr, ← intervalIntegral.integral_of_le hz_pos.le,
        integral_maxUniformPDFReal_zero_to hd hz_pos.le hz_lt1.le]

/-- `uniformIooMeasure` agrees with `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem uniformIooMeasure_eq_uniformMeasure :
    uniformIooMeasure = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [uniformIooMeasure_def, TauCeti.Probability.uniformMeasure_eq_smul]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc

/-- The maximum of $d \ge 1$ i.i.d. $\mathrm{Unif}(0, 1)$ random variables has law
`costMeasure (maxUniformPDFReal d)`. -/
theorem map_sup_uniformMeasure_eq_costMeasure {d : ℕ} (hd : 1 ≤ d) :
    (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun u : Fin d → ℝ ↦ Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ u) =
      costMeasure (maxUniformPDFReal d) := by
  let f : (Fin d → ℝ) → ℝ := fun u ↦ Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ u
  have hpre : ∀ z : ℝ, f ⁻¹' Iic z = Set.univ.pi fun _ : Fin d ↦ Iic z := fun z ↦ by
    ext u
    simp only [f, mem_preimage, mem_Iic, Set.mem_pi, mem_univ, forall_true_left]
    exact ⟨fun h i ↦ (Finset.le_sup' u (Finset.mem_univ i)).trans h,
      fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩
  have hm : Measurable f := measurable_of_Iic fun z ↦ by
    rw [hpre z]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  have : IsProbabilityMeasure (costMeasure (maxUniformPDFReal d)) :=
    isProbabilityMeasure_costMeasure (isNonnegProbDensity_maxUniformPDFReal hd)
  have : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1).map f) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf
  ext z
  rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic, hpre z, Measure.real, Measure.pi_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    ← Measure.real, ← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one z,
    cdf_costMeasure_maxUniformPDFReal hd z]
  by_cases hz0 : z ≤ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hz0),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hz0), zero_pow (by omega : d ≠ 0)]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hz0 h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hz0 h)]
    by_cases hz1 : 1 ≤ z
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hz1),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hz1), one_pow]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hz1 h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hz1 h)]
      simp

/-- The maximum of $d \ge 1$ i.i.d. `uniformIooMeasure` random variables has law
`costMeasure (maxUniformPDFReal d)`. -/
theorem map_sup_uniformIooMeasure_eq_costMeasure {d : ℕ} (hd : 1 ≤ d) :
    (Measure.pi fun _ : Fin d ↦ uniformIooMeasure).map
        (fun u : Fin d → ℝ ↦ Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ u) =
      costMeasure (maxUniformPDFReal d) := by
  simpa [uniformIooMeasure_eq_uniformMeasure] using map_sup_uniformMeasure_eq_costMeasure hd

/-- The density of $\max\{U_1, \dots, U_d\}$ has pseudo-dimension $d \ge 1$. -/
theorem hasPseudoDim_maxUniformPDFReal {d : ℕ} (hd : 1 ≤ d) :
    HasPseudoDim (maxUniformPDFReal d) (d : ℝ) := by
  rw [hasPseudoDim_iff]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hd_pos, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [maxUniformPDFReal_of_mem ⟨hx.1.le, hx.2.le⟩]
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  rw [← hcast, Real.rpow_natCast]
  have hden : (d : ℝ) * x ^ (d - 1) ≠ 0 :=
    mul_ne_zero hd_pos.ne' (pow_ne_zero (d - 1) hx.1.ne')
  exact (div_self hden).symm

/-- Because $\int_0^z \rho(x)\,\mathrm{d}x = z^d$ identically on $(0, 1)$, the density of
$\max\{U_1, \dots, U_d\}$ satisfies the near-zero CDF rate condition for every exponent
$\zeta \in \mathbb{R}$. -/
theorem hasCdfRate_maxUniformPDFReal {d : ℕ} (hd : 1 ≤ d) (ζ : ℝ) :
    HasCdfRate (maxUniformPDFReal d) (d : ℝ) ζ := by
  rw [hasCdfRate_iff]
  refine Asymptotics.IsBigO.of_bound 0 ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
  rw [integral_maxUniformPDFReal_zero_to hd hz.1.le hz.2.le, Real.rpow_natCast, sub_self, norm_zero,
    zero_mul]

/-- Every non-negative $r$-th absolute moment is finite under the law of
$\max\{U_1, \dots, U_d\}$. -/
theorem integrable_rpow_costMeasure_maxUniformPDFReal {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure (maxUniformPDFReal d)) := by
  have : IsProbabilityMeasure (costMeasure (maxUniformPDFReal d)) :=
    isProbabilityMeasure_costMeasure (isNonnegProbDensity_maxUniformPDFReal hd)
  have hae : ∀ᵐ x ∂costMeasure (maxUniformPDFReal d), x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    change costMeasure (maxUniformPDFReal d) (Icc (0 : ℝ) 1)ᶜ = 0
    rw [costMeasure_def, withDensity_apply _ measurableSet_Icc.compl]
    refine setLIntegral_eq_zero measurableSet_Icc.compl fun x hx ↦ ?_
    rw [maxUniformPDFReal_of_notMem hx, ENNReal.ofReal_zero]
    rfl
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ r) (costMeasure (maxUniformPDFReal d)) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hr).measurable.aestronglyMeasurable
  refine (integrable_const (1 : ℝ)).mono' hmeas ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) r), abs_of_nonneg hx.1]
  exact Real.rpow_le_one hx.1 hx.2 hr

/-! ### Section 3: Chi-Squared Distribution with $k > 0$ Degrees of Freedom -/

/-- The edge-cost measure associated with `chiSquaredPDFReal k` ($k > 0$) coincides with
`TauCeti.Probability.chiSquaredMeasure k`. -/
theorem costMeasure_chiSquaredPDFReal_eq {k : ℝ} (hk : 0 < k) :
    costMeasure (TauCeti.Probability.chiSquaredPDFReal k) =
      TauCeti.Probability.chiSquaredMeasure k := by
  rw [costMeasure_def, TauCeti.Probability.chiSquaredMeasure_eq_withDensity hk]
  congr 1
  ext x
  exact (TauCeti.Probability.chiSquaredPDF_eq_ofReal k x).symm

/-- For $k > 0$, `chiSquaredPDFReal k` is a measurable non-negative probability density supported on
$[0, \infty)$. -/
theorem isNonnegProbDensity_chiSquaredPDFReal {k : ℝ} (hk : 0 < k) :
    IsNonnegProbDensity (TauCeti.Probability.chiSquaredPDFReal k) := by
  rw [isNonnegProbDensity_iff]
  have heq : TauCeti.Probability.chiSquaredPDFReal k = gammaPDFReal (k / 2) (1 / 2) :=
    funext (TauCeti.Probability.chiSquaredPDFReal_eq_gammaPDFReal k)
  have hint : Integrable (TauCeti.Probability.chiSquaredPDFReal k) volume := by
    rw [heq]
    exact TauCeti.Probability.integrable_gammaPDFReal (half_pos hk) one_half_pos
  have hnn : ∀ x : ℝ, 0 ≤ TauCeti.Probability.chiSquaredPDFReal k x :=
    TauCeti.Probability.chiSquaredPDFReal_nonneg hk.le
  have htot : ∫ x, TauCeti.Probability.chiSquaredPDFReal k x = 1 := by
    have hlint : ∫⁻ x, ENNReal.ofReal (TauCeti.Probability.chiSquaredPDFReal k x) = 1 := by
      have hprob : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
        TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
      have huniv : TauCeti.Probability.chiSquaredMeasure k univ = 1 := hprob.measure_univ
      rw [TauCeti.Probability.chiSquaredMeasure_eq_withDensity hk,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
      simpa [TauCeti.Probability.chiSquaredPDF_eq_ofReal] using huniv
    have hofReal : ENNReal.ofReal (∫ x, TauCeti.Probability.chiSquaredPDFReal k x) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn), hlint]
    have htoReal := congrArg ENNReal.toReal hofReal
    rwa [ENNReal.toReal_ofReal (integral_nonneg hnn), ENNReal.toReal_one] at htoReal
  exact ⟨TauCeti.Probability.measurable_chiSquaredPDFReal k, hnn,
    fun _ hx ↦ TauCeti.Probability.chiSquaredPDFReal_of_neg hx, hint, htot⟩

/-- Near-zero leading scale factor $a_k = 2^{-k/2} / \Gamma(k/2 + 1)$ of the $\chi^2_k$ density
relative to $(k / 2) x^{k / 2 - 1}$. -/
noncomputable def chiSqScale (k : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(k / 2)) / Real.Gamma (k / 2 + 1)

theorem chiSqScale_def :
    chiSqScale = fun k ↦ (2 : ℝ) ^ (-(k / 2)) / Real.Gamma (k / 2 + 1) := by rfl

@[simp]
theorem chiSqScale_apply (k : ℝ) :
    chiSqScale k = (2 : ℝ) ^ (-(k / 2)) / Real.Gamma (k / 2 + 1) := by rfl

/-- The $\chi^2_k$ scale factor `chiSqScale k` is strictly positive for $k > 0$. -/
theorem chiSqScale_pos {k : ℝ} (hk : 0 < k) : 0 < chiSqScale k := by
  rw [chiSqScale_apply]
  exact div_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith))

private lemma chiSquaredPDFReal_eq_chiSqScale_mul {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) :
    TauCeti.Probability.chiSquaredPDFReal k x =
      chiSqScale k * (k / 2) * x ^ (k / 2 - 1) * Real.exp (-x / 2) := by
  rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hx, chiSqScale_apply,
    Real.Gamma_add_one (half_pos hk).ne', Real.rpow_neg zero_le_two]
  have hk2 : k / 2 ≠ 0 := (half_pos hk).ne'
  have hG : Real.Gamma (k / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hk)).ne'
  have h2 : (2 : ℝ) ^ (k / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  field_simp [hk2, hG, h2]

private lemma intervalIntegral_chiSq_leading {k z : ℝ} (hk : 0 < k) :
    ∫ x in (0 : ℝ)..z, chiSqScale k * (k / 2) * x ^ (k / 2 - 1) =
      chiSqScale k * z ^ (k / 2) := by
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < k / 2 - 1))]
  have hexp : k / 2 - 1 + 1 = k / 2 := by ring
  rw [hexp, Real.zero_rpow (half_pos hk).ne', sub_zero]
  have hk2 : k / 2 ≠ 0 := (half_pos hk).ne'
  field_simp [hk2]

/-- The $\chi^2_k$ density ($k > 0$) satisfies the scaled pseudo-dimension condition with
pseudo-dimension $d = k / 2$ and scale factor `chiSqScale k`. -/
theorem hasScaledPseudoDim_chiSquaredPDFReal {k : ℝ} (hk : 0 < k) :
    HasScaledPseudoDim (TauCeti.Probability.chiSquaredPDFReal k) (k / 2) (chiSqScale k) := by
  rw [hasScaledPseudoDim_iff]
  refine ⟨half_pos hk, chiSqScale_pos hk, ?_⟩
  have hcont : ContinuousAt (fun x : ℝ ↦ chiSqScale k * Real.exp (-x / 2)) 0 :=
    continuousAt_const.mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_id.neg.div_const 2))
  have hval : chiSqScale k * Real.exp (-(0 : ℝ) / 2) = chiSqScale k := by simp
  have htend : Tendsto (fun x : ℝ ↦ chiSqScale k * Real.exp (-x / 2)) (𝓝[>] 0)
      (𝓝 (chiSqScale k)) := by
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    rwa [hval] at ht
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [chiSquaredPDFReal_eq_chiSqScale_mul hk hx.le]
  have hpos : 0 < (k / 2) * x ^ (k / 2 - 1) := mul_pos (half_pos hk) (Real.rpow_pos_of_pos hx _)
  have hrew : chiSqScale k * (k / 2) * x ^ (k / 2 - 1) * Real.exp (-x / 2) =
      (chiSqScale k * Real.exp (-x / 2)) * ((k / 2) * x ^ (k / 2 - 1)) := by ring
  rw [hrew, mul_div_cancel_right₀ _ hpos.ne']

/-- The $\chi^2_k$ density ($k > 0$) satisfies the scaled near-zero CDF rate condition with
pseudo-dimension $d = k / 2$ and exponent $\zeta = 1$. -/
theorem hasScaledCdfRate_chiSquaredPDFReal {k : ℝ} (hk : 0 < k) :
    HasScaledCdfRate (TauCeti.Probability.chiSquaredPDFReal k) (k / 2) (chiSqScale k) 1 := by
  rw [hasScaledCdfRate_iff]
  set C : ℝ := chiSqScale k * k / (4 * (k / 2 + 1))
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  have hint_chi : IntervalIntegrable (TauCeti.Probability.chiSquaredPDFReal k) volume 0 z :=
    (isNonnegProbDensity_iff.mp
      (isNonnegProbDensity_chiSquaredPDFReal hk)).2.2.2.1.intervalIntegrable
  have hint_lead : IntervalIntegrable
      (fun x : ℝ ↦ chiSqScale k * (k / 2) * x ^ (k / 2 - 1)) volume 0 z :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < k / 2 - 1)).const_mul _
  have hint_rem : IntervalIntegrable
      (fun x : ℝ ↦ chiSqScale k * (k / 2) / 2 * x ^ (k / 2)) volume 0 z :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < k / 2)).const_mul _
  have hdiff : chiSqScale k * z ^ (k / 2) -
      ∫ x in (0 : ℝ)..z, TauCeti.Probability.chiSquaredPDFReal k x =
      ∫ x in (0 : ℝ)..z,
        (chiSqScale k * (k / 2) * x ^ (k / 2 - 1) -
          TauCeti.Probability.chiSquaredPDFReal k x) := by
    rw [← intervalIntegral_chiSq_leading hk,
      intervalIntegral.integral_sub hint_lead hint_chi]
  have hnonneg : 0 ≤ chiSqScale k * z ^ (k / 2) -
      ∫ x in (0 : ℝ)..z, TauCeti.Probability.chiSquaredPDFReal k x := by
    rw [hdiff]
    refine intervalIntegral.integral_nonneg hz.le fun x hx ↦ ?_
    rw [chiSquaredPDFReal_eq_chiSqScale_mul hk hx.1]
    have hexp : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
    have hfac : 0 ≤ chiSqScale k * (k / 2) * x ^ (k / 2 - 1) :=
      mul_nonneg (mul_nonneg (chiSqScale_pos hk).le (half_pos hk).le) (Real.rpow_nonneg hx.1 _)
    nlinarith
  have hle : chiSqScale k * z ^ (k / 2) -
      ∫ x in (0 : ℝ)..z, TauCeti.Probability.chiSquaredPDFReal k x ≤
      ∫ x in (0 : ℝ)..z, chiSqScale k * (k / 2) / 2 * x ^ (k / 2) := by
    rw [hdiff]
    refine intervalIntegral.integral_mono_on hz.le (hint_lead.sub hint_chi) hint_rem
      fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [chiSquaredPDFReal_eq_chiSqScale_mul hk le_rfl]
      simp [Real.zero_rpow (by linarith : k / 2 ≠ 0)]
    · rw [chiSquaredPDFReal_eq_chiSqScale_mul hk hx.1]
      have h1 : 1 - Real.exp (-x / 2) ≤ x / 2 := by
        linarith [Real.add_one_le_exp (-x / 2)]
      have hfac : 0 ≤ chiSqScale k * (k / 2) * x ^ (k / 2 - 1) :=
        mul_nonneg (mul_nonneg (chiSqScale_pos hk).le (half_pos hk).le) (Real.rpow_nonneg hx.1 _)
      have hrpow : x ^ (k / 2 - 1) * x = x ^ (k / 2) := by
        calc x ^ (k / 2 - 1) * x = x ^ (k / 2 - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = x ^ ((k / 2 - 1) + 1) := (Real.rpow_add hx_pos (k / 2 - 1) 1).symm
          _ = x ^ (k / 2) := by congr 1; ring
      calc chiSqScale k * (k / 2) * x ^ (k / 2 - 1) -
            chiSqScale k * (k / 2) * x ^ (k / 2 - 1) * Real.exp (-x / 2)
          = chiSqScale k * (k / 2) * x ^ (k / 2 - 1) * (1 - Real.exp (-x / 2)) := by ring
        _ ≤ chiSqScale k * (k / 2) * x ^ (k / 2 - 1) * (x / 2) :=
            mul_le_mul_of_nonneg_left h1 hfac
        _ = chiSqScale k * (k / 2) / 2 * (x ^ (k / 2 - 1) * x) := by ring
        _ = chiSqScale k * (k / 2) / 2 * x ^ (k / 2) := by rw [hrpow]
  have hrhs : ∫ x in (0 : ℝ)..z, chiSqScale k * (k / 2) / 2 * x ^ (k / 2) =
      C * ‖z ^ (k / 2 + 1)‖ := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < k / 2)),
      Real.zero_rpow (by linarith : k / 2 + 1 ≠ 0), sub_zero,
      Real.norm_of_nonneg (Real.rpow_nonneg hz.le _)]
    dsimp only [C]
    have hk1 : k / 2 + 1 ≠ 0 := by linarith
    field_simp [hk1]
    ring
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hnonneg, ← hrhs]
  exact hle

/-- Sharpness of the $\chi^2_k$ near-zero CDF rate: no exponent $\zeta > 1$ satisfies
`HasScaledCdfRate (chiSquaredPDFReal k) (k / 2) (chiSqScale k) ζ`. -/
theorem not_hasScaledCdfRate_chiSquaredPDFReal_of_one_lt {k ζ : ℝ} (hk : 0 < k) (hζ : 1 < ζ) :
    ¬ HasScaledCdfRate (TauCeti.Probability.chiSquaredPDFReal k) (k / 2) (chiSqScale k) ζ := by
  intro hrate
  rw [hasScaledCdfRate_iff] at hrate
  obtain ⟨C, hbound⟩ := hrate.bound
  set c : ℝ := chiSqScale k * k / (8 * (k / 2 + 1))
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact div_pos (mul_pos (chiSqScale_pos hk) hk) (by linarith)
  have hlow : ∀ z ∈ Ioo (0 : ℝ) 2,
      c * z ^ (k / 2 + 1) ≤
        ‖(∫ x in (0 : ℝ)..z, TauCeti.Probability.chiSquaredPDFReal k x) -
          chiSqScale k * z ^ (k / 2)‖ := fun z hz ↦ by
    have hint_chi : IntervalIntegrable (TauCeti.Probability.chiSquaredPDFReal k) volume 0 z :=
      (isNonnegProbDensity_iff.mp
        (isNonnegProbDensity_chiSquaredPDFReal hk)).2.2.2.1.intervalIntegrable
    have hint_lead : IntervalIntegrable
        (fun x : ℝ ↦ chiSqScale k * (k / 2) * x ^ (k / 2 - 1)) volume 0 z :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < k / 2 - 1)).const_mul _
    have hint_lb : IntervalIntegrable
        (fun x : ℝ ↦ chiSqScale k * (k / 2) / 4 * x ^ (k / 2)) volume 0 z :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < k / 2)).const_mul _
    have hdiff : chiSqScale k * z ^ (k / 2) -
        ∫ x in (0 : ℝ)..z, TauCeti.Probability.chiSquaredPDFReal k x =
        ∫ x in (0 : ℝ)..z,
          (chiSqScale k * (k / 2) * x ^ (k / 2 - 1) -
            TauCeti.Probability.chiSquaredPDFReal k x) := by
      rw [← intervalIntegral_chiSq_leading hk,
        intervalIntegral.integral_sub hint_lead hint_chi]
    have hmono : ∫ x in (0 : ℝ)..z, chiSqScale k * (k / 2) / 4 * x ^ (k / 2) ≤
        chiSqScale k * z ^ (k / 2) -
          ∫ x in (0 : ℝ)..z, TauCeti.Probability.chiSquaredPDFReal k x := by
      rw [hdiff]
      refine intervalIntegral.integral_mono_on hz.1.le hint_lb (hint_lead.sub hint_chi)
        fun x hx ↦ ?_
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · rw [chiSquaredPDFReal_eq_chiSqScale_mul hk le_rfl]
        simp [Real.zero_rpow (by linarith : k / 2 ≠ 0)]
      · rw [chiSquaredPDFReal_eq_chiSqScale_mul hk hx.1]
        have hx2 : x ≤ 2 := hx.2.trans hz.2.le
        have hexp : Real.exp (-x / 2) ≤ 1 - x / 2 + (x / 2) ^ 2 / 2 := by
          simpa [neg_div] using exp_neg_le_one_sub_add_half_sq (half_pos hx_pos).le
        have h1 : x / 4 ≤ 1 - Real.exp (-x / 2) := by
          nlinarith [hx_pos, hx2]
        have hfac : 0 ≤ chiSqScale k * (k / 2) * x ^ (k / 2 - 1) :=
          mul_nonneg (mul_nonneg (chiSqScale_pos hk).le (half_pos hk).le) (Real.rpow_nonneg hx.1 _)
        have hrpow : x ^ (k / 2 - 1) * x = x ^ (k / 2) := by
          calc x ^ (k / 2 - 1) * x = x ^ (k / 2 - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = x ^ ((k / 2 - 1) + 1) := (Real.rpow_add hx_pos (k / 2 - 1) 1).symm
            _ = x ^ (k / 2) := by congr 1; ring
        calc chiSqScale k * (k / 2) / 4 * x ^ (k / 2)
            = chiSqScale k * (k / 2) / 4 * (x ^ (k / 2 - 1) * x) := by rw [hrpow]
          _ = chiSqScale k * (k / 2) * x ^ (k / 2 - 1) * (x / 4) := by ring
          _ ≤ chiSqScale k * (k / 2) * x ^ (k / 2 - 1) * (1 - Real.exp (-x / 2)) :=
              mul_le_mul_of_nonneg_left h1 hfac
          _ = chiSqScale k * (k / 2) * x ^ (k / 2 - 1) -
              chiSqScale k * (k / 2) * x ^ (k / 2 - 1) * Real.exp (-x / 2) := by ring
    have hlhs : ∫ x in (0 : ℝ)..z, chiSqScale k * (k / 2) / 4 * x ^ (k / 2) =
        c * z ^ (k / 2 + 1) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < k / 2)),
        Real.zero_rpow (by linarith : k / 2 + 1 ≠ 0), sub_zero]
      dsimp only [c]
      have hk1 : k / 2 + 1 ≠ 0 := by linarith
      field_simp [hk1]
      ring
    rw [hlhs] at hmono
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hmono.trans (le_abs_self _)
  have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), c ≤ C * z ^ (ζ - 1) := by
    filter_upwards [hbound, Ioo_mem_nhdsGT (two_pos : (0 : ℝ) < 2)] with z hbz hz
    have hcz : c * z ^ (k / 2 + 1) ≤ C * z ^ (k / 2 + ζ) := by
      calc c * z ^ (k / 2 + 1)
          ≤ ‖(∫ x in (0 : ℝ)..z, TauCeti.Probability.chiSquaredPDFReal k x) -
              chiSqScale k * z ^ (k / 2)‖ := hlow z hz
        _ ≤ C * ‖z ^ (k / 2 + ζ)‖ := hbz
        _ = C * z ^ (k / 2 + ζ) := by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg hz.1.le _)]
    have hsplit : z ^ (k / 2 + ζ) = z ^ (k / 2 + 1) * z ^ (ζ - 1) := by
      rw [← Real.rpow_add hz.1]
      congr 1
      ring
    rw [hsplit] at hcz
    have hzpow : 0 < z ^ (k / 2 + 1) := Real.rpow_pos_of_pos hz.1 _
    have hmul : c * z ^ (k / 2 + 1) ≤ (C * z ^ (ζ - 1)) * z ^ (k / 2 + 1) := by linarith
    exact le_of_mul_le_mul_right hmul hzpow
  have htend : Tendsto (fun z : ℝ ↦ C * z ^ (ζ - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun z : ℝ ↦ C * z ^ (ζ - 1)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 (ζ - 1) (Or.inr (by linarith)))
    have hval : C * (0 : ℝ) ^ (ζ - 1) = 0 := by
      rw [Real.zero_rpow (by linarith : ζ - 1 ≠ 0), mul_zero]
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    rwa [hval] at ht
  have hc_le : c ≤ 0 := ge_of_tendsto htend hev
  linarith

/-- For $k \ge 4$, the $\chi^2_k$ distribution fails the CLT near-zero CDF rate condition
$\zeta > d / 2$ (where $d = k / 2$). -/
theorem not_exists_hasScaledCdfRate_chiSquaredPDFReal {k : ℝ} (hk : 4 ≤ k) :
    ¬ ∃ ζ : ℝ, (k / 2) / 2 < ζ ∧
      HasScaledCdfRate (TauCeti.Probability.chiSquaredPDFReal k) (k / 2) (chiSqScale k) ζ := by
  rintro ⟨ζ, hζ, hrate⟩
  exact not_hasScaledCdfRate_chiSquaredPDFReal_of_one_lt (by linarith) (by linarith) hrate

/-- Every non-negative $r$-th absolute moment is finite under the $\chi^2_k$ ($k > 0$) edge-cost
measure. -/
theorem integrable_rpow_costMeasure_chiSquaredPDFReal {k r : ℝ} (hk : 0 < k) (hr : 0 ≤ r) :
    Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure (TauCeti.Probability.chiSquaredPDFReal k)) := by
  rw [costMeasure_chiSquaredPDFReal_eq hk]
  have hint : Integrable (fun x : ℝ ↦ x ^ r) (TauCeti.Probability.chiSquaredMeasure k) :=
    (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hk r).mpr (by linarith)
  refine hint.congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hk] with x hx
  rw [abs_of_pos hx]

end Papers.arxiv_2510_22701
