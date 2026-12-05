module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Qi, Bolun Xu, "Locational Energy
   Storage Bid Bounds for Facilitating Social Welfare Convergence", arXiv:2502.18598 (v3),
   https://arxiv.org/abs/2502.18598, DOI: https://doi.org/10.1109/TEMPR.2025.3579671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18598.BidBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Density

/-!
# Errata Counterexamples and Repaired Inequalities

This module formalizes a genuine intended-domain counterexample refuting the reversed inequality
printed in Appendix A, eq. (14) (`\eqref{proof1}`) of Ning Qi and Bolun Xu, *Locational Energy
Storage Bid Bounds for Facilitating Social Welfare Convergence* (`arXiv:2502.18598v3`), together
with the sharp repaired probabilistic upper bound:

1. **Counterexample to Appendix A, eq. (14) (`counterexample_appendix1_eq15`)**: on a 2-bus,
   1-line, 1-generator, 1-storage, 1-period DC-OPF power network (`PowerNetwork`) with non-trivial
   PTDF (`1/2` and `-1/2`), strictly convex quadratic generation cost $C(g) = g^2 + 10 g$,
   continuous symmetric unimodal uniform shock law $\xi \sim \mathrm{Uniform}[-\sqrt{3}, \sqrt{3}]$
   with exact zero mean and unit variance ($\mathrm{Var}(\xi) = 1$), nodal netload
   $d_{1,0}(\omega) = 3 + \omega$ ($\mu = 3, \sigma = 1$), risk tolerance $\epsilon = 1/5 \in
   (1/6, 1/2]$, and exact $(1 - \epsilon)$-quantile
   $q = F^{-1}(1 - \epsilon) = \frac{3}{5}\sqrt{3}$ attaining
   $\mathbb{P}(d_{1,0} \le \mu + q\sigma) = 4/5 = 1 - \epsilon$, both the CED schedule/duals and
   every supported OED realization are primal-feasible and KKT-stationary with nonnegative duals,
   yet $\mathbb{P}(\mathrm{LMP}_{m,t} \ge \widehat{\mathrm{LMP}}_{m,t}) = 1/5 < 4/5 = 1 - \epsilon$.
2. **Repaired inequality (`repaired_appendix1_eq15`, `witness_repaired_appendix1_eq15`)**: with the
   inequality direction reversed to $\mathrm{LMP}_{m,t} \le \widehat{\mathrm{LMP}}_{m,t}$,
   convexity of marginal generator cost and $(1 - \epsilon)$-quantile netload dominance imply
   $\mathbb{P}(\mathrm{LMP}_{m,t} \le \widehat{\mathrm{LMP}}_{m,t}) \ge 1 - \epsilon$, which holds
   sharply with equality ($4/5 = 1 - \epsilon$) on the exact same continuous uniform network.

## Main declarations

- `counterexample_appendix1_eq15`: disproof of the reversed probabilistic LMP inequality under all
  standing network, convexity, moment, quantile-coverage, primal-feasibility, and KKT conditions.
- `repaired_appendix1_eq15`: sharp repaired probabilistic LMP upper bound from convex marginal
  cost and quantile netload dominance.
- `witness_repaired_appendix1_eq15`: sharp verification of the repaired inequality with exact
  probability $1 - \epsilon = 4/5$ on the continuous symmetric unimodal witness network.

## Source correspondence

- `CCOP.tex` (`arXiv:2502.18598v3`, Appendix A, eq. (14), `\eqref{proof1}`).
-/

public section

namespace Papers.arxiv_2502_18598

open MeasureTheory ProbabilityTheory Set

/-- Concrete 2-bus, 1-line, 1-generator, 1-storage DC-OPF power network with strictly convex
quadratic generator cost $C(g) = g^2 + 10 g$ and non-trivial PTDF (`1/2` and `-1/2`). -/
private noncomputable def errataNetwork : PowerNetwork (Fin 1) (Fin 1) (Fin 2) (Fin 1) where
  cost _ g := g ^ 2 + 10 * g
  genNode _ := 0
  gMin _ := 0
  gMax _ := 10
  rampDown _ := 10
  rampUp _ := 10
  gInit _ := 3
  reserveRatio := 1 / 10
  ptdf _ n := if n = 0 then 1 / 2 else -(1 / 2)
  fMax _ := 10
  storageNode _ := 0
  degCost _ := 1
  pMax _ := 2
  eMin _ := 0
  eMax _ := 10
  η _ := 1 / 2
  eInit _ := 0

/-- Continuous symmetric unimodal uniform density on $[-\sqrt{3}, \sqrt{3}]$ with mean $0$ and
exact variance $1$. -/
private noncomputable def errataDensity : ℝ → ℝ :=
  (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator fun _ ↦ 1 / (2 * Real.sqrt 3)

private noncomputable def errataMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (errataDensity x)

private lemma errataDensity_nonneg (x : ℝ) : 0 ≤ errataDensity x :=
  indicator_nonneg (fun _ _ ↦ by positivity) x

private lemma errataDensity_measurable : Measurable errataDensity :=
  measurable_const.indicator measurableSet_Icc

private lemma errataDensity_integrable : Integrable errataDensity volume :=
  (integrableOn_const (C := 1 / (2 * Real.sqrt 3)) (by simp)).integrable_indicator
    measurableSet_Icc

private lemma errataDensity_integral_eq_one : ∫ x, errataDensity x = 1 := by
  have ha : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [errataDensity, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  field_simp [ha.ne']
  norm_num

private instance instIsProbabilityMeasureErrataMeasure :
    IsProbabilityMeasure errataMeasure where
  measure_univ := by
    rw [errataMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal errataDensity_integrable
        (Filter.Eventually.of_forall errataDensity_nonneg),
      errataDensity_integral_eq_one, ENNReal.ofReal_one]

private lemma errataDensity_isUnimodalAt_zero : IsUnimodalAt errataDensity 0 := by
  rw [isUnimodalAt_iff]
  have ha : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · by_cases hx_mem : x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)
    · have hy_mem : y ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) :=
        ⟨hx_mem.1.trans hxy, (mem_Iic.mp hy).trans ha.le⟩
      simp [errataDensity, hx_mem, hy_mem]
    · have hx0 : errataDensity x = 0 := by simp [errataDensity, hx_mem]
      rw [hx0]
      exact errataDensity_nonneg y
  · by_cases hy_mem : y ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)
    · have hx_mem : x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) :=
        ⟨(neg_nonpos.mpr ha.le).trans (mem_Ici.mp hx), hxy.trans hy_mem.2⟩
      simp [errataDensity, hx_mem, hy_mem]
    · have hy0 : errataDensity y = 0 := by simp [errataDensity, hy_mem]
      rw [hy0]
      exact errataDensity_nonneg x

private lemma errataDensity_even : Function.Even errataDensity := by
  intro x
  have hmem : -x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) ↔ x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases hx : x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)
  · simp [errataDensity, hx, hmem.mpr hx]
  · have hnx : -x ∉ Icc (-Real.sqrt 3) (Real.sqrt 3) := fun h ↦ hx (hmem.mp h)
    simp [errataDensity, hx, hnx]

private lemma errataMeasure_memLp_two : MemLp id 2 errataMeasure := by
  let a := Real.sqrt 3
  let c := 1 / (2 * a)
  have hsq_Ioc : IntegrableOn (fun x : ℝ ↦ x ^ 2) (Ioc (-a) a) volume :=
    ((continuous_pow 2).intervalIntegrable (-a) a).1
  have hsq_int : Integrable (fun x ↦ x ^ 2 * errataDensity x) volume := by
    have heq : (fun x ↦ x ^ 2 * errataDensity x) =
        (Icc (-a) a).indicator (fun x ↦ x ^ 2 * c) := by
      ext x; by_cases hx : x ∈ Icc (-a) a <;> simp [errataDensity, a, c, hx]
    rw [heq]
    have hsq_Icc : IntegrableOn (fun x ↦ x ^ 2 * c) (Icc (-a) a) volume :=
      (hsq_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm).mul_const c
    exact hsq_Icc.integrable_indicator measurableSet_Icc
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id, errataMeasure,
    TauCeti.Probability.integrable_withDensity_ofReal_iff errataDensity_measurable.aemeasurable
      (Filter.Eventually.of_forall errataDensity_nonneg)]
  simpa only [id_eq, smul_eq_mul, mul_comm] using hsq_int

private lemma errataMeasure_mean_zero : ∫ x, x ∂errataMeasure = 0 := by
  rw [errataMeasure, TauCeti.Probability.integral_withDensity_ofReal
    errataDensity_measurable.aemeasurable (Filter.Eventually.of_forall errataDensity_nonneg)]
  exact MeasureTheory.integral_eq_zero_of_odd fun x ↦ by
    simp only [smul_eq_mul, errataDensity_even x]; ring

private lemma errataMeasure_variance_one : variance id errataMeasure = 1 := by
  let a := Real.sqrt 3
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have ha_sq : a ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let c := 1 / (2 * a)
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq, errataMeasure_mean_zero, sub_zero]
  rw [errataMeasure, TauCeti.Probability.integral_withDensity_ofReal
    errataDensity_measurable.aemeasurable (Filter.Eventually.of_forall errataDensity_nonneg)]
  have heq : (fun x ↦ errataDensity x • x ^ 2) =
      (Icc (-a) a).indicator (fun x ↦ x ^ 2 * c) := by
    ext x; by_cases hx : x ∈ Icc (-a) a <;> simp [errataDensity, a, c, hx, smul_eq_mul, mul_comm]
  have hIoc : ∫ x in Ioc (-a) a, x ^ 2 = (a ^ 3 - (-a) ^ 3) / 3 := by
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have hderiv : ∀ x ∈ uIcc (-a) a, HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := fun x _ ↦ by
      simpa using (hasDerivAt_pow 3 x).div_const (3 : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_pow 2).intervalIntegrable (-a) a)]
    ring
  rw [heq, integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    integral_mul_const, hIoc]
  have ha3 : a ^ 3 = 3 * a := by calc a ^ 3 = a ^ 2 * a := by ring
    _ = 3 * a := by rw [ha_sq]
  have hneg3 : (-a) ^ 3 = -(3 * a) := by linarith [show (-a) ^ 3 = -(a ^ 3) by ring]
  rw [ha3, hneg3]
  dsimp [c]
  field_simp [ha_pos.ne']
  norm_num

private def errataMean : Fin 2 → Fin 1 → ℝ := fun n _ ↦ if n = 0 then 0 else 3

private def errataStd : Fin 2 → Fin 1 → ℝ := fun n _ ↦ if n = 0 then 0 else 1

private def errataDemand (ω : ℝ) (n : Fin 2) (t : Fin 1) : ℝ :=
  errataMean n t + errataStd n t * ω

private noncomputable def errataEps : ℝ := 1 / 5

private noncomputable def errataInvCdf (u : ℝ) : ℝ :=
  symmetricUnimodalQuantileBound (1 - u)

private noncomputable def errataQuantile : ℝ := errataInvCdf (1 - errataEps)

private lemma errataQuantile_eq : errataQuantile = (3 / 5) * Real.sqrt 3 := by
  simp only [errataQuantile, errataInvCdf, sub_sub_cancel]
  rw [symmetricUnimodalQuantileBound_of_sixth_lt_of_le_half
    (by norm_num [errataEps]) (by norm_num [errataEps])]
  norm_num [errataEps]
  ring

private lemma errataMeasure_real_support :
    errataMeasure.real (Icc (-Real.sqrt 3) (Real.sqrt 3)) = 1 := by
  rw [errataMeasure, measureReal_def, withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal errataDensity_integrable.integrableOn
      (Filter.Eventually.of_forall errataDensity_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg errataDensity_nonneg),
    ← integral_indicator measurableSet_Icc]
  have hInd : (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator errataDensity = errataDensity := by
    ext x; by_cases hx : x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) <;> simp [errataDensity, hx]
  rw [hInd, errataDensity_integral_eq_one]

private lemma errataMeasure_real_Iic_quantile :
    errataMeasure.real (Iic errataQuantile) = 4 / 5 := by
  let a := Real.sqrt 3
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have hq : errataQuantile = (3 / 5) * a := errataQuantile_eq
  have hq_ge : -a ≤ errataQuantile := by rw [hq]; linarith
  have hq_le : errataQuantile ≤ a := by rw [hq]; linarith
  rw [errataMeasure, measureReal_def, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal errataDensity_integrable.integrableOn
      (Filter.Eventually.of_forall errataDensity_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg errataDensity_nonneg),
    ← integral_indicator measurableSet_Iic]
  have hInd : (Iic errataQuantile).indicator errataDensity =
      (Icc (-a) errataQuantile).indicator (fun _ ↦ 1 / (2 * a)) := by
    ext x
    by_cases hxt : x ≤ errataQuantile
    · by_cases hxa : -a ≤ x
      · have h1 : x ∈ Icc (-a) a := ⟨hxa, hxt.trans hq_le⟩
        have h2 : x ∈ Icc (-a) errataQuantile := ⟨hxa, hxt⟩
        simp [errataDensity, a, hxt, h1, h2]
      · have h1 : x ∉ Icc (-a) a := fun h ↦ hxa h.1
        have h2 : x ∉ Icc (-a) errataQuantile := fun h ↦ hxa h.1
        simp [errataDensity, a, hxt, h1, h2]
    · have h2 : x ∉ Icc (-a) errataQuantile := fun h ↦ hxt h.2
      simp [hxt, h2]
  rw [hInd, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le hq_ge, smul_eq_mul, hq]
  field_simp [ha_pos.ne']
  ring

private lemma errataMeasure_real_Ici_quantile :
    errataMeasure.real (Ici errataQuantile) = 1 / 5 := by
  let a := Real.sqrt 3
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have hq : errataQuantile = (3 / 5) * a := errataQuantile_eq
  have hq_ge : -a ≤ errataQuantile := by rw [hq]; linarith
  have hq_le : errataQuantile ≤ a := by rw [hq]; linarith
  rw [errataMeasure, measureReal_def, withDensity_apply _ measurableSet_Ici,
    ← ofReal_integral_eq_lintegral_ofReal errataDensity_integrable.integrableOn
      (Filter.Eventually.of_forall errataDensity_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg errataDensity_nonneg),
    ← integral_indicator measurableSet_Ici]
  have hInd : (Ici errataQuantile).indicator errataDensity =
      (Icc errataQuantile a).indicator (fun _ ↦ 1 / (2 * a)) := by
    ext x
    by_cases hxt : errataQuantile ≤ x
    · by_cases hxa : x ≤ a
      · have h1 : x ∈ Icc (-a) a := ⟨hq_ge.trans hxt, hxa⟩
        have h2 : x ∈ Icc errataQuantile a := ⟨hxt, hxa⟩
        simp [errataDensity, a, mem_Ici.mpr hxt, h1, h2]
      · have h1 : x ∉ Icc (-a) a := fun h ↦ hxa h.2
        have h2 : x ∉ Icc errataQuantile a := fun h ↦ hxa h.2
        simp [errataDensity, a, mem_Ici.mpr hxt, h1, h2]
    · have h1 : x ∉ Ici errataQuantile := hxt
      have h2 : x ∉ Icc errataQuantile a := fun h ↦ hxt h.1
      simp [h1, h2]
  rw [hInd, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le hq_le, smul_eq_mul, hq]
  field_simp [ha_pos.ne']
  ring

private def errataScheduleOfDemand (dVal : ℝ) : OEDSchedule (Fin 1) (Fin 1) 1 where
  g _ _ := dVal
  r _ _ := 1
  p _ _ := 0
  b _ _ := 0
  e _ _ := 0

private noncomputable def errataDualsOfDemand (dVal : ℝ) :
    CEDDuals (Fin 1) (Fin 1) (Fin 2) (Fin 1) 1 where
  lam _ := 2 * dVal + 10
  omegaUnder _ _ := 0
  omegaOver _ _ := 0
  nuUnder _ _ := 0
  nuOver _ _ := 0
  kappaUnder _ _ := 0
  kappaOver _ _ := 0
  alphaUnder _ _ := (6 * dVal + 35) / 4
  alphaOver _ _ := 0
  betaUnder _ _ := 0
  betaOver _ _ := 0
  iotaUnder _ _ := (2 * dVal + 9) / 4
  iotaOver _ _ := 0
  theta _ _ := (2 * dVal + 9) / 4

private lemma deriv_errataCost (g : ℝ) : deriv (errataNetwork.cost 0) g = 2 * g + 10 := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * g) g := by simpa using hasDerivAt_pow 2 g
  have h2 : HasDerivAt (fun x : ℝ ↦ 10 * x) 10 g := by
    simpa using (hasDerivAt_id g).const_mul (10 : ℝ)
  exact (h1.add h2).deriv

private lemma errataDuals_isNonneg {dVal : ℝ} (hd : 0 ≤ dVal) :
    (errataDualsOfDemand dVal).IsDualNonneg where
  lam_nonneg _ := by dsimp [errataDualsOfDemand]; linarith
  omegaUnder_nonneg _ _ := by norm_num [errataDualsOfDemand]
  omegaOver_nonneg _ _ := by norm_num [errataDualsOfDemand]
  nuUnder_nonneg _ _ := by norm_num [errataDualsOfDemand]
  nuOver_nonneg _ _ := by norm_num [errataDualsOfDemand]
  kappaUnder_nonneg _ _ := by norm_num [errataDualsOfDemand]
  kappaOver_nonneg _ _ := by norm_num [errataDualsOfDemand]
  alphaUnder_nonneg _ _ := by dsimp [errataDualsOfDemand]; linarith
  alphaOver_nonneg _ _ := by norm_num [errataDualsOfDemand]
  betaUnder_nonneg _ _ := by norm_num [errataDualsOfDemand]
  betaOver_nonneg _ _ := by norm_num [errataDualsOfDemand]
  iotaUnder_nonneg _ _ := by dsimp [errataDualsOfDemand]; linarith
  iotaOver_nonneg _ _ := by norm_num [errataDualsOfDemand]

private lemma errataDuals_isKKTStationary (dVal : ℝ) :
    IsKKTStationary errataNetwork (errataScheduleOfDemand dVal) (errataDualsOfDemand dVal) where
  genStationarity i t := by
    fin_cases i; fin_cases t
    simp only [Fin.zero_eta]
    rw [deriv_errataCost]
    simp [errataNetwork, errataScheduleOfDemand, errataDualsOfDemand]
  chargeStationarity s t := by
    fin_cases s; fin_cases t
    simp only [Fin.zero_eta, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    dsimp [errataNetwork, errataDualsOfDemand]
    ring
  dischargeStationarity s t := by
    fin_cases s; fin_cases t
    simp only [Fin.zero_eta, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    dsimp [errataNetwork, errataDualsOfDemand]
    ring
  socStationarity s t := by
    fin_cases s; fin_cases t
    simp [nextTheta_def, errataDualsOfDemand]

private lemma errataSchedule_isOEDFeasible {ω : ℝ}
    (hω : ω ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)) :
    IsOEDFeasible errataNetwork (errataDemand ω) (errataScheduleOfDemand (3 + ω)) := by
  have h3hi : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h3lo : -2 ≤ -Real.sqrt 3 := by linarith
  have hlo : 1 ≤ 3 + ω := by linarith [hω.1]
  have hhi : 3 + ω ≤ 5 := by linarith [hω.2]
  refine ⟨fun t ↦ ?_, fun l t ↦ ?_, fun i t ↦ ?_, fun t ↦ ?_, fun i t ↦ ?_,
    fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_⟩
  · fin_cases t
    simp only [isPowerBalancedAt_iff, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    dsimp [errataDemand, errataMean, errataStd, errataScheduleOfDemand]
    ring
  · fin_cases l; fin_cases t
    simp only [isLineFlowFeasibleAt_iff, nodalInjection_apply, Set.indicator, Fin.sum_univ_two,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, abs_le]
    dsimp [errataNetwork, errataDemand, errataMean, errataStd, errataScheduleOfDemand]
    constructor <;> linarith
  · fin_cases i; fin_cases t
    simp only [isGenWithinBoundsAt_iff]
    dsimp [errataNetwork, errataScheduleOfDemand]
    constructor <;> linarith
  · fin_cases t
    simp only [isReserveAdequateAt_iff, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    dsimp [errataNetwork, errataDemand, errataMean, errataStd, errataScheduleOfDemand]
    linarith
  · fin_cases i; fin_cases t
    simp only [isGenRampFeasibleAt_iff, prevGen_def]
    dsimp [errataNetwork, errataScheduleOfDemand]
    constructor <;> linarith
  · fin_cases s; fin_cases t
    simp [isStoragePowerFeasibleAt_iff, errataNetwork, errataScheduleOfDemand]
  · fin_cases s; fin_cases t
    simp [isComplementaryAt_iff, errataScheduleOfDemand]
  · fin_cases s; fin_cases t
    simp [isSoCWithinBoundsAt_iff, errataNetwork, errataScheduleOfDemand]
  · fin_cases s; fin_cases t
    simp [isSoCBalancedAt_iff, prevSoC_def, errataNetwork, errataScheduleOfDemand]

private lemma errataScheduleCED_isReformulatedFeasible :
    IsCEDReformulatedFeasible errataNetwork errataMean errataStd errataInvCdf errataEps
      (errataScheduleOfDemand (3 + errataQuantile)) := by
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3hi : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hq0 : 0 ≤ errataInvCdf (1 - errataEps) := by
    change 0 ≤ errataQuantile; rw [errataQuantile_eq]; positivity
  have hq2 : errataInvCdf (1 - errataEps) ≤ 2 := by
    change errataQuantile ≤ 2; rw [errataQuantile_eq]; linarith
  refine ⟨fun t ↦ ?_, fun l t ↦ ?_, fun i t ↦ ?_, fun t ↦ ?_, fun i t ↦ ?_,
    fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_⟩
  · fin_cases t
    simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    dsimp [errataMean, errataStd, errataScheduleOfDemand, errataQuantile]
    linarith
  · fin_cases l; fin_cases t
    simp only [nodalInjection_apply, Set.indicator, Fin.sum_univ_two, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    dsimp [errataNetwork, errataMean, errataStd, errataScheduleOfDemand, errataQuantile]
    constructor <;> linarith
  · fin_cases i; fin_cases t
    simp only [isGenWithinBoundsAt_iff]
    dsimp [errataNetwork, errataScheduleOfDemand, errataQuantile]
    constructor <;> linarith
  · fin_cases t
    simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    dsimp [errataNetwork, errataMean, errataStd, errataScheduleOfDemand, errataQuantile]
    linarith
  · fin_cases i; fin_cases t
    simp only [isGenRampFeasibleAt_iff, prevGen_def]
    dsimp [errataNetwork, errataScheduleOfDemand, errataQuantile]
    constructor <;> linarith
  · fin_cases s; fin_cases t
    simp [isStoragePowerFeasibleAt_iff, errataNetwork, errataScheduleOfDemand]
  · fin_cases s; fin_cases t
    simp [isComplementaryAt_iff, errataScheduleOfDemand]
  · fin_cases s; fin_cases t
    simp [isSoCWithinBoundsAt_iff, errataNetwork, errataScheduleOfDemand]
  · fin_cases s; fin_cases t
    simp [isSoCBalancedAt_iff, prevSoC_def, errataNetwork, errataScheduleOfDemand]

private lemma errataScheduleCED_isCEDFeasible :
    IsCEDFeasible errataMeasure errataNetwork errataDemand errataEps
      (errataScheduleOfDemand (3 + errataQuantile)) := by
  have hRef := errataScheduleCED_isReformulatedFeasible
  have h3hi : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hq0 : 0 ≤ errataQuantile := by
    rw [errataQuantile_eq]; exact mul_nonneg (by norm_num) (Real.sqrt_nonneg 3)
  have hq2 : errataQuantile ≤ 2 := by rw [errataQuantile_eq]; linarith
  have hEps : (1 : ℝ) - errataEps = 4 / 5 := by norm_num [errataEps]
  refine ⟨fun t ↦ ?_, fun l t ↦ ?_, hRef.genBounds, fun t ↦ ?_, hRef.genRamp,
    hRef.storagePower, hRef.complementarity, hRef.socBounds, hRef.socDynamics⟩
  · fin_cases t
    rw [isChancePowerBalancedAt_iff, hEps]
    have hSub : Iic errataQuantile ⊆ {ω : ℝ | ∑ n : Fin 2, errataDemand ω n 0 ≤
        (∑ i : Fin 1, (errataScheduleOfDemand (3 + errataQuantile)).g i 0) +
          ∑ s : Fin 1, ((errataScheduleOfDemand (3 + errataQuantile)).p s 0 -
            (errataScheduleOfDemand (3 + errataQuantile)).b s 0)} := by
      intro ω hω
      simp only [mem_ofPred_eq, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      dsimp [errataDemand, errataMean, errataStd, errataScheduleOfDemand]
      linarith [mem_Iic.mp hω]
    have hGe := measureReal_mono hSub (measure_ne_top errataMeasure _)
    rwa [errataMeasure_real_Iic_quantile] at hGe
  · fin_cases l; fin_cases t
    rw [isChanceLineFlowFeasibleAt_iff, hEps]
    have hSub : Icc (-Real.sqrt 3) (Real.sqrt 3) ⊆ {ω : ℝ |
        |∑ n : Fin 2, errataNetwork.ptdf 0 n *
          nodalInjection errataNetwork (errataDemand ω)
            (errataScheduleOfDemand (3 + errataQuantile)).g
            (errataScheduleOfDemand (3 + errataQuantile)).p
            (errataScheduleOfDemand (3 + errataQuantile)).b n 0| ≤
        errataNetwork.fMax 0} := by
      intro ω hω
      simp only [mem_ofPred_eq, nodalInjection_apply, Set.indicator, Fin.sum_univ_two,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, abs_le]
      dsimp [errataNetwork, errataDemand, errataMean, errataStd, errataScheduleOfDemand]
      constructor <;> linarith [hω.1, hω.2]
    have hGe := measureReal_mono hSub (measure_ne_top errataMeasure _)
    rw [errataMeasure_real_support] at hGe
    exact (by norm_num : (4 : ℝ) / 5 ≤ 1).trans hGe
  · fin_cases t
    rw [isChanceReserveAdequateAt_iff, hEps]
    have hSub : Icc (-Real.sqrt 3) (Real.sqrt 3) ⊆ {ω : ℝ |
        errataNetwork.reserveRatio * ∑ n : Fin 2, errataDemand ω n 0 ≤
          ∑ i : Fin 1, (errataScheduleOfDemand (3 + errataQuantile)).r i 0} := by
      intro ω hω
      simp only [mem_ofPred_eq, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      dsimp [errataNetwork, errataDemand, errataMean, errataStd, errataScheduleOfDemand]
      linarith [hω.2]
    have hGe := measureReal_mono hSub (measure_ne_top errataMeasure _)
    rw [errataMeasure_real_support] at hGe
    exact (by norm_num : (4 : ℝ) / 5 ≤ 1).trans hGe

private lemma errata_riskAwareLmp_eq (dVal : ℝ) :
    riskAwareLmp errataNetwork (errataDualsOfDemand dVal) 0 0 = 2 * dVal + 10 := by
  simp [riskAwareLmp_apply, errataDualsOfDemand]

private lemma errata_lmp_eq (dVal : ℝ) :
    lmp errataNetwork (errataDualsOfDemand dVal).toOEDDuals 0 0 = 2 * dVal + 10 := by
  rw [lmp_toOEDDuals, errata_riskAwareLmp_eq]

/-- **Counterexample refuting Appendix A, eq. (14) (`\eqref{proof1}`)**: on a 2-bus, 1-line,
1-generator, 1-storage, 1-period DC-OPF network (`PowerNetwork`) with non-trivial PTDF, strictly
convex quadratic cost $C(g) = g^2 + 10 g$, continuous symmetric unimodal shock density $g$ on
`ℝ` ($\mathrm{Uniform}[-\sqrt{3}, \sqrt{3}]$) with exact mean $0$ and exact variance $1$,
uncertain netload $d_{1,0}(\omega) = 3 + \omega$ ($\mu_{1,0} = 3$, $\sigma_{1,0} = 1$), risk
tolerance $\epsilon = 1/5 \in (0, 1)$, and exact $(1 - \epsilon)$-quantile
$q = \mathrm{symmetricUnimodalQuantileBound}(\epsilon) = \frac{3}{5}\sqrt{3}$ attaining
$\mathbb{P}(d_{1,0} \le \mu_{1,0} + q \sigma_{1,0}) = 4/5 = 1 - \epsilon$, both the CED solution
and every supported OED realization are primal-feasible and KKT-stationary with nonnegative duals,
yet $\mathbb{P}(\mathrm{LMP}_{m,t} \ge \widehat{\mathrm{LMP}}_{m,t}) = 1/5 < 4/5 = 1 - \epsilon$. -/
theorem counterexample_appendix1_eq15 :
    ∃ (net : PowerNetwork (Fin 1) (Fin 1) (Fin 2) (Fin 1))
      (g : ℝ → ℝ)
      (d : ℝ → Fin 2 → Fin 1 → ℝ)
      (μ σ : Fin 2 → Fin 1 → ℝ)
      (invCdf : ℝ → ℝ)
      (ε : ℝ)
      (schedOED : ℝ → OEDSchedule (Fin 1) (Fin 1) 1)
      (dualsOED : ℝ → CEDDuals (Fin 1) (Fin 1) (Fin 2) (Fin 1) 1)
      (schedCED : OEDSchedule (Fin 1) (Fin 1) 1)
      (dualsCED : CEDDuals (Fin 1) (Fin 1) (Fin 2) (Fin 1) 1),
      let P := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
      IsProbabilityMeasure P ∧
      IsUnimodalAt g 0 ∧
      Function.Even g ∧
      MemLp id 2 P ∧
      (∫ x, x ∂P = 0) ∧
      variance id P = 1 ∧
      0 < ε ∧ ε < 1 ∧
      net.ptdf 0 0 ≠ net.ptdf 0 1 ∧
      (∀ x y : ℝ, x ≠ y → ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 →
        net.cost 0 (α * x + β * y) < α * net.cost 0 x + β * net.cost 0 y) ∧
      (∀ ω n t, d ω n t = μ n t + σ n t * ω) ∧
      σ 1 0 = Real.sqrt (variance id P) ∧
      invCdf (1 - ε) = symmetricUnimodalQuantileBound ε ∧
      P.real {ω | d ω 1 0 ≤ μ 1 0 + invCdf (1 - ε) * σ 1 0} = 1 - ε ∧
      P.real (Icc (-Real.sqrt 3) (Real.sqrt 3)) = 1 ∧
      (∀ ω ∈ Icc (-Real.sqrt 3) (Real.sqrt 3),
        IsOEDFeasible net (d ω) (schedOED ω) ∧
        (dualsOED ω).IsDualNonneg ∧
        IsKKTStationary net (schedOED ω) (dualsOED ω)) ∧
      IsCEDReformulatedFeasible net μ σ invCdf ε schedCED ∧
      IsCEDFeasible P net d ε schedCED ∧
      dualsCED.IsDualNonneg ∧
      IsKKTStationary net schedCED dualsCED ∧
      P.real {ω | riskAwareLmp net dualsCED (net.storageNode 0) 0 ≤
        lmp net (dualsOED ω).toOEDDuals (net.storageNode 0) 0} < 1 - ε := by
  have h3hi : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h3lo : -2 ≤ -Real.sqrt 3 := by linarith
  have hq0 : 0 ≤ errataQuantile := by
    rw [errataQuantile_eq]; exact mul_nonneg (by norm_num) (Real.sqrt_nonneg 3)
  refine ⟨errataNetwork, errataDensity, errataDemand, errataMean, errataStd, errataInvCdf,
    errataEps, fun ω ↦ errataScheduleOfDemand (3 + ω), fun ω ↦ errataDualsOfDemand (3 + ω),
    errataScheduleOfDemand (3 + errataQuantile), errataDualsOfDemand (3 + errataQuantile),
    instIsProbabilityMeasureErrataMeasure, errataDensity_isUnimodalAt_zero, errataDensity_even,
    errataMeasure_memLp_two, errataMeasure_mean_zero, errataMeasure_variance_one,
    by norm_num [errataEps], by norm_num [errataEps], by norm_num [errataNetwork],
    ?_, fun _ _ _ ↦ rfl, ?_, ?_, ?_, errataMeasure_real_support, ?_,
    errataScheduleCED_isReformulatedFeasible, errataScheduleCED_isCEDFeasible,
    errataDuals_isNonneg (by linarith), errataDuals_isKKTStationary _, ?_⟩
  · intro x y hxy α β hα hβ hSum
    have hSq : 0 < α * β * (x - y) ^ 2 :=
      mul_pos (mul_pos hα hβ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    obtain rfl : β = 1 - α := by linarith
    dsimp [errataNetwork]
    have hId : α * (x ^ 2 + 10 * x) + (1 - α) * (y ^ 2 + 10 * y) -
        ((α * x + (1 - α) * y) ^ 2 + 10 * (α * x + (1 - α) * y)) =
        α * (1 - α) * (x - y) ^ 2 := by ring
    linarith
  · change errataStd 1 0 = Real.sqrt (variance id errataMeasure)
    rw [errataMeasure_variance_one, Real.sqrt_one]; rfl
  · simp [errataInvCdf]
  · have hSet : {ω : ℝ | errataDemand ω 1 0 ≤
        errataMean 1 0 + errataInvCdf (1 - errataEps) * errataStd 1 0} = Iic errataQuantile := by
      ext ω
      simp only [mem_ofPred_eq, mem_Iic]
      dsimp [errataDemand, errataMean, errataStd, errataQuantile]
      constructor <;> intro h <;> linarith
    change errataMeasure.real _ = 1 - errataEps
    rw [hSet, errataMeasure_real_Iic_quantile]
    norm_num [errataEps]
  · intro ω hω
    exact ⟨errataSchedule_isOEDFeasible hω, errataDuals_isNonneg (by linarith [hω.1]),
      errataDuals_isKKTStationary (3 + ω)⟩
  · have hSet : {ω : ℝ |
        riskAwareLmp errataNetwork (errataDualsOfDemand (3 + errataQuantile))
          (errataNetwork.storageNode 0) 0 ≤
        lmp errataNetwork (errataDualsOfDemand (3 + ω)).toOEDDuals
          (errataNetwork.storageNode 0) 0} = Ici errataQuantile := by
      ext ω
      change riskAwareLmp errataNetwork (errataDualsOfDemand (3 + errataQuantile)) 0 0 ≤
          lmp errataNetwork (errataDualsOfDemand (3 + ω)).toOEDDuals 0 0 ↔ errataQuantile ≤ ω
      rw [errata_riskAwareLmp_eq, errata_lmp_eq]
      constructor <;> intro h <;> linarith
    change errataMeasure.real _ < 1 - errataEps
    rw [hSet, errataMeasure_real_Ici_quantile]
    norm_num [errataEps]

/-- Sharp repaired probabilistic LMP bound (see also `prob_lmpOED_le_riskAwareLmp` on full
`PowerNetwork` KKT solutions): when a marginal generator's cost function $C$ is differentiable and
convex on `ℝ`, congestion differential satisfies $c_{\mathrm{OED}}(\omega) \le c_{\mathrm{CED}}$
whenever total realized netload is bounded by the quantile netload $D(\omega) \le D^+$, and
$\mathbb{P}(D(\omega) \le D^+) \ge 1 - \epsilon$, the realized LMP is bounded above by the
risk-aware LMP with probability at least $1 - \epsilon$:
$\mathbb{P}(\mathrm{LMP}(\omega) \le \widehat{\mathrm{LMP}}) \ge 1 - \epsilon$. -/
theorem repaired_appendix1_eq15 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    {C : ℝ → ℝ} (hConv : ConvexOn ℝ univ C) (hDiff : Differentiable ℝ C)
    {D : Ω → ℝ} {DPlus gOffset : ℝ} {cOED : Ω → ℝ} {cCED ε : ℝ}
    (hQuantile : 1 - ε ≤ P.real {ω | D ω ≤ DPlus})
    (hCong : ∀ ω, D ω ≤ DPlus → cOED ω ≤ cCED) :
    1 - ε ≤ P.real {ω | deriv C (gOffset + D ω) + cOED ω ≤ deriv C (gOffset + DPlus) + cCED} := by
  refine hQuantile.trans (measureReal_mono fun ω hω ↦ ?_)
  exact add_le_add (ConvexOn.monotoneOn_deriv hConv (fun x _ ↦ hDiff x)
    (mem_univ _) (mem_univ _) (add_le_add_right hω gOffset)) (hCong ω hω)

/-- Sharp verification of the repaired probabilistic LMP upper bound on the continuous symmetric
unimodal counterexample network: $\mathbb{P}(\mathrm{LMP}_{m,t}(\omega) \le
\widehat{\mathrm{LMP}}_{m,t}) = 4/5 = 1 - \epsilon$ holds with exact equality. -/
theorem witness_repaired_appendix1_eq15 :
    ∃ (net : PowerNetwork (Fin 1) (Fin 1) (Fin 2) (Fin 1))
      (g : ℝ → ℝ)
      (dualsOED : ℝ → CEDDuals (Fin 1) (Fin 1) (Fin 2) (Fin 1) 1)
      (dualsCED : CEDDuals (Fin 1) (Fin 1) (Fin 2) (Fin 1) 1)
      (ε : ℝ),
      let P := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
      IsProbabilityMeasure P ∧ IsUnimodalAt g 0 ∧ Function.Even g ∧
      0 < ε ∧ ε < 1 ∧
      P.real {ω | lmp net (dualsOED ω).toOEDDuals (net.storageNode 0) 0 ≤
        riskAwareLmp net dualsCED (net.storageNode 0) 0} = 1 - ε ∧
      1 - ε ≤ P.real {ω | lmp net (dualsOED ω).toOEDDuals (net.storageNode 0) 0 ≤
        riskAwareLmp net dualsCED (net.storageNode 0) 0} := by
  refine ⟨errataNetwork, errataDensity, fun ω ↦ errataDualsOfDemand (3 + ω),
    errataDualsOfDemand (3 + errataQuantile), errataEps,
    instIsProbabilityMeasureErrataMeasure, errataDensity_isUnimodalAt_zero, errataDensity_even,
    by norm_num [errataEps], by norm_num [errataEps], ?_, ?_⟩
  · have hSet : {ω : ℝ |
        lmp errataNetwork (errataDualsOfDemand (3 + ω)).toOEDDuals
          (errataNetwork.storageNode 0) 0 ≤
        riskAwareLmp errataNetwork (errataDualsOfDemand (3 + errataQuantile))
          (errataNetwork.storageNode 0) 0} = Iic errataQuantile := by
      ext ω
      change lmp errataNetwork (errataDualsOfDemand (3 + ω)).toOEDDuals 0 0 ≤
          riskAwareLmp errataNetwork (errataDualsOfDemand (3 + errataQuantile)) 0 0 ↔
        ω ≤ errataQuantile
      rw [errata_lmp_eq, errata_riskAwareLmp_eq]
      constructor <;> intro h <;> linarith
    change errataMeasure.real _ = 1 - errataEps
    rw [hSet, errataMeasure_real_Iic_quantile]
    norm_num [errataEps]
  · have hSet : {ω : ℝ |
        lmp errataNetwork (errataDualsOfDemand (3 + ω)).toOEDDuals
          (errataNetwork.storageNode 0) 0 ≤
        riskAwareLmp errataNetwork (errataDualsOfDemand (3 + errataQuantile))
          (errataNetwork.storageNode 0) 0} = Iic errataQuantile := by
      ext ω
      change lmp errataNetwork (errataDualsOfDemand (3 + ω)).toOEDDuals 0 0 ≤
          riskAwareLmp errataNetwork (errataDualsOfDemand (3 + errataQuantile)) 0 0 ↔
        ω ≤ errataQuantile
      rw [errata_lmp_eq, errata_riskAwareLmp_eq]
      constructor <;> intro h <;> linarith
    change 1 - errataEps ≤ errataMeasure.real _
    rw [hSet, errataMeasure_real_Iic_quantile]
    norm_num [errataEps]

end Papers.arxiv_2502_18598

end
