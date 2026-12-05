module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Maleki Almani, "Insights into
   Tail-Based and Order Statistics", arXiv:2511.04784, https://arxiv.org/abs/2511.04784.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.Probability.Distributions.OrderStatistic.Basic
public import TauCeti.Probability.Distributions.OrderStatistic.Joint
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Distributions and Joint Laws of Order Statistics

This file formalizes the finite-sample marginal and joint laws of order statistics for
independent and identically distributed real random variables:

1. Marginal cumulative distribution function (via the regularized incomplete beta function and
   binomial tail sum) and Lebesgue probability density function of a single order statistic.
2. Joint Lebesgue probability density function of any strictly increasing subtuple of order
   statistics, and its specialization to the full sorted sample.
3. Closed-form binomial-sum identities for the shifted incomplete beta integral on an arbitrary
   interval.

## Main declarations

- `Papers.«arxiv-2511.04784».singleOrderStatisticPDF`,
  `Papers.«arxiv-2511.04784».cdf_orderStatistic_iid_eq_regularizedIncompleteBeta`,
  `Papers.«arxiv-2511.04784».cdf_orderStatistic_iid_eq_sum`,
  `Papers.«arxiv-2511.04784».map_orderStatistic_iid_eq_withDensity`,
  `Papers.«arxiv-2511.04784».hasPDF_orderStatistic_iid`: marginal CDF and PDF of a single order
  statistic.
- `Papers.«arxiv-2511.04784».jointOrderStatGap`,
  `Papers.«arxiv-2511.04784».jointOrderStatRankStep`,
  `Papers.«arxiv-2511.04784».jointOrderStatisticPDF`,
  `Papers.«arxiv-2511.04784».fullOrderStatisticPDF`,
  `Papers.«arxiv-2511.04784».map_subtuple_orderStatistics_iid_eq_withDensity`,
  `Papers.«arxiv-2511.04784».map_orderStatistics_iid_eq_withDensity`: joint density formulas and
  pushforward theorems for subtuples and full tuples of order statistics.
- `Papers.«arxiv-2511.04784».shiftedIncompleteBeta`,
  `Papers.«arxiv-2511.04784».shiftedIncompleteBeta_eq_sum_Icc`,
  `Papers.«arxiv-2511.04784».shiftedIncompleteBeta_eq_sum_range`: shifted incomplete beta
  identities.

## Source correspondence

From `Ptail.tex` (`arXiv:2511.04784`, Section 2):
- `\eqref{eq:F}`, `\eqref{eq:f}` (Proposition 2.1):
  `cdf_orderStatistic_iid_eq_regularizedIncompleteBeta`, `cdf_orderStatistic_iid_eq_sum`,
  `singleOrderStatisticPDF`, `map_orderStatistic_iid_eq_withDensity`,
  `hasPDF_orderStatistic_iid`.
- `\label{thm: density}` (Theorem 2.2): `jointOrderStatisticPDF`,
  `map_subtuple_orderStatistics_iid_eq_withDensity`.
- `\label{cor: fnn}` (Corollary 2.3): `fullOrderStatisticPDF`,
  `jointOrderStatisticPDF_id_eq_fullOrderStatisticPDF`,
  `map_orderStatistics_iid_eq_withDensity`.
- `\label{lmm: Ibeta}` (Lemma 2.4): `shiftedIncompleteBeta`,
  `shiftedIncompleteBeta_eq_sum_Icc`, `shiftedIncompleteBeta_eq_sum_range`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2511_04784

/-! ### Section 2.1: Marginal CDF and PDF of a Single Order Statistic -/

/-- Marginal Lebesgue probability density function of the `k`-th order statistic (0-indexed,
corresponding to rank `i = k + 1` in 1-indexed notation) of `n` independent observations with
common density `f` and cumulative distribution function `F`:
`(f x / B(k + 1, n - k)) * F x ^ k * (1 - F x) ^ (n - 1 - k)`. -/
def singleOrderStatisticPDF (n : ℕ) (k : Fin n) (f F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f x / beta ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ))) * F x ^ (k : ℕ) * (1 - F x) ^ (n - 1 - (k : ℕ))

/-- Unfolding identity for `singleOrderStatisticPDF`. -/
theorem singleOrderStatisticPDF_def (n : ℕ) (k : Fin n) (f F : ℝ → ℝ) :
    singleOrderStatisticPDF n k f F = fun x ↦
      (f x / beta ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ))) * F x ^ (k : ℕ) *
        (1 - F x) ^ (n - 1 - (k : ℕ)) :=
  (rfl)

@[simp, grind =]
theorem singleOrderStatisticPDF_apply (n : ℕ) (k : Fin n) (f F : ℝ → ℝ) (x : ℝ) :
    singleOrderStatisticPDF n k f F x =
      (f x / beta ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ))) * F x ^ (k : ℕ) *
        (1 - F x) ^ (n - 1 - (k : ℕ)) :=
  (rfl)

section SingleOrderStatistic

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
  {X : Fin n → Ω → ℝ}

private lemma map_orderStatistic_iid_eq_map_pi (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) μ P) (k : Fin n) :
    P.map (fun ω ↦ orderStatistic k (fun j ↦ X j ω)) =
      (Measure.pi fun _ : Fin n ↦ μ).map (orderStatistic k) :=
  ((hasLaw_map (measurable_orderStatistic k).aemeasurable).comp (hindep.hasLaw_pi hlaw)).map_eq

/-- Marginal cumulative distribution function of the `k`-th order statistic (0-indexed) of `n`
independent and identically distributed real random variables, expressed via the regularized
incomplete beta function. -/
theorem cdf_orderStatistic_iid_eq_regularizedIncompleteBeta [IsProbabilityMeasure μ]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (k : Fin n) (x : ℝ) :
    cdf (P.map (fun ω ↦ orderStatistic k (fun j ↦ X j ω))) x =
      regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ)) (cdf μ x) := by
  rw [map_orderStatistic_iid_eq_map_pi hindep hlaw k,
    cdf_map_orderStatistic_pi_eq_regularizedIncompleteBeta]

/-- Marginal cumulative distribution function of the `k`-th order statistic (0-indexed) of `n`
independent and identically distributed real random variables, expressed as a binomial tail sum. -/
theorem cdf_orderStatistic_iid_eq_sum [IsProbabilityMeasure μ]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (k : Fin n) (x : ℝ) :
    cdf (P.map (fun ω ↦ orderStatistic k (fun j ↦ X j ω))) x =
      ∑ J ∈ Finset.Icc ((k : ℕ) + 1) n,
        (n.choose J : ℝ) * cdf μ x ^ J * (1 - cdf μ x) ^ (n - J) := by
  rw [map_orderStatistic_iid_eq_map_pi hindep hlaw k, cdf_map_orderStatistic_pi]

private lemma measurable_singleOrderStatisticPDF {f F : ℝ → ℝ} (n : ℕ) (k : Fin n)
    (hf : Measurable f) (hF : Measurable F) :
    Measurable (singleOrderStatisticPDF n k f F) := by
  rw [singleOrderStatisticPDF_def]
  fun_prop

/-- Pushforward law of the `k`-th order statistic of an independent and identically distributed
sample from an absolutely continuous real probability measure `μ` with nonnegative measurable
Lebesgue density `f`: its distribution is Lebesgue measure weighted by
`singleOrderStatisticPDF n k f (cdf μ)`. -/
theorem map_orderStatistic_iid_eq_withDensity [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (k : Fin n) :
    P.map (fun ω ↦ orderStatistic k (fun j ↦ X j ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (singleOrderStatisticPDF n k f (cdf μ) x)) := by
  have hnoAtoms : NullSingletonClass μ := by
    rw [hμ]
    infer_instance
  let α : ℝ := (k : ℝ) + 1
  let β : ℝ := (n : ℝ) - (k : ℝ)
  let g : ℝ → ℝ := fun u ↦
    (1 / beta α β) * u ^ (k : ℕ) * (1 - u) ^ (n - 1 - (k : ℕ))
  have hg_meas : Measurable g := by fun_prop
  have hpdf_eq : ∀ x, singleOrderStatisticPDF n k f (cdf μ) x = f x * g (cdf μ x) := by
    intro x
    simp only [singleOrderStatisticPDF_apply, g, α, β]
    ring
  rw [map_orderStatistic_iid_eq_map_pi hindep hlaw k,
    map_orderStatistic_pi_eq_map_betaMeasure_quantile]
  ext A hA
  let ψ : ℝ → ℝ≥0∞ := A.indicator fun y ↦ ENNReal.ofReal (g (cdf μ y))
  have hψ_meas : Measurable ψ :=
    ((hg_meas.comp (cdf μ).mono.measurable).ennreal_ofReal).indicator hA
  rw [Measure.map_apply μ.measurable_quantile hA, betaMeasure,
    withDensity_apply _ (μ.measurable_quantile hA), withDensity_apply _ hA]
  have hlhs : ∫⁻ u in μ.quantile ⁻¹' A, betaPDF α β u ∂volume =
      ∫⁻ u in Ioo (0 : ℝ) 1, ψ (μ.quantile u) ∂volume := by
    rw [← lintegral_indicator (μ.measurable_quantile hA), ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
      have hcdf_q : cdf μ (μ.quantile u) = u := μ.cdf_quantile_of_noAtoms hu.1 hu.2
      have hbpdf : betaPDF α β u = ENNReal.ofReal (g u) := by
        rw [betaPDF_of_pos_lt_one hu.1 hu.2]
        congr 1
        dsimp [g, α, β]
        have he1 : (k : ℝ) + 1 - 1 = ((k : ℕ) : ℝ) := by ring
        have hk1 : (k : ℕ) + 1 ≤ n := k.isLt
        have he2 : (n : ℝ) - (k : ℝ) - 1 = ((n - 1 - (k : ℕ) : ℕ) : ℝ) := by
          have hsub : n - 1 - (k : ℕ) = n - ((k : ℕ) + 1) := by omega
          rw [hsub, Nat.cast_sub hk1]
          push_cast
          ring
        rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast]
      by_cases hqA : μ.quantile u ∈ A
      · simp [ψ, hqA, hcdf_q, hbpdf]
      · simp [ψ, hqA]
    · rw [Set.indicator_of_notMem hu]
      have h0 : betaPDF α β u = 0 := by
        rcases le_or_gt u 0 with hu0 | hu0
        · exact betaPDF_eq_zero_of_nonpos hu0
        · have hu1 : 1 ≤ u := le_of_not_gt fun hlt ↦ hu ⟨hu0, hlt⟩
          exact betaPDF_eq_zero_of_one_le hu1
      simp [h0]
  have hrhs : ∫⁻ x in A, ENNReal.ofReal (singleOrderStatisticPDF n k f (cdf μ) x) ∂volume =
      ∫⁻ u in Ioo (0 : ℝ) 1, ψ (μ.quantile u) ∂volume := by
    have h1 : ∫⁻ x in A, ENNReal.ofReal (singleOrderStatisticPDF n k f (cdf μ) x) ∂volume =
        ∫⁻ x, ENNReal.ofReal (f x) * ψ x ∂volume := by
      rw [← lintegral_indicator hA]
      refine lintegral_congr fun x ↦ ?_
      by_cases hxA : x ∈ A
      · simp only [ψ, Set.indicator_of_mem hxA, hpdf_eq x, ENNReal.ofReal_mul (hf_nn x)]
      · simp [ψ, hxA]
    have h2 : ∫⁻ x, ENNReal.ofReal (f x) * ψ x ∂volume = ∫⁻ x, ψ x ∂μ := by
      conv_rhs => rw [hμ]
      exact (lintegral_withDensity_eq_lintegral_mul _ hf_meas.ennreal_ofReal hψ_meas).symm
    have h3 : ∫⁻ x, ψ x ∂μ = ∫⁻ u in Ioo (0 : ℝ) 1, ψ (μ.quantile u) ∂volume := by
      conv_lhs => rw [← μ.map_quantile_volume_Ioo]
      exact lintegral_map hψ_meas μ.measurable_quantile
    rw [h1, h2, h3]
  rw [hlhs, hrhs]

/-- Every single order statistic of an independent and identically distributed sample from an
absolutely continuous probability law admits a Lebesgue probability density (`HasPDF`). -/
theorem hasPDF_orderStatistic_iid [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (k : Fin n) :
    HasPDF (fun ω ↦ orderStatistic k (fun j ↦ X j ω)) P := by
  have hmeas_os := (measurable_orderStatistic k).aemeasurable.comp_aemeasurable
    (hindep.hasLaw_pi hlaw).aemeasurable
  have hlaw_os : HasLaw (fun ω ↦ orderStatistic k (fun j ↦ X j ω))
      (volume.withDensity (fun x ↦ ENNReal.ofReal (singleOrderStatisticPDF n k f (cdf μ) x))) P :=
    ⟨hmeas_os, map_orderStatistic_iid_eq_withDensity hf_meas hf_nn hμ hindep hlaw k⟩
  have hpdf_meas := measurable_singleOrderStatisticPDF n k hf_meas (cdf μ).mono.measurable
  exact hasPDF_of_hasLaw_withDensity hpdf_meas.ennreal_ofReal.aemeasurable hlaw_os

end SingleOrderStatistic

/-! ### Core Shifted Beta Polynomial Integral Helper -/

private lemma beta_nat_succ_inv (m r : ℕ) :
    (beta ((m : ℝ) + 1) ((r : ℝ) + 1))⁻¹ =
      (((m + r + 1).choose r : ℕ) : ℝ) * ((m : ℝ) + 1) := by
  have hmr : ((m : ℝ) + 1) + ((r : ℝ) + 1) = (((m + r + 1 : ℕ) : ℝ) + 1) := by
    push_cast; ring
  rw [ProbabilityTheory.beta, hmr, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, inv_div]
  have hfac : (m + r + 1).choose r * r ! * (m + 1)! = (m + r + 1)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r (m + 1))
    have hsub : m + 1 + r - r = m + 1 := by omega
    have hadd : m + 1 + r = m + r + 1 := by omega
    rwa [hsub, hadd] at h
  have hm_fac : (m + 1)! = (m + 1) * m ! := Nat.factorial_succ m
  have hden : ((m ! : ℝ) * (r ! : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr r.factorial_ne_zero)
  rw [div_eq_iff hden]
  have hcast : (((m + r + 1)! : ℕ) : ℝ) =
      (((m + r + 1).choose r : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) * (r ! : ℝ) := by
    rw [← hfac, hm_fac]
    push_cast
    ring
  rw [hcast]
  push_cast
  ring

private lemma shiftedBetaPoly_deriv (a b : ℝ) (m r : ℕ) (y : ℝ) :
    HasDerivAt
      (fun t ↦ ∑ j ∈ Finset.range (r + 1),
        (((m + r + 1).choose j : ℕ) : ℝ) * (t - a) ^ (m + r + 1 - j) * (b - t) ^ j)
      ((beta ((m : ℝ) + 1) ((r : ℝ) + 1))⁻¹ * ((y - a) ^ m * (b - y) ^ r)) y := by
  let N := m + r + 1
  let A : ℕ → ℝ := fun j ↦
    ((N.choose j : ℕ) : ℝ) * ((N - j : ℕ) : ℝ) * (y - a) ^ (N - j - 1) * (b - y) ^ j
  have hterm0 : HasDerivAt
      (fun t ↦ ((N.choose 0 : ℕ) : ℝ) * (t - a) ^ (N - 0) * (b - t) ^ 0) (A 0) y := by
    have hd : HasDerivAt (fun t : ℝ ↦ (t - a) ^ N)
        (((N : ℕ) : ℝ) * (y - a) ^ (N - 1) * 1) y :=
      HasDerivAt.pow ((hasDerivAt_id y).sub_const a) N
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)).congr_deriv ?_
    simp [A]
  have hterm_succ : ∀ k : ℕ, k < r → HasDerivAt
      (fun t ↦ ((N.choose (k + 1) : ℕ) : ℝ) * (t - a) ^ (N - (k + 1)) * (b - t) ^ (k + 1))
      (A (k + 1) - A k) y := by
    intro k hk
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t - a) ^ (N - (k + 1)))
        (((N - (k + 1) : ℕ) : ℝ) * (y - a) ^ (N - (k + 1) - 1) * 1) y :=
      HasDerivAt.pow ((hasDerivAt_id y).sub_const a) (N - (k + 1))
    have hd2 : HasDerivAt (fun t : ℝ ↦ (b - t) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (b - y) ^ k * (-1)) y :=
      HasDerivAt.pow ((hasDerivAt_id y).const_sub b) (k + 1)
    have hprod := (hd1.mul hd2).const_mul ((N.choose (k + 1) : ℕ) : ℝ)
    refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp [mul_assoc])).congr_deriv ?_
    have hchoose : ((N.choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((N.choose k : ℕ) : ℝ) * ((N - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N k
    have hexp : N - (k + 1) = N - k - 1 := by omega
    dsimp [A]
    rw [hexp]
    linear_combination ((y - a) ^ (N - k - 1) * (b - y) ^ k) * (-hchoose)
  have hsum : ∀ s : ℕ, s ≤ r → HasDerivAt
      (fun t ↦ ∑ j ∈ Finset.range (s + 1),
        ((N.choose j : ℕ) : ℝ) * (t - a) ^ (N - j) * (b - t) ^ j)
      (A s) y := by
    intro s hs
    induction s with
    | zero => simpa [Finset.range_one] using hterm0
    | succ s ih =>
      have hs_lt : s < r := Nat.lt_of_succ_le hs
      have hprev := ih hs_lt.le
      have hnext := hterm_succ s hs_lt
      have hcomb := hprev.add hnext
      refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv
        (by ring)
      simp only [Pi.add_apply, Finset.sum_range_succ]
  refine (hsum r le_rfl).congr_deriv ?_
  rw [beta_nat_succ_inv]
  dsimp [A, N]
  have hNr : m + r + 1 - r = m + 1 := by omega
  rw [hNr]
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

private lemma intervalIntegral_sub_pow_mul_sub_pow_eq_sum (a b y : ℝ) (m r : ℕ) :
    (beta ((m : ℝ) + 1) ((r : ℝ) + 1))⁻¹ * ∫ x in a..y, (x - a) ^ m * (b - x) ^ r =
      ∑ j ∈ Finset.range (r + 1),
        (((m + r + 1).choose j : ℕ) : ℝ) * (y - a) ^ (m + r + 1 - j) * (b - y) ^ j := by
  let L : ℝ → ℝ := fun t ↦
    (beta ((m : ℝ) + 1) ((r : ℝ) + 1))⁻¹ * ∫ x in a..t, (x - a) ^ m * (b - x) ^ r
  let R : ℝ → ℝ := fun t ↦
    ∑ j ∈ Finset.range (r + 1),
      (((m + r + 1).choose j : ℕ) : ℝ) * (t - a) ^ (m + r + 1 - j) * (b - t) ^ j
  have hcont : Continuous (fun x : ℝ ↦ (x - a) ^ m * (b - x) ^ r) := by fun_prop
  have hderivL : ∀ t : ℝ, HasDerivAt L
      ((beta ((m : ℝ) + 1) ((r : ℝ) + 1))⁻¹ * ((t - a) ^ m * (b - t) ^ r)) t := by
    intro t
    exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable a t)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_mul _
  have hdiff : ∀ t : ℝ, HasDerivAt (fun z ↦ L z - R z) 0 t := by
    intro t
    have hs := (hderivL t).sub (shiftedBetaPoly_deriv a b m r t)
    refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ rfl)).congr_deriv ?_
    simp [sub_self]
  have hconst : L y - R y = L a - R a := by
    apply is_const_of_deriv_eq_zero (fun t ↦ (hdiff t).differentiableAt)
    intro t
    exact (hdiff t).deriv
  have hLa : L a = 0 := by simp [L]
  have hRa : R a = 0 := by
    simp only [R, sub_self]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < r + 1 := Finset.mem_range.mp hj
    have hexp : m + r + 1 - j ≠ 0 := by omega
    simp [zero_pow hexp]
  linarith

private lemma setIntegral_Ioo_div_factorial_mul (L R : ℝ) (hLR : L ≤ R) (p q : ℕ) :
    ∫ t in Ioo L R, ((t - L) ^ p / (p ! : ℝ)) * ((R - t) ^ q / (q ! : ℝ)) =
      (R - L) ^ (p + q + 1) / ((p + q + 1)! : ℝ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hLR]
  have hpull : (∫ t in L..R, ((t - L) ^ p / (p ! : ℝ)) * ((R - t) ^ q / (q ! : ℝ))) =
      ((p ! : ℝ) * (q ! : ℝ))⁻¹ * ∫ t in L..R, (t - L) ^ p * (R - t) ^ q := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    field_simp
  rw [hpull]
  have hspec := intervalIntegral_sub_pow_mul_sub_pow_eq_sum L R R p q
  have hsumR : (∑ j ∈ Finset.range (q + 1),
      (((p + q + 1).choose j : ℕ) : ℝ) * (R - L) ^ (p + q + 1 - j) * (R - R) ^ j) =
      (R - L) ^ (p + q + 1) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      simp [sub_self, zero_pow hj0]
    · simp
  rw [hsumR] at hspec
  have hbpos : 0 < beta ((p : ℝ) + 1) ((q : ℝ) + 1) :=
    beta_pos (by positivity) (by positivity)
  have hint : ∫ t in L..R, (t - L) ^ p * (R - t) ^ q =
      beta ((p : ℝ) + 1) ((q : ℝ) + 1) * (R - L) ^ (p + q + 1) := by
    calc ∫ t in L..R, (t - L) ^ p * (R - t) ^ q
        = beta ((p : ℝ) + 1) ((q : ℝ) + 1) *
            ((beta ((p : ℝ) + 1) ((q : ℝ) + 1))⁻¹ *
              ∫ t in L..R, (t - L) ^ p * (R - t) ^ q) := by
          field_simp [hbpos.ne']
      _ = beta ((p : ℝ) + 1) ((q : ℝ) + 1) * (R - L) ^ (p + q + 1) := by rw [hspec]
  rw [hint]
  have hpq : ((p : ℝ) + 1) + ((q : ℝ) + 1) = (((p + q + 1 : ℕ) : ℝ) + 1) := by
    push_cast; ring
  rw [ProbabilityTheory.beta, hpq, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hp0 : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
  have hq0 : (q ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
  have hpq0 : ((p + q + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p + q + 1).factorial_ne_zero
  field_simp [hp0, hq0, hpq0]

/-! ### Section 2.2: Joint PDF of Order Statistics (Subtuples and Full Sample) -/

/-- `i`-th consecutive cumulative-probability increment `F(x_{i+1}) - F(x_i)` for a tuple
`x : Fin k → ℝ` and function `F : ℝ → ℝ`, with boundary values `F(x_0) = 0` and
`F(x_{k+1}) = 1`. -/
def jointOrderStatGap {k : ℕ} (F : ℝ → ℝ) (x : Fin k → ℝ) (i : Fin (k + 1)) : ℝ :=
  (if h : (i : ℕ) < k then F (x ⟨i, h⟩) else 1) -
    (if h0 : (i : ℕ) = 0 then 0 else F (x ⟨(i : ℕ) - 1, by omega⟩))

/-- Unfolding identity for `jointOrderStatGap`. -/
theorem jointOrderStatGap_def {k : ℕ} (F : ℝ → ℝ) (x : Fin k → ℝ) :
    jointOrderStatGap F x = fun i : Fin (k + 1) ↦
      (if h : (i : ℕ) < k then F (x ⟨i, h⟩) else 1) -
        (if h0 : (i : ℕ) = 0 then 0 else F (x ⟨(i : ℕ) - 1, by omega⟩)) :=
  (rfl)

@[simp, grind =]
theorem jointOrderStatGap_apply {k : ℕ} (F : ℝ → ℝ) (x : Fin k → ℝ) (i : Fin (k + 1)) :
    jointOrderStatGap F x i =
      (if h : (i : ℕ) < k then F (x ⟨i, h⟩) else 1) -
        (if h0 : (i : ℕ) = 0 then 0 else F (x ⟨(i : ℕ) - 1, by omega⟩)) :=
  (rfl)

/-- `i`-th consecutive rank-gap exponent `r_{i+1} - r_i - 1` for a 0-indexed rank selection
`r : Fin k → Fin n` (corresponding to 1-indexed ranks `r_j = (r j : ℕ) + 1` with boundary ranks
`r_0 = 0` and `r_{k+1} = n + 1`). -/
def jointOrderStatRankStep (n : ℕ) {k : ℕ} (r : Fin k → Fin n) (i : Fin (k + 1)) : ℕ :=
  (if h : (i : ℕ) < k then (r ⟨i, h⟩ : ℕ) + 1 else n + 1) -
    (if h0 : (i : ℕ) = 0 then 0 else (r ⟨(i : ℕ) - 1, by omega⟩ : ℕ) + 1) - 1

/-- Unfolding identity for `jointOrderStatRankStep`. -/
theorem jointOrderStatRankStep_def (n : ℕ) {k : ℕ} (r : Fin k → Fin n) :
    jointOrderStatRankStep n r = fun i : Fin (k + 1) ↦
      (if h : (i : ℕ) < k then (r ⟨i, h⟩ : ℕ) + 1 else n + 1) -
        (if h0 : (i : ℕ) = 0 then 0 else (r ⟨(i : ℕ) - 1, by omega⟩ : ℕ) + 1) - 1 :=
  (rfl)

@[simp, grind =]
theorem jointOrderStatRankStep_apply (n : ℕ) {k : ℕ} (r : Fin k → Fin n) (i : Fin (k + 1)) :
    jointOrderStatRankStep n r i =
      (if h : (i : ℕ) < k then (r ⟨i, h⟩ : ℕ) + 1 else n + 1) -
        (if h0 : (i : ℕ) = 0 then 0 else (r ⟨(i : ℕ) - 1, by omega⟩ : ℕ) + 1) - 1 :=
  (rfl)

/-- Joint Lebesgue probability density function of the order-statistic subtuple
`(X_{(r 0)}, ..., X_{(r (k - 1))})` for `n` independent observations with common density `f` and
cumulative distribution function `F`, supported on the strictly increasing chamber
`{x : Fin k → ℝ | StrictMono x}`. -/
def jointOrderStatisticPDF {n k : ℕ} (r : Fin k → Fin n) (f F : ℝ → ℝ) (x : Fin k → ℝ) : ℝ :=
  if StrictMono x then
    (n.factorial : ℝ) * (∏ j : Fin k, f (x j)) *
      ∏ i : Fin (k + 1),
        jointOrderStatGap F x i ^ jointOrderStatRankStep n r i /
          ((jointOrderStatRankStep n r i).factorial : ℝ)
  else 0

/-- Unfolding identity for `jointOrderStatisticPDF`. -/
theorem jointOrderStatisticPDF_def {n k : ℕ} (r : Fin k → Fin n) (f F : ℝ → ℝ) :
    jointOrderStatisticPDF r f F = fun x ↦
      if StrictMono x then
        (n.factorial : ℝ) * (∏ j : Fin k, f (x j)) *
          ∏ i : Fin (k + 1),
            jointOrderStatGap F x i ^ jointOrderStatRankStep n r i /
              ((jointOrderStatRankStep n r i).factorial : ℝ)
      else 0 :=
  (rfl)

@[simp, grind =]
theorem jointOrderStatisticPDF_apply {n k : ℕ} (r : Fin k → Fin n) (f F : ℝ → ℝ)
    (x : Fin k → ℝ) :
    jointOrderStatisticPDF r f F x =
      if StrictMono x then
        (n.factorial : ℝ) * (∏ j : Fin k, f (x j)) *
          ∏ i : Fin (k + 1),
            jointOrderStatGap F x i ^ jointOrderStatRankStep n r i /
              ((jointOrderStatRankStep n r i).factorial : ℝ)
      else 0 :=
  (rfl)

/-- Joint Lebesgue probability density function of the full sorted sample
`(X_{(0)}, ..., X_{(n - 1)})` of `n` independent observations with common density `f`:
`n! * ∏ i, f (x i)` when `StrictMono x`, and `0` otherwise. -/
def fullOrderStatisticPDF (n : ℕ) (f : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  if StrictMono x then (n.factorial : ℝ) * ∏ i : Fin n, f (x i) else 0

/-- Unfolding identity for `fullOrderStatisticPDF`. -/
theorem fullOrderStatisticPDF_def (n : ℕ) (f : ℝ → ℝ) :
    fullOrderStatisticPDF n f =
      fun x ↦ if StrictMono x then (n.factorial : ℝ) * ∏ i : Fin n, f (x i) else 0 :=
  (rfl)

@[simp, grind =]
theorem fullOrderStatisticPDF_apply (n : ℕ) (f : ℝ → ℝ) (x : Fin n → ℝ) :
    fullOrderStatisticPDF n f x =
      if StrictMono x then (n.factorial : ℝ) * ∏ i : Fin n, f (x i) else 0 :=
  (rfl)

private lemma jointOrderStatRankStep_id_eq_zero (n : ℕ) (i : Fin (n + 1)) :
    jointOrderStatRankStep n (id : Fin n → Fin n) i = 0 := by
  rw [jointOrderStatRankStep_apply]
  by_cases h : (i : ℕ) < n
  · rw [dite_eq_left h]
    by_cases h0 : (i : ℕ) = 0
    · rw [dite_eq_left h0]
      simp [h0]
    · rw [dite_eq_right h0]
      simp only [id_eq, Fin.val_mk]
      omega
  · rw [dite_eq_right h]
    have hi : (i : ℕ) = n := by omega
    by_cases h0 : (i : ℕ) = 0
    · rw [dite_eq_left h0]
      omega
    · rw [dite_eq_right h0]
      simp only [id_eq, Fin.val_mk]
      omega

/-- For the identity rank map `id : Fin n → Fin n`, every rank-gap exponent vanishes, so
`jointOrderStatisticPDF id f F` coincides identically with `fullOrderStatisticPDF n f`. -/
theorem jointOrderStatisticPDF_id_eq_fullOrderStatisticPDF (n : ℕ) (f F : ℝ → ℝ)
    (x : Fin n → ℝ) :
    jointOrderStatisticPDF (id : Fin n → Fin n) f F x = fullOrderStatisticPDF n f x := by
  rw [jointOrderStatisticPDF_apply, fullOrderStatisticPDF_apply]
  simp_rw [jointOrderStatRankStep_id_eq_zero n, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, Finset.prod_const_one, mul_one]

section JointDensityHelpers

private lemma strictMono_insertNth_iff {α : Type*} [LinearOrder α] {m : ℕ}
    (i₀ : Fin (m + 1)) (t : α) (z : Fin m → α) :
    StrictMono (i₀.insertNth t z) ↔
      StrictMono z ∧
        (∀ h0 : (i₀ : ℕ) ≠ 0, z ⟨(i₀ : ℕ) - 1, by omega⟩ < t) ∧
        (∀ hm : (i₀ : ℕ) < m, t < z ⟨i₀, hm⟩) := by
  constructor
  · intro hy
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      simpa [i₀.insertNth_apply_succAbove] using hy (Fin.strictMono_succAbove i₀ hab)
    · intro h0
      let a : Fin m := ⟨(i₀ : ℕ) - 1, by omega⟩
      have ha_lt : i₀.succAbove a < i₀ := by
        rw [Fin.lt_def, Fin.succAbove_of_castSucc_lt]
        · exact Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos
        · rw [Fin.lt_def, Fin.val_castSucc]
          exact Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos
      simpa [i₀.insertNth_apply_succAbove, i₀.insertNth_apply_same] using hy ha_lt
    · intro hm
      let b : Fin m := ⟨i₀, hm⟩
      have hb_gt : i₀ < i₀.succAbove b := by
        rw [Fin.lt_def, Fin.succAbove_of_le_castSucc]
        · simp [b]
        · rw [Fin.le_def]
          simp [b]
      simpa [i₀.insertNth_apply_succAbove, i₀.insertNth_apply_same] using hy hb_gt
  · rintro ⟨hz, hL, hR⟩ u v huv
    by_cases hu : u = i₀
    · subst u
      obtain ⟨w, rfl⟩ := Fin.exists_succAbove_eq huv.ne'
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      have hiw : (i₀ : ℕ) ≤ (w : ℕ) := by
        by_contra hlt
        push Not at hlt
        have hval : (i₀.succAbove w : ℕ) = (w : ℕ) := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hlt)]
          rfl
        exact absurd (Fin.lt_def.mp huv) (by omega)
      have hm : (i₀ : ℕ) < m := lt_of_le_of_lt hiw w.isLt
      exact (hR hm).trans_le (hz.monotone (Fin.le_def.mpr hiw))
    · obtain ⟨w₁, rfl⟩ := Fin.exists_succAbove_eq hu
      by_cases hv : v = i₀
      · subst v
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        have hw_lt : (w₁ : ℕ) < (i₀ : ℕ) := by
          by_contra hge
          push Not at hge
          have hval : (i₀.succAbove w₁ : ℕ) = (w₁ : ℕ) + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hge)]
            rfl
          exact absurd (Fin.lt_def.mp huv) (by omega)
        have h0 : (i₀ : ℕ) ≠ 0 := by omega
        have hw_le : w₁ ≤ ⟨(i₀ : ℕ) - 1, by omega⟩ := Fin.le_def.mpr (by simp; omega)
        exact (hz.monotone hw_le).trans_lt (hL h0)
      · obtain ⟨w₂, rfl⟩ := Fin.exists_succAbove_eq hv
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        exact hz ((Fin.strictMono_succAbove i₀).lt_iff_lt.mp huv)

private def gapLower {m : ℕ} (z : Fin m → ℝ) (i₀ : Fin (m + 1)) : ℝ :=
  if h0 : (i₀ : ℕ) = 0 then 0 else z ⟨(i₀ : ℕ) - 1, by omega⟩

private def gapUpper {m : ℕ} (z : Fin m → ℝ) (i₀ : Fin (m + 1)) : ℝ :=
  if hm : (i₀ : ℕ) < m then z ⟨i₀, hm⟩ else 1

private lemma gapUpper_sub_gapLower {m : ℕ} (z : Fin m → ℝ) (i₀ : Fin (m + 1)) :
    gapUpper z i₀ - gapLower z i₀ = jointOrderStatGap id z i₀ := by
  simp [gapUpper, gapLower, jointOrderStatGap_apply]

private lemma strictMono_and_mem_Ioo_insertNth_iff {m : ℕ} (i₀ : Fin (m + 1))
    (t : ℝ) (z : Fin m → ℝ) :
    (StrictMono (i₀.insertNth (α := fun _ ↦ ℝ) t z) ∧
        ∀ j, i₀.insertNth (α := fun _ ↦ ℝ) t z j ∈ Ioo (0 : ℝ) 1) ↔
      (StrictMono z ∧ ∀ j, z j ∈ Ioo (0 : ℝ) 1) ∧ t ∈ Ioo (gapLower z i₀) (gapUpper z i₀) := by
  rw [strictMono_insertNth_iff]
  constructor
  · rintro ⟨⟨hz, hL, hR⟩, hmem⟩
    have hz_mem : ∀ j, z j ∈ Ioo (0 : ℝ) 1 := fun j ↦ by
      simpa [i₀.insertNth_apply_succAbove] using hmem (i₀.succAbove j)
    have ht_mem : t ∈ Ioo (0 : ℝ) 1 := by
      simpa [i₀.insertNth_apply_same] using hmem i₀
    refine ⟨⟨hz, hz_mem⟩, ?_, ?_⟩
    · dsimp [gapLower]
      split_ifs with h0
      · exact ht_mem.1
      · exact hL h0
    · dsimp [gapUpper]
      split_ifs with hm
      · exact hR hm
      · exact ht_mem.2
  · rintro ⟨⟨hz, hz_mem⟩, htL, htR⟩
    have ht0 : 0 < t := by
      dsimp [gapLower] at htL
      split_ifs at htL with h0
      · exact htL
      · exact (hz_mem _).1.trans htL
    have ht1 : t < 1 := by
      dsimp [gapUpper] at htR
      split_ifs at htR with hm
      · exact htR.trans (hz_mem _).2
      · exact htR
    refine ⟨⟨hz, ?_, ?_⟩, ?_⟩
    · intro h0
      dsimp [gapLower] at htL
      rwa [dite_eq_right h0] at htL
    · intro hm
      dsimp [gapUpper] at htR
      rwa [dite_eq_left hm] at htR
    · intro j
      by_cases hj : j = i₀
      · subst j
        simpa [i₀.insertNth_apply_same] using ⟨ht0, ht1⟩
      · obtain ⟨w, rfl⟩ := Fin.exists_succAbove_eq hj
        simpa [i₀.insertNth_apply_succAbove] using hz_mem w

private lemma jointOrderStatGap_insertNth_castSucc {m : ℕ} (i₀ : Fin (m + 1))
    (t : ℝ) (z : Fin m → ℝ) :
    jointOrderStatGap id (i₀.insertNth (α := fun _ ↦ ℝ) t z) i₀.castSucc = t - gapLower z i₀ := by
  rw [jointOrderStatGap_apply]
  have hlt : (i₀.castSucc : ℕ) < m + 1 := i₀.isLt
  rw [dite_eq_left hlt]
  have hidx : (⟨(i₀.castSucc : ℕ), hlt⟩ : Fin (m + 1)) = i₀ := Fin.ext rfl
  rw [hidx, id_eq, Fin.insertNth_apply_same]
  congr 1
  dsimp [gapLower]
  by_cases h0 : (i₀ : ℕ) = 0
  · rw [dite_eq_left h0, dite_eq_left h0]
  · rw [dite_eq_right h0, dite_eq_right h0]
    have hpred : (⟨(i₀ : ℕ) - 1, by omega⟩ : Fin (m + 1)) =
        i₀.succAbove ⟨(i₀ : ℕ) - 1, by omega⟩ := by
      ext
      rw [Fin.succAbove_of_castSucc_lt]
      · simp
      · rw [Fin.lt_def, Fin.val_castSucc]
        exact Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos
    change id (i₀.insertNth (α := fun _ ↦ ℝ) t z ⟨(i₀ : ℕ) - 1, by omega⟩) =
      z ⟨(i₀ : ℕ) - 1, by omega⟩
    rw [id_eq, hpred, Fin.insertNth_apply_succAbove]

private lemma jointOrderStatGap_insertNth_succ {m : ℕ} (i₀ : Fin (m + 1))
    (t : ℝ) (z : Fin m → ℝ) :
    jointOrderStatGap id (i₀.insertNth (α := fun _ ↦ ℝ) t z) i₀.succ = gapUpper z i₀ - t := by
  rw [jointOrderStatGap_apply]
  have hne0 : (i₀.succ : ℕ) ≠ 0 := Nat.succ_ne_zero _
  rw [dite_eq_right hne0]
  have hpred : (⟨(i₀.succ : ℕ) - 1, by omega⟩ : Fin (m + 1)) = i₀ := Fin.ext (by simp)
  rw [id_eq, hpred, Fin.insertNth_apply_same]
  congr 1
  dsimp [gapUpper]
  by_cases h2 : (i₀ : ℕ) < m
  · have h1 : (i₀ : ℕ) + 1 < m + 1 := Nat.succ_lt_succ h2
    rw [dite_eq_left h1, dite_eq_left h2]
    have hsucc : (⟨(i₀ : ℕ) + 1, h1⟩ : Fin (m + 1)) = i₀.succAbove ⟨i₀, h2⟩ := by
      ext
      rw [Fin.succAbove_of_le_castSucc]
      · simp
      · exact Fin.le_def.mpr le_rfl
    change id (i₀.insertNth (α := fun _ ↦ ℝ) t z ⟨(i₀ : ℕ) + 1, h1⟩) = z ⟨(i₀ : ℕ), h2⟩
    rw [id_eq, hsucc, Fin.insertNth_apply_succAbove]
  · have h1 : ¬ (i₀ : ℕ) + 1 < m + 1 := by omega
    rw [dite_eq_right h1, dite_eq_right h2]

private lemma jointOrderStatGap_insertNth_other {m : ℕ} (i₀ : Fin (m + 1))
    (t : ℝ) (z : Fin m → ℝ) (v : Fin m) :
    jointOrderStatGap id (i₀.insertNth (α := fun _ ↦ ℝ) t z)
        (i₀.castSucc.succAbove (i₀.succAbove v)) =
      jointOrderStatGap id z (i₀.succAbove v) := by
  rcases lt_or_ge (v : ℕ) (i₀ : ℕ) with hv | hv
  · have hu : i₀.succAbove v = v.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hv)
    have hs : i₀.castSucc.succAbove (i₀.succAbove v) = v.castSucc.castSucc := by
      rw [hu]
      exact Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hv)
    rw [hs, hu, jointOrderStatGap_apply, jointOrderStatGap_apply]
    have hlt1 : (v.castSucc.castSucc : ℕ) < m + 1 := Nat.lt_succ_of_lt v.isLt
    have hlt2 : (v.castSucc : ℕ) < m := v.isLt
    rw [dite_eq_left hlt1, dite_eq_left hlt2]
    have heq1 : (⟨(v.castSucc.castSucc : ℕ), hlt1⟩ : Fin (m + 1)) = i₀.succAbove v := by
      rw [hu]; rfl
    change id (i₀.insertNth (α := fun _ ↦ ℝ) t z ⟨(v.castSucc.castSucc : ℕ), hlt1⟩) - _ =
      id (z ⟨(v.castSucc : ℕ), hlt2⟩) - _
    rw [id_eq, id_eq, heq1, Fin.insertNth_apply_succAbove]
    congr 1
    by_cases h0 : (v.castSucc : ℕ) = 0
    · have h0' : (v.castSucc.castSucc : ℕ) = 0 := h0
      rw [dite_eq_left h0', dite_eq_left h0]
    · have h0' : (v.castSucc.castSucc : ℕ) ≠ 0 := h0
      rw [dite_eq_right h0', dite_eq_right h0]
      have heq2 : (⟨(v.castSucc.castSucc : ℕ) - 1, by omega⟩ : Fin (m + 1)) =
          i₀.succAbove ⟨(v : ℕ) - 1, by omega⟩ := by
        ext
        rw [Fin.succAbove_of_castSucc_lt]
        · simp
        · rw [Fin.lt_def]; simp; omega
      change id (i₀.insertNth (α := fun _ ↦ ℝ) t z ⟨(v.castSucc.castSucc : ℕ) - 1, by omega⟩) =
        id (z ⟨(v.castSucc : ℕ) - 1, by omega⟩)
      rw [id_eq, id_eq, heq2, Fin.insertNth_apply_succAbove]
      rfl
  · have hu : i₀.succAbove v = v.succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hv)
    have hs : i₀.castSucc.succAbove (i₀.succAbove v) = v.succ.succ := by
      rw [hu]
      exact Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))
    rw [hs, hu, jointOrderStatGap_apply, jointOrderStatGap_apply]
    have hne1 : (v.succ.succ : ℕ) ≠ 0 := by simp
    have hne2 : (v.succ : ℕ) ≠ 0 := by simp
    rw [dite_eq_right hne1, dite_eq_right hne2]
    have hlow : (⟨(v.succ.succ : ℕ) - 1, by omega⟩ : Fin (m + 1)) = i₀.succAbove v := by
      rw [hu]; ext; simp
    change _ - id (i₀.insertNth (α := fun _ ↦ ℝ) t z ⟨(v.succ.succ : ℕ) - 1, by omega⟩) =
      _ - id (z ⟨(v.succ : ℕ) - 1, by omega⟩)
    rw [id_eq, id_eq, hlow, Fin.insertNth_apply_succAbove]
    congr 1
    · by_cases h1 : (v.succ.succ : ℕ) < m + 1
      · have h2 : (v.succ : ℕ) < m := by simp only [Fin.val_succ] at h1 ⊢; omega
        rw [dite_eq_left h1, dite_eq_left h2]
        have hup : (⟨(v.succ.succ : ℕ), h1⟩ : Fin (m + 1)) =
            i₀.succAbove ⟨(v : ℕ) + 1, h2⟩ := by
          ext
          rw [Fin.succAbove_of_le_castSucc]
          · simp
          · rw [Fin.le_def]; simp; omega
        change id (i₀.insertNth (α := fun _ ↦ ℝ) t z ⟨(v.succ.succ : ℕ), h1⟩) =
          id (z ⟨(v.succ : ℕ), h2⟩)
        rw [id_eq, id_eq, hup, Fin.insertNth_apply_succAbove]
        rfl
      · have h2 : ¬ (v.succ : ℕ) < m := by simp only [Fin.val_succ] at h1 ⊢; omega
        rw [dite_eq_right h1, dite_eq_right h2]

private def uniformOrderStatPDF {m : ℕ} (C : ℝ) (a : Fin (m + 1) → ℕ) (y : Fin m → ℝ) : ℝ :=
  if StrictMono y ∧ ∀ j, y j ∈ Ioo (0 : ℝ) 1 then
    C * ∏ i : Fin (m + 1), jointOrderStatGap id y i ^ a i / ((a i)! : ℝ)
  else 0

private lemma measurable_uniformOrderStatPDF {m : ℕ} (C : ℝ) (a : Fin (m + 1) → ℕ) :
    Measurable (uniformOrderStatPDF C a) := by
  unfold uniformOrderStatPDF
  refine Measurable.ite (measurableSet_strictMono_mem_Ioo m 0 1) ?_ measurable_const
  refine measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ ?_)
  have hg : Measurable (fun y : Fin m → ℝ ↦ jointOrderStatGap id y i) := by
    simp only [jointOrderStatGap_apply, id_eq]
    refine Measurable.sub ?_ ?_
    · by_cases h : (i : ℕ) < m
      · simp only [dite_eq_left h]
        exact measurable_pi_apply (⟨(i : ℕ), h⟩ : Fin m)
      · simp only [dite_eq_right h]
        exact measurable_const
    · by_cases h0 : (i : ℕ) = 0
      · simp only [dite_eq_left h0]
        exact measurable_const
      · simp only [dite_eq_right h0]
        exact measurable_pi_apply (⟨(i : ℕ) - 1, by omega⟩ : Fin m)
  exact (hg.pow_const _).div_const _

private def mergeExponents {m : ℕ} (i₀ : Fin (m + 1)) (a : Fin (m + 2) → ℕ) :
    Fin (m + 1) → ℕ :=
  i₀.insertNth (a i₀.castSucc + a i₀.succ + 1)
    (fun v ↦ a (i₀.castSucc.succAbove (i₀.succAbove v)))

private lemma map_succAbove_withDensity_uniformOrderStatPDF {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (a : Fin (m + 2) → ℕ) (i₀ : Fin (m + 1)) :
    ((Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)).withDensity
        (fun y ↦ ENNReal.ofReal (uniformOrderStatPDF C a y))).map
      (fun y : Fin (m + 1) → ℝ ↦ y ∘ i₀.succAbove) =
      (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)).withDensity
        (fun z ↦ ENNReal.ofReal (uniformOrderStatPDF C (mergeExponents i₀ a) z)) := by
  let ν₁ := Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)
  let ν₀ := Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀
  have hmp : MeasurePreserving e ν₁ ((volume : Measure ℝ).prod ν₀) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) i₀
  have hproj_meas : Measurable (fun y : Fin (m + 1) → ℝ ↦ y ∘ i₀.succAbove) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i₀.succAbove j)
  ext B hB
  rw [Measure.map_apply hproj_meas hB, withDensity_apply _ (hproj_meas hB), withDensity_apply _ hB,
    ← lintegral_indicator (hproj_meas hB), ← lintegral_indicator hB]
  let Φ : (Fin (m + 1) → ℝ) → ℝ≥0∞ :=
    ((fun y : Fin (m + 1) → ℝ ↦ y ∘ i₀.succAbove) ⁻¹' B).indicator
      (fun y ↦ ENNReal.ofReal (uniformOrderStatPDF C a y))
  have hΦ_meas : Measurable Φ :=
    ((measurable_uniformOrderStatPDF C a).ennreal_ofReal).indicator (hproj_meas hB)
  have htrans : ∫⁻ y, Φ y ∂ν₁ = ∫⁻ p : ℝ × (Fin m → ℝ), (Φ ∘ e.symm) p ∂(volume.prod ν₀) := by
    rw [← hmp.symm.map_eq, lintegral_map hΦ_meas e.symm.measurable]
    rfl
  change ∫⁻ y, Φ y ∂ν₁ = _
  rw [htrans, lintegral_prod_symm (Φ ∘ e.symm) (hΦ_meas.comp e.symm.measurable).aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  simp_rw [Function.comp_apply]
  have he_symm : ∀ t : ℝ, e.symm (t, z) = i₀.insertNth t z := fun t ↦ by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hproj_insert : ∀ t : ℝ, (i₀.insertNth (α := fun _ ↦ ℝ) t z) ∘ i₀.succAbove = z := fun t ↦ by
    funext v
    exact i₀.insertNth_apply_succAbove (α := fun _ ↦ ℝ) t z v
  by_cases hzB : z ∈ B
  · rw [Set.indicator_of_mem hzB]
    have hsimp_B : (∫⁻ t : ℝ, Φ (e.symm (t, z)) ∂volume) =
        ∫⁻ t : ℝ, ENNReal.ofReal (uniformOrderStatPDF C a (i₀.insertNth t z)) ∂volume := by
      refine lintegral_congr fun t ↦ ?_
      simp [Φ, he_symm, hproj_insert, hzB]
    rw [hsimp_B]
    by_cases hz_ord : StrictMono z ∧ ∀ j, z j ∈ Ioo (0 : ℝ) 1
    · let p := a i₀.castSucc
      let q := a i₀.succ
      let L := gapLower z i₀
      let R := gapUpper z i₀
      have hLR : L ≤ R := by
        dsimp [L, R, gapLower, gapUpper]
        rcases hz_ord with ⟨hz_mono, hz_mem⟩
        by_cases h0 : (i₀ : ℕ) = 0 <;> by_cases hm : (i₀ : ℕ) < m
        · simp only [dite_eq_left h0, dite_eq_left hm]; exact (hz_mem _).1.le
        · simp only [dite_eq_left h0, dite_eq_right hm]; norm_num
        · simp only [dite_eq_right h0, dite_eq_left hm]
          exact hz_mono.monotone (Fin.le_def.mpr (by simp))
        · simp only [dite_eq_right h0, dite_eq_right hm]; exact (hz_mem _).2.le
      let rest : ℝ := C * ∏ v : Fin m,
        jointOrderStatGap id z (i₀.succAbove v) ^ a (i₀.castSucc.succAbove (i₀.succAbove v)) /
          ((a (i₀.castSucc.succAbove (i₀.succAbove v)))! : ℝ)
      have hrest_nn : 0 ≤ rest := by
        dsimp [rest]
        refine mul_nonneg hC (Finset.prod_nonneg fun v _ ↦ div_nonneg (pow_nonneg ?_ _)
          (Nat.cast_nonneg _))
        rw [jointOrderStatGap_apply]
        rcases hz_ord with ⟨hmono, hmem⟩
        by_cases h1 : (i₀.succAbove v : ℕ) < m <;> by_cases h2 : (i₀.succAbove v : ℕ) = 0
        · simp only [dite_eq_left h1, dite_eq_left h2, id_eq, sub_zero]
          exact (hmem _).1.le
        · simp only [dite_eq_left h1, dite_eq_right h2, id_eq, sub_nonneg]
          exact hmono.monotone (Fin.le_def.mpr (by simp))
        · simp only [dite_eq_right h1, dite_eq_left h2, id_eq, sub_zero]; norm_num
        · simp only [dite_eq_right h1, dite_eq_right h2, id_eq, sub_nonneg]
          exact (hmem _).2.le
      have hintegrand : ∀ t : ℝ,
          ENNReal.ofReal (uniformOrderStatPDF C a (i₀.insertNth t z)) =
            (Ioo L R).indicator (fun t ↦ ENNReal.ofReal rest *
              ENNReal.ofReal (((t - L) ^ p / (p ! : ℝ)) * ((R - t) ^ q / (q ! : ℝ)))) t := by
        intro t
        unfold uniformOrderStatPDF
        by_cases ht : t ∈ Ioo L R
        · have hcond : StrictMono (i₀.insertNth (α := fun _ ↦ ℝ) t z) ∧
              ∀ j, i₀.insertNth (α := fun _ ↦ ℝ) t z j ∈ Ioo (0 : ℝ) 1 :=
            (strictMono_and_mem_Ioo_insertNth_iff i₀ t z).mpr ⟨hz_ord, ht⟩
          rw [ite_eq_left hcond, Set.indicator_of_mem ht]
          have hprod_split : (∏ s : Fin (m + 2),
              jointOrderStatGap id (i₀.insertNth t z) s ^ a s / ((a s)! : ℝ)) =
              ((t - L) ^ p / (p ! : ℝ)) * (((R - t) ^ q / (q ! : ℝ)) *
                ∏ v : Fin m, jointOrderStatGap id z (i₀.succAbove v) ^
                  a (i₀.castSucc.succAbove (i₀.succAbove v)) /
                    ((a (i₀.castSucc.succAbove (i₀.succAbove v)))! : ℝ)) := by
            rw [Fin.prod_univ_succAbove _ i₀.castSucc, Fin.prod_univ_succAbove _ i₀]
            have hsucc_eq : i₀.castSucc.succAbove i₀ = i₀.succ := by
              rw [Fin.succAbove_of_le_castSucc]
              exact Fin.le_def.mpr le_rfl
            rw [hsucc_eq, jointOrderStatGap_insertNth_castSucc,
              jointOrderStatGap_insertNth_succ]
            congr 2
            refine Finset.prod_congr rfl fun v _ ↦ ?_
            rw [jointOrderStatGap_insertNth_other]
          rw [hprod_split, ← ENNReal.ofReal_mul hrest_nn]
          congr 1
          dsimp [rest]
          ring
        · have hcond : ¬ (StrictMono (i₀.insertNth (α := fun _ ↦ ℝ) t z) ∧
              ∀ j, i₀.insertNth (α := fun _ ↦ ℝ) t z j ∈ Ioo (0 : ℝ) 1) :=
            fun hc ↦ ht ((strictMono_and_mem_Ioo_insertNth_iff i₀ t z).mp hc).2
          rw [ite_eq_right hcond, Set.indicator_of_notMem ht, ENNReal.ofReal_zero]
      rw [lintegral_congr hintegrand, lintegral_indicator measurableSet_Ioo,
        lintegral_const_mul _ (by fun_prop)]
      have hker_nn : ∀ᵐ t ∂volume.restrict (Ioo L R),
          0 ≤ ((t - L) ^ p / (p ! : ℝ)) * ((R - t) ^ q / (q ! : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have htL : 0 ≤ t - L := sub_nonneg.mpr ht.1.le
        have htR : 0 ≤ R - t := sub_nonneg.mpr ht.2.le
        positivity
      have hker_int : IntegrableOn
          (fun t ↦ ((t - L) ^ p / (p ! : ℝ)) * ((R - t) ^ q / (q ! : ℝ))) (Ioo L R) volume :=
        (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hker_int hker_nn,
        setIntegral_Ioo_div_factorial_mul L R hLR p q, ← ENNReal.ofReal_mul hrest_nn]
      congr 1
      unfold uniformOrderStatPDF
      rw [ite_eq_left hz_ord, Fin.prod_univ_succAbove _ i₀]
      simp only [mergeExponents, i₀.insertNth_apply_same, i₀.insertNth_apply_succAbove]
      rw [← gapUpper_sub_gapLower z i₀]
      dsimp [rest, L, R, p, q]
      ring
    · have hzero : ∀ t : ℝ, uniformOrderStatPDF C a (i₀.insertNth t z) = 0 := by
        intro t
        unfold uniformOrderStatPDF
        have hc : ¬ (StrictMono (i₀.insertNth (α := fun _ ↦ ℝ) t z) ∧
            ∀ j, i₀.insertNth (α := fun _ ↦ ℝ) t z j ∈ Ioo (0 : ℝ) 1) :=
          fun h ↦ hz_ord ((strictMono_and_mem_Ioo_insertNth_iff i₀ t z).mp h).1
        exact ite_eq_right hc
      simp_rw [hzero]
      unfold uniformOrderStatPDF
      rw [ite_eq_right hz_ord]
      simp
  · rw [Set.indicator_of_notMem hzB]
    have h0 : ∀ t : ℝ, Φ (e.symm (t, z)) = 0 := fun t ↦ by
      simp [Φ, he_symm, hproj_insert, hzB]
    simp [h0]

private def rankBoundary (n : ℕ) {k : ℕ} (r : Fin k → Fin n) (m : ℕ) : ℕ :=
  if m = 0 then 0 else if h : m - 1 < k then (r ⟨m - 1, h⟩ : ℕ) + 1 else n + 1

private lemma rankBoundary_lt_succ {n k : ℕ} {r : Fin k → Fin n} (hr : StrictMono r)
    (i : Fin (k + 1)) :
    rankBoundary n r (i : ℕ) < rankBoundary n r ((i : ℕ) + 1) := by
  have hi := i.isLt
  dsimp [rankBoundary]
  by_cases h0 : (i : ℕ) = 0
  · rw [ite_eq_left h0]
    split_ifs <;> exact Nat.succ_pos _
  · have hprev : (i : ℕ) - 1 < k := by omega
    rw [ite_eq_right h0, dite_eq_left hprev]
    split_ifs with hk
    · have hlt : (⟨(i : ℕ) - 1, hprev⟩ : Fin k) < ⟨(i : ℕ), hk⟩ :=
        Fin.lt_def.mpr (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos)
      exact Nat.add_lt_add_right (Fin.lt_def.mp (hr hlt)) 1
    · exact Nat.add_lt_add_right (r ⟨(i : ℕ) - 1, hprev⟩).isLt 1

private lemma jointOrderStatRankStep_add_one {n k : ℕ} {r : Fin k → Fin n} (hr : StrictMono r)
    (i : Fin (k + 1)) :
    jointOrderStatRankStep n r i + 1 =
      rankBoundary n r ((i : ℕ) + 1) - rankBoundary n r (i : ℕ) := by
  have hlt := rankBoundary_lt_succ hr i
  have heq : jointOrderStatRankStep n r i =
      rankBoundary n r ((i : ℕ) + 1) - rankBoundary n r (i : ℕ) - 1 := by
    rw [jointOrderStatRankStep_apply]
    dsimp [rankBoundary]
    by_cases h0 : (i : ℕ) = 0
    · simp [h0]
    · have hprev : (i : ℕ) - 1 < k := by omega
      simp [h0, hprev]
  omega

private lemma sum_jointOrderStatRankStep_add_k {n k : ℕ} {r : Fin k → Fin n} (hr : StrictMono r) :
    (∑ i : Fin (k + 1), jointOrderStatRankStep n r i) + k = n := by
  have hsum1 : ∑ i : Fin (k + 1), (jointOrderStatRankStep n r i + 1) =
      (∑ i : Fin (k + 1), jointOrderStatRankStep n r i) + (k + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have htel : ∀ m : ℕ, m ≤ k + 1 →
      ∑ j ∈ Finset.range m, (rankBoundary n r (j + 1) - rankBoundary n r j) =
        rankBoundary n r m - rankBoundary n r 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_le : m ≤ k := by omega
      have hprev := ih (by omega)
      have hstep := rankBoundary_lt_succ hr ⟨m, by omega⟩
      have hstep' : rankBoundary n r m < rankBoundary n r (m + 1) := hstep
      have h0_le : rankBoundary n r 0 ≤ rankBoundary n r m := by
        dsimp [rankBoundary]; simp
      rw [Finset.sum_range_succ, hprev]
      omega
  have hfin : ∑ i : Fin (k + 1), (jointOrderStatRankStep n r i + 1) =
      rankBoundary n r (k + 1) - rankBoundary n r 0 := by
    calc ∑ i : Fin (k + 1), (jointOrderStatRankStep n r i + 1)
        = ∑ i : Fin (k + 1), (rankBoundary n r ((i : ℕ) + 1) - rankBoundary n r (i : ℕ)) :=
          Finset.sum_congr rfl fun i _ ↦ jointOrderStatRankStep_add_one hr i
      _ = ∑ j ∈ Finset.range (k + 1), (rankBoundary n r (j + 1) - rankBoundary n r j) :=
          Fin.sum_univ_eq_sum_range (fun j ↦ rankBoundary n r (j + 1) - rankBoundary n r j) (k + 1)
      _ = rankBoundary n r (k + 1) - rankBoundary n r 0 := htel (k + 1) le_rfl
  have hb0 : rankBoundary n r 0 = 0 := by simp [rankBoundary]
  have hbk : rankBoundary n r (k + 1) = n + 1 := by simp [rankBoundary]
  rw [hb0, hbk] at hfin
  omega

private lemma eq_id_of_strictMono_fin {n : ℕ} {r : Fin n → Fin n} (hr : StrictMono r) :
    r = id := by
  have hsum := sum_jointOrderStatRankStep_add_k hr
  have hzero_sum : ∑ i : Fin (n + 1), jointOrderStatRankStep n r i = 0 := by omega
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), jointOrderStatRankStep n r i = 0 :=
    Finset.sum_eq_zero_iff.mp hzero_sum
  have hrec : ∀ m : ℕ, m ≤ n + 1 → rankBoundary n r m = m := by
    intro m hm
    induction m with
    | zero => simp [rankBoundary]
    | succ m ih =>
      have hi := jointOrderStatRankStep_add_one hr ⟨m, by omega⟩
      have hz := hzero ⟨m, by omega⟩ (Finset.mem_univ _)
      have hprev := ih (by omega)
      have hlt := rankBoundary_lt_succ hr ⟨m, by omega⟩
      have hstep : jointOrderStatRankStep n r ⟨m, by omega⟩ + 1 =
          rankBoundary n r (m + 1) - rankBoundary n r m := hi
      have hlt' : rankBoundary n r m < rankBoundary n r (m + 1) := hlt
      omega
  funext j
  have hj := hrec ((j : ℕ) + 1) (by omega)
  dsimp [rankBoundary] at hj
  simp only [j.isLt, ↓reduceIte] at hj
  exact Fin.ext (by change (r j : ℕ) = (j : ℕ); omega)

private lemma mergeExponents_rankStep {n m : ℕ} {r : Fin m → Fin n} {i₀ : Fin (m + 1)}
    {x₀ : Fin n} (hr' : StrictMono (i₀.insertNth x₀ r)) :
    mergeExponents i₀ (jointOrderStatRankStep n (i₀.insertNth x₀ r)) =
      jointOrderStatRankStep n r := by
  have hr : StrictMono r := (strictMono_insertNth_iff i₀ x₀ r).mp hr' |>.1
  funext u
  by_cases hu : u = i₀
  · subst u
    simp only [mergeExponents, Fin.insertNth_apply_same]
    have h1 := jointOrderStatRankStep_add_one hr' i₀.castSucc
    have h2 := jointOrderStatRankStep_add_one hr' i₀.succ
    have h3 := jointOrderStatRankStep_add_one hr i₀
    have hlow : rankBoundary n (i₀.insertNth x₀ r) (i₀.castSucc : ℕ) =
        rankBoundary n r (i₀ : ℕ) := by
      dsimp [rankBoundary]
      by_cases h0 : (i₀ : ℕ) = 0
      · simp [h0]
      · have hm1 : (i₀ : ℕ) - 1 < m := by omega
        have hm2 : (i₀ : ℕ) - 1 < m + 1 := by omega
        rw [ite_eq_right h0, dite_eq_left hm2, ite_eq_right h0, dite_eq_left hm1]
        have hidx : (⟨(i₀ : ℕ) - 1, hm2⟩ : Fin (m + 1)) = i₀.succAbove ⟨(i₀ : ℕ) - 1, hm1⟩ := by
          ext
          rw [Fin.succAbove_of_castSucc_lt]
          · simp
          · exact Fin.lt_def.mpr (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos)
        rw [hidx, i₀.insertNth_apply_succAbove]
    have hmid : rankBoundary n (i₀.insertNth x₀ r) ((i₀.castSucc : ℕ) + 1) =
        rankBoundary n (i₀.insertNth x₀ r) (i₀.succ : ℕ) := rfl
    have hhigh : rankBoundary n (i₀.insertNth x₀ r) ((i₀.succ : ℕ) + 1) =
        rankBoundary n r ((i₀ : ℕ) + 1) := by
      dsimp [rankBoundary]
      split_ifs with h1' h2'
      · have hidx : (⟨(i₀ : ℕ) + 1, h1'⟩ : Fin (m + 1)) = i₀.succAbove ⟨(i₀ : ℕ), h2'⟩ := by
          ext; rw [Fin.succAbove_of_le_castSucc]; · simp
          · exact Fin.le_def.mpr le_rfl
        rw [hidx, i₀.insertNth_apply_succAbove]
      · omega
      · omega
      · rfl
    have hlt1 := rankBoundary_lt_succ hr' i₀.castSucc
    have hlt2 := rankBoundary_lt_succ hr' i₀.succ
    omega
  · obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hu
    simp only [mergeExponents, Fin.insertNth_apply_succAbove]
    rcases lt_or_ge (v : ℕ) (i₀ : ℕ) with hv | hv
    · have hu' : i₀.succAbove v = v.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hv)
      have hs : i₀.castSucc.succAbove (i₀.succAbove v) = v.castSucc.castSucc := by
        rw [hu']; exact Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hv)
      rw [hs, hu', jointOrderStatRankStep_apply, jointOrderStatRankStep_apply]
      have hlt1 : (v.castSucc.castSucc : ℕ) < m + 1 := Nat.lt_succ_of_lt v.isLt
      have hlt2 : (v.castSucc : ℕ) < m := v.isLt
      rw [dite_eq_left hlt1, dite_eq_left hlt2]
      have heq1 : (⟨(v.castSucc.castSucc : ℕ), hlt1⟩ : Fin (m + 1)) = i₀.succAbove v := by
        rw [hu']; rfl
      change _ - (if h0 : (v.castSucc.castSucc : ℕ) = 0 then _ else _) - 1 =
        _ - (if h0 : (v.castSucc : ℕ) = 0 then _ else _) - 1
      rw [show (⟨(v.castSucc.castSucc : ℕ), hlt1⟩ : Fin (m + 1)) = i₀.succAbove v from heq1,
        Fin.insertNth_apply_succAbove]
      congr 2
      by_cases h0 : (v.castSucc : ℕ) = 0
      · have h0' : (v.castSucc.castSucc : ℕ) = 0 := h0
        rw [dite_eq_left h0', dite_eq_left h0]
      · have h0' : (v.castSucc.castSucc : ℕ) ≠ 0 := h0
        rw [dite_eq_right h0', dite_eq_right h0]
        have heq2 : (⟨(v.castSucc.castSucc : ℕ) - 1, by omega⟩ : Fin (m + 1)) =
            i₀.succAbove ⟨(v : ℕ) - 1, by omega⟩ := by
          ext; rw [Fin.succAbove_of_castSucc_lt]; · simp
          · rw [Fin.lt_def]; simp; omega
        rw [heq2, Fin.insertNth_apply_succAbove]
        rfl
    · have hu' : i₀.succAbove v = v.succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hv)
      have hs : i₀.castSucc.succAbove (i₀.succAbove v) = v.succ.succ := by
        rw [hu']; exact Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))
      rw [hs, hu', jointOrderStatRankStep_apply, jointOrderStatRankStep_apply]
      have hne1 : (v.succ.succ : ℕ) ≠ 0 := by simp
      have hne2 : (v.succ : ℕ) ≠ 0 := by simp
      rw [dite_eq_right hne1, dite_eq_right hne2]
      have hlow : (⟨(v.succ.succ : ℕ) - 1, by omega⟩ : Fin (m + 1)) = i₀.succAbove v := by
        rw [hu']; ext; simp
      rw [hlow, Fin.insertNth_apply_succAbove]
      congr 2
      · by_cases h1' : (v.succ.succ : ℕ) < m + 1
        · have h2' : (v.succ : ℕ) < m := by simp only [Fin.val_succ] at h1' ⊢; omega
          rw [dite_eq_left h1', dite_eq_left h2']
          have hup : (⟨(v.succ.succ : ℕ), h1'⟩ : Fin (m + 1)) =
              i₀.succAbove ⟨(v : ℕ) + 1, h2'⟩ := by
            ext; rw [Fin.succAbove_of_le_castSucc]; · simp
            · rw [Fin.le_def]; simp; omega
          rw [hup, Fin.insertNth_apply_succAbove]
          rfl
        · have h2' : ¬ (v.succ : ℕ) < m := by simp only [Fin.val_succ] at h1' ⊢; omega
          rw [dite_eq_right h1', dite_eq_right h2']

private lemma map_subtuple_orderStatistics_pi_uniformMeasure {n k : ℕ}
    {r : Fin k → Fin n} (hr : StrictMono r) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).map
        (fun u (j : Fin k) ↦ orderStatistic (r j) u) =
      (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)).withDensity
        (fun u ↦ ENNReal.ofReal
          (uniformOrderStatPDF (n ! : ℝ) (jointOrderStatRankStep n r) u)) := by
  have hkn : k ≤ n := by
    have := sum_jointOrderStatRankStep_add_k hr
    omega
  suffices ∀ d : ℕ, ∀ {k : ℕ}, k + d = n → ∀ (r : Fin k → Fin n), StrictMono r →
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).map
          (fun u (j : Fin k) ↦ orderStatistic (r j) u) =
        (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)).withDensity
          (fun u ↦ ENNReal.ofReal
            (uniformOrderStatPDF (n ! : ℝ) (jointOrderStatRankStep n r) u)) from
    this (n - k) (by omega) r hr
  intro d
  induction d with
  | zero =>
    intro k hk r hr
    have hk_eq : k = n := by omega
    subst hk_eq
    have hid : r = id := eq_id_of_strictMono_fin hr
    subst hid
    have hbase := map_orderStatistics_pi_uniformMeasure k
    change (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1).map
        (fun x i ↦ orderStatistic i x) = _
    rw [hbase]
    congr 1
    funext y
    unfold uniformOrderStatPDF
    by_cases hy : StrictMono y ∧ ∀ j, y j ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy, ite_eq_left hy]
      simp_rw [jointOrderStatRankStep_id_eq_zero k, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, Finset.prod_const_one, mul_one, ENNReal.ofReal_natCast]
    · rw [Set.indicator_of_notMem hy, ite_eq_right hy, ENNReal.ofReal_zero]
  | succ d ih =>
    intro k hk r hr
    have hsum := sum_jointOrderStatRankStep_add_k hr
    have hpos : 0 < ∑ i : Fin (k + 1), jointOrderStatRankStep n r i := by omega
    obtain ⟨i₀, _, hi₀⟩ : ∃ i₀ ∈ (Finset.univ : Finset (Fin (k + 1))),
        0 < jointOrderStatRankStep n r i₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin (k + 1), jointOrderStatRankStep n r i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hall i hi)
      omega
    have hstep_eq := jointOrderStatRankStep_add_one hr i₀
    have hupper_le : rankBoundary n r ((i₀ : ℕ) + 1) ≤ n + 1 := by
      dsimp [rankBoundary]
      split_ifs with hlt
      · exact Nat.add_le_add_right (r ⟨i₀, hlt⟩).isLt.le 1
      · exact le_rfl
    let x₀ : Fin n := ⟨rankBoundary n r (i₀ : ℕ), by omega⟩
    let r' : Fin (k + 1) → Fin n := i₀.insertNth x₀ r
    have hr' : StrictMono r' := by
      rw [strictMono_insertNth_iff]
      refine ⟨hr, ?_, ?_⟩
      · intro h0
        rw [Fin.lt_def]
        dsimp [x₀, rankBoundary]
        have hprev : (i₀ : ℕ) - 1 < k := by omega
        simp [h0, hprev]
      · intro hk_lt
        rw [Fin.lt_def]
        have hup : rankBoundary n r ((i₀ : ℕ) + 1) = (r ⟨i₀, hk_lt⟩ : ℕ) + 1 := by
          dsimp [rankBoundary]
          simp [hk_lt]
        change rankBoundary n r (i₀ : ℕ) < (r ⟨i₀, hk_lt⟩ : ℕ)
        omega
    have hih := ih (k := k + 1) (by omega) r' hr'
    have hcomp : (fun u (j : Fin k) ↦ orderStatistic (r j) u) =
        (fun y : Fin (k + 1) → ℝ ↦ y ∘ i₀.succAbove) ∘
          (fun u (j : Fin (k + 1)) ↦ orderStatistic (r' j) u) := by
      funext u j
      simp [r', i₀.insertNth_apply_succAbove]
    have hm1 : Measurable (fun y : Fin (k + 1) → ℝ ↦ y ∘ i₀.succAbove) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i₀.succAbove j)
    have hm2 : Measurable (fun u : Fin n → ℝ ↦ fun j : Fin (k + 1) ↦ orderStatistic (r' j) u) :=
      by fun_prop
    rw [hcomp, ← Measure.map_map hm1 hm2, hih,
      map_succAbove_withDensity_uniformOrderStatPDF (Nat.cast_nonneg _) _ i₀,
      mergeExponents_rankStep hr']

end JointDensityHelpers

section JointOrderStatistics

variable {n k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
  {X : Fin n → Ω → ℝ}

/-- Joint pushforward law of any strictly increasing subtuple of order statistics
`(X_{(r 0)}, ..., X_{(r (k - 1))})` for `n` independent and identically distributed random
variables with common Lebesgue density `f`: its distribution on `Fin k → ℝ` is product Lebesgue
measure weighted by `jointOrderStatisticPDF r f (cdf μ)`. -/
theorem map_subtuple_orderStatistics_iid_eq_withDensity [IsProbabilityMeasure μ]
    {r : Fin k → Fin n} (hr : StrictMono r)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) :
    P.map (fun ω (j : Fin k) ↦ orderStatistic (r j) (fun m ↦ X m ω)) =
      (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (jointOrderStatisticPDF r f (cdf μ) x)) := by
  classical
  have hnoAtoms : NullSingletonClass μ := by
    rw [hμ]
    infer_instance
  let U := uniformMeasure 0 1
  have hU : U = volume.restrict (Ioo (0 : ℝ) 1) := by
    dsimp [U]
    rw [uniformMeasure_eq_smul]
    norm_num
    exact MeasureTheory.restrict_Ioo_eq_restrict_Ioc.symm
  have hquantile : U.map μ.quantile = μ := by
    rw [hU]
    exact μ.map_quantile_volume_Ioo
  have hmemU : ∀ᵐ u ∂U, u ∈ Ioo (0 : ℝ) 1 := by
    rw [hU]
    exact ae_restrict_mem measurableSet_Ioo
  have hmem_pi : ∀ᵐ v ∂Measure.pi (fun _ : Fin n ↦ U), ∀ m, v m ∈ Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun m ↦ Measure.tendsto_eval_ae_ae.eventually hmemU
  let S_r : (Fin n → ℝ) → (Fin k → ℝ) := fun v j ↦ orderStatistic (r j) v
  have hSr_meas : Measurable S_r := by fun_prop
  let Q : (Fin k → ℝ) → (Fin k → ℝ) := fun u j ↦ μ.quantile (u j)
  have hQ_meas : Measurable Q := measurable_pi_iff.mpr fun j ↦
    μ.measurable_quantile.comp (measurable_pi_apply j)
  have hpi := hindep.hasLaw_pi hlaw
  have hstep1 : P.map (fun ω (j : Fin k) ↦ orderStatistic (r j) (fun m ↦ X m ω)) =
      (Measure.pi fun _ : Fin n ↦ μ).map S_r :=
    ((hasLaw_map hSr_meas.aemeasurable).comp hpi).map_eq
  have hstep2 : (Measure.pi fun _ : Fin n ↦ μ).map S_r =
      ((Measure.pi fun _ : Fin n ↦ U).map S_r).map Q := by
    calc (Measure.pi fun _ : Fin n ↦ μ).map S_r
        = ((Measure.pi fun _ : Fin n ↦ U).map fun v m ↦ μ.quantile (v m)).map S_r := by
          rw [Measure.pi_map_pi fun _ ↦ μ.measurable_quantile.aemeasurable, hquantile]
      _ = (Measure.pi fun _ : Fin n ↦ U).map (fun v ↦ S_r (fun m ↦ μ.quantile (v m))) := by
          rw [Measure.map_map hSr_meas (by fun_prop)]
          rfl
      _ = (Measure.pi fun _ : Fin n ↦ U).map (fun v ↦ Q (S_r v)) := by
          apply Measure.map_congr
          filter_upwards [hmem_pi] with v hv
          funext j
          exact orderStatistic_comp_of_monotoneOn μ.quantile μ.monotoneOn_quantile hv (r j)
      _ = ((Measure.pi fun _ : Fin n ↦ U).map S_r).map Q := by
          rw [Measure.map_map hQ_meas hSr_meas]
          rfl
  rw [hstep1, hstep2, map_subtuple_orderStatistics_pi_uniformMeasure hr]
  let g : (Fin k → ℝ) → ℝ := fun u ↦
    (n ! : ℝ) * ∏ i : Fin (k + 1),
      jointOrderStatGap id u i ^ jointOrderStatRankStep n r i /
        ((jointOrderStatRankStep n r i).factorial : ℝ)
  have hg_meas : Measurable g := by
    refine measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ ?_)
    have hgap : Measurable (fun u : Fin k → ℝ ↦ jointOrderStatGap id u i) := by
      simp only [jointOrderStatGap_apply, id_eq]
      refine Measurable.sub ?_ ?_
      · by_cases h : (i : ℕ) < k
        · simp only [dite_eq_left h]
          exact measurable_pi_apply (⟨(i : ℕ), h⟩ : Fin k)
        · simp only [dite_eq_right h]
          exact measurable_const
      · by_cases h0 : (i : ℕ) = 0
        · simp only [dite_eq_left h0]
          exact measurable_const
        · simp only [dite_eq_right h0]
          exact measurable_pi_apply (⟨(i : ℕ) - 1, by omega⟩ : Fin k)
    exact (hgap.pow_const _).div_const _
  ext A hA
  rw [Measure.map_apply hQ_meas hA, withDensity_apply _ (hQ_meas hA), withDensity_apply _ hA]
  let Ψ : (Fin k → ℝ) → ℝ≥0∞ := fun x ↦
    if x ∈ A ∧ StrictMono x then ENNReal.ofReal (g (fun j ↦ cdf μ (x j))) else 0
  have hΨ_meas : Measurable Ψ := by
    have hcdf_vec : Measurable (fun x : Fin k → ℝ ↦ fun j ↦ cdf μ (x j)) :=
      measurable_pi_iff.mpr fun j ↦ (cdf μ).mono.measurable.comp (measurable_pi_apply j)
    exact Measurable.ite (hA.inter measurableSet_setOf_strictMono)
      ((hg_meas.comp hcdf_vec).ennreal_ofReal) measurable_const
  have hlhs : (∫⁻ u in Q ⁻¹' A,
        ENNReal.ofReal (uniformOrderStatPDF (n ! : ℝ) (jointOrderStatRankStep n r) u)
          ∂Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) =
      ∫⁻ u, Ψ (Q u) ∂Measure.pi (fun _ : Fin k ↦ U) := by
    have hU_pi : Measure.pi (fun _ : Fin k ↦ U) =
        (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)).restrict
          (Set.univ.pi fun _ : Fin k ↦ Ioo (0 : ℝ) 1) := by
      simp_rw [hU]
      exact (Measure.restrict_pi_pi _ _).symm
    rw [hU_pi, ← lintegral_indicator (hQ_meas hA),
      ← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Set.univ.pi fun _ : Fin k ↦ Ioo (0 : ℝ) 1
    · have hu_all : ∀ j, u j ∈ Ioo (0 : ℝ) 1 := fun j ↦ hu j (Set.mem_univ j)
      rw [Set.indicator_of_mem hu]
      have hstrict_iff : StrictMono u ↔ StrictMono (Q u) := by
        have hqm := μ.strictMonoOn_quantile_of_noAtoms
        constructor
        · intro hsu a b hab
          exact hqm (hu_all a) (hu_all b) (hsu hab)
        · intro hsq a b hab
          by_contra hnot
          push Not at hnot
          exact (not_lt_of_ge (hqm.monotoneOn (hu_all b) (hu_all a) hnot)) (hsq hab)
      have hcdf_Q : (fun j ↦ cdf μ (Q u j)) = u := by
        funext j
        exact μ.cdf_quantile_of_noAtoms (hu_all j).1 (hu_all j).2
      by_cases hQA : Q u ∈ A
      · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hQA)]
        dsimp [Ψ, uniformOrderStatPDF]
        by_cases hsu : StrictMono u
        · have hsq : StrictMono (Q u) := hstrict_iff.mp hsu
          have hc1 : StrictMono u ∧ ∀ j, u j ∈ Ioo (0 : ℝ) 1 := ⟨hsu, hu_all⟩
          have hc2 : Q u ∈ A ∧ StrictMono (Q u) := ⟨hQA, hsq⟩
          rw [ite_eq_left hc1, ite_eq_left hc2, hcdf_Q]
        · have hnsq : ¬ StrictMono (Q u) := fun hsq ↦ hsu (hstrict_iff.mpr hsq)
          have hc1 : ¬ (StrictMono u ∧ ∀ j, u j ∈ Ioo (0 : ℝ) 1) := fun hc ↦ hsu hc.1
          have hc2 : ¬ (Q u ∈ A ∧ StrictMono (Q u)) := fun hc ↦ hnsq hc.2
          rw [ite_eq_right hc1, ite_eq_right hc2, ENNReal.ofReal_zero]
      · rw [Set.indicator_of_notMem (fun hmem ↦ hQA (Set.mem_preimage.mp hmem))]
        have hc2 : ¬ (Q u ∈ A ∧ StrictMono (Q u)) := fun hc ↦ hQA hc.1
        dsimp [Ψ]
        rw [ite_eq_right hc2]
    · rw [Set.indicator_of_notMem hu]
      have hnot_all : ¬ ∀ j, u j ∈ Ioo (0 : ℝ) 1 := fun hall ↦ hu fun j _ ↦ hall j
      have hc1 : ¬ (StrictMono u ∧ ∀ j, u j ∈ Ioo (0 : ℝ) 1) := fun hc ↦ hnot_all hc.2
      dsimp [uniformOrderStatPDF]
      simp only [Set.indicator_apply, ite_eq_right hc1, ENNReal.ofReal_zero, ite_self]
  have hrhs : (∫⁻ x in A, ENNReal.ofReal (jointOrderStatisticPDF r f (cdf μ) x)
        ∂Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) =
      ∫⁻ u, Ψ (Q u) ∂Measure.pi (fun _ : Fin k ↦ U) := by
    have hprod_eq : (∫⁻ x in A, ENNReal.ofReal (jointOrderStatisticPDF r f (cdf μ) x)
          ∂Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) =
        ∫⁻ x, (∏ j : Fin k, ENNReal.ofReal (f (x j))) * Ψ x
          ∂Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ) := by
      rw [← lintegral_indicator hA]
      refine lintegral_congr fun x ↦ ?_
      have hf_prod_nn : 0 ≤ ∏ j : Fin k, f (x j) :=
        Finset.prod_nonneg fun j _ ↦ hf_nn (x j)
      have hf_prod_ofReal : ENNReal.ofReal (∏ j : Fin k, f (x j)) =
          ∏ j : Fin k, ENNReal.ofReal (f (x j)) :=
        ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hf_nn (x j)
      by_cases hx : x ∈ A ∧ StrictMono x
      · rw [Set.indicator_of_mem hx.1, jointOrderStatisticPDF_apply, ite_eq_left hx.2]
        dsimp [Ψ]
        rw [ite_eq_left hx, ← hf_prod_ofReal, ← ENNReal.ofReal_mul hf_prod_nn]
        congr 1
        dsimp [g]
        have hg_eq : (∏ i : Fin (k + 1),
            jointOrderStatGap (cdf μ) x i ^ jointOrderStatRankStep n r i /
              ((jointOrderStatRankStep n r i).factorial : ℝ)) =
            ∏ i : Fin (k + 1),
              jointOrderStatGap id (fun j ↦ cdf μ (x j)) i ^ jointOrderStatRankStep n r i /
                ((jointOrderStatRankStep n r i).factorial : ℝ) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [jointOrderStatGap_apply]
        rw [hg_eq]
        ring
      · dsimp [Ψ]
        rw [ite_eq_right hx, mul_zero]
        by_cases hxA : x ∈ A
        · have hnx : ¬ StrictMono x := fun hs ↦ hx ⟨hxA, hs⟩
          rw [Set.indicator_of_mem hxA, jointOrderStatisticPDF_apply, ite_eq_right hnx,
            ENNReal.ofReal_zero]
        · rw [Set.indicator_of_notMem hxA]
    have hμ_pi : Measure.pi (fun _ : Fin k ↦ μ) =
        (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)).withDensity
          (fun x ↦ ∏ j : Fin k, ENNReal.ofReal (f (x j))) := by
      have hfactor : ∀ _ : Fin k, SigmaFinite
          ((volume : Measure ℝ).withDensity (fun y ↦ ENNReal.ofReal (f y))) := fun _ ↦ by
        rw [← hμ]; infer_instance
      let _ := hfactor
      conv_lhs => rw [show (fun _ : Fin k ↦ μ) =
        fun _ : Fin k ↦ (volume : Measure ℝ).withDensity (fun y ↦ ENNReal.ofReal (f y)) from
          funext fun _ ↦ hμ]
      exact TauCeti.pi_withDensity (fun _ : Fin k ↦ (volume : Measure ℝ))
        (fun _ ↦ hf_meas.ennreal_ofReal)
    have h2 : (∫⁻ x, (∏ j : Fin k, ENNReal.ofReal (f (x j))) * Ψ x
          ∂Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) =
        ∫⁻ x, Ψ x ∂Measure.pi (fun _ : Fin k ↦ μ) := by
      have hw_meas : Measurable (fun x : Fin k → ℝ ↦ ∏ j : Fin k, ENNReal.ofReal (f (x j))) :=
        Finset.measurable_prod _ fun j _ ↦ hf_meas.ennreal_ofReal.comp (measurable_pi_apply j)
      conv_rhs => rw [hμ_pi]
      exact (lintegral_withDensity_eq_lintegral_mul _ hw_meas hΨ_meas).symm
    have h3 : (∫⁻ x, Ψ x ∂Measure.pi (fun _ : Fin k ↦ μ)) =
        ∫⁻ u, Ψ (Q u) ∂Measure.pi (fun _ : Fin k ↦ U) := by
      have hQ_pi : (Measure.pi fun _ : Fin k ↦ U).map Q = Measure.pi (fun _ : Fin k ↦ μ) := by
        dsimp [Q]
        rw [Measure.pi_map_pi fun _ ↦ μ.measurable_quantile.aemeasurable, hquantile]
      conv_lhs => rw [← hQ_pi]
      exact lintegral_map hΨ_meas hQ_meas
    rw [hprod_eq, h2, h3]
  rw [hlhs, hrhs]

/-- Joint pushforward law of the full sorted sample `(X_{(0)}, ..., X_{(n - 1)})` for `n`
independent and identically distributed random variables with common Lebesgue density `f`: its
distribution on `Fin n → ℝ` is product Lebesgue measure weighted by `fullOrderStatisticPDF n f`. -/
theorem map_orderStatistics_iid_eq_withDensity [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) :
    P.map (fun ω (i : Fin n) ↦ orderStatistic i (fun m ↦ X m ω)) =
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (fullOrderStatisticPDF n f x)) := by
  have h := map_subtuple_orderStatistics_iid_eq_withDensity (r := (id : Fin n → Fin n))
    strictMono_id hf_meas hf_nn hμ hindep hlaw
  simpa only [id_eq, jointOrderStatisticPDF_id_eq_fullOrderStatisticPDF] using h

end JointOrderStatistics

/-! ### Section 2.3: Shifted Incomplete Beta Identities -/

/-- Shifted incomplete beta integral
`(B(p, q))⁻¹ * ∫ x in a..y, (x - a) ^ (p - 1) * (b - x) ^ (q - 1)` for natural shape parameters
`p, q` and real endpoints `a, b, y`. -/
def shiftedIncompleteBeta (a b y : ℝ) (p q : ℕ) : ℝ :=
  (beta (p : ℝ) (q : ℝ))⁻¹ * ∫ x in a..y, (x - a) ^ (p - 1) * (b - x) ^ (q - 1)

/-- Unfolding identity for `shiftedIncompleteBeta`. -/
theorem shiftedIncompleteBeta_def (a b y : ℝ) (p q : ℕ) :
    shiftedIncompleteBeta a b y p q =
      (beta (p : ℝ) (q : ℝ))⁻¹ * ∫ x in a..y, (x - a) ^ (p - 1) * (b - x) ^ (q - 1) :=
  (rfl)

@[simp, grind =]
theorem shiftedIncompleteBeta_apply (a b y : ℝ) (p q : ℕ) :
    shiftedIncompleteBeta a b y p q =
      (beta (p : ℝ) (q : ℝ))⁻¹ * ∫ x in a..y, (x - a) ^ (p - 1) * (b - x) ^ (q - 1) :=
  (rfl)

/-- Closed-form binomial-sum representation of `shiftedIncompleteBeta a b y p q` indexed over
`Finset.range q`, valid for all positive integers `p, q ≥ 1` and all `a, b, y : ℝ`. -/
theorem shiftedIncompleteBeta_eq_sum_range (a b y : ℝ) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    shiftedIncompleteBeta a b y p q =
      ∑ j ∈ Finset.range q,
        ((p + q - 1).choose j : ℝ) * (y - a) ^ (p + q - 1 - j) * (b - y) ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [shiftedIncompleteBeta_apply]
  have hm : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hr : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
  have hsub : m + 1 + (r + 1) - 1 = m + r + 1 := by omega
  rw [hm, hr, Nat.add_sub_cancel, Nat.add_sub_cancel, hsub]
  exact intervalIntegral_sub_pow_mul_sub_pow_eq_sum a b y m r

/-- Closed-form binomial-tail representation of `shiftedIncompleteBeta a b y p q` indexed over
`Finset.Icc p (p + q - 1)`, valid for all positive integers `p, q ≥ 1` and all `a, b, y : ℝ`. -/
theorem shiftedIncompleteBeta_eq_sum_Icc (a b y : ℝ) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    shiftedIncompleteBeta a b y p q =
      ∑ j ∈ Finset.Icc p (p + q - 1),
        ((p + q - 1).choose j : ℝ) * (y - a) ^ j * (b - y) ^ (p + q - 1 - j) := by
  rw [shiftedIncompleteBeta_eq_sum_range a b y hp hq]
  refine Finset.sum_bij (fun j _ ↦ p + q - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨p + q - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    have hle : j ≤ p + q - 1 := by omega
    have hsub : p + q - 1 - (p + q - 1 - j) = j := by omega
    rw [Nat.choose_symm hle, hsub]

end Papers.arxiv_2511_04784
