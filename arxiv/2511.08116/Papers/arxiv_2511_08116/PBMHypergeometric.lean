module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "A diffusion model
   of surface soil pollution based on planar finite-velocity stochastic motion with random
   lifetime", arXiv:2511.08116, https://arxiv.org/abs/2511.08116v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Generalized Hypergeometric Function `${}_1F_2` and Mellin–Beta Series Identities

This module formalizes the generalized hypergeometric series `${}_1F_2(\xi; \eta, \zeta; z)` and
establishes the analytical series, derivative, and Euler Beta continuation
lemmas used to evaluate the Prudnikov–Brychkov–Marichev Laplace transform in
`Papers.arxiv_2511_08116.PBMLaplaceIntegral`.

## Main declarations

* `Papers.arxiv_2511_08116.generalizedHypergeometric1F2`,
  `Papers.arxiv_2511_08116.generalizedHypergeometric1F2_def`,
  `Papers.arxiv_2511_08116.generalizedHypergeometric1F2_zero`,
  `Papers.arxiv_2511_08116.summable_generalizedHypergeometric1F2`:
  the generalized hypergeometric series `${}_1F_2(\xi; \eta, \zeta; z)`.

## Source correspondence

* `RandomLifetime.tex`:
  - `\label{1F2}`: `generalizedHypergeometric1F2`, `generalizedHypergeometric1F2_def`,
    `generalizedHypergeometric1F2_zero`.

## Formalization Notes

None in the definition of `${}_1F_2`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Real Nat Interval

namespace Papers.arxiv_2511_08116

/-! ### Generalized hypergeometric function `${}_1F_2` -/

/-- Generalized hypergeometric function
`${}_1F_2(\xi; \eta, \zeta; z) = \sum_{n=0}^{\infty}
\frac{(\xi)_n}{(\eta)_n (\zeta)_n} \frac{z^n}{n!}`
defined via the ascending Pochhammer symbol `ascPochhammer ℝ n`. -/
def generalizedHypergeometric1F2 (xi eta zeta z : ℝ) : ℝ :=
  ∑' n : ℕ,
    ((ascPochhammer ℝ n).eval xi /
      ((ascPochhammer ℝ n).eval eta * (ascPochhammer ℝ n).eval zeta)) *
    (z ^ n / n.factorial)

/-- Unfolding formula for `generalizedHypergeometric1F2`. -/
theorem generalizedHypergeometric1F2_def (xi eta zeta z : ℝ) :
    generalizedHypergeometric1F2 xi eta zeta z =
      ∑' n : ℕ,
        ((ascPochhammer ℝ n).eval xi /
          ((ascPochhammer ℝ n).eval eta * (ascPochhammer ℝ n).eval zeta)) *
        (z ^ n / n.factorial) := rfl

/-- Evaluation of `generalizedHypergeometric1F2` at `z = 0`. -/
@[simp]
theorem generalizedHypergeometric1F2_zero (xi eta zeta : ℝ) :
    generalizedHypergeometric1F2 xi eta zeta 0 = 1 := by
  rw [generalizedHypergeometric1F2_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

lemma ascPochhammer_eval_ne_zero_of_forall {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) (n : ℕ) :
    (ascPochhammer ℝ n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩
  exact hc k (by linear_combination hkc)

/-- Absolute summability of the `${}_1F_2(\xi; \eta, \zeta; z)` power series for all `z : ℝ`
whenever the lower parameters `η, ζ` avoid nonpositive integers. -/
theorem summable_generalizedHypergeometric1F2 (xi : ℝ) {eta zeta : ℝ}
    (heta : ∀ n : ℕ, eta + n ≠ 0) (hzeta : ∀ n : ℕ, zeta + n ≠ 0) (z : ℝ) :
    Summable fun n : ℕ ↦
      ((ascPochhammer ℝ n).eval xi /
        ((ascPochhammer ℝ n).eval eta * (ascPochhammer ℝ n).eval zeta)) *
      (z ^ n / n.factorial) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * (|xi| + |eta| + |zeta| + |z| + 2))
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_ne_zero (by omega)
  have hn_gt : 8 * (|xi| + |eta| + |zeta| + |z| + 2) < (n : ℝ) :=
    hN.trans (by exact_mod_cast Nat.lt_of_succ_le hn)
  have heta_n : (ascPochhammer ℝ n).eval eta ≠ 0 := ascPochhammer_eval_ne_zero_of_forall heta n
  have hzeta_n : (ascPochhammer ℝ n).eval zeta ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hzeta n
  have heta_n1 : eta + n ≠ 0 := heta n
  have hzeta_n1 : zeta + n ≠ 0 := hzeta n
  have hfact_n : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hstep :
      (((ascPochhammer ℝ (n + 1)).eval xi /
        ((ascPochhammer ℝ (n + 1)).eval eta * (ascPochhammer ℝ (n + 1)).eval zeta)) *
        (z ^ (n + 1) / (n + 1).factorial)) =
      (((ascPochhammer ℝ n).eval xi /
        ((ascPochhammer ℝ n).eval eta * (ascPochhammer ℝ n).eval zeta)) *
        (z ^ n / n.factorial)) *
      (((xi + n) * z) / ((eta + n) * (zeta + n) * (n + 1))) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [heta_n, hzeta_n, heta_n1, hzeta_n1, hfact_n, hn1_ne]
  rw [hstep, norm_mul, mul_comm (1 / 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul]
  have hxi_le : |xi + n| ≤ 2 * (n : ℝ) := by
    calc |xi + n| ≤ |xi| + |(n : ℝ)| := abs_add_le _ _
      _ = |xi| + n := by rw [abs_of_pos hn_pos]
      _ ≤ 2 * (n : ℝ) := by linarith [abs_nonneg eta, abs_nonneg zeta, abs_nonneg z]
  have heta_ge : (n : ℝ) / 2 ≤ |eta + n| := by
    have h1 : (n : ℝ) - |eta| ≤ |eta + n| := by
      have := abs_sub_abs_le_abs_sub (n : ℝ) (-eta)
      simpa [sub_neg_eq_add, abs_of_pos hn_pos, add_comm] using this
    linarith [abs_nonneg xi, abs_nonneg zeta, abs_nonneg z]
  have hzeta_ge : (n : ℝ) / 2 ≤ |zeta + n| := by
    have h1 : (n : ℝ) - |zeta| ≤ |zeta + n| := by
      have := abs_sub_abs_le_abs_sub (n : ℝ) (-zeta)
      simpa [sub_neg_eq_add, abs_of_pos hn_pos, add_comm] using this
    linarith [abs_nonneg xi, abs_nonneg eta, abs_nonneg z]
  have hn1_ge : (2 : ℝ) ≤ |(n : ℝ) + 1| := by
    rw [abs_of_pos (by positivity)]
    linarith [abs_nonneg xi, abs_nonneg eta, abs_nonneg zeta, abs_nonneg z]
  have hden_pos : 0 < ((n : ℝ) / 2) * ((n : ℝ) / 2) * 2 := by positivity
  calc |xi + n| * |z| / (|eta + n| * |zeta + n| * |(n : ℝ) + 1|)
      ≤ (2 * (n : ℝ) * |z|) / (((n : ℝ) / 2) * ((n : ℝ) / 2) * 2) := by
        gcongr
    _ = 4 * |z| / (n : ℝ) := by field_simp [hn_pos.ne']; ring
    _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn_pos two_pos]
        nlinarith [abs_nonneg xi, abs_nonneg eta, abs_nonneg zeta, abs_nonneg z]

/-! ### Exponential series, Binomial series for `(1 - t)^(-1/2)`, and Euler Beta identities -/

lemma real_hasSum_exp (x : ℝ) : HasSum (fun n : ℕ ↦ x ^ n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma hasSum_integral_of_nonneg_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} {f : α → ℝ}
    (hF_meas : ∀ n : ℕ, Measurable (F n))
    (hF_nonneg : ∀ n : ℕ, ∀ᵐ a ∂μ, 0 ≤ F n a)
    (hF_sum : ∀ᵐ a ∂μ, HasSum (fun n : ℕ ↦ F n a) (f a))
    (hf_int : Integrable f μ) :
    HasSum (fun n : ℕ ↦ ∫ a, F n a ∂μ) (∫ a, f a ∂μ) := by
  refine MeasureTheory.hasSum_integral_of_dominated_convergence F
    (fun n ↦ (hF_meas n).aestronglyMeasurable)
    (fun n ↦ (hF_nonneg n).mono fun a ha ↦ le_of_eq (Real.norm_of_nonneg ha))
    (hF_sum.mono fun a ha ↦ ha.summable)
    (hf_int.congr (hF_sum.mono fun a ha ↦ ha.tsum_eq.symm))
    hF_sum

private lemma ring_choose_one_half_eq (n : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + n - 1) n = (ascPochhammer ℝ n).eval (1 / 2) / n.factorial := by
  simp only [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_cast, Polynomial.ascPochhammer_smeval_eq_eval,
    smul_eq_mul, div_eq_inv_mul]
  ring_nf

lemma hasSum_one_sub_rpow_neg_one_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) * t ^ n)
      ((1 - t) ^ (-(1 / 2 : ℝ))) := by
  have hfps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)
  have hball : t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact ENNReal.ofReal_lt_one.mpr ht1
  have hs := hfps.hasSum hball
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    ring_choose_one_half_eq] at hs
  have hrhs : 1 / (1 - t) ^ (1 / 2 : ℝ) = (1 - t) ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg (by linarith)]
  rwa [hrhs] at hs

lemma ascPochhammer_one_half_pos (n : ℕ) : 0 < (ascPochhammer ℝ n).eval (1 / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    positivity

lemma ascPochhammer_one_half_div_fact_le_one (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2) / n.factorial ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : (1 / 2 : ℝ) + (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have h2 : 0 ≤ (ascPochhammer ℝ n).eval (1 / 2) / n.factorial := by
      have := ascPochhammer_one_half_pos n
      positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    calc ((ascPochhammer ℝ n).eval (1 / 2) * (1 / 2 + (n : ℝ))) / (((n : ℝ) + 1) * n.factorial)
        = ((1 / 2 + (n : ℝ)) / ((n : ℝ) + 1)) *
            ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) := by
          field_simp [hf, hn1]
      _ ≤ 1 * 1 := by
          refine mul_le_mul ?_ ih h2 zero_le_one
          rw [div_le_one (by positivity)]
          linarith
      _ = 1 := mul_one 1

lemma hasSum_beta_one_half_inv_add {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) / (n + s))
      (ProbabilityTheory.beta (1 / 2) s) := by
  let f : ℕ → ℝ → ℝ := fun n t ↦
    ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) * t ^ ((n : ℝ) + s - 1)
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun _ ↦ by fun_prop
  have hf_nonneg : ∀ n : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f n t := fun n t ht ↦ by
    dsimp only [f]
    have h1 := ascPochhammer_one_half_pos n
    have h2 := ht.1
    positivity
  have hf_sum : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ f n t) (t ^ (s - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) := by
    intro t ht
    have hs1 := (hasSum_one_sub_rpow_neg_one_half ht.1.le ht.2).mul_left (t ^ (s - 1))
    refine hs1.congr_fun fun n ↦ ?_
    dsimp only [f]
    calc ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) * t ^ ((n : ℝ) + s - 1)
        = ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) *
            (t ^ (s - 1) * t ^ (n : ℝ)) := by
          rw [← Real.rpow_add ht.1]
          congr 2; ring
      _ = t ^ (s - 1) * (((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) * t ^ n) := by
          rw [Real.rpow_natCast]
          ring
  have hint_eq : ∀ n : ℕ,
      (∫ t in Ioo (0 : ℝ) 1, f n t) =
        ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) / (n + s) := by
    intro n
    dsimp only [f]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hexp : (-1 : ℝ) < (n : ℝ) + s - 1 := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    rw [integral_rpow (Or.inl hexp)]
    have hns : (n : ℝ) + s - 1 + 1 = (n : ℝ) + s := by ring
    rw [hns, Real.zero_rpow (by positivity), Real.one_rpow]
    ring
  have hbeta_int : (∫ t in Ioo (0 : ℝ) 1, t ^ (s - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) =
      ProbabilityTheory.beta (1 / 2) s := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num,
      TauCeti.integral_rpow_mul_one_sub_rpow hs (by norm_num : (0 : ℝ) < 1 / 2),
      ProbabilityTheory.beta_comm]
  have hbeta_integrable :
      IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) := by
    rw [← Ioc_union_Ioo_eq_Ioo (a := (0 : ℝ)) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num)]
    refine IntegrableOn.union ?_ ?_
    · have hpow : IntegrableOn (fun t : ℝ ↦ (2 : ℝ) * t ^ (s - 1)) (Ioc 0 (1 / 2)) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
        exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
      refine hpow.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _)
        (Real.rpow_pos_of_pos (by linarith [ht.2]) _))]
      have h1 : (1 - t) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) := by
        calc (1 - t) ^ (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [ht.2]) (by norm_num)
          _ = (2 : ℝ) ^ (1 / 2 : ℝ) := by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
          _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have h2 : 0 ≤ t ^ (s - 1) := (Real.rpow_pos_of_pos ht.1 _).le
      nlinarith
    · have hpow : IntegrableOn
          (fun t : ℝ ↦ max (1 : ℝ) ((1 / 2 : ℝ) ^ (s - 1)) * (1 - t) ^ (-(1 / 2 : ℝ)))
          (Ioo (1 / 2) 1) := by
        have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 (1 / 2) :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have h2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) volume
            (1 - 1 / 2) (1 - 0) := (h1.comp_sub_left 1).symm
        norm_num at h2
        exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h2).mono_set
          Ioo_subset_Ioc_self).const_mul _
      refine hpow.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht_pos _)
        (Real.rpow_pos_of_pos h1t_pos _))]
      have ht_le : t ^ (s - 1) ≤ max (1 : ℝ) ((1 / 2 : ℝ) ^ (s - 1)) := by
        rcases le_or_gt (s - 1) 0 with hs1 | hs1
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) ht.1.le hs1).trans (le_max_right _ _)
        · exact (Real.rpow_le_one ht_pos.le ht.2.le hs1.le).trans (le_max_left _ _)
      have h1t_nn : 0 ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos h1t_pos _).le
      nlinarith
  have hton := hasSum_integral_of_nonneg_le (μ := volume.restrict (Ioo (0 : ℝ) 1))
    hf_meas (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioo (hf_nonneg n))
    (ae_restrict_of_forall_mem measurableSet_Ioo hf_sum) hbeta_integrable
  simp_rw [hint_eq] at hton
  rwa [hbeta_int] at hton

private noncomputable def halfBinom (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval (1 / 2) / n.factorial

private lemma halfBinom_zero : halfBinom 0 = 1 := by simp [halfBinom]

private lemma halfBinom_pos (n : ℕ) : 0 < halfBinom n := by
  dsimp only [halfBinom]
  have := ascPochhammer_one_half_pos n
  positivity

private lemma halfBinom_succ (n : ℕ) :
    ((n : ℝ) + 1) * halfBinom (n + 1) = ((n : ℝ) + 1 / 2) * halfBinom n := by
  dsimp only [halfBinom]
  rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hf, hn1]
  ring

private lemma tendsto_halfBinom_zero : Tendsto halfBinom atTop (𝓝 0) := by
  have h1_summ : Summable fun n : ℕ ↦ halfBinom n / ((n : ℝ) + 1) :=
    (hasSum_beta_one_half_inv_add one_pos).summable
  have hanti : Antitone halfBinom := antitone_nat_of_succ_le fun n ↦ by
    have h1 := halfBinom_succ n
    have ha_pos := halfBinom_pos n
    nlinarith
  refine squeeze_zero
    (g := fun n : ℕ ↦ 2 * ∑ m ∈ Finset.Ico (n / 2) (2 * (n / 2) + 1),
      halfBinom m / ((m : ℝ) + 1))
    (fun n ↦ (halfBinom_pos n).le) (fun n ↦ ?_) ?_
  · set k := n / 2
    have h2k_le : 2 * k ≤ n := Nat.mul_div_le n 2
    have hcard : (Finset.Ico k (2 * k + 1)).card = k + 1 := by simp; omega
    have hterm : ∀ m ∈ Finset.Ico k (2 * k + 1),
        halfBinom (2 * k) / (2 * ((k : ℝ) + 1)) ≤ halfBinom m / ((m : ℝ) + 1) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hm_le : (m : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by
        have : m + 1 ≤ 2 * (k + 1) := by omega
        exact_mod_cast this
      have hm_ge : halfBinom (2 * k) ≤ halfBinom m := hanti (by omega)
      calc halfBinom (2 * k) / (2 * ((k : ℝ) + 1))
          ≤ halfBinom (2 * k) / ((m : ℝ) + 1) :=
            div_le_div_of_nonneg_left (halfBinom_pos _).le (by positivity) hm_le
        _ ≤ halfBinom m / ((m : ℝ) + 1) :=
            div_le_div_of_nonneg_right hm_ge (by positivity)
    have hsum_ge := Finset.sum_le_sum hterm
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum_ge
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    calc halfBinom n ≤ halfBinom (2 * k) := hanti h2k_le
      _ = 2 * (((k : ℝ) + 1) * (halfBinom (2 * k) / (2 * ((k : ℝ) + 1)))) := by
            field_simp [hk1]
      _ ≤ 2 * ∑ m ∈ Finset.Ico k (2 * k + 1), halfBinom m / ((m : ℝ) + 1) := by gcongr
  · have ht := h1_summ.hasSum.tendsto_sum_nat
    have ht_div2 : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
      tendsto_atTop_atTop_of_monotone
        (fun _ _ h ↦ Nat.div_le_div_right h) (fun b ↦ ⟨2 * b, by omega⟩)
    have ht_hi : Tendsto (fun n : ℕ ↦ 2 * (n / 2) + 1) atTop atTop :=
      tendsto_atTop_atTop_of_monotone
        (fun _ _ h ↦ by have := Nat.div_le_div_right (c := 2) h; omega)
        (fun b ↦ ⟨2 * b, by omega⟩)
    have hdiff : Tendsto (fun n : ℕ ↦
        2 * ((∑ m ∈ Finset.range (2 * (n / 2) + 1), halfBinom m / ((m : ℝ) + 1)) -
          (∑ m ∈ Finset.range (n / 2), halfBinom m / ((m : ℝ) + 1)))) atTop (𝓝 0) := by
      simpa using ((ht.comp ht_hi).sub (ht.comp ht_div2)).const_mul (2 : ℝ)
    refine hdiff.congr fun n ↦ ?_
    have hle : n / 2 ≤ 2 * (n / 2) + 1 := by omega
    rw [← Finset.sum_Ico_eq_sub _ hle]

private lemma halfBinom_term_id {t : ℝ} (ht0 : ∀ n : ℕ, t + (n : ℝ) ≠ 0) (n : ℕ) :
    (halfBinom n - halfBinom (n + 1)) + t * (halfBinom (n + 1) / ((n : ℝ) + (t + 1))) =
      (t + 1 / 2) * (halfBinom n / ((n : ℝ) + (t + 1))) := by
  have hnt : (n : ℝ) + (t + 1) ≠ 0 := fun h ↦
    ht0 (n + 1) (by push_cast; linear_combination h)
  calc (halfBinom n - halfBinom (n + 1)) + t * (halfBinom (n + 1) / ((n : ℝ) + (t + 1)))
      = ((halfBinom n - halfBinom (n + 1)) * ((n : ℝ) + (t + 1)) +
          t * halfBinom (n + 1)) / ((n : ℝ) + (t + 1)) := by field_simp [hnt]
    _ = (halfBinom n * ((n : ℝ) + (t + 1)) - ((n : ℝ) + 1) * halfBinom (n + 1)) /
          ((n : ℝ) + (t + 1)) := by ring
    _ = (halfBinom n * ((n : ℝ) + (t + 1)) - ((n : ℝ) + 1 / 2) * halfBinom n) /
          ((n : ℝ) + (t + 1)) := by rw [halfBinom_succ]
    _ = (t + 1 / 2) * (halfBinom n / ((n : ℝ) + (t + 1))) := by ring

private lemma summable_halfBinom_div_add_one {t : ℝ}
    (ht0 : ∀ n : ℕ, t + (n : ℝ) ≠ 0) (ht1 : ∀ n : ℕ, t + 1 / 2 + (n : ℝ) ≠ 0)
    (hsum_t : Summable fun n : ℕ ↦ halfBinom n / ((n : ℝ) + t)) :
    Summable fun n : ℕ ↦ halfBinom n / ((n : ℝ) + (t + 1)) := by
  have ha_diff_nn : ∀ n : ℕ, 0 ≤ halfBinom n - halfBinom (n + 1) := fun n ↦ by
    have h1 := halfBinom_succ n
    have ha_pos := halfBinom_pos n
    nlinarith
  have hdiff_summ : Summable fun n : ℕ ↦ halfBinom n - halfBinom (n + 1) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg ha_diff_nn 1).mpr ?_ |>.summable
    have hpart : ∀ M : ℕ,
        ∑ n ∈ Finset.range M, (halfBinom n - halfBinom (n + 1)) = 1 - halfBinom M := fun M ↦ by
      induction M with
      | zero => simp [halfBinom_zero]
      | succ M ihM => rw [Finset.sum_range_succ, ihM]; ring
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub tendsto_halfBinom_zero
  have hs' : Summable fun n : ℕ ↦ halfBinom (n + 1) / ((n : ℝ) + (t + 1)) :=
    ((summable_nat_add_iff 1).mpr hsum_t).congr fun n ↦ by congr 1; push_cast; ring
  have h0 := (hdiff_summ.add (hs'.mul_left t)).congr fun n ↦ halfBinom_term_id ht0 n
  have ht12_ne : t + 1 / 2 ≠ 0 := by simpa using ht1 0
  refine (h0.mul_left (t + 1 / 2)⁻¹).congr fun n ↦ ?_
  field_simp [ht12_ne]
  rw [mul_div_mul_left _ _ (fun h ↦ ht12_ne (by linear_combination (1 / 2 : ℝ) * h))]

private lemma tsum_halfBinom_step {t : ℝ}
    (ht0 : ∀ n : ℕ, t + (n : ℝ) ≠ 0) (ht1 : ∀ n : ℕ, t + 1 / 2 + (n : ℝ) ≠ 0)
    (hsum_t : Summable fun n : ℕ ↦ halfBinom n / ((n : ℝ) + t))
    (hrec : (∑' n : ℕ, halfBinom n / ((n : ℝ) + (t + 1))) =
      Real.Gamma (1 / 2) * Real.Gamma (t + 1) / Real.Gamma (t + 1 + 1 / 2)) :
    (∑' n : ℕ, halfBinom n / ((n : ℝ) + t)) =
      Real.Gamma (1 / 2) * Real.Gamma t / Real.Gamma (t + 1 / 2) := by
  have ha_diff_nn : ∀ n : ℕ, 0 ≤ halfBinom n - halfBinom (n + 1) := fun n ↦ by
    have h1 := halfBinom_succ n
    have ha_pos := halfBinom_pos n
    nlinarith
  have hdiff_sum : HasSum (fun n : ℕ ↦ halfBinom n - halfBinom (n + 1)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg ha_diff_nn 1]
    have hpart : ∀ M : ℕ,
        ∑ n ∈ Finset.range M, (halfBinom n - halfBinom (n + 1)) = 1 - halfBinom M := fun M ↦ by
      induction M with
      | zero => simp [halfBinom_zero]
      | succ M ihM => rw [Finset.sum_range_succ, ihM]; ring
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub tendsto_halfBinom_zero
  have hsum_shift : HasSum (fun n : ℕ ↦ halfBinom (n + 1) / ((n : ℝ) + (t + 1)))
      ((∑' n : ℕ, halfBinom n / ((n : ℝ) + t)) - 1 / t) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hsum_t.hasSum
    rw [Finset.sum_range_one, Nat.cast_zero, zero_add, halfBinom_zero] at h1
    refine h1.congr_fun fun n ↦ ?_
    congr 1; push_cast; ring
  have hcomb :=
    (hdiff_sum.add (hsum_shift.mul_left t)).congr_fun fun n ↦ (halfBinom_term_id ht0 n).symm
  have hsum_t1 := summable_halfBinom_div_add_one ht0 ht1 hsum_t
  have h1 := (hsum_t1.hasSum.mul_left (t + 1 / 2)).unique hcomb
  have ht_ne : t ≠ 0 := by simpa using ht0 0
  have h1' : (t + 1 / 2) * ∑' n : ℕ, halfBinom n / ((n : ℝ) + (t + 1)) =
      t * ∑' n : ℕ, halfBinom n / ((n : ℝ) + t) := by
    calc (t + 1 / 2) * ∑' n : ℕ, halfBinom n / ((n : ℝ) + (t + 1))
        = 1 + t * ((∑' n : ℕ, halfBinom n / ((n : ℝ) + t)) - 1 / t) := h1
      _ = t * ∑' n : ℕ, halfBinom n / ((n : ℝ) + t) := by field_simp [ht_ne]; ring
  rw [hrec] at h1'
  have ht12_ne : t + 1 / 2 ≠ 0 := by simpa using ht1 0
  have ht21_ne : t * 2 + 1 ≠ 0 := fun h ↦ ht12_ne (by linear_combination (1 / 2 : ℝ) * h)
  have hga_ne : Real.Gamma (t + 1 / 2) ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ ht1 m (by linarith)
  have hga21_ne : Real.Gamma ((t * 2 + 1) / 2) ≠ 0 := by
    convert hga_ne using 2; ring
  have hga1 : Real.Gamma (t + 1) = t * Real.Gamma t := Real.Gamma_add_one ht_ne
  have hga2 : Real.Gamma (t + 1 + 1 / 2) = (t + 1 / 2) * Real.Gamma (t + 1 / 2) := by
    rw [show t + 1 + 1 / 2 = (t + 1 / 2) + 1 by ring]
    exact Real.Gamma_add_one ht12_ne
  rw [hga1, hga2] at h1'
  field_simp [ht_ne, ht12_ne, ht21_ne, hga_ne, hga21_ne] at h1' ⊢
  rw [h1']

lemma hasSum_beta_one_half_inv_add_of_ne {s : ℝ}
    (hs0 : ∀ n : ℕ, s + (n : ℝ) ≠ 0) (hs1 : ∀ n : ℕ, s + 1 / 2 + (n : ℝ) ≠ 0) :
    HasSum (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) / ((n : ℝ) + s))
      (Real.Gamma (1 / 2) * Real.Gamma s / Real.Gamma (s + 1 / 2)) := by
  change HasSum (fun n : ℕ ↦ halfBinom n / ((n : ℝ) + s))
    (Real.Gamma (1 / 2) * Real.Gamma s / Real.Gamma (s + 1 / 2))
  have h1_summ : Summable fun n : ℕ ↦ halfBinom n / ((n : ℝ) + 1) :=
    (hasSum_beta_one_half_inv_add one_pos).summable
  have hsumm : Summable fun n : ℕ ↦ halfBinom n / ((n : ℝ) + s) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * |s| + 2)
    rw [← summable_nat_add_iff (N + 1)]
    refine Summable.of_norm_bounded (((summable_nat_add_iff (N + 1)).mpr h1_summ).mul_left 2)
      fun m ↦ ?_
    have hN_le : (N : ℝ) ≤ ((m + (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N ≤ m + (N + 1))
    have hn_gt : 2 * |s| + 2 < ((m + (N + 1) : ℕ) : ℝ) := hN.trans_le hN_le
    have hap : 0 < halfBinom (m + (N + 1)) := halfBinom_pos _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hap]
    have hden : (((m + (N + 1) : ℕ) : ℝ) + 1) / 2 ≤ |((m + (N + 1) : ℕ) : ℝ) + s| := by
      have h0 : |((m + (N + 1) : ℕ) : ℝ)| = ((m + (N + 1) : ℕ) : ℝ) := abs_of_pos (by positivity)
      have h1 := abs_sub_abs_le_abs_sub ((m + (N + 1) : ℕ) : ℝ) (-s)
      rw [sub_neg_eq_add, h0, abs_neg] at h1
      linarith [abs_nonneg s]
    calc halfBinom (m + (N + 1)) / |((m + (N + 1) : ℕ) : ℝ) + s|
        ≤ halfBinom (m + (N + 1)) / ((((m + (N + 1) : ℕ) : ℝ) + 1) / 2) :=
          div_le_div_of_nonneg_left hap.le (by positivity) hden
      _ = 2 * (halfBinom (m + (N + 1)) / (((m + (N + 1) : ℕ) : ℝ) + 1)) := by
          rw [div_div_eq_mul_div]; ring
  obtain ⟨N, hN⟩ := exists_nat_gt (-s + 1)
  have hposN : 0 < s + (N : ℝ) := by linarith
  suffices h : ∀ k : ℕ, ∀ t : ℝ, 0 < t + (k : ℝ) →
      (∀ n : ℕ, t + (n : ℝ) ≠ 0) → (∀ n : ℕ, t + 1 / 2 + (n : ℝ) ≠ 0) →
      Summable (fun n : ℕ ↦ halfBinom n / ((n : ℝ) + t)) →
      (∑' n : ℕ, halfBinom n / ((n : ℝ) + t)) =
        Real.Gamma (1 / 2) * Real.Gamma t / Real.Gamma (t + 1 / 2) by
    rw [← h N s hposN hs0 hs1 hsumm]
    exact hsumm.hasSum
  intro k
  induction k with
  | zero =>
    intro t ht _ _ _
    simp only [Nat.cast_zero, add_zero] at ht
    have h0 : (∑' n : ℕ, halfBinom n / ((n : ℝ) + t)) = ProbabilityTheory.beta (1 / 2) t :=
      (hasSum_beta_one_half_inv_add ht).tsum_eq
    rw [h0, ProbabilityTheory.beta, add_comm (1 / 2 : ℝ) t]
  | succ k ih =>
    intro t htk ht0 ht1 hsum_t
    have htk1 : 0 < (t + 1) + (k : ℝ) := by push_cast at htk ⊢; linarith
    have ht1_0 : ∀ n : ℕ, (t + 1) + (n : ℝ) ≠ 0 := fun n h ↦
      ht0 (n + 1) (by push_cast; linear_combination h)
    have ht1_1 : ∀ n : ℕ, (t + 1) + 1 / 2 + (n : ℝ) ≠ 0 := fun n h ↦
      ht1 (n + 1) (by push_cast; linear_combination h)
    have hsum_t1 := summable_halfBinom_div_add_one ht0 ht1 hsum_t
    exact tsum_halfBinom_step ht0 ht1 hsum_t (ih (t + 1) htk1 ht1_0 ht1_1 hsum_t1)

lemma gamma_sub_two_mul_eq (x : ℝ) (hx : ∀ n : ℕ, x - (n : ℝ) ≠ 0) (n : ℕ) :
    Real.Gamma (x - 2 * (n : ℝ)) =
      Real.Gamma x / ((4 : ℝ) ^ n * (ascPochhammer ℝ n).eval (-((x - 1) / 2)) *
        (ascPochhammer ℝ n).eval (-((x - 2) / 2))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : x - 2 * (n : ℝ) - 1 ≠ 0 := fun h ↦
      hx (2 * n + 1) (by push_cast; linear_combination h)
    have h2 : x - 2 * (n : ℝ) - 2 ≠ 0 := fun h ↦
      hx (2 * n + 2) (by push_cast; linear_combination h)
    have h2' : x - 2 * ((n + 1 : ℕ) : ℝ) ≠ 0 := fun h ↦
      h2 (by push_cast at h; linear_combination h)
    have hstep : Real.Gamma (x - 2 * (n : ℝ)) =
        (x - 2 * (n : ℝ) - 1) * (x - 2 * (n : ℝ) - 2) *
          Real.Gamma (x - 2 * ((n + 1 : ℕ) : ℝ)) := by
      calc Real.Gamma (x - 2 * (n : ℝ))
          = Real.Gamma ((x - 2 * (n : ℝ) - 1) + 1) := by congr 1; ring
        _ = (x - 2 * (n : ℝ) - 1) * Real.Gamma (x - 2 * (n : ℝ) - 1) := Real.Gamma_add_one h1
        _ = (x - 2 * (n : ℝ) - 1) * Real.Gamma ((x - 2 * ((n + 1 : ℕ) : ℝ)) + 1) := by
              congr 2; push_cast; ring
        _ = (x - 2 * (n : ℝ) - 1) *
              ((x - 2 * ((n + 1 : ℕ) : ℝ)) * Real.Gamma (x - 2 * ((n + 1 : ℕ) : ℝ))) := by
              rw [Real.Gamma_add_one h2']
        _ = (x - 2 * (n : ℝ) - 1) * (x - 2 * (n : ℝ) - 2) *
              Real.Gamma (x - 2 * ((n + 1 : ℕ) : ℝ)) := by push_cast; ring
    have hprod_ne : (x - 2 * (n : ℝ) - 1) * (x - 2 * (n : ℝ) - 2) ≠ 0 := mul_ne_zero h1 h2
    rw [pow_succ, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hp1 : (-((x - 1) / 2) + (n : ℝ)) ≠ 0 := fun h0 ↦ h1 (by linarith)
    have hp2 : (-((x - 2) / 2) + (n : ℝ)) ≠ 0 := fun h0 ↦ h2 (by linarith)
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have ha1 : (ascPochhammer ℝ n).eval (-((x - 1) / 2)) ≠ 0 := by
      refine ascPochhammer_eval_ne_zero_of_forall (fun m hm ↦ ?_) n
      exact hx (2 * m + 1) (by push_cast; linear_combination -2 * hm)
    have ha2 : (ascPochhammer ℝ n).eval (-((x - 2) / 2)) ≠ 0 := by
      refine ascPochhammer_eval_ne_zero_of_forall (fun m hm ↦ ?_) n
      exact hx (2 * m + 2) (by push_cast; linear_combination -2 * hm)
    have heq1 : x - 2 * (n : ℝ) - 1 = -2 * (-((x - 1) / 2) + (n : ℝ)) := by ring
    have heq2 : x - 2 * (n : ℝ) - 2 = -2 * (-((x - 2) / 2) + (n : ℝ)) := by ring
    calc Real.Gamma (x - 2 * ((n + 1 : ℕ) : ℝ))
        = Real.Gamma (x - 2 * (n : ℝ)) /
            ((x - 2 * (n : ℝ) - 1) * (x - 2 * (n : ℝ) - 2)) := by
          rw [hstep]; field_simp [hprod_ne]
      _ = Real.Gamma x /
            ((4 : ℝ) ^ n * 4 *
              ((ascPochhammer ℝ n).eval (-((x - 1) / 2)) * (-((x - 1) / 2) + (n : ℝ))) *
              ((ascPochhammer ℝ n).eval (-((x - 2) / 2)) * (-((x - 2) / 2) + (n : ℝ)))) := by
          rw [ih, heq1, heq2]; field_simp [h4, ha1, ha2, hp1, hp2]; ring

lemma gamma_sub_nat_eq (x : ℝ) (hx : ∀ n : ℕ, x - (n : ℝ) ≠ 0) (j : ℕ) :
    Real.Gamma (x - (j : ℝ)) = (-1 : ℝ) ^ j * Real.Gamma x / (ascPochhammer ℝ j).eval (1 - x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : x - (j : ℝ) - 1 ≠ 0 := fun h ↦
      hx (j + 1) (by push_cast; linear_combination h)
    have h1' : x - ((j + 1 : ℕ) : ℝ) ≠ 0 := fun h ↦
      h1 (by push_cast at h; linear_combination h)
    have hstep : Real.Gamma (x - (j : ℝ)) =
        (x - (j : ℝ) - 1) * Real.Gamma (x - ((j + 1 : ℕ) : ℝ)) := by
      calc Real.Gamma (x - (j : ℝ))
          = Real.Gamma ((x - ((j + 1 : ℕ) : ℝ)) + 1) := by congr 1; push_cast; ring
        _ = (x - ((j + 1 : ℕ) : ℝ)) * Real.Gamma (x - ((j + 1 : ℕ) : ℝ)) := Real.Gamma_add_one h1'
        _ = (x - (j : ℝ) - 1) * Real.Gamma (x - ((j + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [hstep] at ih
    rw [pow_succ, ascPochhammer_succ_eval]
    have hp : 1 - x + (j : ℝ) ≠ 0 := fun h0 ↦ h1 (by linarith)
    have ha : (ascPochhammer ℝ j).eval (1 - x) ≠ 0 := by
      refine ascPochhammer_eval_ne_zero_of_forall (fun m hm ↦ ?_) j
      exact hx (m + 1) (by push_cast; linear_combination -hm)
    field_simp [hp, ha] at ih ⊢
    linear_combination -ih

lemma factorial_two_mul (j : ℕ) :
    ((2 * j).factorial : ℝ) =
      (4 : ℝ) ^ j * j.factorial * (ascPochhammer ℝ j).eval (1 / 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have heq : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [heq, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, ih,
      pow_succ, Nat.factorial_succ, Nat.cast_mul, ascPochhammer_succ_eval]
    push_cast
    ring

lemma factorial_two_mul_add_one (j : ℕ) :
    ((2 * j + 1).factorial : ℝ) =
      (4 : ℝ) ^ j * j.factorial * (ascPochhammer ℝ j).eval (3 / 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have heq : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by omega
    have heq2 : 2 * j + 2 = (2 * j + 1) + 1 := by omega
    rw [heq, Nat.factorial_succ, heq2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, ih,
      pow_succ, Nat.factorial_succ, Nat.cast_mul, ascPochhammer_succ_eval]
    push_cast
    ring

lemma hasSum_even_odd_split {f : ℕ → ℝ} (hf : Summable f) :
    HasSum (fun j : ℕ ↦ f (2 * j) + f (2 * j + 1)) (∑' m : ℕ, f m) := by
  have heven : Summable fun j : ℕ ↦ f (2 * j) :=
    hf.comp_injective (fun _ _ h ↦ by omega)
  have hodd : Summable fun j : ℕ ↦ f (2 * j + 1) :=
    hf.comp_injective (fun _ _ h ↦ by omega)
  rw [(heven.add hodd).hasSum_iff_tendsto_nat]
  have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) =
      ∑ m ∈ Finset.range (2 * N), f m := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  simp_rw [hpart]
  have h2top : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
  exact (hf.hasSum_iff_tendsto_nat.mp hf.hasSum).comp h2top

private lemma ascPochhammer_mul_succ_eval (c : ℝ) (m : ℕ) :
    c * (ascPochhammer ℝ m).eval (c + 1) = (ascPochhammer ℝ m).eval c * (c + (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    linear_combination (c + (m : ℝ) + 1) * ih

lemma hasDerivAt_1F2_quad (xi : ℝ) {eta zeta : ℝ}
    (heta : ∀ n : ℕ, eta + (n : ℝ) ≠ 0) (hzeta : ∀ n : ℕ, zeta + (n : ℝ) ≠ 0) (z : ℝ) :
    HasDerivAt (fun s : ℝ ↦ generalizedHypergeometric1F2 xi eta zeta (s ^ 2 / 4))
      ((z * xi / (2 * eta * zeta)) *
        generalizedHypergeometric1F2 (xi + 1) (eta + 1) (zeta + 1) (z ^ 2 / 4)) z := by
  let term : ℕ → ℝ → ℝ := fun n s ↦
    ((ascPochhammer ℝ n).eval xi / ((ascPochhammer ℝ n).eval eta * (ascPochhammer ℝ n).eval zeta)) *
      ((s ^ 2 / 4) ^ n / n.factorial)
  let term' : ℕ → ℝ → ℝ := fun n s ↦
    ((ascPochhammer ℝ n).eval xi / ((ascPochhammer ℝ n).eval eta * (ascPochhammer ℝ n).eval zeta)) *
      ((n : ℝ) * (s ^ 2 / 4) ^ (n - 1) * (s / 2) / n.factorial)
  let R : ℝ := |z| + 1
  have hR_pos : 0 < R := by positivity
  let bound : ℕ → ℝ := fun n ↦
    |((ascPochhammer ℝ n).eval xi /
      ((ascPochhammer ℝ n).eval eta * (ascPochhammer ℝ n).eval zeta))| *
      ((n : ℝ) * (R ^ 2 / 4) ^ (n - 1) * (R / 2) / n.factorial)
  have hderiv : ∀ n : ℕ, ∀ s ∈ Metric.ball z 1, HasDerivAt (term n) (term' n s) s := by
    intro n s _
    dsimp only [term, term']
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4) (s / 2) s := by
      convert ((hasDerivAt_pow 2 s).div_const 4).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have h2 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 / 4) ^ n)
        ((n : ℝ) * (s ^ 2 / 4) ^ (n - 1) * (s / 2)) s :=
      (hasDerivAt_pow n (s ^ 2 / 4)).comp s h1
    exact (h2.div_const (n.factorial : ℝ)).const_mul _
  have hbound : ∀ n : ℕ, ∀ s ∈ Metric.ball z 1, ‖term' n s‖ ≤ bound n := by
    intro n s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_le : |s| ≤ R := by
      have := abs_sub_abs_le_abs_sub s z
      dsimp only [R]
      linarith
    dsimp only [term', bound]
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_div, abs_pow, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < n.factorial),
      abs_of_nonneg (Nat.cast_nonneg n)]
    have hsq : |s| ^ 2 / 4 ≤ R ^ 2 / 4 := by gcongr
    gcongr
  have hbound_sum : Summable bound := by
    have hshift : Summable fun m : ℕ ↦ bound (m + 1) := by
      have heta1 : ∀ n : ℕ, (eta + 1) + (n : ℝ) ≠ 0 := fun n h ↦
        heta (n + 1) (by push_cast; linear_combination h)
      have hzeta1 : ∀ n : ℕ, (zeta + 1) + (n : ℝ) ≠ 0 := fun n h ↦
        hzeta (n + 1) (by push_cast; linear_combination h)
      have hs := (summable_generalizedHypergeometric1F2 (xi + 1) heta1 hzeta1
        (R ^ 2 / 4)).norm.mul_left (R * |xi| / (2 * |eta| * |zeta|))
      refine hs.congr fun m ↦ ?_
      dsimp only [bound]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_div, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < R ^ 2 / 4),
        abs_of_pos (by positivity : (0 : ℝ) < m.factorial),
        ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hfact : (m.factorial : ℝ) ≠ 0 := by positivity
      have heta0 : |eta| ≠ 0 := abs_ne_zero.mpr (by simpa using heta 0)
      have hzeta0 : |zeta| ≠ 0 := abs_ne_zero.mpr (by simpa using hzeta 0)
      have hetam : |(ascPochhammer ℝ m).eval eta| ≠ 0 :=
        abs_ne_zero.mpr (ascPochhammer_eval_ne_zero_of_forall heta m)
      have hzetam : |(ascPochhammer ℝ m).eval zeta| ≠ 0 :=
        abs_ne_zero.mpr (ascPochhammer_eval_ne_zero_of_forall hzeta m)
      have hetam1 : |(ascPochhammer ℝ m).eval (eta + 1)| ≠ 0 :=
        abs_ne_zero.mpr (ascPochhammer_eval_ne_zero_of_forall heta1 m)
      have hzetam1 : |(ascPochhammer ℝ m).eval (zeta + 1)| ≠ 0 :=
        abs_ne_zero.mpr (ascPochhammer_eval_ne_zero_of_forall hzeta1 m)
      have hetam_s : |eta + (m : ℝ)| ≠ 0 := abs_ne_zero.mpr (heta m)
      have hzetam_s : |zeta + (m : ℝ)| ≠ 0 := abs_ne_zero.mpr (hzeta m)
      simp only [abs_div, abs_mul, Nat.add_sub_cancel]
      have hpa := congr_arg abs (ascPochhammer_mul_succ_eval xi m)
      have hpb := congr_arg abs (ascPochhammer_mul_succ_eval eta m)
      have hpc := congr_arg abs (ascPochhammer_mul_succ_eval zeta m)
      simp only [abs_mul] at hpa hpb hpc
      rw [← hpa, ← hpb, ← hpc]
      field_simp [hm1, hfact, heta0, hzeta0, hetam, hzetam, hetam1, hzetam1, hetam_s, hzetam_s]
    exact (summable_nat_add_iff 1).mp hshift
  have hsum_z : Summable fun n : ℕ ↦ term n z :=
    summable_generalizedHypergeometric1F2 xi heta hzeta (z ^ 2 / 4)
  have hd := hasDerivAt_tsum_of_isPreconnected hbound_sum Metric.isOpen_ball
    (convex_ball z 1).isPreconnected hderiv hbound (Metric.mem_ball_self zero_lt_one)
    hsum_z (Metric.mem_ball_self zero_lt_one)
  have hfun : (fun s : ℝ ↦ generalizedHypergeometric1F2 xi eta zeta (s ^ 2 / 4)) =
      fun s : ℝ ↦ ∑' n : ℕ, term n s := rfl
  rw [hfun]
  refine hd.congr_deriv ?_
  have hsum_d : Summable fun n : ℕ ↦ term' n z :=
    hbound_sum.of_norm_bounded (fun n ↦ hbound n z (Metric.mem_ball_self zero_lt_one))
  rw [← hsum_d.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, mul_zero, zero_add, term',
    Nat.add_sub_cancel]
  rw [generalizedHypergeometric1F2_def, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have heta1 : ∀ n : ℕ, (eta + 1) + (n : ℝ) ≠ 0 := fun n h ↦
    heta (n + 1) (by push_cast; linear_combination h)
  have hzeta1 : ∀ n : ℕ, (zeta + 1) + (n : ℝ) ≠ 0 := fun n h ↦
    hzeta (n + 1) (by push_cast; linear_combination h)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hfact : (m.factorial : ℝ) ≠ 0 := by positivity
  have heta0 : eta ≠ 0 := by simpa using heta 0
  have hzeta0 : zeta ≠ 0 := by simpa using hzeta 0
  have hetam : (ascPochhammer ℝ m).eval eta ≠ 0 := ascPochhammer_eval_ne_zero_of_forall heta m
  have hzetam : (ascPochhammer ℝ m).eval zeta ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hzeta m
  have hetam1 : (ascPochhammer ℝ m).eval (eta + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall heta1 m
  have hzetam1 : (ascPochhammer ℝ m).eval (zeta + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall hzeta1 m
  have hetam_s : eta + (m : ℝ) ≠ 0 := heta m
  have hzetam_s : zeta + (m : ℝ) ≠ 0 := hzeta m
  have hpa := ascPochhammer_mul_succ_eval xi m
  have hpb := ascPochhammer_mul_succ_eval eta m
  have hpc := ascPochhammer_mul_succ_eval zeta m
  rw [← hpa, ← hpb, ← hpc]
  field_simp [hm1, hfact, heta0, hzeta0, hetam, hzetam, hetam1, hzetam1, hetam_s, hzetam_s]

end Papers.arxiv_2511_08116
