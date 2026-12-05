module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María González-Calderón, María Jaenada,
   Leandro Pardo, "Robust statistical inference for accelerated life-tests with one-shot devices
   under log-logistic distributions", arXiv:2502.20467, https://arxiv.org/abs/2502.20467.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2502_20467.WmdpEstimators

import PaperLib.Statistics.Asymptotic.MEstimator
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# One-Shot Device Sampling Space and Parametric Consistency

This module formalizes the canonical one-shot device sampling space, failure-count laws of large
numbers, and general parametric WMDPDE/MLE consistency on compact parameter spaces from
Section 3 and Appendices A.2–A.3 of González-Calderón, Jaenada, and Pardo (`arXiv:2502.20467`):

1. **Canonical sampling space (`SamplingSpace`)**: `DeviceSample`, `altSampleMeasure` (Bernoulli
   product measure across all strata and devices), `failureCount`, binomial laws
   (`hasLaw_failureCount`, `hasLaw_natCast_failureCount`), exact means and variances, and
   Chebyshev laws of large numbers (`tendsto_measureReal_abs_empFailureProp_sub_ge`,
   `tendsto_measureReal_abs_failureCount_div_totalDevices_sub_ge`).
2. **Parametric objectives and consistency (`ParametricConsistency`)**: binary KL positivity,
   general parametric objectives (`paramWeightedDPD`, `paramWeightedDPDCore`, `paramWeightedKL`),
   estimating vector `paramDPDScoreVec`, population score `paramDPDPopScore`, measurable global
   minimizer existence (`exists_measurable_dpdMinimizer`, `exists_measurable_klMinimizer`), and
   weak consistency on compact parameter spaces (`tendsto_measureReal_dist_ge_dpdMinimizer`,
   `tendsto_measureReal_dist_ge_klMinimizer`).

## Main declarations

* `Papers.arxiv_2502_20467.DeviceSample`, `altSampleMeasure`, `failureCount`,
  `hasLaw_failureCount`, `hasLaw_natCast_failureCount`, `integral_failureCount`,
  `variance_failureCount`, `memLp_natCast_failureCount`,
  `tendsto_measureReal_abs_empFailureProp_sub_ge`,
  `tendsto_measureReal_abs_failureCount_div_totalDevices_sub_ge`.
* `Papers.arxiv_2502_20467.paramWeightedDPD`, `paramWeightedDPDCore`, `paramWeightedKL`,
  `paramDPDScoreVec`, `paramDPDPopScore`, `exists_measurable_dpdMinimizer`,
  `exists_measurable_klMinimizer`, `tendsto_measureReal_dist_ge_dpdMinimizer`,
  `tendsto_measureReal_dist_ge_klMinimizer`.

## Source correspondence

* Section 3 (Proposition 2 `\label{prop:eclibro}`, Theorem 3 `\label{th:asim_distr}`,
  Corollary 4 `\label{prop:emvdistr}`), Appendix A.2, and Appendix A.3.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set WithLp
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2502_20467

/-! ### 1. Canonical One-Shot Device Sampling Space and Failure Counts -/

section SamplingSpace

/-- Canonical sample space of binary device failure indicators across `I` testing conditions with
`K i` one-shot devices placed in stratum `i`. -/
abbrev DeviceSample {I : ℕ} (K : Fin I → ℕ) : Type :=
  ((i : Fin I) × Fin (K i)) → ℕ

/-- Product Bernoulli sampling probability measure on `DeviceSample K` with stratum failure
probabilities `p i : unitInterval`. -/
def altSampleMeasure {I : ℕ} (p : Fin I → unitInterval) (K : Fin I → ℕ) :
    Measure (DeviceSample K) :=
  Measure.pi fun u ↦ Ber((1 : ℕ), 0, p u.1)

/-- Unfolding lemma for `altSampleMeasure`. -/
theorem altSampleMeasure_def {I : ℕ} (p : Fin I → unitInterval) (K : Fin I → ℕ) :
    altSampleMeasure p K = Measure.pi fun u ↦ Ber((1 : ℕ), 0, p u.1) := rfl

instance isProbabilityMeasure_altSampleMeasure {I : ℕ} (p : Fin I → unitInterval)
    (K : Fin I → ℕ) : IsProbabilityMeasure (altSampleMeasure p K) := by
  rw [altSampleMeasure_def]
  infer_instance

/-- Observed number of device failures in stratum `i` for sample `ω : DeviceSample K`. -/
def failureCount {I : ℕ} (K : Fin I → ℕ) (ω : DeviceSample K) (i : Fin I) : ℕ :=
  ∑ k : Fin (K i), ω ⟨i, k⟩

/-- Unfolding lemma for `failureCount`. -/
theorem failureCount_def {I : ℕ} (K : Fin I → ℕ) (ω : DeviceSample K) (i : Fin I) :
    failureCount K ω i = ∑ k : Fin (K i), ω ⟨i, k⟩ := rfl

/-- Measurability of the stratum-`i` failure count `ω ↦ failureCount K ω i`. -/
theorem measurable_failureCount_apply {I : ℕ} (K : Fin I → ℕ) (i : Fin I) :
    Measurable fun ω : DeviceSample K ↦ failureCount K ω i :=
  Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply (⟨i, k⟩ : (j : Fin I) × Fin (K j))

/-- Measurability of the full failure-count vector `ω ↦ failureCount K ω`. -/
theorem measurable_failureCount {I : ℕ} (K : Fin I → ℕ) :
    Measurable (failureCount K) :=
  Measurable.of_eval fun i ↦ measurable_failureCount_apply K i

/-- Almost surely under `altSampleMeasure p K`, every device indicator takes values in `{0, 1}`. -/
theorem ae_mem_zero_one_altSampleMeasure {I : ℕ} (p : Fin I → unitInterval) (K : Fin I → ℕ) :
    ∀ᵐ ω ∂altSampleMeasure p K, ∀ u, ω u = 0 ∨ ω u = 1 := by
  rw [ae_all_iff]
  intro u
  have hu : HasLaw (fun ω : DeviceSample K ↦ ω u) Ber((1 : ℕ), 0, p u.1)
      (altSampleMeasure p K) := by
    rw [altSampleMeasure_def]
    exact (measurePreserving_eval (fun v : (i : Fin I) × Fin (K i) ↦
      Ber((1 : ℕ), 0, p v.1)) u).hasLaw
  rw [hu.ae_iff (p := fun n : ℕ ↦ n = 0 ∨ n = 1) Measurable.of_discrete]
  change Ber((1 : ℕ), 0, p u.1) {n : ℕ | ¬(n = 0 ∨ n = 1)} = 0
  exact bernoulliMeasure_apply_of_notMem_of_notMem (p u.1) MeasurableSet.of_discrete
    (by simp) (by simp)

/-- Almost surely under `altSampleMeasure p K`, the failure count in every stratum `i` is bounded
by `K i`. -/
theorem ae_failureCount_le {I : ℕ} (p : Fin I → unitInterval) (K : Fin I → ℕ) :
    ∀ᵐ ω ∂altSampleMeasure p K, ∀ i, failureCount K ω i ≤ K i := by
  filter_upwards [ae_mem_zero_one_altSampleMeasure p K] with ω hω i
  rw [failureCount_def]
  calc
    ∑ k : Fin (K i), ω ⟨i, k⟩ ≤ ∑ _k : Fin (K i), 1 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rcases hω ⟨i, k⟩ with h0 | h1
      · simp [h0]
      · simp [h1]
    _ = K i := by simp

/-- Under `altSampleMeasure p K`, `failureCount K · i` follows the binomial law `Bin(K i, p i)`. -/
theorem hasLaw_failureCount {I : ℕ} (p : Fin I → unitInterval) (K : Fin I → ℕ) (i : Fin I) :
    HasLaw (fun ω : DeviceSample K ↦ failureCount K ω i) Bin(K i, p i)
      (altSampleMeasure p K) := by
  have hind_all : iIndepFun (fun u (ω : DeviceSample K) ↦ ω u) (altSampleMeasure p K) := by
    rw [altSampleMeasure_def]
    exact iIndepFun_pi (μ := fun u : (j : Fin I) × Fin (K j) ↦ Ber((1 : ℕ), 0, p u.1))
      fun _ ↦ measurable_id.aemeasurable
  have hinj : Function.Injective (fun k : Fin (K i) ↦ (⟨i, k⟩ : (j : Fin I) × Fin (K j))) := by
    intro k₁ k₂ h
    cases h
    rfl
  have hind_i : iIndepFun (fun (k : Fin (K i)) (ω : DeviceSample K) ↦ ω ⟨i, k⟩)
      (altSampleMeasure p K) := hind_all.precomp hinj
  have hk_law (k : Fin (K i)) : HasLaw (fun ω : DeviceSample K ↦ ω ⟨i, k⟩)
      Ber((1 : ℕ), 0, p i) (altSampleMeasure p K) := by
    rw [altSampleMeasure_def]
    exact (measurePreserving_eval (fun u : (j : Fin I) × Fin (K j) ↦
      Ber((1 : ℕ), 0, p u.1)) ⟨i, k⟩).hasLaw
  simpa only [failureCount_def, Fintype.card_fin] using
    TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind_i hk_law

/-- Under `altSampleMeasure p K`, the real-cast failure count `(failureCount K ω i : ℝ)` has law
`Bin(ℝ, K i, p i)`. -/
theorem hasLaw_natCast_failureCount {I : ℕ} (p : Fin I → unitInterval) (K : Fin I → ℕ)
    (i : Fin I) :
    HasLaw (fun ω : DeviceSample K ↦ (failureCount K ω i : ℝ)) Bin(ℝ, K i, p i)
      (altSampleMeasure p K) := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, K i, p i) Bin(K i, p i) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  simpa only [Function.comp_def] using hcast.comp (hasLaw_failureCount p K i)

/-- Mean of `(failureCount K ω i : ℝ)` under `altSampleMeasure p K`. -/
theorem integral_failureCount {I : ℕ} (p : Fin I → unitInterval) (K : Fin I → ℕ) (i : Fin I) :
    ∫ ω, (failureCount K ω i : ℝ) ∂altSampleMeasure p K = (p i : ℝ) * (K i : ℝ) :=
  integral_of_hasLaw_binomial (hasLaw_natCast_failureCount p K i)

/-- Variance of `(failureCount K ω i : ℝ)` under `altSampleMeasure p K`. -/
theorem variance_failureCount {I : ℕ} (p : Fin I → unitInterval) (K : Fin I → ℕ) (i : Fin I) :
    Var[fun ω ↦ (failureCount K ω i : ℝ); altSampleMeasure p K] =
      (p i : ℝ) * (1 - (p i : ℝ)) * (K i : ℝ) :=
  TauCeti.Probability.variance_of_hasLaw_binomial (hasLaw_natCast_failureCount p K i)

/-- Square-integrability of `(failureCount K ω i : ℝ)` under `altSampleMeasure p K`. -/
theorem memLp_natCast_failureCount {I : ℕ} (p : Fin I → unitInterval) (K : Fin I → ℕ) (i : Fin I) :
    MemLp (fun ω ↦ (failureCount K ω i : ℝ)) 2 (altSampleMeasure p K) := by
  have hlaw := hasLaw_natCast_failureCount p K i
  have hid : MemLp id 2 Bin(ℝ, K i, p i) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_map_cast_binomial _)
  rw [← hlaw.map_eq] at hid
  exact (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).mp hid

/-- Mean of the empirical failure proportion `empFailureProp K (failureCount K ω) i` when
`0 < K i`. -/
theorem integral_empFailureProp {I : ℕ} (p : Fin I → unitInterval) {K : Fin I → ℕ}
    {i : Fin I} (hKi : 0 < K i) :
    ∫ ω, empFailureProp K (failureCount K ω) i ∂altSampleMeasure p K = (p i : ℝ) := by
  have hrew : (fun ω ↦ empFailureProp K (failureCount K ω) i) =
      fun ω ↦ (K i : ℝ)⁻¹ * (failureCount K ω i : ℝ) := by
    ext ω; rw [empFailureProp_def, div_eq_inv_mul]
  rw [hrew, integral_const_mul, integral_failureCount]
  have hKne : (K i : ℝ) ≠ 0 := (Nat.cast_pos.mpr hKi).ne'
  field_simp [hKne]

/-- Variance of `empFailureProp K (failureCount K ω) i` when `0 < K i`. -/
theorem variance_empFailureProp {I : ℕ} (p : Fin I → unitInterval) {K : Fin I → ℕ}
    {i : Fin I} (hKi : 0 < K i) :
    Var[fun ω ↦ empFailureProp K (failureCount K ω) i; altSampleMeasure p K] =
      (p i : ℝ) * (1 - (p i : ℝ)) / (K i : ℝ) := by
  have hrew : (fun ω ↦ empFailureProp K (failureCount K ω) i) =
      fun ω ↦ (K i : ℝ)⁻¹ * (failureCount K ω i : ℝ) := by
    ext ω; rw [empFailureProp_def, div_eq_inv_mul]
  rw [hrew, variance_const_mul, variance_failureCount]
  have hKne : (K i : ℝ) ≠ 0 := (Nat.cast_pos.mpr hKi).ne'
  field_simp [hKne]

/-- Weak law of large numbers in probability for `empFailureProp (K m) (failureCount (K m) ω) i`
converging to `(p i : ℝ)` as `K m i → ∞`. -/
theorem tendsto_measureReal_abs_empFailureProp_sub_ge {I : ℕ} (p : Fin I → unitInterval)
    (K : ℕ → Fin I → ℕ) (i : Fin I) (hKi : ∀ m, 0 < K m i)
    (hK_top : Tendsto (fun m ↦ (K m i : ℝ)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (altSampleMeasure p (K m)).real
      {ω | ε ≤ |empFailureProp (K m) (failureCount (K m) ω) i - (p i : ℝ)|}) atTop (𝓝 0) := by
  have hdom : Tendsto (fun m ↦ ((K m i : ℝ) * ε ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hK_top.atTop_mul_const (sq_pos_of_pos hε))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hdom
  have hmem : MemLp (fun ω ↦ empFailureProp (K m) (failureCount (K m) ω) i) 2
      (altSampleMeasure p (K m)) := by
    have hrew : (fun ω ↦ empFailureProp (K m) (failureCount (K m) ω) i) =
        fun ω ↦ (K m i : ℝ)⁻¹ * (failureCount (K m) ω i : ℝ) := by
      ext ω; rw [empFailureProp_def, div_eq_inv_mul]
    rw [hrew]
    exact (memLp_natCast_failureCount p (K m) i).const_mul _
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem hε
  rw [integral_empFailureProp p (hKi m), variance_empFailureProp p (hKi m)] at hcheb
  have hKpos : (0 : ℝ) < (K m i : ℝ) := Nat.cast_pos.mpr (hKi m)
  have hp0 : 0 ≤ (p i : ℝ) := (p i).2.1
  have hp1 : (p i : ℝ) ≤ 1 := (p i).2.2
  have hvar_le : (p i : ℝ) * (1 - (p i : ℝ)) / (K m i : ℝ) / ε ^ 2 ≤
      ((K m i : ℝ) * ε ^ 2)⁻¹ := by
    have hmul_le : (p i : ℝ) * (1 - (p i : ℝ)) ≤ 1 := by nlinarith
    calc
      (p i : ℝ) * (1 - (p i : ℝ)) / (K m i : ℝ) / ε ^ 2
          = ((p i : ℝ) * (1 - (p i : ℝ))) / ((K m i : ℝ) * ε ^ 2) := by ring
      _ ≤ 1 / ((K m i : ℝ) * ε ^ 2) :=
          div_le_div_of_nonneg_right hmul_le (by positivity)
      _ = ((K m i : ℝ) * ε ^ 2)⁻¹ := one_div _
  have hnonneg : 0 ≤ (p i : ℝ) * (1 - (p i : ℝ)) / (K m i : ℝ) / ε ^ 2 := by positivity
  have hreal : (altSampleMeasure p (K m)).real
      {ω | ε ≤ |empFailureProp (K m) (failureCount (K m) ω) i - (p i : ℝ)|} ≤
      (p i : ℝ) * (1 - (p i : ℝ)) / (K m i : ℝ) / ε ^ 2 := by
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal hnonneg] at hmono
  exact hreal.trans hvar_le

lemma pos_of_tendsto_totalDevices {I : ℕ} (K : ℕ → Fin I → ℕ)
    (hK_pos : ∀ m i, 0 < K m i)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop) :
    ∀ m, 0 < totalDevices (K m) := by
  have hI : 0 < I := by
    by_contra hI0
    have hI_eq : I = 0 := Nat.eq_zero_of_not_pos hI0
    subst hI_eq
    have hzero : (fun m ↦ (totalDevices (K m) : ℝ)) = 0 := by
      ext m; simp [totalDevices_def]
    rw [hzero] at hKtot
    obtain ⟨m, hm⟩ := (tendsto_atTop.mp hKtot 1).exists
    change (1 : ℝ) ≤ (0 : ℝ) at hm
    linarith
  intro m
  rw [totalDevices_def]
  exact Finset.sum_pos (fun i _ ↦ hK_pos m i) ⟨⟨0, hI⟩, Finset.mem_univ _⟩

private lemma tendsto_measureReal_abs_failureCount_div_sub_expectation {I : ℕ}
    (p : Fin I → unitInterval) (K : ℕ → Fin I → ℕ) (i : Fin I)
    (hK_pos : ∀ m j, 0 < K m j)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (altSampleMeasure p (K m)).real
      {ω | ε ≤ |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
        ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * (p i : ℝ)|}) atTop (𝓝 0) := by
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  have hdom : Tendsto (fun m ↦ ((totalDevices (K m) : ℝ) * ε ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hKtot.atTop_mul_const (sq_pos_of_pos hε))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hdom
  let N : ℝ := (totalDevices (K m) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (hKtot_pos m)
  have hmem : MemLp (fun ω ↦ (failureCount (K m) ω i : ℝ) / N) 2
      (altSampleMeasure p (K m)) := by
    have hrew : (fun ω ↦ (failureCount (K m) ω i : ℝ) / N) =
        fun ω ↦ N⁻¹ * (failureCount (K m) ω i : ℝ) := by
      ext ω; rw [div_eq_inv_mul]
    rw [hrew]
    exact (memLp_natCast_failureCount p (K m) i).const_mul _
  have hint : ∫ ω, (failureCount (K m) ω i : ℝ) / N ∂altSampleMeasure p (K m) =
      ((K m i : ℝ) / N) * (p i : ℝ) := by
    simp_rw [div_eq_inv_mul]
    rw [integral_const_mul, integral_failureCount]
    ring
  have hvar : Var[fun ω ↦ (failureCount (K m) ω i : ℝ) / N; altSampleMeasure p (K m)] =
      N⁻¹ ^ 2 * ((p i : ℝ) * (1 - (p i : ℝ)) * (K m i : ℝ)) := by
    simp_rw [div_eq_inv_mul]
    rw [variance_const_mul, variance_failureCount]
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem hε
  rw [hint, hvar] at hcheb
  have hp0 : 0 ≤ (p i : ℝ) := (p i).2.1
  have hp1 : (p i : ℝ) ≤ 1 := (p i).2.2
  have hKi_le : (K m i : ℝ) ≤ N := by
    change (K m i : ℝ) ≤ (totalDevices (K m) : ℝ)
    rw [totalDevices_def]
    exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hp_le : (p i : ℝ) * (1 - (p i : ℝ)) ≤ 1 := by nlinarith
  have hvar_le : N⁻¹ ^ 2 * ((p i : ℝ) * (1 - (p i : ℝ)) * (K m i : ℝ)) / ε ^ 2 ≤
      (N * ε ^ 2)⁻¹ := by
    calc
      N⁻¹ ^ 2 * ((p i : ℝ) * (1 - (p i : ℝ)) * (K m i : ℝ)) / ε ^ 2
          = ((p i : ℝ) * (1 - (p i : ℝ))) * ((K m i : ℝ) / N) / (N * ε ^ 2) := by
            field_simp [hN_pos.ne']
      _ ≤ 1 * 1 / (N * ε ^ 2) := by
          gcongr
          exact (div_le_one hN_pos).mpr hKi_le
      _ = (N * ε ^ 2)⁻¹ := by simp [one_div]
  have hnonneg : 0 ≤ N⁻¹ ^ 2 * ((p i : ℝ) * (1 - (p i : ℝ)) * (K m i : ℝ)) / ε ^ 2 := by
    positivity
  have hreal : (altSampleMeasure p (K m)).real
      {ω | ε ≤ |(failureCount (K m) ω i : ℝ) / N - ((K m i : ℝ) / N) * (p i : ℝ)|} ≤
      N⁻¹ ^ 2 * ((p i : ℝ) * (1 - (p i : ℝ)) * (K m i : ℝ)) / ε ^ 2 := by
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal hnonneg] at hmono
  exact hreal.trans hvar_le

/-- Weak law of large numbers in probability for the total-device normalized count
`(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) → w i * (p i : ℝ)`. -/
theorem tendsto_measureReal_abs_failureCount_div_totalDevices_sub_ge {I : ℕ}
    (p : Fin I → unitInterval) (K : ℕ → Fin I → ℕ) (w : Fin I → ℝ) (i : Fin I)
    (hK_pos : ∀ m j, 0 < K m j)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop)
    (hw : Tendsto (fun m ↦ (K m i : ℝ) / (totalDevices (K m) : ℝ)) atTop (𝓝 (w i)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (altSampleMeasure p (K m)).real
      {ω | ε ≤ |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
        w i * (p i : ℝ)|}) atTop (𝓝 0) := by
  have hbase := tendsto_measureReal_abs_failureCount_div_sub_expectation p K i hK_pos hKtot
    (half_pos hε)
  have hw_ev : ∀ᶠ m in atTop,
      |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| * (p i : ℝ) < ε / 2 := by
    have hmul : Tendsto (fun m ↦ |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| * (p i : ℝ))
        atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero, zero_mul] using
        ((hw.sub_const (w i)).abs.mul_const (p i : ℝ))
    exact hmul.eventually (gt_mem_nhds (half_pos hε))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbase
  filter_upwards [hw_ev] with m hm
  refine measureReal_mono fun ω (hω : ε ≤ _) ↦ ?_
  change ε / 2 ≤ |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
    ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * (p i : ℝ)|
  have htri : |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) - w i * (p i : ℝ)| ≤
      |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
        ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * (p i : ℝ)| +
      |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| * (p i : ℝ) := by
    have hdiff : (failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) - w i * (p i : ℝ) =
        ((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
          ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * (p i : ℝ)) +
        ((K m i : ℝ) / (totalDevices (K m) : ℝ) - w i) * (p i : ℝ) := by ring
    rw [hdiff]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_of_nonneg (p i).2.1]
  linarith

end SamplingSpace

/-! ### 2. Binary KL Positivity and General Parametric WMDPDE Consistency -/

section ParametricConsistency

-- Nonnegativity of `bernoulliKL p q` for `0 < p < 1` and `0 < q < 1`.
private lemma bernoulliKL_nonneg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) : 0 ≤ bernoulliKL p q := by
  rw [bernoulliKL_def]
  have hq0' : 0 < 1 - q := sub_pos.mpr hq1
  have hp0' : 0 < 1 - p := sub_pos.mpr hp1
  have h1 : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos (div_pos hq0 hp0)
  have h2 : Real.log ((1 - q) / (1 - p)) ≤ (1 - q) / (1 - p) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hq0' hp0')
  have hl1 : Real.log (p / q) = -Real.log (q / p) := by
    rw [← Real.log_inv (q / p), inv_div]
  have hl2 : Real.log ((1 - p) / (1 - q)) = -Real.log ((1 - q) / (1 - p)) := by
    rw [← Real.log_inv ((1 - q) / (1 - p)), inv_div]
  rw [hl1, hl2]
  have hm1 : p * Real.log (q / p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left h1 hp0.le
  have hm2 : (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ (1 - p) * ((1 - q) / (1 - p) - 1) :=
    mul_le_mul_of_nonneg_left h2 hp0'.le
  have hsum : p * (q / p - 1) + (1 - p) * ((1 - q) / (1 - p) - 1) = 0 := by
    field_simp [hp0.ne', hp0'.ne']
    ring
  linarith

-- Strict positivity and zero characterization `bernoulliKL p q = 0 ↔ p = q` for `p, q ∈ (0, 1)`.
private lemma bernoulliKL_eq_zero_iff {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) : bernoulliKL p q = 0 ↔ p = q := by
  constructor
  · intro heq
    by_contra hne
    have hq0' : 0 < 1 - q := sub_pos.mpr hq1
    have hp0' : 0 < 1 - p := sub_pos.mpr hp1
    have hne_div : q / p ≠ 1 := fun hd ↦ hne ((div_eq_one_iff_eq hp0.ne').mp hd).symm
    have h1 : Real.log (q / p) < q / p - 1 := Real.log_lt_sub_one_of_pos (div_pos hq0 hp0) hne_div
    have h2 : Real.log ((1 - q) / (1 - p)) ≤ (1 - q) / (1 - p) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hq0' hp0')
    have hl1 : Real.log (p / q) = -Real.log (q / p) := by
      rw [← Real.log_inv (q / p), inv_div]
    have hl2 : Real.log ((1 - p) / (1 - q)) = -Real.log ((1 - q) / (1 - p)) := by
      rw [← Real.log_inv ((1 - q) / (1 - p)), inv_div]
    rw [bernoulliKL_def, hl1, hl2] at heq
    have hm1 : p * Real.log (q / p) < p * (q / p - 1) := mul_lt_mul_of_pos_left h1 hp0
    have hm2 : (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ (1 - p) * ((1 - q) / (1 - p) - 1) :=
      mul_le_mul_of_nonneg_left h2 hp0'.le
    have hsum : p * (q / p - 1) + (1 - p) * ((1 - q) / (1 - p) - 1) = 0 := by
      field_simp [hp0.ne', hp0'.ne']
      ring
    linarith
  · rintro rfl
    simp [bernoulliKL_def]

/-- General parametric weighted density power divergence objective for a stratum success-probability
map `p : EuclideanSpace ℝ κ → Fin I → ℝ`. -/
def paramWeightedDPD {I : ℕ} {κ : Type*} (p : EuclideanSpace ℝ κ → Fin I → ℝ)
    (K n : Fin I → ℕ) (γ : ℝ) (θ : EuclideanSpace ℝ κ) : ℝ :=
  ∑ i : Fin I, ((K i : ℝ) / (totalDevices K : ℝ)) *
    dpdBernoulli γ (empFailureProp K n i) (p θ i)

/-- Unfolding lemma for `paramWeightedDPD`. -/
theorem paramWeightedDPD_def {I : ℕ} {κ : Type*} (p : EuclideanSpace ℝ κ → Fin I → ℝ)
    (K n : Fin I → ℕ) (γ : ℝ) (θ : EuclideanSpace ℝ κ) :
    paramWeightedDPD p K n γ θ =
      ∑ i : Fin I, ((K i : ℝ) / (totalDevices K : ℝ)) *
        dpdBernoulli γ (empFailureProp K n i) (p θ i) := rfl

/-- Reduced general parametric weighted density power divergence objective omitting the
`θ`-independent entropy term. -/
def paramWeightedDPDCore {I : ℕ} {κ : Type*} (p : EuclideanSpace ℝ κ → Fin I → ℝ)
    (K n : Fin I → ℕ) (γ : ℝ) (θ : EuclideanSpace ℝ κ) : ℝ :=
  ∑ i : Fin I, ((K i : ℝ) / (totalDevices K : ℝ)) *
    dpdBernoulliCore γ (empFailureProp K n i) (p θ i)

/-- Unfolding lemma for `paramWeightedDPDCore`. -/
theorem paramWeightedDPDCore_def {I : ℕ} {κ : Type*} (p : EuclideanSpace ℝ κ → Fin I → ℝ)
    (K n : Fin I → ℕ) (γ : ℝ) (θ : EuclideanSpace ℝ κ) :
    paramWeightedDPDCore p K n γ θ =
      ∑ i : Fin I, ((K i : ℝ) / (totalDevices K : ℝ)) *
        dpdBernoulliCore γ (empFailureProp K n i) (p θ i) := rfl

/-- Minimizing `paramWeightedDPD` over any set `S` is equivalent to minimizing
`paramWeightedDPDCore`. -/
theorem isMinOn_paramWeightedDPD_iff_isMinOn_paramWeightedDPDCore {I : ℕ} {κ : Type*}
    (p : EuclideanSpace ℝ κ → Fin I → ℝ) (K n : Fin I → ℕ) (γ : ℝ)
    (S : Set (EuclideanSpace ℝ κ)) (θ₀ : EuclideanSpace ℝ κ) :
    IsMinOn (paramWeightedDPD p K n γ) S θ₀ ↔ IsMinOn (paramWeightedDPDCore p K n γ) S θ₀ := by
  let C : ℝ := ∑ i : Fin I, ((K i : ℝ) / (totalDevices K : ℝ)) *
    ((1 / γ) * ((empFailureProp K n i) ^ (γ + 1) + (1 - empFailureProp K n i) ^ (γ + 1)))
  have heq (θ : EuclideanSpace ℝ κ) :
      paramWeightedDPD p K n γ θ = paramWeightedDPDCore p K n γ θ + C := by
    rw [paramWeightedDPD_def, paramWeightedDPDCore_def]
    simp only [dpdBernoulli_eq_core_add, mul_add, Finset.sum_add_distrib, C]
  constructor <;> intro h θ hθ
  · have h1 : paramWeightedDPD p K n γ θ₀ ≤ paramWeightedDPD p K n γ θ := h hθ
    change paramWeightedDPDCore p K n γ θ₀ ≤ paramWeightedDPDCore p K n γ θ
    rw [heq θ₀, heq θ] at h1
    linarith
  · have h1 : paramWeightedDPDCore p K n γ θ₀ ≤ paramWeightedDPDCore p K n γ θ := h hθ
    change paramWeightedDPD p K n γ θ₀ ≤ paramWeightedDPD p K n γ θ
    rw [heq θ₀, heq θ]
    linarith

/-- General parametric weighted Kullback–Leibler divergence objective (`γ = 0`). -/
def paramWeightedKL {I : ℕ} {κ : Type*} (p : EuclideanSpace ℝ κ → Fin I → ℝ)
    (K n : Fin I → ℕ) (θ : EuclideanSpace ℝ κ) : ℝ :=
  ∑ i : Fin I, ((K i : ℝ) / (totalDevices K : ℝ)) *
    bernoulliKL (empFailureProp K n i) (p θ i)

/-- Unfolding lemma for `paramWeightedKL`. -/
theorem paramWeightedKL_def {I : ℕ} {κ : Type*} (p : EuclideanSpace ℝ κ → Fin I → ℝ)
    (K n : Fin I → ℕ) (θ : EuclideanSpace ℝ κ) :
    paramWeightedKL p K n θ =
      ∑ i : Fin I, ((K i : ℝ) / (totalDevices K : ℝ)) *
        bernoulliKL (empFailureProp K n i) (p θ i) := rfl

/-- General parametric WMDPDE score vector `∑ i, (K_i p_i(θ) - n_i) (p_i^(γ-1) + R_i^(γ-1)) • ∇p_i`.
-/
def paramDPDScoreVec {I : ℕ} {κ : Type*} (p : EuclideanSpace ℝ κ → Fin I → ℝ)
    (grad : EuclideanSpace ℝ κ → Fin I → EuclideanSpace ℝ κ) (K n : Fin I → ℕ) (γ : ℝ)
    (θ : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  ∑ i : Fin I, (((K i : ℝ) * p θ i - (n i : ℝ)) *
    ((p θ i) ^ (γ - 1) + (1 - p θ i) ^ (γ - 1))) • grad θ i

/-- Unfolding lemma for `paramDPDScoreVec`. -/
theorem paramDPDScoreVec_def {I : ℕ} {κ : Type*} (p : EuclideanSpace ℝ κ → Fin I → ℝ)
    (grad : EuclideanSpace ℝ κ → Fin I → EuclideanSpace ℝ κ) (K n : Fin I → ℕ) (γ : ℝ)
    (θ : EuclideanSpace ℝ κ) :
    paramDPDScoreVec p grad K n γ θ =
      ∑ i : Fin I, (((K i : ℝ) * p θ i - (n i : ℝ)) *
        ((p θ i) ^ (γ - 1) + (1 - p θ i) ^ (γ - 1))) • grad θ i := rfl

/-- General population score vector `∑ i, w_i (p_i(θ) - p_i(θ₀)) (p_i^(γ-1) + R_i^(γ-1)) • ∇p_i`.
-/
def paramDPDPopScore {I : ℕ} {κ : Type*} (w : Fin I → ℝ)
    (p : EuclideanSpace ℝ κ → Fin I → ℝ) (grad : EuclideanSpace ℝ κ → Fin I → EuclideanSpace ℝ κ)
    (γ : ℝ) (θ₀ θ : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  ∑ i : Fin I, (w i * (p θ i - p θ₀ i) *
    ((p θ i) ^ (γ - 1) + (1 - p θ i) ^ (γ - 1))) • grad θ i

/-- Unfolding lemma for `paramDPDPopScore`. -/
theorem paramDPDPopScore_def {I : ℕ} {κ : Type*} (w : Fin I → ℝ)
    (p : EuclideanSpace ℝ κ → Fin I → ℝ) (grad : EuclideanSpace ℝ κ → Fin I → EuclideanSpace ℝ κ)
    (γ : ℝ) (θ₀ θ : EuclideanSpace ℝ κ) :
    paramDPDPopScore w p grad γ θ₀ θ =
      ∑ i : Fin I, (w i * (p θ i - p θ₀ i) *
        ((p θ i) ^ (γ - 1) + (1 - p θ i) ^ (γ - 1))) • grad θ i := rfl

lemma continuous_finset_sum' {X ι E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s his ih =>
      simp only [Finset.sum_insert his]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma tendsto_finset_sum' {α ι E : Type*} {l : Filter α} [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s his ih =>
      simp only [Finset.sum_insert his]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma exists_measurable_minimizer_of_continuous {I : ℕ} {κ : Type*}
    {Θ : Set (EuclideanSpace ℝ κ)} (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    (K : Fin I → ℕ) (obj : (Fin I → ℕ) → EuclideanSpace ℝ κ → ℝ)
    (hcont : ∀ n : Fin I → ℕ, Continuous (obj n)) :
    ∃ θ_hat : DeviceSample K → EuclideanSpace ℝ κ,
      Measurable θ_hat ∧ (∀ ω, θ_hat ω ∈ Θ) ∧
        ∀ ω, IsMinOn (obj (failureCount K ω)) Θ (θ_hat ω) := by
  have hex (n : Fin I → ℕ) : ∃ θ ∈ Θ, IsMinOn (obj n) Θ θ :=
    hΘ_compact.exists_isMinOn hΘ_ne (hcont n).continuousOn
  let θ_of_counts : (Fin I → ℕ) → EuclideanSpace ℝ κ := fun n ↦ Classical.choose (hex n)
  refine ⟨fun ω ↦ θ_of_counts (failureCount K ω), ?_, ?_, ?_⟩
  · exact (measurable_of_countable θ_of_counts).comp (measurable_failureCount K)
  · exact fun ω ↦ (Classical.choose_spec (hex (failureCount K ω))).1
  · exact fun ω ↦ (Classical.choose_spec (hex (failureCount K ω))).2

/-- Continuity of `paramWeightedDPDCore p K n γ` on `EuclideanSpace ℝ κ`. -/
theorem continuous_paramWeightedDPDCore {I : ℕ} {κ : Type*}
    {p : EuclideanSpace ℝ κ → Fin I → ℝ} (hp_cont : ∀ i, Continuous (fun θ ↦ p θ i))
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1) (K n : Fin I → ℕ) (γ : ℝ) :
    Continuous (paramWeightedDPDCore p K n γ) := by
  have heq : paramWeightedDPDCore p K n γ = fun θ ↦ ∑ i : Fin I,
      ((K i : ℝ) / (totalDevices K : ℝ)) * dpdBernoulliCore γ (empFailureProp K n i) (p θ i) :=
    funext fun θ ↦ paramWeightedDPDCore_def p K n γ θ
  rw [heq]
  simp_rw [dpdBernoulliCore_def]
  refine continuous_finset_sum' Finset.univ _ fun i _ ↦ ?_
  have h1 : Continuous fun θ ↦ (p θ i) ^ (γ + 1) :=
    (hp_cont i).rpow_const fun θ ↦ Or.inl (hp01 θ i).1.ne'
  have h2 : Continuous fun θ ↦ (1 - p θ i) ^ (γ + 1) :=
    (continuous_const.sub (hp_cont i)).rpow_const fun θ ↦
      Or.inl (sub_pos.mpr (hp01 θ i).2).ne'
  have h3 : Continuous fun θ ↦ (p θ i) ^ γ :=
    (hp_cont i).rpow_const fun θ ↦ Or.inl (hp01 θ i).1.ne'
  have h4 : Continuous fun θ ↦ (1 - p θ i) ^ γ :=
    (continuous_const.sub (hp_cont i)).rpow_const fun θ ↦
      Or.inl (sub_pos.mpr (hp01 θ i).2).ne'
  exact continuous_const.mul ((h1.add h2).sub (continuous_const.mul
    ((continuous_const.mul h3).add (continuous_const.mul h4))))

/-- Continuity of `paramWeightedKL p K n` on `EuclideanSpace ℝ κ`. -/
theorem continuous_paramWeightedKL {I : ℕ} {κ : Type*}
    {p : EuclideanSpace ℝ κ → Fin I → ℝ} (hp_cont : ∀ i, Continuous (fun θ ↦ p θ i))
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1) (K n : Fin I → ℕ) :
    Continuous (paramWeightedKL p K n) := by
  have heq : paramWeightedKL p K n = fun θ ↦ ∑ i : Fin I,
      ((K i : ℝ) / (totalDevices K : ℝ)) * bernoulliKL (empFailureProp K n i) (p θ i) :=
    funext fun θ ↦ paramWeightedKL_def p K n θ
  rw [heq]
  simp_rw [bernoulliKL_def]
  refine continuous_finset_sum' Finset.univ _ fun i _ ↦ ?_
  have h1 : Continuous fun θ ↦
      empFailureProp K n i * Real.log (empFailureProp K n i / p θ i) := by
    by_cases hp : empFailureProp K n i = 0
    · simp only [hp, zero_mul]
      exact continuous_const
    · exact continuous_const.mul ((continuous_const.div (hp_cont i)
        fun θ ↦ (hp01 θ i).1.ne').log fun θ ↦ div_ne_zero hp (hp01 θ i).1.ne')
  have h2 : Continuous fun θ ↦
      (1 - empFailureProp K n i) * Real.log ((1 - empFailureProp K n i) / (1 - p θ i)) := by
    by_cases hp : 1 - empFailureProp K n i = 0
    · simp only [hp, zero_mul]
      exact continuous_const
    · exact continuous_const.mul ((continuous_const.div (continuous_const.sub (hp_cont i))
        fun θ ↦ (sub_pos.mpr (hp01 θ i).2).ne').log fun θ ↦
          div_ne_zero hp (sub_pos.mpr (hp01 θ i).2).ne')
  exact continuous_const.mul (h1.add h2)

/-- Existence of a measurable global minimizer of `paramWeightedDPDCore` on any compact nonempty
set `Θ ⊆ EuclideanSpace ℝ κ`. -/
theorem exists_measurable_dpdMinimizer {I : ℕ} {κ : Type*}
    {p : EuclideanSpace ℝ κ → Fin I → ℝ} (hp_cont : ∀ i, Continuous (fun θ ↦ p θ i))
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1) {Θ : Set (EuclideanSpace ℝ κ)}
    (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty) (K : Fin I → ℕ) (γ : ℝ) :
    ∃ θ_hat : DeviceSample K → EuclideanSpace ℝ κ,
      Measurable θ_hat ∧ (∀ ω, θ_hat ω ∈ Θ) ∧
        ∀ ω, IsMinOn (paramWeightedDPDCore p K (failureCount K ω) γ) Θ (θ_hat ω) :=
  exists_measurable_minimizer_of_continuous hΘ_compact hΘ_ne K
    (fun n ↦ paramWeightedDPDCore p K n γ)
    fun n ↦ continuous_paramWeightedDPDCore hp_cont hp01 K n γ

/-- Existence of a measurable global minimizer of `paramWeightedKL` on any compact nonempty set
`Θ ⊆ EuclideanSpace ℝ κ`. -/
theorem exists_measurable_klMinimizer {I : ℕ} {κ : Type*}
    {p : EuclideanSpace ℝ κ → Fin I → ℝ} (hp_cont : ∀ i, Continuous (fun θ ↦ p θ i))
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1) {Θ : Set (EuclideanSpace ℝ κ)}
    (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty) (K : Fin I → ℕ) :
    ∃ θ_hat : DeviceSample K → EuclideanSpace ℝ κ,
      Measurable θ_hat ∧ (∀ ω, θ_hat ω ∈ Θ) ∧
        ∀ ω, IsMinOn (paramWeightedKL p K (failureCount K ω)) Θ (θ_hat ω) :=
  exists_measurable_minimizer_of_continuous hΘ_compact hΘ_ne K
    (fun n ↦ paramWeightedKL p K n)
    fun n ↦ continuous_paramWeightedKL hp_cont hp01 K n

lemma weight_nonneg_of_tendsto {I : ℕ} {K : ℕ → Fin I → ℕ} {w : Fin I → ℝ}
    (hK_pos : ∀ m i, 0 < K m i)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m ↦ (K m i : ℝ) / (totalDevices (K m) : ℝ)) atTop (𝓝 (w i))) :
    ∀ i, 0 ≤ w i := by
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  intro i
  exact ge_of_tendsto (hw i) (Eventually.of_forall fun m ↦ by positivity)

private lemma tendsto_measureReal_uniformError_ge {I : ℕ} (p_unit : Fin I → unitInterval)
    (K : ℕ → Fin I → ℕ) (w : Fin I → ℝ) (hK_pos : ∀ m i, 0 < K m i)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m ↦ (K m i : ℝ) / (totalDevices (K m) : ℝ)) atTop (𝓝 (w i)))
    (a b : ℝ) (hb : 0 ≤ b) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m ↦ (altSampleMeasure p_unit (K m)).real
      {ω | c ≤ ∑ i : Fin I,
        (a * |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| +
          b * |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
            w i * (p_unit i : ℝ)|)}) atTop (𝓝 0) := by
  by_cases hI : I = 0
  · subst hI
    have hemp (m : ℕ) : {ω : DeviceSample (K m) | c ≤ ∑ i : Fin 0,
        (a * |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| +
          b * |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
            w i * (p_unit i : ℝ)|)} = ∅ := by
      ext ω; simp [not_le.mpr hc]
    simp only [hemp, measureReal_empty, tendsto_const_nhds]
  have hI_pos : 0 < (I : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI)
  let δ : ℝ := c / (2 * (I : ℝ))
  have hδ : 0 < δ := by positivity
  have h_det (i : Fin I) : ∀ᶠ m in atTop,
      a * |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| < δ := by
    have ht : Tendsto (fun m ↦ a * |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i|)
        atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero, mul_zero] using
        ((hw i).sub_const (w i)).abs.const_mul a
    exact ht.eventually (gt_mem_nhds hδ)
  have h_det_all : ∀ᶠ m in atTop, ∀ i : Fin I,
      a * |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| < δ :=
    eventually_all.mpr h_det
  have h_sum_rand : Tendsto (fun m ↦ ∑ i : Fin I, (altSampleMeasure p_unit (K m)).real
      {ω | δ ≤ b * |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
        w i * (p_unit i : ℝ)|}) atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _i : Fin I, 0 := by simp
    rw [hzero]
    refine tendsto_finset_sum' Finset.univ fun i _ ↦ ?_
    by_cases hb0 : b = 0
    · simp only [hb0, zero_mul, not_le.mpr hδ, Set.ofPred_false, measureReal_empty,
        tendsto_const_nhds]
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hlln := tendsto_measureReal_abs_failureCount_div_totalDevices_sub_ge p_unit K w i
        hK_pos hKtot (hw i) (div_pos hδ hb_pos)
      refine hlln.congr fun m ↦ ?_
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq, div_le_iff₀' hb_pos]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_sum_rand
  filter_upwards [h_det_all] with m hm
  have hsub : {ω : DeviceSample (K m) | c ≤ ∑ i : Fin I,
      (a * |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| +
        b * |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
          w i * (p_unit i : ℝ)|)} ⊆
      ⋃ i : Fin I, {ω | δ ≤ b * |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
        w i * (p_unit i : ℝ)|} := by
    intro ω hω
    change c ≤ ∑ i : Fin I, _ at hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hlt : ∑ i : Fin I, (a * |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| +
        b * |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
          w i * (p_unit i : ℝ)|) < ∑ _i : Fin I, (δ + δ) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, Nat.pos_of_ne_zero hI⟩, Finset.mem_univ _⟩
        fun i _ ↦ add_lt_add (hm i) (hnot i)
    have hsum_eq : ∑ _i : Fin I, (δ + δ) = c := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
      field_simp [hI_pos.ne']; ring
    linarith
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

private lemma bernoulliKL_eq_entropy_sub {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    bernoulliKL p q =
      (p * Real.log p + (1 - p) * Real.log (1 - p)) -
        (p * Real.log q + (1 - p) * Real.log (1 - q)) := by
  rw [bernoulliKL_def]
  have hq0' : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have h1 : p * Real.log (p / q) = p * Real.log p - p * Real.log q := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [Real.log_div hp0 hq0.ne']; ring
  have h2 : (1 - p) * Real.log ((1 - p) / (1 - q)) =
      (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - q) := by
    by_cases hp1 : 1 - p = 0
    · simp [hp1]
    · rw [Real.log_div hp1 hq0']; ring
  rw [h1, h2]; ring

/-- Consistency in probability of global minimizers of `paramWeightedDPDCore` on a compact set `Θ`
for `0 < γ`. -/
theorem tendsto_measureReal_dist_ge_dpdMinimizer {I : ℕ} {κ : Type*} [Fintype κ]
    {p : EuclideanSpace ℝ κ → Fin I → ℝ} (hp_cont : ∀ i, Continuous (fun θ ↦ p θ i))
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1) {Θ : Set (EuclideanSpace ℝ κ)}
    (hΘ_compact : IsCompact Θ) {θ₀ : EuclideanSpace ℝ κ} (hθ₀_mem : θ₀ ∈ Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → p θ i = p θ₀ i) → θ = θ₀)
    {γ : ℝ} (hγ : 0 < γ) (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m i, 0 < K m i)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m ↦ (K m i : ℝ) / (totalDevices (K m) : ℝ)) atTop (𝓝 (w i)))
    {θ_hat : (m : ℕ) → DeviceSample (K m) → EuclideanSpace ℝ κ}
    (hθ_mem : ∀ m ω, θ_hat m ω ∈ Θ)
    (hθ_min : ∀ m ω,
      IsMinOn (paramWeightedDPDCore p (K m) (failureCount (K m) ω) γ) Θ (θ_hat m ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (altSampleMeasure (fun i ↦
      ⟨p θ₀ i, (hp01 θ₀ i).1.le, (hp01 θ₀ i).2.le⟩) (K m)).real
      {ω | ε ≤ dist (θ_hat m ω) θ₀}) atTop (𝓝 0) := by
  have : CompactSpace ↥Θ := isCompact_iff_compactSpace.mp hΘ_compact
  have hw_nn : ∀ i, 0 ≤ w i := weight_nonneg_of_tendsto hK_pos hKtot hw
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  let p_unit : Fin I → unitInterval := fun i ↦ ⟨p θ₀ i, (hp01 θ₀ i).1.le, (hp01 θ₀ i).2.le⟩
  let P : (m : ℕ) → Measure (DeviceSample (K m)) := fun m ↦ altSampleMeasure p_unit (K m)
  let θ₀_sub : ↥Θ := ⟨θ₀, hθ₀_mem⟩
  let θ_hat_sub : (m : ℕ) → DeviceSample (K m) → ↥Θ := fun m ω ↦ ⟨θ_hat m ω, hθ_mem m ω⟩
  let M : ↥Θ → ℝ := fun θ ↦ -∑ i : Fin I, w i * dpdBernoulliCore γ (p θ₀ i) (p θ.1 i)
  let C₀ : ℝ := ∑ i : Fin I, w i *
    ((1 / γ) * ((p θ₀ i) ^ (γ + 1) + (1 - p θ₀ i) ^ (γ + 1)))
  have hM_eq (θ : ↥Θ) : M θ = C₀ - ∑ i : Fin I, w i * dpdBernoulli γ (p θ₀ i) (p θ.1 i) := by
    simp only [M, C₀, dpdBernoulli_eq_core_add, mul_add, Finset.sum_add_distrib]
    ring
  have hM_cont : Continuous M := by
    refine Continuous.neg (continuous_finset_sum' Finset.univ _ fun i _ ↦ ?_)
    simp_rw [dpdBernoulliCore_def]
    have h1 : Continuous fun θ : ↥Θ ↦ (p θ.1 i) ^ (γ + 1) :=
      ((hp_cont i).comp continuous_subtype_val).rpow_const fun θ ↦ Or.inl (hp01 θ.1 i).1.ne'
    have h2 : Continuous fun θ : ↥Θ ↦ (1 - p θ.1 i) ^ (γ + 1) :=
      (continuous_const.sub ((hp_cont i).comp continuous_subtype_val)).rpow_const fun θ ↦
        Or.inl (sub_pos.mpr (hp01 θ.1 i).2).ne'
    have h3 : Continuous fun θ : ↥Θ ↦ (p θ.1 i) ^ γ :=
      ((hp_cont i).comp continuous_subtype_val).rpow_const fun θ ↦ Or.inl (hp01 θ.1 i).1.ne'
    have h4 : Continuous fun θ : ↥Θ ↦ (1 - p θ.1 i) ^ γ :=
      (continuous_const.sub ((hp_cont i).comp continuous_subtype_val)).rpow_const fun θ ↦
        Or.inl (sub_pos.mpr (hp01 θ.1 i).2).ne'
    exact continuous_const.mul ((h1.add h2).sub (continuous_const.mul
      ((continuous_const.mul h3).add (continuous_const.mul h4))))
  have hM_strict : ∀ θ : ↥Θ, θ ≠ θ₀_sub → M θ < M θ₀_sub := by
    intro θ hne
    have hne1 : θ.1 ≠ θ₀ := fun h ↦ hne (Subtype.ext h)
    have hex : ∃ i : Fin I, 0 < w i ∧ p θ.1 i ≠ p θ₀ i := by
      by_contra hnot
      simp only [not_exists, not_and, not_not] at hnot
      exact hne1 (hident θ.1 θ.2 hnot)
    obtain ⟨i₀, hi₀_pos, hi₀_ne⟩ := hex
    have hsum0 : ∑ i : Fin I, w i * dpdBernoulli γ (p θ₀ i) (p θ₀ i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [(dpdBernoulli_eq_zero_iff hγ (hp01 θ₀ i).1.le (hp01 θ₀ i).2.le
        (hp01 θ₀ i).1 (hp01 θ₀ i).2).mpr rfl, mul_zero]
    have hsum_pos : 0 < ∑ i : Fin I, w i * dpdBernoulli γ (p θ₀ i) (p θ.1 i) := by
      refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw_nn i)
        (dpdBernoulli_nonneg hγ (hp01 θ₀ i).1.le (hp01 θ₀ i).2.le
          (hp01 θ.1 i).1 (hp01 θ.1 i).2))
        ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀_pos ?_⟩
      have hnn := dpdBernoulli_nonneg hγ (hp01 θ₀ i₀).1.le (hp01 θ₀ i₀).2.le
        (hp01 θ.1 i₀).1 (hp01 θ.1 i₀).2
      refine lt_of_le_of_ne hnn fun h0 ↦ hi₀_ne ?_
      exact ((dpdBernoulli_eq_zero_iff hγ (hp01 θ₀ i₀).1.le (hp01 θ₀ i₀).2.le
        (hp01 θ.1 i₀).1 (hp01 θ.1 i₀).2).mp h0.symm).symm
    rw [hM_eq θ, hM_eq θ₀_sub, hsum0, sub_zero]
    linarith
  have hsep : IsWellSeparatedMaximizer M θ₀_sub :=
    isWellSeparatedMaximizer_of_compact hM_cont.upperSemicontinuous hM_strict
  let M_crit : (m : ℕ) → DeviceSample (K m) → ↥Θ → ℝ :=
    fun m ω θ ↦ -paramWeightedDPDCore p (K m) (failureCount (K m) ω) γ θ.1
  have hmax : IsApproxMaximizer atTop P M_crit θ₀_sub θ_hat_sub := by
    rw [isApproxMaximizer_iff]
    refine ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ _ ↦ le_rfl,
      fun c hc ↦ by simp [not_le.mpr hc], fun m ω ↦ ?_⟩
    have hle := hθ_min m ω (θ₀_sub.2)
    change paramWeightedDPDCore p (K m) (failureCount (K m) ω) γ (θ_hat m ω) ≤
      paramWeightedDPDCore p (K m) (failureCount (K m) ω) γ θ₀ at hle
    dsimp only [M_crit, θ₀_sub, θ_hat_sub]
    linarith
  let a : ℝ := 2 + (γ + 1) / γ
  let b : ℝ := 2 * ((γ + 1) / γ)
  let U : (m : ℕ) → DeviceSample (K m) → ℝ := fun m ω ↦ ∑ i : Fin I,
    (a * |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| +
      b * |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) - w i * p θ₀ i|)
  have hU_meas (m : ℕ) : Measurable (U m) := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.add ?_ ?_
    · exact measurable_const
    · exact continuous_abs.measurable.comp
        (((Measurable.of_discrete.comp (measurable_failureCount_apply (K m) i)).div_const
          _).sub measurable_const) |>.const_mul b
  have hU_bound (m : ℕ) (ω : DeviceSample (K m)) (θ : ↥Θ) :
      |M_crit m ω θ - M θ| ≤ U m ω := by
    dsimp only [M_crit, M]
    rw [paramWeightedDPDCore_def]
    have hdiff_eq : -∑ i : Fin I, ((K m i : ℝ) / (totalDevices (K m) : ℝ)) *
          dpdBernoulliCore γ (empFailureProp (K m) (failureCount (K m) ω) i) (p θ.1 i) -
        (-∑ i : Fin I, w i * dpdBernoulliCore γ (p θ₀ i) (p θ.1 i)) =
        ∑ i : Fin I, (w i * dpdBernoulliCore γ (p θ₀ i) (p θ.1 i) -
          ((K m i : ℝ) / (totalDevices (K m) : ℝ)) *
            dpdBernoulliCore γ (empFailureProp (K m) (failureCount (K m) ω) i) (p θ.1 i)) := by
      rw [sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    rw [hdiff_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hKi_ne : (K m i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hK_pos m i)).ne'
    have hKtot_ne : (totalDevices (K m) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hKtot_pos m)).ne'
    let q := p θ.1 i
    let r := 1 - q
    have hq0 : 0 < q := (hp01 θ.1 i).1
    have hq1 : q < 1 := (hp01 θ.1 i).2
    have hr0 : 0 < r := sub_pos.mpr hq1
    have hr1 : r < 1 := by linarith
    have hq_pow1 : |q ^ (γ + 1)| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg hq0.le _)]
      exact Real.rpow_le_one hq0.le hq1.le (by positivity)
    have hr_pow1 : |r ^ (γ + 1)| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
      exact Real.rpow_le_one hr0.le hr1.le (by positivity)
    have hq_pow : |q ^ γ| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg hq0.le _)]
      exact Real.rpow_le_one hq0.le hq1.le hγ.le
    have hr_pow : |r ^ γ| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
      exact Real.rpow_le_one hr0.le hr1.le hγ.le
    let A := q ^ (γ + 1) + r ^ (γ + 1) - ((γ + 1) / γ) * r ^ γ
    let B := ((γ + 1) / γ) * (q ^ γ - r ^ γ)
    have hA_le : |A| ≤ a := by
      have h1 : |q ^ (γ + 1) + r ^ (γ + 1)| ≤ 2 := by
        linarith [abs_add_le (q ^ (γ + 1)) (r ^ (γ + 1)), hq_pow1, hr_pow1]
      have h2 : |((γ + 1) / γ) * r ^ γ| ≤ (γ + 1) / γ := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (γ + 1) / γ)]
        exact mul_le_of_le_one_right (by positivity) hr_pow
      have h3 : |q ^ (γ + 1) + r ^ (γ + 1) - ((γ + 1) / γ) * r ^ γ| ≤
          |q ^ (γ + 1) + r ^ (γ + 1)| + |((γ + 1) / γ) * r ^ γ| :=
        abs_sub _ _
      dsimp only [A, a]; linarith
    have hB_le : |B| ≤ b := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (γ + 1) / γ)]
      have hsub : |q ^ γ - r ^ γ| ≤ 2 := by
        have h := abs_sub (q ^ γ) (r ^ γ)
        linarith [hq_pow, hr_pow]
      have hγ_nn : 0 ≤ (γ + 1) / γ := by positivity
      dsimp only [B, b]
      calc
        ((γ + 1) / γ) * |q ^ γ - r ^ γ| ≤ ((γ + 1) / γ) * 2 :=
          mul_le_mul_of_nonneg_left hsub hγ_nn
        _ = 2 * ((γ + 1) / γ) := by ring
    have halg : w i * dpdBernoulliCore γ (p θ₀ i) q -
        ((K m i : ℝ) / (totalDevices (K m) : ℝ)) *
          dpdBernoulliCore γ (empFailureProp (K m) (failureCount (K m) ω) i) q =
        (w i - (K m i : ℝ) / (totalDevices (K m) : ℝ)) * A +
          ((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) - w i * p θ₀ i) * B := by
      simp only [dpdBernoulliCore_def, empFailureProp_def, A, B, r]
      field_simp [hKi_ne, hKtot_ne]
      ring
    rw [halg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_sub_comm (w i) ((K m i : ℝ) / (totalDevices (K m) : ℝ))]
    exact add_le_add (by nlinarith [abs_nonneg ((K m i : ℝ) / (totalDevices (K m) : ℝ) - w i)])
      (by nlinarith [abs_nonneg ((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
        w i * p θ₀ i)])
  have hU_tend (c : ℝ) (hc : 0 < c) : Tendsto (fun m ↦ (P m).real {ω | c ≤ U m ω}) atTop (𝓝 0) :=
    tendsto_measureReal_uniformError_ge p_unit K w hK_pos hKtot hw a b (by positivity) hc
  exact tendsto_measureReal_dist_ge_of_isApproxMaximizer hsep hmax hU_meas hU_bound hU_tend hε

/-- Consistency in probability of global minimizers of `paramWeightedKL` on a compact set `Θ`. -/
theorem tendsto_measureReal_dist_ge_klMinimizer {I : ℕ} {κ : Type*} [Fintype κ]
    {p : EuclideanSpace ℝ κ → Fin I → ℝ} (hp_cont : ∀ i, Continuous (fun θ ↦ p θ i))
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1) {Θ : Set (EuclideanSpace ℝ κ)}
    (hΘ_compact : IsCompact Θ) {θ₀ : EuclideanSpace ℝ κ} (hθ₀_mem : θ₀ ∈ Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → p θ i = p θ₀ i) → θ = θ₀)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m i, 0 < K m i)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m ↦ (K m i : ℝ) / (totalDevices (K m) : ℝ)) atTop (𝓝 (w i)))
    {θ_hat : (m : ℕ) → DeviceSample (K m) → EuclideanSpace ℝ κ}
    (hθ_mem : ∀ m ω, θ_hat m ω ∈ Θ)
    (hθ_min : ∀ m ω,
      IsMinOn (paramWeightedKL p (K m) (failureCount (K m) ω)) Θ (θ_hat m ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (altSampleMeasure (fun i ↦
      ⟨p θ₀ i, (hp01 θ₀ i).1.le, (hp01 θ₀ i).2.le⟩) (K m)).real
      {ω | ε ≤ dist (θ_hat m ω) θ₀}) atTop (𝓝 0) := by
  have : CompactSpace ↥Θ := isCompact_iff_compactSpace.mp hΘ_compact
  have hw_nn : ∀ i, 0 ≤ w i := weight_nonneg_of_tendsto hK_pos hKtot hw
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  let p_unit : Fin I → unitInterval := fun i ↦ ⟨p θ₀ i, (hp01 θ₀ i).1.le, (hp01 θ₀ i).2.le⟩
  let P : (m : ℕ) → Measure (DeviceSample (K m)) := fun m ↦ altSampleMeasure p_unit (K m)
  let θ₀_sub : ↥Θ := ⟨θ₀, hθ₀_mem⟩
  let θ_hat_sub : (m : ℕ) → DeviceSample (K m) → ↥Θ := fun m ω ↦ ⟨θ_hat m ω, hθ_mem m ω⟩
  let M : ↥Θ → ℝ := fun θ ↦ ∑ i : Fin I,
    w i * (p θ₀ i * Real.log (p θ.1 i) + (1 - p θ₀ i) * Real.log (1 - p θ.1 i))
  have hM_cont : Continuous M := by
    refine continuous_finset_sum' Finset.univ _ fun i _ ↦ ?_
    refine continuous_const.mul (Continuous.add ?_ ?_)
    · exact continuous_const.mul (((hp_cont i).comp continuous_subtype_val).log
        fun θ ↦ (hp01 θ.1 i).1.ne')
    · exact continuous_const.mul ((continuous_const.sub ((hp_cont i).comp
        continuous_subtype_val)).log fun θ ↦ (sub_pos.mpr (hp01 θ.1 i).2).ne')
  have hM_strict : ∀ θ : ↥Θ, θ ≠ θ₀_sub → M θ < M θ₀_sub := by
    intro θ hne
    have hne1 : θ.1 ≠ θ₀ := fun h ↦ hne (Subtype.ext h)
    have hex : ∃ i : Fin I, 0 < w i ∧ p θ.1 i ≠ p θ₀ i := by
      by_contra hnot
      simp only [not_exists, not_and, not_not] at hnot
      exact hne1 (hident θ.1 θ.2 hnot)
    obtain ⟨i₀, hi₀_pos, hi₀_ne⟩ := hex
    have hdiff : M θ₀_sub - M θ = ∑ i : Fin I, w i * bernoulliKL (p θ₀ i) (p θ.1 i) := by
      dsimp only [M, θ₀_sub]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [bernoulliKL_eq_entropy_sub (hp01 θ.1 i).1 (hp01 θ.1 i).2]
      ring
    have hpos : 0 < ∑ i : Fin I, w i * bernoulliKL (p θ₀ i) (p θ.1 i) := by
      refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw_nn i)
        (bernoulliKL_nonneg (hp01 θ₀ i).1 (hp01 θ₀ i).2 (hp01 θ.1 i).1 (hp01 θ.1 i).2))
        ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀_pos ?_⟩
      have hnn := bernoulliKL_nonneg (hp01 θ₀ i₀).1 (hp01 θ₀ i₀).2 (hp01 θ.1 i₀).1
        (hp01 θ.1 i₀).2
      refine lt_of_le_of_ne hnn fun h0 ↦ hi₀_ne ?_
      exact ((bernoulliKL_eq_zero_iff (hp01 θ₀ i₀).1 (hp01 θ₀ i₀).2 (hp01 θ.1 i₀).1
        (hp01 θ.1 i₀).2).mp h0.symm).symm
    linarith [hdiff, hpos]
  have hsep : IsWellSeparatedMaximizer M θ₀_sub :=
    isWellSeparatedMaximizer_of_compact hM_cont.upperSemicontinuous hM_strict
  let M_crit : (m : ℕ) → DeviceSample (K m) → ↥Θ → ℝ := fun m ω θ ↦
    ∑ i : Fin I, ((K m i : ℝ) / (totalDevices (K m) : ℝ)) *
      (empFailureProp (K m) (failureCount (K m) ω) i * Real.log (p θ.1 i) +
        (1 - empFailureProp (K m) (failureCount (K m) ω) i) * Real.log (1 - p θ.1 i))
  have hmax : IsApproxMaximizer atTop P M_crit θ₀_sub θ_hat_sub := by
    rw [isApproxMaximizer_iff]
    refine ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ _ ↦ le_rfl,
      fun c hc ↦ by simp [not_le.mpr hc], fun m ω ↦ ?_⟩
    let C_ent : ℝ := ∑ i : Fin I, ((K m i : ℝ) / (totalDevices (K m) : ℝ)) *
      (empFailureProp (K m) (failureCount (K m) ω) i *
        Real.log (empFailureProp (K m) (failureCount (K m) ω) i) +
      (1 - empFailureProp (K m) (failureCount (K m) ω) i) *
        Real.log (1 - empFailureProp (K m) (failureCount (K m) ω) i))
    have hkl_eq (θ : ↥Θ) : paramWeightedKL p (K m) (failureCount (K m) ω) θ.1 =
        C_ent - M_crit m ω θ := by
      rw [paramWeightedKL_def]
      dsimp only [C_ent, M_crit]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [bernoulliKL_eq_entropy_sub (hp01 θ.1 i).1 (hp01 θ.1 i).2]
      ring
    have hle := hθ_min m ω (θ₀_sub.2)
    change paramWeightedKL p (K m) (failureCount (K m) ω) (θ_hat m ω) ≤
      paramWeightedKL p (K m) (failureCount (K m) ω) θ₀ at hle
    have hle' : C_ent - M_crit m ω (θ_hat_sub m ω) ≤ C_ent - M_crit m ω θ₀_sub := by
      simpa only [← hkl_eq] using hle
    linarith
  have hlog_bdd (i : Fin I) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ θ : ↥Θ, |Real.log (p θ.1 i)| ≤ B ∧ |Real.log (1 - p θ.1 i)| ≤ B := by
    have h1 : Continuous fun θ : ↥Θ ↦ |Real.log (p θ.1 i)| :=
      (((hp_cont i).comp continuous_subtype_val).log fun θ ↦ (hp01 θ.1 i).1.ne').abs
    have h2 : Continuous fun θ : ↥Θ ↦ |Real.log (1 - p θ.1 i)| :=
      ((continuous_const.sub ((hp_cont i).comp continuous_subtype_val)).log
        fun θ ↦ (sub_pos.mpr (hp01 θ.1 i).2).ne').abs
    obtain ⟨θ₁, _, hmax1⟩ := isCompact_univ.exists_isMaxOn ⟨θ₀_sub, Set.mem_univ _⟩ h1.continuousOn
    obtain ⟨θ₂, _, hmax2⟩ := isCompact_univ.exists_isMaxOn ⟨θ₀_sub, Set.mem_univ _⟩ h2.continuousOn
    refine ⟨max |Real.log (p θ₁.1 i)| |Real.log (1 - p θ₂.1 i)|,
      le_max_of_le_left (abs_nonneg _), fun θ ↦ ⟨?_, ?_⟩⟩
    · exact (hmax1 (Set.mem_univ θ)).trans (le_max_left _ _)
    · exact (hmax2 (Set.mem_univ θ)).trans (le_max_right _ _)
  let B_fun : Fin I → ℝ := fun i ↦ Classical.choose (hlog_bdd i)
  let B : ℝ := ∑ i : Fin I, B_fun i
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ (Classical.choose_spec (hlog_bdd i)).1
  have hB_bound (i : Fin I) (θ : ↥Θ) :
      |Real.log (p θ.1 i)| ≤ B ∧ |Real.log (1 - p θ.1 i)| ≤ B := by
    have hi := (Classical.choose_spec (hlog_bdd i)).2 θ
    have hle : B_fun i ≤ B := Finset.single_le_sum
      (fun j _ ↦ (Classical.choose_spec (hlog_bdd j)).1) (Finset.mem_univ i)
    exact ⟨hi.1.trans hle, hi.2.trans hle⟩
  let U : (m : ℕ) → DeviceSample (K m) → ℝ := fun m ω ↦ ∑ i : Fin I,
    (B * |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| +
      (2 * B) * |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) - w i * p θ₀ i|)
  have hU_meas (m : ℕ) : Measurable (U m) := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.add ?_ ?_
    · exact measurable_const
    · exact continuous_abs.measurable.comp
        (((Measurable.of_discrete.comp (measurable_failureCount_apply (K m) i)).div_const
          _).sub measurable_const) |>.const_mul (2 * B)
  have hU_bound (m : ℕ) (ω : DeviceSample (K m)) (θ : ↥Θ) :
      |M_crit m ω θ - M θ| ≤ U m ω := by
    dsimp only [M_crit, M]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hKi_ne : (K m i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hK_pos m i)).ne'
    have hKtot_ne : (totalDevices (K m) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hKtot_pos m)).ne'
    have halg : ((K m i : ℝ) / (totalDevices (K m) : ℝ)) *
          (empFailureProp (K m) (failureCount (K m) ω) i * Real.log (p θ.1 i) +
            (1 - empFailureProp (K m) (failureCount (K m) ω) i) * Real.log (1 - p θ.1 i)) -
        w i * (p θ₀ i * Real.log (p θ.1 i) + (1 - p θ₀ i) * Real.log (1 - p θ.1 i)) =
        ((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) - w i * p θ₀ i) *
          (Real.log (p θ.1 i) - Real.log (1 - p θ.1 i)) +
        ((K m i : ℝ) / (totalDevices (K m) : ℝ) - w i) * Real.log (1 - p θ.1 i) := by
      rw [empFailureProp_def]
      field_simp [hKi_ne, hKtot_ne]
      ring
    rw [halg]
    obtain ⟨hb1, hb2⟩ := hB_bound i θ
    have hb_diff : |Real.log (p θ.1 i) - Real.log (1 - p θ.1 i)| ≤ 2 * B := by
      linarith [abs_sub (Real.log (p θ.1 i)) (Real.log (1 - p θ.1 i)), hb1, hb2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) - w i * p θ₀ i| *
        |Real.log (p θ.1 i) - Real.log (1 - p θ.1 i)| ≤
        (2 * B) * |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) - w i * p θ₀ i| := by
      nlinarith [abs_nonneg ((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
        w i * p θ₀ i)]
    have h2 : |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| * |Real.log (1 - p θ.1 i)| ≤
        B * |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| := by
      nlinarith [abs_nonneg ((K m i : ℝ) / (totalDevices (K m) : ℝ) - w i)]
    linarith
  have hU_tend (c : ℝ) (hc : 0 < c) : Tendsto (fun m ↦ (P m).real {ω | c ≤ U m ω}) atTop (𝓝 0) :=
    tendsto_measureReal_uniformError_ge p_unit K w hK_pos hKtot hw B (2 * B)
      (by linarith) hc
  exact tendsto_measureReal_dist_ge_of_isApproxMaximizer hsep hmax hU_meas hU_bound hU_tend hε

end ParametricConsistency

end Papers.arxiv_2502_20467

end
