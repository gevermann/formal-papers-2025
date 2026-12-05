module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. M. Markovich, D. V. Osipov, "Information
   Spreading in Random Graphs Evoving by Norros-Reittu Model", arXiv:2505.09713,
   https://arxiv.org/abs/2505.09713. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09713.Defs
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Renewal.Exponential.Basic

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Group.Convolution
import Papers.arxiv_2505_09713.SuccessProb

/-!
# Poisson-Clock Evolution Steps and Poisson-Binomial Spread Law

Formalization of the Poisson arrival clock for graph evolution steps (Section 1, equation `(3)`
and $\mathbb{E}(K^*) = \lambda T^*$), exact combinatorial formulas and Pascal recurrence for the
Poisson-binomial infected-count PMF $\psi(i, p, k)$ (Section 2, equations `(12a)` and `(12aa)`),
the marginal distribution of $\#S_{K^*}$ at a Poisson-clock horizon (Lemma 1 and equation
`(\ref{eq:11})`, including the exact boundary term at $k = i - 1$), and its connection to the
full Norros–Reittu Markov chain `norrosReittuClockSpreadPMF`.

## Main declarations

* `poissonClock_hasLaw`, `poissonClock_hasLaw_poissonPMF`, `poissonClock_pmf`,
  `poissonClock_pmf_eq_poissonPMF`, `poissonClock_expectation`,
  `poissonClock_expectation_eq_integral_poissonPMF`: Poisson law, singleton probabilities, and
  mean $r T^*$ of the step count $K^* = \nu(T^*)$, linked to `poissonPMF (r * Tstar)`.
* `poissonBinomialCountPMF_eq_subset_sum`, `poissonBinomialCountPMF_eq_indicator_sum`,
  `poissonBinomialCountPMF_one`, `poissonBinomialCountPMF_succ_self`,
  `poissonBinomialCountPMF_zero_step`: subset-sum, three-indicator, and boundary evaluations of
  $\psi(i, p, k)$.
* `sum_poissonBinomialCountPMF`, `poissonBinomialCountPMF_le_one`,
  `poissonBinomialCountPMF_step_succ`: normalization and Pascal recurrence for $\psi(i, p, k)$.
* `poissonClockSpreadPMF`, `poissonClockSpreadPMF_real_singleton_zero`,
  `poissonClockSpreadPMF_real_singleton_eq_tsum`,
  `poissonClockSpreadPMF_real_singleton_of_two_le`,
  `poissonClockSpreadPMF_real_singleton_one`: exact Poisson-mixture law of $\#S_{K^*}$.
* `norrosReittuClockSpreadPMF_eq_of_infected_eq`, `norrosReittuClockSpreadPMF_randomInit_eq`,
  `norrosReittuClockSpreadPMF_real_singleton_zero`,
  `norrosReittuClockSpreadPMF_real_singleton_eq_tsum`,
  `norrosReittuClockSpreadPMF_real_singleton_one`,
  `norrosReittuClockSpreadPMF_real_singleton_one_eq_poissonClockSpreadPMF`: Poisson-clock
  marginal spread law on the full Norros–Reittu Markov chain and its exact non-propagation
  agreement with `poissonClockSpreadPMF`.

## Source correspondence

* `main__3_.tex`, Section 1 (equation `(3)`), Section 2
  (`\label{lemma1}`, equations `(12a)`, `(12aa)`), and Section 3 (equation `(\ref{eq:11})`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Nat NNReal Topology unitInterval

namespace Papers.arxiv_2505_09713

noncomputable section

/-! ### Poisson clock for evolution steps -/

/-- For independent exponential interarrival times of rate `r`, the number of evolution steps
$K^* = \nu(T^*)$ in time $T^*$ has the Poisson distribution with mean $r T^*$. -/
theorem poissonClock_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}
    {r : ℝ≥0} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (ProbabilityTheory.expMeasure r) P)
    (Tstar : ℝ≥0) :
    HasLaw (TauCeti.Probability.renewalCountNat T Tstar)
      (ProbabilityTheory.poissonMeasure (r * Tstar)) P := by
  have _ := hT
  exact TauCeti.Probability.hasLaw_renewalCountNat_poissonMeasure hindep hlaw Tstar

/-- Law of the Poisson-clock step count $K^* = \nu(T^*)$ expressed via `poissonPMF (r * Tstar)`.
-/
theorem poissonClock_hasLaw_poissonPMF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (ProbabilityTheory.expMeasure r) P)
    (Tstar : ℝ≥0) :
    HasLaw (TauCeti.Probability.renewalCountNat T Tstar) (poissonPMF (r * Tstar)).toMeasure P := by
  rw [poissonPMF_toMeasure]
  exact poissonClock_hasLaw hT hindep hlaw Tstar

/-- Exact probability mass function of the evolution step count $K^* = \nu(T^*)$:
$\mathbb{P}\{K^* = k\} = e^{-r T^*} (r T^*)^k / k!$. -/
theorem poissonClock_pmf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}
    {r : ℝ≥0} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (ProbabilityTheory.expMeasure r) P)
    (Tstar : ℝ≥0) (k : ℕ) :
    P.real {ω | TauCeti.Probability.renewalCountNat T Tstar ω = k} =
      Real.exp (-((r * Tstar : ℝ≥0) : ℝ)) * ((r * Tstar : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) := by
  have _ := hT
  simpa using
    TauCeti.Probability.measureReal_renewalCountNat_eq_of_expMeasure hindep hlaw Tstar k

/-- Agreement of the singleton probability $\mathbb{P}\{K^* = k\}$ with `poissonPMF (r * Tstar)`.
-/
theorem poissonClock_pmf_eq_poissonPMF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (ProbabilityTheory.expMeasure r) P)
    (Tstar : ℝ≥0) (k : ℕ) :
    P.real {ω | TauCeti.Probability.renewalCountNat T Tstar ω = k} =
        (poissonPMF (r * Tstar)).toMeasure.real {k} ∧
      P.real {ω | TauCeti.Probability.renewalCountNat T Tstar ω = k} =
        (poissonPMF (r * Tstar) k).toReal := by
  have hpmf :
      (poissonPMF (r * Tstar) k).toReal =
        Real.exp (-((r * Tstar : ℝ≥0) : ℝ)) * ((r * Tstar : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) := by
    rw [poissonPMF_apply, ENNReal.toReal_ofReal (by positivity)]
  have hmeas :
      (poissonPMF (r * Tstar)).toMeasure.real {k} = (poissonPMF (r * Tstar) k).toReal := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton k)]
  have hclock := poissonClock_pmf hT hindep hlaw Tstar k
  exact ⟨hclock.trans (hmeas.trans hpmf).symm, hclock.trans hpmf.symm⟩

/-- Expectation of the number of evolution steps in time $T^*$: $\mathbb{E}(K^*) = r T^*$. -/
theorem poissonClock_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (ProbabilityTheory.expMeasure r) P)
    (Tstar : ℝ≥0) :
    ∫ ω, (TauCeti.Probability.renewalCountNat T Tstar ω : ℝ) ∂P =
      ((r * Tstar : ℝ≥0) : ℝ) := by
  have _ := hT
  exact TauCeti.Probability.integral_renewalCountNat_of_expMeasure hindep hlaw Tstar

/-- Expectation of the Poisson-clock step count $K^* = \nu(T^*)$ expressed as the expectation
under `(poissonPMF (r * Tstar)).toMeasure`. -/
theorem poissonClock_expectation_eq_integral_poissonPMF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (ProbabilityTheory.expMeasure r) P)
    (Tstar : ℝ≥0) :
    ∫ ω, (TauCeti.Probability.renewalCountNat T Tstar ω : ℝ) ∂P =
      ∫ k : ℕ, (k : ℝ) ∂(poissonPMF (r * Tstar)).toMeasure := by
  rw [poissonClock_expectation hT hindep hlaw Tstar, poissonPMF_toMeasure,
    TauCeti.Probability.integral_natCast_poissonMeasure]

/-! ### Combinatorial formulas and Pascal recurrence for $\psi(i, p, k)$ -/

/-- Subset-sum expansion of $\psi(i, p, k)$ for $1 \le i \le k + 1$, summing over all
$(i - 1)$-element subsets of $\{0, \dots, k - 1\}$. -/
theorem poissonBinomialCountPMF_eq_subset_sum {i k : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1)
    (p : ℕ → unitInterval) :
    poissonBinomialCountPMF i p k =
      ∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard (i - 1),
        (∏ j ∈ A, (p (j.1 + 1) : ℝ)) * ∏ j ∈ Aᶜ, (1 - (p (j.1 + 1) : ℝ)) := by
  rw [poissonBinomialCountPMF_of_mem hi1 hik,
    TauCeti.Probability.poissonBinomialMeasure_real_singleton]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [TauCeti.Probability.poissonBinomialWeight_def]
  simp [unitInterval.coe_symm_eq]

/-- Boundary case $i = 1$ (no transmission successes over $k$ steps):
$\psi(1, p, k) = \prod_{j=1}^k (1 - p_j)$. -/
theorem poissonBinomialCountPMF_one (p : ℕ → unitInterval) (k : ℕ) :
    poissonBinomialCountPMF 1 p k = ∏ j : Fin k, (1 - (p (j.1 + 1) : ℝ)) := by
  rw [poissonBinomialCountPMF_eq_subset_sum le_rfl (by omega) p]
  simp [Finset.compl_empty]

/-- Boundary case $i = k + 1$ (all $k$ steps succeed):
$\psi(k + 1, p, k) = \prod_{j=1}^k p_j$. -/
theorem poissonBinomialCountPMF_succ_self (p : ℕ → unitInterval) (k : ℕ) :
    poissonBinomialCountPMF (k + 1) p k = ∏ j : Fin k, (p (j.1 + 1) : ℝ) := by
  rw [poissonBinomialCountPMF_eq_subset_sum (by omega) le_rfl p]
  have hk : k = (Finset.univ : Finset (Fin k)).card := by simp
  have hcard : (Finset.univ : Finset (Fin k)).powersetCard ((k + 1) - 1) =
      {Finset.univ} := by
    rw [Nat.add_sub_cancel]
    have hself := Finset.powersetCard_self (Finset.univ : Finset (Fin k))
    rwa [Finset.card_univ, Fintype.card_fin] at hself
  rw [hcard, Finset.sum_singleton, Finset.compl_univ, Finset.prod_empty, mul_one]

/-- Initial condition at step $k = 0$: $\psi(i, p, 0) = 1$ if $i = 1$ and $0$ otherwise. -/
theorem poissonBinomialCountPMF_zero_step (i : ℕ) (p : ℕ → unitInterval) :
    poissonBinomialCountPMF i p 0 = if i = 1 then 1 else 0 := by
  rcases i with _ | _ | i
  · simp
  · simp [poissonBinomialCountPMF_one]
  · rw [poissonBinomialCountPMF_of_gt (by omega) p]
    simp

/-- Exact three-indicator expansion of $\psi(i, p, k)$ for all $i, k \in \mathbb{N}$: interior
subset-sum regime $2 \le i \le k$, non-propagation term $i = 1$ with $1 \le k$, and full-spread
term $i = k + 1$ (covering $i = 1, k = 0$ as well as $i \ge 2$). -/
theorem poissonBinomialCountPMF_eq_indicator_sum (i : ℕ) (p : ℕ → unitInterval) (k : ℕ) :
    poissonBinomialCountPMF i p k =
      (if 2 ≤ i ∧ i ≤ k then
        ∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard (i - 1),
          (∏ j ∈ A, (p (j.1 + 1) : ℝ)) * ∏ j ∈ Aᶜ, (1 - (p (j.1 + 1) : ℝ))
      else 0) +
      (if i = 1 ∧ 1 ≤ k then ∏ j : Fin k, (1 - (p (j.1 + 1) : ℝ)) else 0) +
      (if i = k + 1 then ∏ j : Fin k, (p (j.1 + 1) : ℝ) else 0) := by
  by_cases hi0 : i = 0
  · subst hi0
    simp
  · by_cases hik : k + 1 < i
    · rw [poissonBinomialCountPMF_of_gt hik]
      have h1 : ¬ (2 ≤ i ∧ i ≤ k) := by omega
      have h2 : ¬ (i = 1 ∧ 1 ≤ k) := by omega
      have h3 : i ≠ k + 1 := by omega
      simp [h1, h2, h3]
    · by_cases hik_eq : i = k + 1
      · subst hik_eq
        have h1 : ¬ (2 ≤ k + 1 ∧ k + 1 ≤ k) := by omega
        have h2 : ¬ (k + 1 = 1 ∧ 1 ≤ k) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl, zero_add, zero_add,
          poissonBinomialCountPMF_succ_self]
      · by_cases hi1 : i = 1
        · subst hi1
          have hk1 : 1 ≤ k := by omega
          have h1 : ¬ (2 ≤ 1 ∧ 1 ≤ k) := by omega
          have h3 : (1 : ℕ) ≠ k + 1 := by omega
          rw [ite_eq_right h1, ite_eq_left ⟨rfl, hk1⟩, ite_eq_right h3, zero_add, add_zero,
            poissonBinomialCountPMF_one]
        · have hi2 : 2 ≤ i := by omega
          have hik_le : i ≤ k := by omega
          have h2 : ¬ (i = 1 ∧ 1 ≤ k) := by omega
          rw [ite_eq_left ⟨hi2, hik_le⟩, ite_eq_right h2, ite_eq_right hik_eq, add_zero, add_zero]
          exact poissonBinomialCountPMF_eq_subset_sum (by omega) (by omega) p

/-- Total probability normalization $\sum_{i=1}^{k+1} \psi(i, p, k) = 1$. -/
theorem sum_poissonBinomialCountPMF (p : ℕ → unitInterval) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 (k + 1), poissonBinomialCountPMF i p k = 1 := by
  let q : Fin k → unitInterval := fun j ↦ p (j.1 + 1)
  have hsum :
      ∑ i ∈ Finset.Icc 1 (k + 1), poissonBinomialCountPMF i p k =
        ∑ m ∈ Finset.range (k + 1),
          (TauCeti.Probability.poissonBinomialMeasure q).real {m} := by
    refine Finset.sum_nbij' (fun i ↦ i - 1) (fun m ↦ m + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_range]
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_Icc]
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      omega
    · intro m _
      simp
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [poissonBinomialCountPMF_of_mem hi.1 hi.2 p]
  rw [hsum, MeasureTheory.sum_measureReal_singleton]
  have hset : ((Finset.range (k + 1) : Finset ℕ) : Set ℕ) =
      Set.Iic (Fintype.card (Fin k)) := by
    ext m
    simp
  rw [hset, measureReal_def, TauCeti.Probability.poissonBinomialMeasure_Iic_card q,
    ENNReal.toReal_one]

/-- Upper bound $\psi(i, p, k) \le 1$ for every $i, k \in \mathbb{N}$. -/
theorem poissonBinomialCountPMF_le_one (i : ℕ) (p : ℕ → unitInterval) (k : ℕ) :
    poissonBinomialCountPMF i p k ≤ 1 := by
  by_cases h : 1 ≤ i ∧ i ≤ k + 1
  · rw [poissonBinomialCountPMF_of_mem h.1 h.2, measureReal_def]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  · rw [poissonBinomialCountPMF_of_not_mem h]
    exact zero_le_one

private lemma conv_bernoulliMeasure_singleton (μ : Measure ℕ)
    (q : unitInterval) (m : ℕ) :
    (μ ∗ Ber((1 : ℕ), 0, q)) {m} =
      μ ((· + 1) ⁻¹' {m}) * unitInterval.toNNReal q +
        μ {m} * unitInterval.toNNReal (σ q) := by
  rw [← lintegral_indicator_one (MeasurableSet.singleton m),
    Measure.lintegral_conv (f := Set.indicator {m} (1 : ℕ → ℝ≥0∞))
      (Measurable.indicator measurable_const (MeasurableSet.singleton m))]
  have hinner (x : ℕ) :
      (∫⁻ y, Set.indicator {m} (1 : ℕ → ℝ≥0∞) (x + y) ∂Ber((1 : ℕ), 0, q)) =
        Set.indicator ((· + 1) ⁻¹' {m}) 1 x * unitInterval.toNNReal q +
          Set.indicator {m} 1 x * unitInterval.toNNReal (σ q) := by
    have hind : (fun y ↦ Set.indicator {m} (1 : ℕ → ℝ≥0∞) (x + y)) =
        Set.indicator {y | x + y = m} 1 := by
      ext y
      simp [Set.indicator]
    rw [hind, lintegral_indicator_one (MeasurableSet.of_discrete),
      ProbabilityTheory.bernoulliMeasure_apply _ (MeasurableSet.of_discrete)]
    by_cases hx1 : x + 1 = m <;> by_cases hx0 : x = m <;> simp [Set.indicator, hx1, hx0]
  simp_rw [hinner]
  rw [lintegral_add_right _ (by fun_prop), lintegral_mul_const _ (by fun_prop),
    lintegral_mul_const _ (by fun_prop),
    lintegral_indicator_one (MeasurableSet.of_discrete),
    lintegral_indicator_one (MeasurableSet.singleton m)]

private lemma poissonBinomialMeasure_succ_eq_conv (p : ℕ → unitInterval) (k : ℕ) :
    TauCeti.Probability.poissonBinomialMeasure (fun j : Fin (k + 1) ↦ p (j.1 + 1)) =
      TauCeti.Probability.poissonBinomialMeasure (fun j : Fin k ↦ p (j.1 + 1)) ∗
        Ber((1 : ℕ), 0, p (k + 1)) := by
  rw [TauCeti.Probability.poissonBinomialMeasure_eq_conv_bernoulliMeasure (Fin.last k)]
  simp only [Fin.val_last]
  congr 1
  let e : {j : Fin (k + 1) // j ≠ Fin.last k} ≃ Fin k :=
    { toFun := fun j ↦ ⟨j.1.1, lt_of_le_of_ne (Fin.le_last j.1) (Fin.val_ne_of_ne j.2)⟩
      invFun := fun j ↦ ⟨j.castSucc, Fin.ne_of_lt (Fin.castSucc_lt_last j)⟩
      left_inv := fun j ↦ by ext; rfl
      right_inv := fun j ↦ by ext; rfl }
  simp only [TauCeti.Probability.poissonBinomialMeasure_eq_sum, Measure.sum_fintype]
  refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans
    (Equiv.sum_comp (Equiv.finsetCongr e) fun s ↦
      (TauCeti.Probability.poissonBinomialWeight (fun j : Fin k ↦ p (j.1 + 1)) s : ℝ≥0∞) •
        Measure.dirac s.card)
  have hcard : (Equiv.finsetCongr e s).card = s.card := Finset.card_map _
  rw [hcard]
  congr 2
  rw [TauCeti.Probability.poissonBinomialWeight_def,
    TauCeti.Probability.poissonBinomialWeight_def]
  congr 1
  · rw [Equiv.finsetCongr_apply, Finset.prod_map]
    rfl
  · have hcompl : (Equiv.finsetCongr e s)ᶜ = Equiv.finsetCongr e sᶜ := by
      ext x
      simp [Equiv.finsetCongr_apply]
    rw [hcompl, Equiv.finsetCongr_apply, Finset.prod_map]
    rfl

/-- Pascal recurrence for the Poisson-binomial infected-count PMF:
$\psi(i, p, k + 1) = \psi(i, p, k)(1 - p_{k+1}) + \psi(i - 1, p, k) p_{k+1}$ for all $i \ge 1$. -/
theorem poissonBinomialCountPMF_step_succ {i : ℕ} (hi : 1 ≤ i) (p : ℕ → unitInterval) (k : ℕ) :
    poissonBinomialCountPMF i p (k + 1) =
      poissonBinomialCountPMF i p k * (1 - (p (k + 1) : ℝ)) +
        poissonBinomialCountPMF (i - 1) p k * (p (k + 1) : ℝ) := by
  by_cases hik : k + 2 < i
  · rw [poissonBinomialCountPMF_of_gt hik,
      poissonBinomialCountPMF_of_gt (by omega),
      poissonBinomialCountPMF_of_gt (by omega)]
    ring
  · push Not at hik
    rw [poissonBinomialCountPMF_of_mem hi hik, poissonBinomialMeasure_succ_eq_conv,
      measureReal_def, conv_bernoulliMeasure_singleton, ENNReal.toReal_add
        (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.coe_ne_top)
        (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.coe_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    have hcur :
        (TauCeti.Probability.poissonBinomialMeasure
            (fun j : Fin k ↦ p (j.1 + 1)) {i - 1}).toReal =
          poissonBinomialCountPMF i p k := by
      by_cases hik' : i ≤ k + 1
      · rw [poissonBinomialCountPMF_of_mem hi hik', measureReal_def]
      · have heq : i = k + 2 := by omega
        subst heq
        rw [poissonBinomialCountPMF_of_gt (by omega),
          TauCeti.Probability.poissonBinomialMeasure_singleton_eq_zero _ (by simp),
          ENNReal.toReal_zero]
    rw [hcur]
    rcases eq_or_lt_of_le hi with rfl | hi2
    · have hpre : ((· + 1) ⁻¹' ({0} : Set ℕ)) = ∅ := by
        ext x
        simp
      rw [hpre]
      simp [mul_comm]
    · have hpre : ((· + 1) ⁻¹' ({i - 1} : Set ℕ)) = {i - 2} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        omega
      have hprev :
          (TauCeti.Probability.poissonBinomialMeasure
              (fun j : Fin k ↦ p (j.1 + 1)) {i - 2}).toReal =
            poissonBinomialCountPMF (i - 1) p k := by
        have hsub : i - 2 = (i - 1) - 1 := by omega
        rw [hsub, poissonBinomialCountPMF_of_mem (by omega) (by omega), measureReal_def]
      rw [hpre, hprev]
      ring

/-! ### Marginal distribution of $\#S_{K^*}$ at a Poisson-clock horizon -/

/-- Marginal PMF of $\#S_{K^*}$ at a Poisson-clock horizon $K^* \sim \mathrm{Poisson}(r)$ with
step-wise transmission probabilities $p_1, p_2, \dots$ starting from $\#S_0 = 1$. -/
def poissonClockSpreadPMF (p : ℕ → unitInterval) (r : ℝ≥0) : PMF ℕ :=
  poissonPMF r |>.bind fun k ↦
    (TauCeti.Probability.poissonBinomialMeasure (fun j : Fin k ↦ p (j.1 + 1))).toPMF.map (· + 1)

theorem poissonClockSpreadPMF_def (p : ℕ → unitInterval) (r : ℝ≥0) :
    poissonClockSpreadPMF p r =
      (poissonPMF r |>.bind fun k ↦
        (TauCeti.Probability.poissonBinomialMeasure
          (fun j : Fin k ↦ p (j.1 + 1))).toPMF.map (· + 1)) := by
  unfold poissonClockSpreadPMF; rfl

private lemma summable_poissonTerm_mul_count (i : ℕ) (p : ℕ → unitInterval) (r : ℝ≥0) :
    Summable fun k : ℕ ↦
      if i - 1 ≤ k then
        ((r : ℝ) ^ k / (k ! : ℝ)) * poissonBinomialCountPMF i p k
      else 0 := by
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).summable
  · split_ifs
    · exact mul_nonneg (by positivity) (poissonBinomialCountPMF_nonneg i p k)
    · exact le_rfl
  · split_ifs
    · calc
        ((r : ℝ) ^ k / (k ! : ℝ)) * poissonBinomialCountPMF i p k ≤
            ((r : ℝ) ^ k / (k ! : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (poissonBinomialCountPMF_le_one i p k) (by positivity)
        _ = (r : ℝ) ^ k / (k ! : ℝ) := mul_one _
    · positivity

/-- Since $\#S_0 = 1$ and $\#S_k$ is nondecreasing, $\mathbb{P}\{\#S_{K^*} = 0\} = 0$. -/
theorem poissonClockSpreadPMF_real_singleton_zero (p : ℕ → unitInterval) (r : ℝ≥0) :
    (poissonClockSpreadPMF p r).toMeasure.real {0} = 0 := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton 0),
    poissonClockSpreadPMF_def, PMF.bind_apply]
  simp [PMF.map_apply]

/-- Exact Poisson-mixture series for $\mathbb{P}\{\#S_{K^*} = i\}$ for all $i \ge 1$:
$\mathbb{P}\{\#S_{K^*} = i\} = e^{-r} \sum_{k = i - 1}^{\infty} \frac{r^k}{k!} \psi(i, p, k)$. -/
theorem poissonClockSpreadPMF_real_singleton_eq_tsum {i : ℕ} (hi : 1 ≤ i)
    (p : ℕ → unitInterval) (r : ℝ≥0) :
    (poissonClockSpreadPMF p r).toMeasure.real {i} =
      Real.exp (-(r : ℝ)) *
        ∑' k : ℕ, if i - 1 ≤ k then
          ((r : ℝ) ^ k / (k ! : ℝ)) * poissonBinomialCountPMF i p k
        else 0 := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton i),
    poissonClockSpreadPMF_def, PMF.bind_apply]
  have hterm (k : ℕ) :
      poissonPMF r k *
          ((TauCeti.Probability.poissonBinomialMeasure
            (fun j : Fin k ↦ p (j.1 + 1))).toPMF.map (· + 1)) i =
        ENNReal.ofReal
          (Real.exp (-(r : ℝ)) *
            if i - 1 ≤ k then
              ((r : ℝ) ^ k / (k ! : ℝ)) * poissonBinomialCountPMF i p k
            else 0) := by
    rw [PMF.map_apply]
    have hmul :
        (poissonPMF r k *
          ∑' m : ℕ,
            if i = m + 1 then
              (TauCeti.Probability.poissonBinomialMeasure
                (fun j : Fin k ↦ p (j.1 + 1))).toPMF m
            else 0) =
          poissonPMF r k *
            TauCeti.Probability.poissonBinomialMeasure
              (fun j : Fin k ↦ p (j.1 + 1)) {i - 1} := by
      congr 1
      rw [tsum_eq_single (i - 1)]
      · have hi_eq : i = (i - 1) + 1 := (Nat.sub_add_cancel hi).symm
        split_ifs
        rw [Measure.toPMF_apply]
      · intro m hm
        have hne : i ≠ m + 1 := by omega
        split_ifs with h
        · exact absurd h hne
        · rfl
    have hmul' :
        (poissonPMF r k *
          ∑' a : ℕ,
            @ite ℝ≥0∞ (i = a + 1) (Classical.propDecidable (i = a + 1))
              ((TauCeti.Probability.poissonBinomialMeasure
                (fun j : Fin k ↦ p (j.1 + 1))).toPMF a) 0) =
          poissonPMF r k *
            TauCeti.Probability.poissonBinomialMeasure
              (fun j : Fin k ↦ p (j.1 + 1)) {i - 1} := by
      convert hmul using 2
      refine tsum_congr fun a ↦ ?_
      congr 1
    refine hmul'.trans ?_
    by_cases hk : i - 1 ≤ k
    · simp only [hk, ↓reduceIte]
      rw [poissonPMF_apply, poissonBinomialCountPMF_of_mem hi (by omega) p,
        measureReal_def, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
        ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      ring_nf
    · simp only [hk, ↓reduceIte]
      rw [TauCeti.Probability.poissonBinomialMeasure_singleton_eq_zero _ (by simp; omega),
        mul_zero, mul_zero, ENNReal.ofReal_zero]
  simp_rw [hterm]
  have hnonneg (k : ℕ) :
      0 ≤ Real.exp (-(r : ℝ)) *
        if i - 1 ≤ k then
          ((r : ℝ) ^ k / (k ! : ℝ)) * poissonBinomialCountPMF i p k
        else 0 := by
    refine mul_nonneg (Real.exp_nonneg _) ?_
    split_ifs
    · exact mul_nonneg (by positivity) (poissonBinomialCountPMF_nonneg i p k)
    · exact le_rfl
  have hsum :
      Summable fun k : ℕ ↦
        Real.exp (-(r : ℝ)) *
          if i - 1 ≤ k then
            ((r : ℝ) ^ k / (k ! : ℝ)) * poissonBinomialCountPMF i p k
          else 0 :=
    (summable_poissonTerm_mul_count i p r).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum,
    ENNReal.toReal_ofReal (tsum_nonneg hnonneg), tsum_mul_left]

/-- Splitting off the $k = i - 1$ all-success boundary term from
`poissonClockSpreadPMF_real_singleton_eq_tsum` for $i \ge 2$. -/
theorem poissonClockSpreadPMF_real_singleton_of_two_le {i : ℕ} (hi : 2 ≤ i)
    (p : ℕ → unitInterval) (r : ℝ≥0) :
    (poissonClockSpreadPMF p r).toMeasure.real {i} =
      Real.exp (-(r : ℝ)) *
        (((r : ℝ) ^ (i - 1) / ((i - 1)! : ℝ)) *
          ∏ j : Fin (i - 1), (p (j.1 + 1) : ℝ)) +
      Real.exp (-(r : ℝ)) *
        ∑' k : ℕ, if i ≤ k then
          ((r : ℝ) ^ k / (k ! : ℝ)) * poissonBinomialCountPMF i p k
        else 0 := by
  have hi1 : 1 ≤ i := by omega
  rw [poissonClockSpreadPMF_real_singleton_eq_tsum hi1 p r,
    (summable_poissonTerm_mul_count i p r).tsum_eq_add_tsum_ite (i - 1)]
  simp only [le_refl, ↓reduceIte]
  have hi_eq : i = (i - 1) + 1 := (Nat.sub_add_cancel hi1).symm
  have hhead : poissonBinomialCountPMF i p (i - 1) = ∏ j : Fin (i - 1), (p (j.1 + 1) : ℝ) := by
    conv_lhs => rw [hi_eq]
    exact poissonBinomialCountPMF_succ_self p (i - 1)
  have htail :
      (∑' k : ℕ,
        if k = i - 1 then 0
        else if i - 1 ≤ k then
          ((r : ℝ) ^ k / (k ! : ℝ)) * poissonBinomialCountPMF i p k
        else 0) =
      ∑' k : ℕ, if i ≤ k then
        ((r : ℝ) ^ k / (k ! : ℝ)) * poissonBinomialCountPMF i p k
      else 0 := by
    refine tsum_congr fun k ↦ ?_
    by_cases hk1 : k = i - 1
    · subst hk1
      simp [show ¬ (i ≤ i - 1) by omega]
    · simp only [hk1, ↓reduceIte]
      by_cases hk2 : i - 1 ≤ k
      · have hk3 : i ≤ k := by omega
        simp [hk2, hk3]
      · have hk3 : ¬ (i ≤ k) := by omega
        simp [hk2, hk3]
  rw [hhead, htail, mul_add]

/-- Splitting off the $k = 0$ term for $i = 1$:
$\mathbb{P}\{\#S_{K^*} = 1\} = e^{-r} + e^{-r} \sum_{k=1}^{\infty} \frac{r^k}{k!} \psi(1, p, k)$. -/
theorem poissonClockSpreadPMF_real_singleton_one (p : ℕ → unitInterval) (r : ℝ≥0) :
    (poissonClockSpreadPMF p r).toMeasure.real {1} =
      Real.exp (-(r : ℝ)) +
      Real.exp (-(r : ℝ)) *
        ∑' k : ℕ, if 1 ≤ k then
          ((r : ℝ) ^ k / (k ! : ℝ)) * poissonBinomialCountPMF 1 p k
        else 0 := by
  rw [poissonClockSpreadPMF_real_singleton_eq_tsum le_rfl p r,
    (summable_poissonTerm_mul_count 1 p r).tsum_eq_add_tsum_ite 0]
  simp only [Nat.sub_self, le_refl, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, poissonBinomialCountPMF_zero_step, mul_one, mul_add]
  have htail :
      (∑' k : ℕ,
        if k = 0 then 0
        else if 0 ≤ k then
          ((r : ℝ) ^ k / (k ! : ℝ)) * poissonBinomialCountPMF 1 p k
        else 0) =
      ∑' k : ℕ, if 1 ≤ k then
        ((r : ℝ) ^ k / (k ! : ℝ)) * poissonBinomialCountPMF 1 p k
      else 0 := by
    refine tsum_congr fun k ↦ ?_
    rcases k with _ | k <;> simp
  rw [htail]

/-- Sharpness of the lower summation limit $k = i - 1$: for $i = 1$ and $r = 1$, starting the
series at $k = i = 1$ omits the $k = 0$ term $e^{-1}$, underestimating
`(poissonClockSpreadPMF p 1).toMeasure.real {1}` by $e^{-1} > 0$. -/
theorem lemma1_counterexample_lower_limit (p : ℕ → unitInterval) :
    (poissonClockSpreadPMF p 1).toMeasure.real {1} -
      (Real.exp (-(1 : ℝ)) *
        ∑' k : ℕ, if 1 ≤ k then
          ((1 : ℝ) ^ k / (k ! : ℝ)) * poissonBinomialCountPMF 1 p k
        else 0) = Real.exp (-1) ∧
    0 < Real.exp (-1) := by
  rw [poissonClockSpreadPMF_real_singleton_one]
  refine ⟨?_, Real.exp_pos (-1)⟩
  simp

/-! ### Connection to the full Norros–Reittu Markov chain -/

/-- For two initial states with identical infected vertex sets $S_0 \subseteq \{0\}$, the
Poisson-clock infected-node-count law `norrosReittuClockSpreadPMF` depends only on `infected`,
not on initial self-loop or edge multiplicities. -/
theorem norrosReittuClockSpreadPMF_eq_of_infected_eq {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i)
    {init₁ init₂ : NorrosReittuState} (h₁ : init₁.infected ⊆ Finset.range 1)
    (h₂ : init₁.infected = init₂.infected) (r : ℝ≥0) :
    norrosReittuClockSpreadPMF Λ init₁ r = norrosReittuClockSpreadPMF Λ init₂ r := by
  rw [norrosReittuClockSpreadPMF_def, norrosReittuClockSpreadPMF_def]
  congr 1
  ext k
  have hcomp : ∀ init : NorrosReittuState,
      ((norrosReittuPathPMF Λ init k).map fun path ↦ (path (Fin.last k)).infected.card) =
        ((norrosReittuPathPMF Λ init k).map (fun path j ↦ (path j).infected)).map
          fun spath ↦ (spath (Fin.last k)).card := fun _ ↦ by
    rw [PMF.map_comp]
    rfl
  have h₂' : init₂.infected ⊆ Finset.range 1 := h₂ ▸ h₁
  rw [hcomp init₁, hcomp init₂, norrosReittuPathPMF_infected_eq hΛ h₁ k,
    norrosReittuPathPMF_infected_eq hΛ h₂' k, h₂]

/-- Starting from the random initial self-loop state `initialNorrosReittuRandomState Λ`, the
Poisson-clock spread law equals `norrosReittuClockSpreadPMF Λ initialNorrosReittuState r`. -/
theorem norrosReittuClockSpreadPMF_randomInit_eq {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (r : ℝ≥0) :
    (initialNorrosReittuRandomState Λ).bind
        (fun init ↦ norrosReittuClockSpreadPMF Λ init r) =
      norrosReittuClockSpreadPMF Λ initialNorrosReittuState r := by
  ext i
  rw [PMF.bind_apply]
  have hterm : ∀ init : NorrosReittuState,
      initialNorrosReittuRandomState Λ init * norrosReittuClockSpreadPMF Λ init r i =
        initialNorrosReittuRandomState Λ init *
          norrosReittuClockSpreadPMF Λ initialNorrosReittuState r i := by
    intro init
    by_cases hsupp : init ∈ (initialNorrosReittuRandomState Λ).support
    · have hinf : init.infected = {0} :=
        mem_support_initialNorrosReittuRandomState_infected hsupp
      have hsub : init.infected ⊆ Finset.range 1 := by simp [hinf]
      have heq : init.infected = initialNorrosReittuState.infected := by simp [hinf]
      rw [norrosReittuClockSpreadPMF_eq_of_infected_eq hΛ hsub heq r]
    · rw [PMF.mem_support_iff, not_not] at hsupp
      simp [hsupp]
  simp_rw [hterm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Monotonicity of infected sets along trajectories in the support of
`norrosReittuPathPMF Λ init k`: the initial infected set stays contained in `S_k`. -/
lemma norrosReittuPathPMF_support_infected_subset_init (Λ : ℕ → ℝ)
    (init : NorrosReittuState) :
    ∀ (k : ℕ) {path : Fin (k + 1) → NorrosReittuState},
      path ∈ (norrosReittuPathPMF Λ init k).support →
        init.infected ⊆ (path (Fin.last k)).infected
  | 0, path, hpath => by
    rw [norrosReittuPathPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hpath
    subst hpath
    exact Finset.Subset.rfl
  | k + 1, path, hpath => by
    rw [norrosReittuPathPMF_succ, PMF.mem_support_bind_iff] at hpath
    rcases hpath with ⟨prev, hprev, hnext⟩
    rw [PMF.mem_support_map_iff] at hnext
    rcases hnext with ⟨next, hnext_supp, rfl⟩
    rw [Fin.snoc_last]
    rw [norrosReittuStepPMF_def, PMF.mem_support_bind_iff] at hnext_supp
    rcases hnext_supp with ⟨_, _, hnew⟩
    rw [PMF.mem_support_map_iff] at hnew
    rcases hnew with ⟨newEdges, _, rfl⟩
    have hprev_sub := norrosReittuPathPMF_support_infected_subset_init Λ init k hprev
    rw [updateInfected_def]
    split_ifs
    · exact hprev_sub.trans (Finset.subset_insert _ _)
    · exact hprev_sub

/-- Lower bound `1 ≤ #S_k` on the support of `norrosReittuPathPMF Λ init k` whenever
`init.infected.Nonempty`. -/
lemma norrosReittuPathPMF_card_last_ge_one (Λ : ℕ → ℝ) {init : NorrosReittuState}
    (hinit : init.infected.Nonempty) (k : ℕ) {path : Fin (k + 1) → NorrosReittuState}
    (hpath : path ∈ (norrosReittuPathPMF Λ init k).support) :
    1 ≤ (path (Fin.last k)).infected.card :=
  Finset.card_pos.mpr
    (hinit.mono (norrosReittuPathPMF_support_infected_subset_init Λ init k hpath))

/-- Whenever the initial infected set is nonempty, the full Norros–Reittu Markov chain assigns
zero probability to $\#S_{K^*} = 0$. -/
theorem norrosReittuClockSpreadPMF_real_singleton_zero (Λ : ℕ → ℝ) {init : NorrosReittuState}
    (hinit : init.infected.Nonempty) (r : ℝ≥0) :
    (norrosReittuClockSpreadPMF Λ init r).toMeasure.real {0} = 0 := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton 0),
    norrosReittuClockSpreadPMF_def, PMF.bind_apply]
  have hzero : ∀ k : ℕ,
      poissonPMF r k *
          ((norrosReittuPathPMF Λ init k).map fun path ↦ (path (Fin.last k)).infected.card) 0 =
        0 := by
    intro k
    have hmap0 :
        ((norrosReittuPathPMF Λ init k).map
            fun path ↦ (path (Fin.last k)).infected.card) 0 = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun path ↦ ?_
      by_cases hpath : path ∈ (norrosReittuPathPMF Λ init k).support
      · have hpos := norrosReittuPathPMF_card_last_ge_one Λ hinit k hpath
        have hne : (0 : ℕ) ≠ (path (Fin.last k)).infected.card := by omega
        simp [hne]
      · rw [PMF.mem_support_iff, not_not] at hpath
        simp [hpath]
    rw [hmap0, mul_zero]
  simp_rw [hzero]
  simp

/-- Upper bound `#S_k ≤ k + 1` on the support of `norrosReittuPathPMF Λ init k` whenever
`init.infected ⊆ {0}`. -/
lemma norrosReittuPathPMF_card_last_le_succ {init : NorrosReittuState}
    (hinit : init.infected ⊆ Finset.range 1) (Λ : ℕ → ℝ) (k : ℕ)
    {path : Fin (k + 1) → NorrosReittuState}
    (hpath : path ∈ (norrosReittuPathPMF Λ init k).support) :
    (path (Fin.last k)).infected.card ≤ k + 1 := by
  have hsub := norrosReittuPathPMF_support_infected_subset hinit k hpath (Fin.last k)
  simpa using (Finset.card_le_card hsub).trans_eq (Finset.card_range (k + 1))

private lemma summable_norrosReittu_poissonTerm (Λ : ℕ → ℝ) (init : NorrosReittuState)
    (i : ℕ) (r : ℝ≥0) :
    Summable fun k : ℕ ↦
      if i - 1 ≤ k then
        ((r : ℝ) ^ k / (k ! : ℝ)) *
          ((norrosReittuPathPMF Λ init k).map
            fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {i}
      else 0 := by
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).summable
  · split_ifs
    · exact mul_nonneg (by positivity) measureReal_nonneg
    · exact le_rfl
  · split_ifs
    · have hle :
          ((norrosReittuPathPMF Λ init k).map
            fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {i} ≤ 1 := by
        rw [measureReal_def]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      calc
        ((r : ℝ) ^ k / (k ! : ℝ)) *
            ((norrosReittuPathPMF Λ init k).map
              fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {i} ≤
            ((r : ℝ) ^ k / (k ! : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (r : ℝ) ^ k / (k ! : ℝ) := mul_one _
    · positivity

/-- Exact Poisson-mixture series for the full Norros–Reittu spread law
`norrosReittuClockSpreadPMF Λ init r` for all $i \ge 1$ when $S_0 \subseteq \{0\}$. -/
theorem norrosReittuClockSpreadPMF_real_singleton_eq_tsum (Λ : ℕ → ℝ)
    {init : NorrosReittuState} (hinit : init.infected ⊆ Finset.range 1) {i : ℕ} (hi : 1 ≤ i)
    (r : ℝ≥0) :
    (norrosReittuClockSpreadPMF Λ init r).toMeasure.real {i} =
      Real.exp (-(r : ℝ)) *
        ∑' k : ℕ, if i - 1 ≤ k then
          ((r : ℝ) ^ k / (k ! : ℝ)) *
            ((norrosReittuPathPMF Λ init k).map
              fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {i}
        else 0 := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton i),
    norrosReittuClockSpreadPMF_def, PMF.bind_apply]
  have hterm (k : ℕ) :
      poissonPMF r k *
          ((norrosReittuPathPMF Λ init k).map
            fun path ↦ (path (Fin.last k)).infected.card) i =
        ENNReal.ofReal
          (Real.exp (-(r : ℝ)) *
            if i - 1 ≤ k then
              ((r : ℝ) ^ k / (k ! : ℝ)) *
                ((norrosReittuPathPMF Λ init k).map
                  fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {i}
            else 0) := by
    by_cases hk : i - 1 ≤ k
    · simp only [hk, ↓reduceIte]
      rw [poissonPMF_apply, ← PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton i),
        ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    · simp only [hk, ↓reduceIte]
      have hmap0 :
          ((norrosReittuPathPMF Λ init k).map
            fun path ↦ (path (Fin.last k)).infected.card) i = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun path ↦ ?_
        by_cases hpath : path ∈ (norrosReittuPathPMF Λ init k).support
        · have hle := norrosReittuPathPMF_card_last_le_succ hinit Λ k hpath
          have hne : i ≠ (path (Fin.last k)).infected.card := by omega
          simp [hne]
        · rw [PMF.mem_support_iff, not_not] at hpath
          simp [hpath]
      rw [hmap0, mul_zero, mul_zero, ENNReal.ofReal_zero]
  simp_rw [hterm]
  have hnonneg (k : ℕ) :
      0 ≤ Real.exp (-(r : ℝ)) *
        if i - 1 ≤ k then
          ((r : ℝ) ^ k / (k ! : ℝ)) *
            ((norrosReittuPathPMF Λ init k).map
              fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {i}
        else 0 := by
    refine mul_nonneg (Real.exp_nonneg _) ?_
    split_ifs
    · exact mul_nonneg (by positivity) measureReal_nonneg
    · exact le_rfl
  have hsum :
      Summable fun k : ℕ ↦
        Real.exp (-(r : ℝ)) *
          if i - 1 ≤ k then
            ((r : ℝ) ^ k / (k ! : ℝ)) *
              ((norrosReittuPathPMF Λ init k).map
                fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {i}
          else 0 :=
    (summable_norrosReittu_poissonTerm Λ init i r).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum,
    ENNReal.toReal_ofReal (tsum_nonneg hnonneg), tsum_mul_left]

/-- Exact complete non-propagation probability under the full Norros–Reittu Markov chain at a
Poisson-clock horizon starting from $S_0 = \{0\}$. -/
theorem norrosReittuClockSpreadPMF_real_singleton_one {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i)
    {init : NorrosReittuState} (hinit : init.infected = {0}) (r : ℝ≥0) :
    (norrosReittuClockSpreadPMF Λ init r).toMeasure.real {1} =
      Real.exp (-(r : ℝ)) +
      Real.exp (-(r : ℝ)) *
        ∑' k : ℕ, if 1 ≤ k then
          ((r : ℝ) ^ k / (k ! : ℝ)) *
            Real.exp (-(Λ 0 * ∑ j ∈ Finset.Icc 1 k, Λ j / totalCapacity Λ j))
        else 0 := by
  have hsub : init.infected ⊆ Finset.range 1 := by simp [hinit]
  have heq : init.infected = initialNorrosReittuState.infected := by simp [hinit]
  rw [norrosReittuClockSpreadPMF_eq_of_infected_eq hΛ hsub heq r,
    norrosReittuClockSpreadPMF_real_singleton_eq_tsum Λ (by simp) le_rfl r]
  have hstep (k : ℕ) :
      ((norrosReittuPathPMF Λ initialNorrosReittuState k).map
          fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {1} =
        Real.exp (-(Λ 0 * ∑ j ∈ Finset.Icc 1 k, Λ j / totalCapacity Λ j)) :=
    nonPropagation_prob_exact hΛ k
  simp_rw [hstep]
  have hsumm :
      Summable fun k : ℕ ↦
        if 0 ≤ k then
          ((r : ℝ) ^ k / (k ! : ℝ)) *
            Real.exp (-(Λ 0 * ∑ j ∈ Finset.Icc 1 k, Λ j / totalCapacity Λ j))
        else 0 := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
      (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).summable
    · positivity
    · have hexp_le :
          Real.exp (-(Λ 0 * ∑ j ∈ Finset.Icc 1 k, Λ j / totalCapacity Λ j)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg (hΛ 0) (Finset.sum_nonneg fun j _ ↦
          div_nonneg (hΛ j) (totalCapacity_nonneg hΛ j))
      simpa using mul_le_of_le_one_right (by positivity) hexp_le
  rw [Nat.sub_self, hsumm.tsum_eq_add_tsum_ite 0]
  simp only [le_refl, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, mul_zero, neg_zero,
    Real.exp_zero, mul_one, mul_add]
  have htail :
      (∑' k : ℕ,
        if k = 0 then 0
        else if 0 ≤ k then
          ((r : ℝ) ^ k / (k ! : ℝ)) *
            Real.exp (-(Λ 0 * ∑ j ∈ Finset.Icc 1 k, Λ j / totalCapacity Λ j))
        else 0) =
      ∑' k : ℕ, if 1 ≤ k then
        ((r : ℝ) ^ k / (k ! : ℝ)) *
          Real.exp (-(Λ 0 * ∑ j ∈ Finset.Icc 1 k, Λ j / totalCapacity Λ j))
      else 0 := by
    refine tsum_congr fun k ↦ ?_
    rcases k with _ | k <;> simp
  rw [htail]

/-- Exact agreement of the full Norros–Reittu Poisson-clock non-propagation probability with the
Poisson-binomial spread law `poissonClockSpreadPMF` at $i = 1$. -/
theorem norrosReittuClockSpreadPMF_real_singleton_one_eq_poissonClockSpreadPMF
    {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) {init : NorrosReittuState} (hinit : init.infected = {0})
    (r : ℝ≥0) :
    (norrosReittuClockSpreadPMF Λ init r).toMeasure.real {1} =
      (poissonClockSpreadPMF (fun k ↦ transmissionProb Λ {0} (k - 1)) r).toMeasure.real
        {1} := by
  rw [norrosReittuClockSpreadPMF_real_singleton_one hΛ hinit r,
    poissonClockSpreadPMF_real_singleton_one]
  congr 2
  refine tsum_congr fun k ↦ ?_
  split_ifs
  · rw [nonPropagation_prob_poissonBinomial hΛ k]
  · rfl

end

end Papers.arxiv_2505_09713
