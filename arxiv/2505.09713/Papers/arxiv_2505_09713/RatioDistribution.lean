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

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2505_09713.Defs
public import Papers.arxiv_2505_09713.PoissonBinomialSpread
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Renewal.Exponential.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Papers.arxiv_2505_09713.SuccessProb

/-!
# Node-Count and Infected-Ratio Distributions under a Poisson Evolution Clock

Exact probability mass function of the total node count $N_{K^*} = K^* + 1$ and cumulative
distribution function of the infected-node fraction $\#S_{K^*} / N_{K^*}$ at a random Poisson
observation horizon $K^* \sim \mathrm{Poisson}(\lambda T^*)$, both in the Poisson-binomial model
and on the exact Norros–Reittu multigraph Markov chain.

## Main declarations

* `poissonClockNodeCountPMF`, `poissonClockNodeCountPMF_real_singleton`,
  `renewalNodeCount_hasLaw`, `renewalNodeCount_real_singleton`,
  `renewalNodeCount_real_singleton_eq_poissonClockNodeCountPMF`: shifted-Poisson PMF and
  renewal-process realization of $N_{K^*} = K^* + 1$.
* `poissonClockJointPMF`, `poissonClockJointPMF_map_fst`, `poissonClockJointPMF_map_snd`,
  `ratioCDF`, `ratioCDF_eq_tsum`, `ratioCDF_eq_of_one_le`, `ratioCDF_eq_zero_of_lt_zero`: joint
  Poisson-clock spread/node-count law and ratio CDF in the Poisson-binomial model.
* `lemma5_counterexample_below_one`: explicit discrepancy of $e^{-1} > 0$ at $r = 1$, $x = 1/2$
  when the $k = 0$ term $e^{-\lambda T^*}$ is separated out unconditionally.
* `norrosReittuClockJointPMF_map_fst`, `norrosReittuClockJointPMF_map_snd`,
  `norrosReittuClockJointPMF_snd_real_singleton`, `norrosReittuClockJointPMF_randomInit_eq`:
  marginal spread and shifted-Poisson node-count laws on the full Norros–Reittu Markov chain.
* `norrosReittuRatioCDF_eq_tsum`, `norrosReittuRatioCDF_eq_of_one_le`,
  `norrosReittuRatioCDF_eq_zero_of_lt_zero`, `norrosReittuRatioCDF_randomInit_eq`: exact series
  and random-initial-state invariance for `norrosReittuRatioCDF` on the full Markov chain.
* `norrosReittu_nonvacuity_benchmark`: concrete intended-domain verification with regularly
  varying capacity weights $\Lambda_n = (n + 1)^{1/2}$ and Pareto tail capacities.

## Source correspondence

* `main__3_.tex`, Section 1 (equations `(2)`, `(3a)`),
  Section 2 (`\label{Sec2}`, Step 1), and Section 3 (`\label{Sec3}`, Lemma 4 `\label{lemma4}`
  and Lemma 5 `\label{lemma5}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Nat NNReal Topology unitInterval

namespace Papers.arxiv_2505_09713

noncomputable section

/-! ### Node-count PMF under a Poisson evolution clock (Lemma 4) -/

/-- Probability mass function of the total node count $N_{K^*} = K^* + 1$ when $K^*$ follows a
Poisson distribution of rate $r = \lambda T^*$. -/
def poissonClockNodeCountPMF (r : ℝ≥0) : PMF ℕ :=
  (poissonPMF r).map (· + 1)

lemma poissonClockNodeCountPMF_def (r : ℝ≥0) :
    poissonClockNodeCountPMF r = (poissonPMF r).map (· + 1) := by
  unfold poissonClockNodeCountPMF; rfl

@[simp]
lemma poissonClockNodeCountPMF_apply_zero (r : ℝ≥0) :
    poissonClockNodeCountPMF r 0 = 0 := by
  rw [poissonClockNodeCountPMF_def, PMF.map_apply]
  simp

lemma poissonClockNodeCountPMF_apply_of_one_le (r : ℝ≥0) {i : ℕ} (hi : 1 ≤ i) :
    poissonClockNodeCountPMF r i = poissonPMF r (i - 1) := by
  rw [poissonClockNodeCountPMF_def, PMF.map_apply, tsum_eq_single (i - 1)]
  · simp [Nat.sub_add_cancel hi]
  · intro k hk
    have hne : i ≠ k + 1 := by omega
    simp [hne]

/-- The node count $N_{K^*} = K^* + 1$ assigns zero probability to $\{0\}$. -/
theorem poissonClockNodeCountPMF_real_singleton_zero (r : ℝ≥0) :
    (poissonClockNodeCountPMF r).toMeasure.real {0} = 0 := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton 0),
    poissonClockNodeCountPMF_apply_zero, ENNReal.toReal_zero]

/-- Exact singleton mass of the total node count $N_{K^*} = K^* + 1$ under a Poisson evolution
clock of rate $r$: $\mathbb{P}(N_{K^*} = i) = r^{i-1} e^{-r} / (i - 1)!$ for all $i \ge 1$. -/
theorem poissonClockNodeCountPMF_real_singleton (r : ℝ≥0) {i : ℕ} (hi : 1 ≤ i) :
    (poissonClockNodeCountPMF r).toMeasure.real {i} =
      (r : ℝ) ^ (i - 1) * Real.exp (-(r : ℝ)) / ((i - 1)! : ℝ) := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton i),
    poissonClockNodeCountPMF_apply_of_one_le r hi, poissonPMF_apply,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Renewal-process realization of the node-count mass formula: for i.i.d. $\mathrm{Exp}(\lambda)$
interarrival times $T_0, T_1, \dots$ and observation horizon $T^*$, the node count
$N_{K^*} = K^*(T^*) + 1$ satisfies
$\mathbb{P}(N_{K^*} = i) = (\lambda T^*)^{i-1} e^{-\lambda T^*} / (i - 1)!$ for $i \ge 1$. -/
theorem renewalNodeCount_real_singleton {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {lam : ℝ≥0} (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure lam) P)
    (Tstar : ℝ≥0) {i : ℕ} (hi : 1 ≤ i) :
    P.real {ω | TauCeti.Probability.renewalCountNat T Tstar ω + 1 = i} =
      ((lam * Tstar : ℝ≥0) : ℝ) ^ (i - 1) *
        Real.exp (-((lam * Tstar : ℝ≥0) : ℝ)) / ((i - 1)! : ℝ) := by
  have _ := hT
  have hev : {ω | TauCeti.Probability.renewalCountNat T Tstar ω + 1 = i} =
      {ω | TauCeti.Probability.renewalCountNat T Tstar ω = i - 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    omega
  rw [hev, TauCeti.Probability.measureReal_renewalCountNat_eq_of_expMeasure hindep hlaw
    Tstar (i - 1)]
  push_cast
  ring

/-- Renewal-process law of the total node count $N_{K^*} = K^*(T^*) + 1$: for i.i.d.
$\mathrm{Exp}(\lambda)$ interarrival times and horizon $T^*$, $N_{K^*}$ has law
`poissonClockNodeCountPMF (lam * Tstar)`. -/
theorem renewalNodeCount_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {lam : ℝ≥0} (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure lam) P)
    (Tstar : ℝ≥0) :
    HasLaw (fun ω ↦ TauCeti.Probability.renewalCountNat T Tstar ω + 1)
      (poissonClockNodeCountPMF (lam * Tstar)).toMeasure P := by
  have hclock := poissonClock_hasLaw_poissonPMF hT hindep hlaw Tstar
  have hsucc : HasLaw (fun k : ℕ ↦ k + 1)
      ((poissonPMF (lam * Tstar)).toMeasure.map (fun k ↦ k + 1))
      (poissonPMF (lam * Tstar)).toMeasure :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  rw [PMF.toMeasure_map _ _ Measurable.of_discrete, ← poissonClockNodeCountPMF_def] at hsucc
  exact hsucc.comp hclock

/-- Exact agreement of the renewal-process node-count singleton probabilities
$\mathbb{P}(K^*(T^*) + 1 = i)$ with `poissonClockNodeCountPMF (lam * Tstar)` for all
$i \in \mathbb{N}$. -/
theorem renewalNodeCount_real_singleton_eq_poissonClockNodeCountPMF {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {lam : ℝ≥0}
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure lam) P)
    (Tstar : ℝ≥0) (i : ℕ) :
    P.real {ω | TauCeti.Probability.renewalCountNat T Tstar ω + 1 = i} =
      (poissonClockNodeCountPMF (lam * Tstar)).toMeasure.real {i} := by
  rcases i with _ | i
  · have hempty :
        {ω : Ω | TauCeti.Probability.renewalCountNat T Tstar ω + 1 = 0} = ∅ := by
      ext ω
      simp
    rw [hempty, measureReal_empty, poissonClockNodeCountPMF_real_singleton_zero]
  · rw [renewalNodeCount_real_singleton hT hindep hlaw Tstar (Nat.succ_pos i),
      poissonClockNodeCountPMF_real_singleton (lam * Tstar) (Nat.succ_pos i)]

/-! ### Joint Poisson-clock spread and node-count law and ratio CDF -/

/-- Joint probability mass function of $(\#S_{K^*}, N_{K^*}) = (\#S_{K^*}, K^* + 1)$ when
$K^* \sim \mathrm{Poisson}(r)$ and $\#S_k - 1$ follows the Poisson-binomial distribution with
step success probabilities $p_1, \dots, p_k$. -/
def poissonClockJointPMF (p : ℕ → unitInterval) (r : ℝ≥0) : PMF (ℕ × ℕ) :=
  (poissonPMF r).bind fun k ↦
    (TauCeti.Probability.poissonBinomialMeasure (fun j : Fin k ↦ p (j.1 + 1))).toPMF.map
      fun m ↦ (m + 1, k + 1)

lemma poissonClockJointPMF_def (p : ℕ → unitInterval) (r : ℝ≥0) :
    poissonClockJointPMF p r =
      (poissonPMF r).bind fun k ↦
        (TauCeti.Probability.poissonBinomialMeasure (fun j : Fin k ↦ p (j.1 + 1))).toPMF.map
          fun m ↦ (m + 1, k + 1) := by
  unfold poissonClockJointPMF; rfl

/-- The first marginal of `poissonClockJointPMF p r` equals `poissonClockSpreadPMF p r`. -/
theorem poissonClockJointPMF_map_fst (p : ℕ → unitInterval) (r : ℝ≥0) :
    (poissonClockJointPMF p r).map Prod.fst = poissonClockSpreadPMF p r := by
  rw [poissonClockJointPMF_def, poissonClockSpreadPMF_def, PMF.map_bind]
  congr 1
  ext k
  rw [PMF.map_comp]
  rfl

/-- The second marginal of `poissonClockJointPMF p r` equals `poissonClockNodeCountPMF r`. -/
theorem poissonClockJointPMF_map_snd (p : ℕ → unitInterval) (r : ℝ≥0) :
    (poissonClockJointPMF p r).map Prod.snd = poissonClockNodeCountPMF r := by
  rw [poissonClockJointPMF_def, poissonClockNodeCountPMF_def, PMF.map_bind]
  have hinner : ∀ k : ℕ,
      ((TauCeti.Probability.poissonBinomialMeasure (fun j : Fin k ↦ p (j.1 + 1))).toPMF.map
          fun m ↦ (m + 1, k + 1)).map Prod.snd =
        PMF.pure (k + 1) := fun k ↦ by
    rw [PMF.map_comp]
    exact PMF.map_const _ (k + 1)
  simp_rw [hinner]
  exact PMF.bind_pure_comp (· + 1) (poissonPMF r)

private lemma poissonClockJointPMF_apply_snd_zero (p : ℕ → unitInterval) (r : ℝ≥0) (a : ℕ) :
    poissonClockJointPMF p r (a, 0) = 0 := by
  rw [poissonClockJointPMF_def, PMF.bind_apply, tsum_eq_zero_iff]
  intro k
  rw [PMF.map_apply]
  refine mul_eq_zero.mpr (Or.inr ?_)
  rw [tsum_eq_zero_iff]
  intro m
  simp

private lemma poissonClockJointPMF_apply_succ (p : ℕ → unitInterval) (r : ℝ≥0) (a k : ℕ) :
    poissonClockJointPMF p r (a, k + 1) =
      poissonPMF r k * ENNReal.ofReal (poissonBinomialCountPMF a p k) := by
  rw [poissonClockJointPMF_def, PMF.bind_apply]
  cases a with
  | zero =>
    rw [poissonBinomialCountPMF_zero_left, ENNReal.ofReal_zero, mul_zero, tsum_eq_zero_iff]
    intro k'
    rw [PMF.map_apply]
    refine mul_eq_zero.mpr (Or.inr ?_)
    rw [tsum_eq_zero_iff]
    intro m
    simp
  | succ m₀ =>
    rw [tsum_eq_single k]
    · rw [PMF.map_apply, tsum_eq_single m₀]
      · simp only [↓reduceIte, Measure.toPMF_apply]
        congr 1
        by_cases hm : m₀ ≤ k
        · rw [poissonBinomialCountPMF_of_mem (by omega) (by omega) p, ofReal_measureReal]
          simp
        · have hgt : k < m₀ := Nat.lt_of_not_ge hm
          rw [poissonBinomialCountPMF_of_gt (by omega) p, ENNReal.ofReal_zero,
            TauCeti.Probability.poissonBinomialMeasure_singleton_eq_zero _
              (by simpa using hgt)]
      · intro m hm
        have hne : (m₀ + 1, k + 1) ≠ (m + 1, k + 1) := by
          intro h
          exact hm (Nat.succ.inj (Prod.mk.inj h).1).symm
        simp [hne]
    · intro k' hk'
      rw [PMF.map_apply]
      refine mul_eq_zero.mpr (Or.inr ?_)
      rw [tsum_eq_zero_iff]
      intro m
      have hne : (m₀ + 1, k + 1) ≠ (m + 1, k' + 1) := by
        intro h
        exact hk' (Nat.succ.inj (Prod.mk.inj h).2).symm
      simp [hne]

private lemma sum_Icc_poissonBinomialCountPMF_eq_one (p : ℕ → unitInterval) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 (k + 1), poissonBinomialCountPMF i p k = 1 := by
  let μ := TauCeti.Probability.poissonBinomialMeasure (fun j : Fin k ↦ p (j.1 + 1))
  have h1 : ∑ i ∈ Finset.Icc 1 (k + 1), poissonBinomialCountPMF i p k =
      ∑ m ∈ Finset.Iic k, μ.real {m} := by
    refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      simp only [Finset.mem_Iic]
      omega
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro m hm
      simp only [Finset.mem_Iic] at hm
      refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      exact poissonBinomialCountPMF_of_mem hi.1 hi.2 p
  rw [h1, ← measureReal_biUnion_finset]
  · have hunion : (⋃ m ∈ Finset.Iic k, ({m} : Set ℕ)) =
        Set.Iic (Fintype.card (Fin k)) := by
      ext m
      simp
    rw [hunion, measureReal_def, TauCeti.Probability.poissonBinomialMeasure_Iic_card,
      ENNReal.toReal_one]
  · intro m₁ _ m₂ _ hne
    exact Set.disjoint_singleton.mpr hne
  · intro m _
    exact MeasurableSet.singleton m

private lemma sum_Icc_poissonBinomialCountPMF_le_one (p : ℕ → unitInterval) (k N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, poissonBinomialCountPMF i p k ≤ 1 := by
  calc
    ∑ i ∈ Finset.Icc 1 N, poissonBinomialCountPMF i p k ≤
        ∑ i ∈ Finset.Icc 1 (max N (k + 1)), poissonBinomialCountPMF i p k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun i _ _ ↦ poissonBinomialCountPMF_nonneg i p k)
      intro i hi
      simp only [Finset.mem_Icc] at hi ⊢
      exact ⟨hi.1, le_trans hi.2 (le_max_left N (k + 1))⟩
    _ = ∑ i ∈ Finset.Icc 1 (k + 1), poissonBinomialCountPMF i p k := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro i hi
        simp only [Finset.mem_Icc] at hi ⊢
        exact ⟨hi.1, le_trans hi.2 (le_max_right N (k + 1))⟩
      · intro i hi hnot
        simp only [Finset.mem_Icc] at hi hnot
        have hgt : k + 1 < i := by omega
        exact poissonBinomialCountPMF_of_gt hgt p
    _ = 1 := sum_Icc_poissonBinomialCountPMF_eq_one p k

private lemma summable_pow_div_factorial (r : ℝ≥0) :
    Summable (fun k : ℕ ↦ (r : ℝ) ^ k / (k ! : ℝ)) := by
  have h := (TauCeti.Probability.hasSum_pow_poissonMeasure r 1).summable.mul_left
    (Real.exp (r : ℝ))
  refine h.congr fun k ↦ ?_
  have hexp : Real.exp (r : ℝ) * Real.exp (-(r : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    Real.exp (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ) * 1 ^ k) =
        (Real.exp (r : ℝ) * Real.exp (-(r : ℝ))) * ((r : ℝ) ^ k / (k ! : ℝ)) := by ring
    _ = (r : ℝ) ^ k / (k ! : ℝ) := by rw [hexp, one_mul]

private lemma mem_Icc_floor_iff {i k : ℕ} (hi : 1 ≤ i) (x : ℝ) :
    i ∈ Finset.Icc 1 (Int.toNat ⌊x * ((k : ℝ) + 1)⌋) ↔
      (i : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ x := by
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hkcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hicast : (i : ℝ) = ((i : ℤ) : ℝ) := (Int.cast_natCast i).symm
  rw [div_le_iff₀ hkpos, hkcast, hicast, ← Int.le_floor, Finset.mem_Icc]
  constructor
  · rintro ⟨_, hle⟩
    have hpos : 0 < Int.toNat ⌊x * ((k : ℝ) + 1)⌋ := lt_of_lt_of_le (by omega) hle
    have hnonneg : 0 ≤ ⌊x * ((k : ℝ) + 1)⌋ := by
      by_contra hlt
      push Not at hlt
      simp [Int.toNat_of_nonpos hlt.le] at hpos
    have hcast : (Int.toNat ⌊x * ((k : ℝ) + 1)⌋ : ℤ) = ⌊x * ((k : ℝ) + 1)⌋ :=
      Int.toNat_of_nonneg hnonneg
    omega
  · intro hle
    refine ⟨hi, ?_⟩
    have hnonneg : 0 ≤ ⌊x * ((k : ℝ) + 1)⌋ := le_trans (by positivity) hle
    have hcast : (Int.toNat ⌊x * ((k : ℝ) + 1)⌋ : ℤ) = ⌊x * ((k : ℝ) + 1)⌋ :=
      Int.toNat_of_nonneg hnonneg
    omega

/-- Cumulative distribution function $\mathbb{P}(\#S_{K^*} / N_{K^*} \le x)$ of the infected
fraction under the Poisson-clock joint distribution `poissonClockJointPMF p r`. -/
def ratioCDF (p : ℕ → unitInterval) (r : ℝ≥0) (x : ℝ) : ℝ :=
  (poissonClockJointPMF p r).toMeasure.real
    { pair : ℕ × ℕ | (pair.1 : ℝ) / (pair.2 : ℝ) ≤ x }

lemma ratioCDF_def (p : ℕ → unitInterval) (r : ℝ≥0) (x : ℝ) :
    ratioCDF p r x =
      (poissonClockJointPMF p r).toMeasure.real
        { pair : ℕ × ℕ | (pair.1 : ℝ) / (pair.2 : ℝ) ≤ x } := by
  unfold ratioCDF; rfl

/-- Exact series representation of `ratioCDF p r x` valid for every $x \in \mathbb{R}$ and
$r \ge 0$:
$$\mathbb{P}(\#S_{K^*} / N_{K^*} \le x)
  = e^{-r} \sum_{k=0}^{\infty} \frac{r^k}{k!}
    \sum_{i=1}^{\lfloor x(k+1) \rfloor} \psi(i, p, k).$$ -/
theorem ratioCDF_eq_tsum (p : ℕ → unitInterval) (r : ℝ≥0) (x : ℝ) :
    ratioCDF p r x =
      Real.exp (-(r : ℝ)) *
        ∑' k : ℕ, ((r : ℝ) ^ k / (k ! : ℝ)) *
          ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊x * ((k : ℝ) + 1)⌋),
            poissonBinomialCountPMF i p k := by
  let S : Set (ℕ × ℕ) := { pair : ℕ × ℕ | (pair.1 : ℝ) / (pair.2 : ℝ) ≤ x }
  let term : ℕ → ℝ := fun k ↦
    ((r : ℝ) ^ k / (k ! : ℝ)) *
      ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊x * ((k : ℝ) + 1)⌋), poissonBinomialCountPMF i p k
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ term k := fun k ↦
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ poissonBinomialCountPMF_nonneg i p k)
  have hterm_summable : Summable term := by
    refine Summable.of_nonneg_of_le hterm_nonneg (fun k ↦ ?_) (summable_pow_div_factorial r)
    calc
      term k ≤ ((r : ℝ) ^ k / (k ! : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (sum_Icc_poissonBinomialCountPMF_le_one p k _) (by positivity)
      _ = (r : ℝ) ^ k / (k ! : ℝ) := mul_one _
  have hinner_enn : ∀ k : ℕ,
      (∑' a : ℕ, S.indicator (poissonClockJointPMF p r) (a, k + 1)) =
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * term k) := by
    intro k
    let N := Int.toNat ⌊x * ((k : ℝ) + 1)⌋
    have hcongr : ∀ a : ℕ,
        S.indicator (poissonClockJointPMF p r) (a, k + 1) =
          if a ∈ Finset.Icc 1 N then
            poissonPMF r k * ENNReal.ofReal (poissonBinomialCountPMF a p k)
          else 0 := by
      intro a
      cases a with
      | zero =>
        simp [S, poissonClockJointPMF_apply_succ, poissonBinomialCountPMF_zero_left]
      | succ m =>
        have hmem : (m + 1, k + 1) ∈ S ↔ m + 1 ∈ Finset.Icc 1 N :=
          (mem_Icc_floor_iff (by omega) x).symm
        by_cases ha : m + 1 ∈ Finset.Icc 1 N
        · have hs : (m + 1, k + 1) ∈ S := hmem.mpr ha
          simp [Set.indicator_of_mem hs, ha, poissonClockJointPMF_apply_succ]
        · have hs : (m + 1, k + 1) ∉ S := fun h ↦ ha (hmem.mp h)
          simp [Set.indicator_of_notMem hs, ha]
    simp_rw [hcongr]
    rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun a ha ↦ by simp [ha])]
    have hsum : ∑ a ∈ Finset.Icc 1 N,
        (if a ∈ Finset.Icc 1 N then
          poissonPMF r k * ENNReal.ofReal (poissonBinomialCountPMF a p k) else 0) =
        poissonPMF r k *
          ENNReal.ofReal (∑ a ∈ Finset.Icc 1 N, poissonBinomialCountPMF a p k) := by
      have hite : ∑ a ∈ Finset.Icc 1 N,
          (if a ∈ Finset.Icc 1 N then
            poissonPMF r k * ENNReal.ofReal (poissonBinomialCountPMF a p k) else 0) =
          ∑ a ∈ Finset.Icc 1 N,
            poissonPMF r k * ENNReal.ofReal (poissonBinomialCountPMF a p k) :=
        Finset.sum_congr rfl fun a ha ↦ by simp [ha]
      rw [hite, ← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
        (fun a _ ↦ poissonBinomialCountPMF_nonneg a p k)]
    rw [hsum, poissonPMF_apply, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [term, N]
    ring
  have hmeas : (poissonClockJointPMF p r).toMeasure S =
      ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(r : ℝ)) * term k) := by
    rw [PMF.toMeasure_apply,
      tsum_prod (f := fun a b : ℕ ↦ S.indicator (poissonClockJointPMF p r) (a, b)),
      tsum_comm]
    · let f : ℕ → ℝ≥0∞ := fun k ↦ ∑' a : ℕ, S.indicator (poissonClockJointPMF p r) (a, k)
      let e : ℕ ≃ ↑(({0} : Set ℕ)ᶜ) :=
        { toFun := fun k ↦ ⟨k + 1, Nat.succ_ne_zero k⟩
          invFun := fun k ↦ k.1 - 1
          left_inv := fun k ↦ Nat.add_sub_cancel k 1
          right_inv := fun k ↦ by
            ext
            exact Nat.sub_add_cancel (Nat.pos_of_ne_zero k.2) }
      have h0add : ∑' k : ℕ, f k = f 0 + ∑' k : ℕ, f (k + 1) := by
        rw [← (CompleteLattice.summable (f := f ∘ Subtype.val)).tsum_add_tsum_compl
          (s := ({0} : Set ℕ)) CompleteLattice.summable, tsum_singleton,
          ← Equiv.tsum_eq e (fun x : ↑(({0} : Set ℕ)ᶜ) ↦ f x.1)]
        rfl
      rw [h0add]
      dsimp only [f]
      have hzero : (∑' a : ℕ, S.indicator (poissonClockJointPMF p r) (a, 0)) = 0 := by
        rw [tsum_eq_zero_iff]
        intro a
        by_cases ha : (a, 0) ∈ S
        · simp [Set.indicator_of_mem ha, poissonClockJointPMF_apply_snd_zero]
        · simp [Set.indicator_of_notMem ha]
      rw [hzero, zero_add]
      exact tsum_congr hinner_enn
    · exact MeasurableSet.of_discrete
  have hsum_scaled : Summable (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * term k) :=
    hterm_summable.mul_left (Real.exp (-(r : ℝ)))
  rw [ratioCDF_def, measureReal_def, hmeas,
    ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (Real.exp_nonneg _) (hterm_nonneg k)) hsum_scaled,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ mul_nonneg (Real.exp_nonneg _) (hterm_nonneg k)),
    tsum_mul_left]

/-- For $x \ge 1$ and $r \ge 0$, splitting out the $k = 0$ term ($N_0 = 1$, $\#S_0 = 1$,
$\#S_0 / N_0 = 1 \le x$) yields
$$\mathbb{P}(\#S_{K^*} / N_{K^*} \le x)
  = e^{-r} + e^{-r} \sum_{m=0}^{\infty} \frac{r^{m+1}}{(m+1)!}
    \sum_{i=1}^{\lfloor x(m+2) \rfloor} \psi(i, p, m + 1).$$ -/
theorem ratioCDF_eq_of_one_le (p : ℕ → unitInterval) (r : ℝ≥0) {x : ℝ} (hx : 1 ≤ x) :
    ratioCDF p r x =
      Real.exp (-(r : ℝ)) +
        Real.exp (-(r : ℝ)) *
          ∑' m : ℕ, ((r : ℝ) ^ (m + 1) / ((m + 1)! : ℝ)) *
            ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊x * ((m : ℝ) + 2)⌋),
              poissonBinomialCountPMF i p (m + 1) := by
  let term : ℕ → ℝ := fun k ↦
    ((r : ℝ) ^ k / (k ! : ℝ)) *
      ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊x * ((k : ℝ) + 1)⌋), poissonBinomialCountPMF i p k
  have hterm_summable : Summable term := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ poissonBinomialCountPMF_nonneg i p k))
      (fun k ↦ ?_) (summable_pow_div_factorial r)
    calc
      term k ≤ ((r : ℝ) ^ k / (k ! : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (sum_Icc_poissonBinomialCountPMF_le_one p k _) (by positivity)
      _ = (r : ℝ) ^ k / (k ! : ℝ) := mul_one _
  have hzero : term 0 = 1 := by
    dsimp [term]
    simp only [Nat.cast_zero, pow_zero, Nat.cast_one, div_one, zero_add, mul_one, one_mul]
    have hfloor : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx)
    have htoNat : 1 ≤ Int.toNat ⌊x⌋ := by omega
    rw [← sum_Icc_poissonBinomialCountPMF_eq_one p 0]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro i hi
      simp only [Finset.mem_Icc] at hi ⊢
      have hi2 : i ≤ 1 := hi.2
      exact ⟨hi.1, le_trans hi2 htoNat⟩
    · intro i hi hnot
      simp only [Finset.mem_Icc] at hi hnot
      have hgt : 1 < i := by omega
      exact poissonBinomialCountPMF_of_gt (by omega) p
  rw [ratioCDF_eq_tsum, hterm_summable.tsum_eq_zero_add, hzero]
  have hshift : (∑' m : ℕ, term (m + 1)) =
      ∑' m : ℕ, ((r : ℝ) ^ (m + 1) / ((m + 1)! : ℝ)) *
        ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊x * ((m : ℝ) + 2)⌋),
          poissonBinomialCountPMF i p (m + 1) := by
    refine tsum_congr fun m ↦ ?_
    dsimp [term]
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    rw [hcast]
  rw [hshift]
  ring

/-- For $x < 0$, the ratio CDF vanishes identically because $\#S_{K^*} / N_{K^*} > 0$ almost
surely. -/
theorem ratioCDF_eq_zero_of_lt_zero (p : ℕ → unitInterval) (r : ℝ≥0) {x : ℝ} (hx : x < 0) :
    ratioCDF p r x = 0 := by
  rw [ratioCDF_eq_tsum]
  have hzero : ∀ k : ℕ,
      ((r : ℝ) ^ k / (k ! : ℝ)) *
        ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊x * ((k : ℝ) + 1)⌋),
          poissonBinomialCountPMF i p k = 0 := by
    intro k
    have hneg : x * ((k : ℝ) + 1) < 0 := mul_neg_of_neg_of_pos hx (by positivity)
    have hfl : ⌊x * ((k : ℝ) + 1)⌋ < 0 := Int.floor_lt.mpr (by exact_mod_cast hneg)
    have htn : Int.toNat ⌊x * ((k : ℝ) + 1)⌋ = 0 := Int.toNat_of_nonpos hfl.le
    simp [htn]
  simp [hzero]

/-- Sharpness of the $x \ge 1$ threshold: at $r = 1$ and $x = 1/2$, the $k = 0$ event has
$\#S_0 / N_0 = 1/1 = 1 > 1/2$, so separating out a leading $e^{-1}$ term overestimates
`ratioCDF p 1 (1 / 2)` by $e^{-1} > 0$. -/
theorem lemma5_counterexample_below_one (p : ℕ → unitInterval) :
    (Real.exp (-(1 : ℝ)) +
      Real.exp (-(1 : ℝ)) *
        ∑' m : ℕ, ((1 : ℝ) ^ (m + 1) / ((m + 1)! : ℝ)) *
          ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊(1 / 2 : ℝ) * ((m : ℝ) + 2)⌋),
            poissonBinomialCountPMF i p (m + 1)) -
      ratioCDF p 1 (1 / 2) = Real.exp (-1) ∧
    0 < Real.exp (-1) := by
  let term : ℕ → ℝ := fun k ↦
    (((1 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ)) *
      ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊(1 / 2 : ℝ) * ((k : ℝ) + 1)⌋),
        poissonBinomialCountPMF i p k
  have hterm_summable : Summable term := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ poissonBinomialCountPMF_nonneg i p k))
      (fun k ↦ ?_) (summable_pow_div_factorial 1)
    calc
      term k ≤ (((1 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (sum_Icc_poissonBinomialCountPMF_le_one p k _) (by positivity)
      _ = ((1 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) := mul_one _
  have hzero : term 0 = 0 := by
    dsimp [term]
    have hfl : ⌊(1 / 2 : ℝ) * ((0 : ℕ) + 1)⌋ ≤ 0 := Int.floor_le_iff.mpr (by norm_num)
    have htn : Int.toNat ⌊(1 / 2 : ℝ) * ((0 : ℕ) + 1)⌋ = 0 := Int.toNat_of_nonpos hfl
    have hempty : Finset.Icc 1 0 = ∅ := by decide
    rw [htn, hempty, Finset.sum_empty, mul_zero]
  have hcdf : ratioCDF p 1 (1 / 2) =
      Real.exp (-(1 : ℝ)) *
        ∑' m : ℕ, ((1 : ℝ) ^ (m + 1) / ((m + 1)! : ℝ)) *
          ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊(1 / 2 : ℝ) * ((m : ℝ) + 2)⌋),
            poissonBinomialCountPMF i p (m + 1) := by
    rw [ratioCDF_eq_tsum, hterm_summable.tsum_eq_zero_add, hzero, zero_add]
    simp only [NNReal.coe_one]
    congr 1
    refine tsum_congr fun m ↦ ?_
    dsimp [term]
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    rw [hcast]
  refine ⟨?_, Real.exp_pos (-1)⟩
  rw [hcdf]
  ring

/-! ### Exact Norros–Reittu Markov chain joint law and ratio CDF -/

/-- The first marginal of `norrosReittuClockJointPMF Λ init r` equals
`norrosReittuClockSpreadPMF Λ init r`. -/
theorem norrosReittuClockJointPMF_map_fst (Λ : ℕ → ℝ) (init : NorrosReittuState) (r : ℝ≥0) :
    (norrosReittuClockJointPMF Λ init r).map Prod.fst = norrosReittuClockSpreadPMF Λ init r := by
  rw [norrosReittuClockJointPMF_def, norrosReittuClockSpreadPMF_def, PMF.map_bind]
  congr 1
  ext k
  rw [PMF.map_comp]
  rfl

/-- The second marginal of `norrosReittuClockJointPMF Λ init r` equals
`poissonClockNodeCountPMF r`. -/
theorem norrosReittuClockJointPMF_map_snd (Λ : ℕ → ℝ) (init : NorrosReittuState) (r : ℝ≥0) :
    (norrosReittuClockJointPMF Λ init r).map Prod.snd = poissonClockNodeCountPMF r := by
  rw [norrosReittuClockJointPMF_def, poissonClockNodeCountPMF_def, PMF.map_bind]
  have hinner : ∀ k : ℕ,
      ((norrosReittuPathPMF Λ init k).map fun path ↦
          ((path (Fin.last k)).infected.card, k + 1)).map Prod.snd =
        PMF.pure (k + 1) := fun k ↦ by
    rw [PMF.map_comp]
    exact PMF.map_const _ (k + 1)
  simp_rw [hinner]
  exact PMF.bind_pure_comp (· + 1) (poissonPMF r)

/-- Under the full Norros–Reittu joint law `norrosReittuClockJointPMF`, the total node count
$N_{K^*} = K^* + 1$ assigns zero probability to $\{0\}$. -/
theorem norrosReittuClockJointPMF_snd_real_singleton_zero (Λ : ℕ → ℝ) (init : NorrosReittuState)
    (r : ℝ≥0) :
    ((norrosReittuClockJointPMF Λ init r).map Prod.snd).toMeasure.real {0} = 0 := by
  rw [norrosReittuClockJointPMF_map_snd, poissonClockNodeCountPMF_real_singleton_zero]

/-- Exact shifted-Poisson node-count PMF $\mathbb{P}(N_{K^*} = i) = r^{i-1} e^{-r} / (i - 1)!$
for $i \ge 1$ on the full Norros–Reittu Markov chain. -/
theorem norrosReittuClockJointPMF_snd_real_singleton (Λ : ℕ → ℝ) (init : NorrosReittuState)
    (r : ℝ≥0) {i : ℕ} (hi : 1 ≤ i) :
    ((norrosReittuClockJointPMF Λ init r).map Prod.snd).toMeasure.real {i} =
      (r : ℝ) ^ (i - 1) * Real.exp (-(r : ℝ)) / ((i - 1)! : ℝ) := by
  rw [norrosReittuClockJointPMF_map_snd, poissonClockNodeCountPMF_real_singleton r hi]

/-- For two initial states with identical infected vertex sets $S_0 \subseteq \{0\}$, the full
Poisson-clock joint law `norrosReittuClockJointPMF` depends only on `infected`, not on initial
self-loops or edges. -/
theorem norrosReittuClockJointPMF_eq_of_infected_eq {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i)
    {init₁ init₂ : NorrosReittuState} (h₁ : init₁.infected ⊆ Finset.range 1)
    (h₂ : init₁.infected = init₂.infected) (r : ℝ≥0) :
    norrosReittuClockJointPMF Λ init₁ r = norrosReittuClockJointPMF Λ init₂ r := by
  rw [norrosReittuClockJointPMF_def, norrosReittuClockJointPMF_def]
  congr 1
  ext k
  have hcomp : ∀ init : NorrosReittuState,
      ((norrosReittuPathPMF Λ init k).map fun path ↦
          ((path (Fin.last k)).infected.card, k + 1)) =
        ((norrosReittuPathPMF Λ init k).map (fun path j ↦ (path j).infected)).map
          fun spath ↦ ((spath (Fin.last k)).card, k + 1) := fun _ ↦ by
    rw [PMF.map_comp]
    rfl
  have h₂' : init₂.infected ⊆ Finset.range 1 := h₂ ▸ h₁
  rw [hcomp init₁, hcomp init₂, norrosReittuPathPMF_infected_eq hΛ h₁ k,
    norrosReittuPathPMF_infected_eq hΛ h₂' k, h₂]

/-- Starting from the random initial self-loop state `initialNorrosReittuRandomState Λ`, the
Poisson-clock joint law equals `norrosReittuClockJointPMF Λ initialNorrosReittuState r`. -/
theorem norrosReittuClockJointPMF_randomInit_eq {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (r : ℝ≥0) :
    (initialNorrosReittuRandomState Λ).bind
        (fun init ↦ norrosReittuClockJointPMF Λ init r) =
      norrosReittuClockJointPMF Λ initialNorrosReittuState r := by
  ext pair
  rw [PMF.bind_apply]
  have hterm : ∀ init : NorrosReittuState,
      initialNorrosReittuRandomState Λ init * norrosReittuClockJointPMF Λ init r pair =
        initialNorrosReittuRandomState Λ init *
          norrosReittuClockJointPMF Λ initialNorrosReittuState r pair := by
    intro init
    by_cases hsupp : init ∈ (initialNorrosReittuRandomState Λ).support
    · have hinf : init.infected = {0} :=
        mem_support_initialNorrosReittuRandomState_infected hsupp
      have hsub : init.infected ⊆ Finset.range 1 := by simp [hinf]
      have heq : init.infected = initialNorrosReittuState.infected := by simp [hinf]
      rw [norrosReittuClockJointPMF_eq_of_infected_eq hΛ hsub heq r]
    · rw [PMF.mem_support_iff, not_not] at hsupp
      simp [hsupp]
  simp_rw [hterm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private lemma norrosReittuClockJointPMF_apply_snd_zero (Λ : ℕ → ℝ) (init : NorrosReittuState)
    (r : ℝ≥0) (a : ℕ) :
    norrosReittuClockJointPMF Λ init r (a, 0) = 0 := by
  rw [norrosReittuClockJointPMF_def, PMF.bind_apply, tsum_eq_zero_iff]
  intro k
  rw [PMF.map_apply]
  refine mul_eq_zero.mpr (Or.inr ?_)
  rw [tsum_eq_zero_iff]
  intro path
  simp

private lemma norrosReittuClockJointPMF_apply_succ (Λ : ℕ → ℝ) (init : NorrosReittuState)
    (r : ℝ≥0) (a k : ℕ) :
    norrosReittuClockJointPMF Λ init r (a, k + 1) =
      poissonPMF r k *
        ((norrosReittuPathPMF Λ init k).map fun path ↦ (path (Fin.last k)).infected.card) a := by
  rw [norrosReittuClockJointPMF_def, PMF.bind_apply, tsum_eq_single k]
  · congr 1
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun path ↦ ?_
    simp [Prod.ext_iff]
  · intro k' hk'
    rw [PMF.map_apply]
    refine mul_eq_zero.mpr (Or.inr ?_)
    rw [tsum_eq_zero_iff]
    intro path
    have hne : (a, k + 1) ≠ ((path (Fin.last k')).infected.card, k' + 1) := by
      intro h
      exact hk' (Nat.succ.inj (Prod.mk.inj h).2).symm
    simp [hne]

private lemma sum_Icc_norrosReittuCard_le_one (Λ : ℕ → ℝ) (init : NorrosReittuState) (k N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N,
        ((norrosReittuPathPMF Λ init k).map
          fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {i} ≤ 1 := by
  let μ := ((norrosReittuPathPMF Λ init k).map
    fun path ↦ (path (Fin.last k)).infected.card).toMeasure
  rw [← measureReal_biUnion_finset]
  · exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])
  · intro i _ j _ hne
    exact Set.disjoint_singleton.mpr hne
  · intro i _
    exact MeasurableSet.singleton i

/-- Exact series representation of `norrosReittuRatioCDF Λ init r x` on the full Norros–Reittu
Markov chain for every $x \in \mathbb{R}$, $r \ge 0$, and initial state with $S_0 \ne \emptyset$. -/
theorem norrosReittuRatioCDF_eq_tsum (Λ : ℕ → ℝ) {init : NorrosReittuState}
    (hne : init.infected.Nonempty) (r : ℝ≥0) (x : ℝ) :
    norrosReittuRatioCDF Λ init r x =
      Real.exp (-(r : ℝ)) *
        ∑' k : ℕ, ((r : ℝ) ^ k / (k ! : ℝ)) *
          ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊x * ((k : ℝ) + 1)⌋),
            ((norrosReittuPathPMF Λ init k).map
              fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {i} := by
  let S : Set (ℕ × ℕ) := { pair : ℕ × ℕ | (pair.1 : ℝ) / (pair.2 : ℝ) ≤ x }
  let q : ℕ → ℕ → ℝ := fun k i ↦
    ((norrosReittuPathPMF Λ init k).map
      fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {i}
  let term : ℕ → ℝ := fun k ↦
    ((r : ℝ) ^ k / (k ! : ℝ)) * ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊x * ((k : ℝ) + 1)⌋), q k i
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ term k := fun k ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ measureReal_nonneg)
  have hterm_summable : Summable term := by
    refine Summable.of_nonneg_of_le hterm_nonneg (fun k ↦ ?_) (summable_pow_div_factorial r)
    calc
      term k ≤ ((r : ℝ) ^ k / (k ! : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (sum_Icc_norrosReittuCard_le_one Λ init k _) (by positivity)
      _ = (r : ℝ) ^ k / (k ! : ℝ) := mul_one _
  have hcard0 : ∀ k : ℕ,
      ((norrosReittuPathPMF Λ init k).map
        fun path ↦ (path (Fin.last k)).infected.card) 0 = 0 := by
    intro k
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro path
    by_cases hpath : path ∈ (norrosReittuPathPMF Λ init k).support
    · have hpos := norrosReittuPathPMF_card_last_ge_one Λ hne k hpath
      have hne0 : (0 : ℕ) ≠ (path (Fin.last k)).infected.card := by omega
      simp [hne0]
    · rw [PMF.mem_support_iff, not_not] at hpath
      simp [hpath]
  have hinner_enn : ∀ k : ℕ,
      (∑' a : ℕ, S.indicator (norrosReittuClockJointPMF Λ init r) (a, k + 1)) =
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * term k) := by
    intro k
    let N := Int.toNat ⌊x * ((k : ℝ) + 1)⌋
    have hcongr : ∀ a : ℕ,
        S.indicator (norrosReittuClockJointPMF Λ init r) (a, k + 1) =
          if a ∈ Finset.Icc 1 N then
            poissonPMF r k * ENNReal.ofReal (q k a)
          else 0 := by
      intro a
      cases a with
      | zero =>
        simp [S, norrosReittuClockJointPMF_apply_succ, hcard0]
      | succ m =>
        have hmem : (m + 1, k + 1) ∈ S ↔ m + 1 ∈ Finset.Icc 1 N :=
          (mem_Icc_floor_iff (by omega) x).symm
        by_cases ha : m + 1 ∈ Finset.Icc 1 N
        · have hs : (m + 1, k + 1) ∈ S := hmem.mpr ha
          rw [Set.indicator_of_mem hs, ite_eq_left ha, norrosReittuClockJointPMF_apply_succ]
          congr 1
          rw [ofReal_measureReal, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
        · have hs : (m + 1, k + 1) ∉ S := fun h ↦ ha (hmem.mp h)
          simp [Set.indicator_of_notMem hs, ha]
    simp_rw [hcongr]
    rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun a ha ↦ by simp [ha])]
    have hsum : ∑ a ∈ Finset.Icc 1 N,
        (if a ∈ Finset.Icc 1 N then poissonPMF r k * ENNReal.ofReal (q k a) else 0) =
        poissonPMF r k * ENNReal.ofReal (∑ a ∈ Finset.Icc 1 N, q k a) := by
      have hite : ∑ a ∈ Finset.Icc 1 N,
          (if a ∈ Finset.Icc 1 N then poissonPMF r k * ENNReal.ofReal (q k a) else 0) =
          ∑ a ∈ Finset.Icc 1 N, poissonPMF r k * ENNReal.ofReal (q k a) :=
        Finset.sum_congr rfl fun a ha ↦ by simp [ha]
      rw [hite, ← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ measureReal_nonneg)]
    rw [hsum, poissonPMF_apply, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [term, N]
    ring
  have hmeas : (norrosReittuClockJointPMF Λ init r).toMeasure S =
      ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(r : ℝ)) * term k) := by
    rw [PMF.toMeasure_apply,
      tsum_prod (f := fun a b : ℕ ↦ S.indicator (norrosReittuClockJointPMF Λ init r) (a, b)),
      tsum_comm]
    · let f : ℕ → ℝ≥0∞ := fun k ↦
        ∑' a : ℕ, S.indicator (norrosReittuClockJointPMF Λ init r) (a, k)
      let e : ℕ ≃ ↑(({0} : Set ℕ)ᶜ) :=
        { toFun := fun k ↦ ⟨k + 1, Nat.succ_ne_zero k⟩
          invFun := fun k ↦ k.1 - 1
          left_inv := fun k ↦ Nat.add_sub_cancel k 1
          right_inv := fun k ↦ by
            ext
            exact Nat.sub_add_cancel (Nat.pos_of_ne_zero k.2) }
      have h0add : ∑' k : ℕ, f k = f 0 + ∑' k : ℕ, f (k + 1) := by
        rw [← (CompleteLattice.summable (f := f ∘ Subtype.val)).tsum_add_tsum_compl
          (s := ({0} : Set ℕ)) CompleteLattice.summable, tsum_singleton,
          ← Equiv.tsum_eq e (fun x : ↑(({0} : Set ℕ)ᶜ) ↦ f x.1)]
        rfl
      rw [h0add]
      dsimp only [f]
      have hzero : (∑' a : ℕ, S.indicator (norrosReittuClockJointPMF Λ init r) (a, 0)) = 0 := by
        rw [tsum_eq_zero_iff]
        intro a
        by_cases ha : (a, 0) ∈ S
        · simp [Set.indicator_of_mem ha, norrosReittuClockJointPMF_apply_snd_zero]
        · simp [Set.indicator_of_notMem ha]
      rw [hzero, zero_add]
      exact tsum_congr hinner_enn
    · exact MeasurableSet.of_discrete
  have hsum_scaled : Summable (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * term k) :=
    hterm_summable.mul_left (Real.exp (-(r : ℝ)))
  rw [norrosReittuRatioCDF_def, measureReal_def, hmeas,
    ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (Real.exp_nonneg _) (hterm_nonneg k)) hsum_scaled,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ mul_nonneg (Real.exp_nonneg _) (hterm_nonneg k)),
    tsum_mul_left]

/-- Exact series representation of `norrosReittuRatioCDF Λ init r x` for $x \ge 1$ with the
$k = 0$ boundary term $e^{-r}$ separated out. -/
theorem norrosReittuRatioCDF_eq_of_one_le (Λ : ℕ → ℝ) {init : NorrosReittuState}
    (hne : init.infected.Nonempty) (hsub : init.infected ⊆ Finset.range 1)
    (r : ℝ≥0) {x : ℝ} (hx : 1 ≤ x) :
    norrosReittuRatioCDF Λ init r x =
      Real.exp (-(r : ℝ)) +
        Real.exp (-(r : ℝ)) *
          ∑' m : ℕ, ((r : ℝ) ^ (m + 1) / ((m + 1)! : ℝ)) *
            ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊x * ((m : ℝ) + 2)⌋),
              ((norrosReittuPathPMF Λ init (m + 1)).map
                fun path ↦ (path (Fin.last (m + 1))).infected.card).toMeasure.real {i} := by
  let q : ℕ → ℕ → ℝ := fun k i ↦
    ((norrosReittuPathPMF Λ init k).map
      fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {i}
  let term : ℕ → ℝ := fun k ↦
    ((r : ℝ) ^ k / (k ! : ℝ)) * ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊x * ((k : ℝ) + 1)⌋), q k i
  have hterm_summable : Summable term := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ measureReal_nonneg))
      (fun k ↦ ?_) (summable_pow_div_factorial r)
    calc
      term k ≤ ((r : ℝ) ^ k / (k ! : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (sum_Icc_norrosReittuCard_le_one Λ init k _) (by positivity)
      _ = (r : ℝ) ^ k / (k ! : ℝ) := mul_one _
  have hinit0 : init.infected = {0} := by
    rcases hne with ⟨w, hw⟩
    have hw0 : w = 0 := by simpa using hsub hw
    subst hw0
    ext z
    constructor
    · intro hz
      simpa using hsub hz
    · intro hz
      simp only [Finset.mem_singleton] at hz
      rwa [hz]
  have hq0_one : q 0 1 = 1 := by
    dsimp [q]
    rw [norrosReittuPathPMF_zero, PMF.pure_map, measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton 1), PMF.pure_apply, hinit0]
    simp
  have hq0_ne : ∀ i : ℕ, i ≠ 1 → q 0 i = 0 := by
    intro i hi
    dsimp [q]
    rw [norrosReittuPathPMF_zero, PMF.pure_map, measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton i), PMF.pure_apply, hinit0]
    simp [hi]
  have hzero : term 0 = 1 := by
    dsimp [term]
    simp only [Nat.cast_zero, pow_zero, Nat.cast_one, div_one, zero_add, mul_one, one_mul]
    have hfloor : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx)
    have htoNat : 1 ≤ Int.toNat ⌊x⌋ := by omega
    rw [Finset.sum_eq_single 1]
    · exact hq0_one
    · intro i _ hi
      exact hq0_ne i hi
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, htoNat⟩) hnot
  rw [norrosReittuRatioCDF_eq_tsum Λ hne, hterm_summable.tsum_eq_zero_add, hzero]
  have hshift : (∑' m : ℕ, term (m + 1)) =
      ∑' m : ℕ, ((r : ℝ) ^ (m + 1) / ((m + 1)! : ℝ)) *
        ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊x * ((m : ℝ) + 2)⌋), q (m + 1) i := by
    refine tsum_congr fun m ↦ ?_
    dsimp [term]
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    rw [hcast]
  rw [hshift]
  ring

/-- For $x < 0$, `norrosReittuRatioCDF Λ init r x` vanishes identically because both `#S_{K*}` and
`N_{K*}` are nonnegative. -/
theorem norrosReittuRatioCDF_eq_zero_of_lt_zero (Λ : ℕ → ℝ) (init : NorrosReittuState)
    (r : ℝ≥0) {x : ℝ} (hx : x < 0) :
    norrosReittuRatioCDF Λ init r x = 0 := by
  rw [norrosReittuRatioCDF_def]
  have hempty : { pair : ℕ × ℕ | (pair.1 : ℝ) / (pair.2 : ℝ) ≤ x } = ∅ := by
    ext pair
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le hx (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [hempty, measureReal_empty]

/-- For two initial states with identical infected vertex sets $S_0 \subseteq \{0\}$, the
Poisson-clock ratio CDF `norrosReittuRatioCDF` depends only on `infected`, not on initial
self-loops or edges. -/
theorem norrosReittuRatioCDF_eq_of_infected_eq {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i)
    {init₁ init₂ : NorrosReittuState} (h₁ : init₁.infected ⊆ Finset.range 1)
    (h₂ : init₁.infected = init₂.infected) (r : ℝ≥0) (x : ℝ) :
    norrosReittuRatioCDF Λ init₁ r x = norrosReittuRatioCDF Λ init₂ r x := by
  rw [norrosReittuRatioCDF_def, norrosReittuRatioCDF_def,
    norrosReittuClockJointPMF_eq_of_infected_eq hΛ h₁ h₂ r]

/-- Starting from the random initial self-loop state `initialNorrosReittuRandomState Λ`, the
ratio CDF equals `norrosReittuRatioCDF Λ initialNorrosReittuState r x`. -/
theorem norrosReittuRatioCDF_randomInit_eq {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (r : ℝ≥0) (x : ℝ) :
    ((initialNorrosReittuRandomState Λ).bind
        fun init ↦ norrosReittuClockJointPMF Λ init r).toMeasure.real
        { pair : ℕ × ℕ | (pair.1 : ℝ) / (pair.2 : ℝ) ≤ x } =
      norrosReittuRatioCDF Λ initialNorrosReittuState r x := by
  rw [norrosReittuClockJointPMF_randomInit_eq hΛ r, norrosReittuRatioCDF_def]

/-! ### Intended-domain non-vacuity benchmark -/

/-- Non-vacuity benchmark on the intended Norros–Reittu domain with regularly varying node
capacities $\Lambda_n = (n + 1)^{1/2} \ge 1$, Pareto tail laws at $\tau = 3/2$ and $\tau = 5/2$,
Poisson clock rate $r = 6$ ($\lambda = 2$, $T^* = 3$), threshold evaluations $x = 1$ and $x = 1/2$,
single-seed transmission probabilities $p_k = p_k(\{0\}, \Lambda)$, and full Markov-chain
random-initial-state agreement. -/
theorem norrosReittu_nonvacuity_benchmark :
    let Λ : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ) ^ (1 / 2 : ℝ))
    let p : ℕ → unitInterval := fun k ↦ transmissionProb Λ {0} (k - 1)
    (∀ i, 0 < Λ i) ∧
    0 < totalCapacity Λ 2 ∧
    0 < (transmissionProb Λ {0} 0 : ℝ) ∧
    (transmissionProb Λ {0} 0 : ℝ) < 1 ∧
    0 < poissonBinomialCountPMF 1 p 2 ∧
    ratioCDF p 6 1 = 1 ∧
    HasNorrosReittuCapacityTail (cdf (paretoMeasure 1 (3 / 2 - 1))) (3 / 2) (fun _ ↦ 1) ∧
    ¬ Integrable id (paretoMeasure 1 (3 / 2 - 1)) ∧
    Integrable id (paretoMeasure 1 (5 / 2 - 1)) ∧
    0 < (norrosReittuClockSpreadPMF Λ initialNorrosReittuState 6).toMeasure.real {1} ∧
    ((initialNorrosReittuRandomState Λ).bind
      fun init ↦ norrosReittuClockJointPMF Λ init 6) =
      norrosReittuClockJointPMF Λ initialNorrosReittuState 6 ∧
    norrosReittuRatioCDF Λ initialNorrosReittuState 6 1 = 1 ∧
    0 < norrosReittuRatioCDF Λ initialNorrosReittuState 6 (1 / 2) ∧
    norrosReittuRatioCDF Λ initialNorrosReittuState 6 (1 / 2) < 1 := by
  dsimp only
  set Λ : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ) ^ (1 / 2 : ℝ))
  set p : ℕ → unitInterval := fun k ↦ transmissionProb Λ {0} (k - 1)
  have hΛ_pos : ∀ i, 0 < Λ i := fun i ↦ Real.rpow_pos_of_pos (by positivity) _
  have hΛ_nonneg : ∀ i, 0 ≤ Λ i := fun i ↦ (hΛ_pos i).le
  have hp_lt_one : ∀ k, transmissionProb Λ {0} k ≠ 1 := by
    intro k hEq
    have hval : (transmissionProb Λ {0} k : ℝ) = 1 := congrArg Subtype.val hEq
    rw [coe_transmissionProb_singleton_zero hΛ_nonneg k] at hval
    have hL : 0 < totalCapacity Λ (k + 1) := totalCapacity_pos hΛ_pos (k + 1)
    have hpos : 0 < Λ 0 * Λ (k + 1) / totalCapacity Λ (k + 1) :=
      div_pos (mul_pos (hΛ_pos 0) (hΛ_pos (k + 1))) hL
    have hexp : 0 < Real.exp (-(Λ 0 * Λ (k + 1) / totalCapacity Λ (k + 1))) := Real.exp_pos _
    linarith
  have hp0_bounds : 0 < (transmissionProb Λ {0} 0 : ℝ) ∧ (transmissionProb Λ {0} 0 : ℝ) < 1 := by
    rw [coe_transmissionProb_singleton_zero hΛ_nonneg 0]
    have hL : 0 < totalCapacity Λ 1 := totalCapacity_pos hΛ_pos 1
    have hpos : 0 < Λ 0 * Λ 1 / totalCapacity Λ 1 :=
      div_pos (mul_pos (hΛ_pos 0) (hΛ_pos 1)) hL
    have hexp_pos : 0 < Real.exp (-(Λ 0 * Λ 1 / totalCapacity Λ 1)) := Real.exp_pos _
    have hexp_lt : Real.exp (-(Λ 0 * Λ 1 / totalCapacity Λ 1)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hpsi : 0 < poissonBinomialCountPMF 1 p 2 := by
    rw [poissonBinomialCountPMF_of_mem (by omega) (by omega) p,
      TauCeti.Probability.poissonBinomialMeasure_real_singleton, Finset.powersetCard_zero,
      Finset.sum_singleton]
    refine NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ?_)
    rw [TauCeti.Probability.poissonBinomialWeight_ne_zero_iff]
    refine ⟨by simp, fun j _ ↦ ?_⟩
    exact hp_lt_one (j.1 + 1 - 1)
  have hcdf : ratioCDF p 6 1 = 1 := by
    rw [ratioCDF_eq_tsum]
    have hinner : ∀ k : ℕ,
        ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊(1 : ℝ) * ((k : ℝ) + 1)⌋),
          poissonBinomialCountPMF i p k = 1 := by
      intro k
      have hfl : ⌊(1 : ℝ) * ((k : ℝ) + 1)⌋ = ((k + 1 : ℕ) : ℤ) := by
        have h1 : (1 : ℝ) * ((k : ℝ) + 1) = (((k + 1 : ℕ) : ℤ) : ℝ) := by push_cast; ring
        rw [h1, Int.floor_intCast]
      rw [hfl, Int.toNat_natCast]
      exact sum_Icc_poissonBinomialCountPMF_eq_one p k
    simp_rw [hinner, mul_one]
    have hpois := (TauCeti.Probability.hasSum_pow_poissonMeasure 6 1).tsum_eq
    simp only [one_pow, mul_one, NNReal.coe_ofNat, sub_self, zero_mul, Real.exp_zero] at hpois
    calc
      Real.exp (-(6 : ℝ)) * ∑' k : ℕ, (6 : ℝ) ^ k / (k ! : ℝ) =
          ∑' k : ℕ, Real.exp (-(6 : ℝ)) * (6 : ℝ) ^ k / (k ! : ℝ) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        ring
      _ = 1 := hpois
  have htail : HasNorrosReittuCapacityTail (cdf (paretoMeasure 1 (3 / 2 - 1))) (3 / 2)
      (fun _ ↦ 1) :=
    hasNorrosReittuCapacityTail_cdf_paretoMeasure (by norm_num)
  have hnotInt : ¬ Integrable id (paretoMeasure 1 (3 / 2 - 1)) :=
    paretoMeasure_not_integrable_id (by norm_num) (by norm_num)
  have hInt : Integrable id (paretoMeasure 1 (5 / 2 - 1)) :=
    (paretoMeasure_integral_id (by norm_num)).1
  have hspread1 : 0 < (norrosReittuClockSpreadPMF Λ initialNorrosReittuState 6).toMeasure.real
      {1} := by
    rw [norrosReittuClockSpreadPMF_real_singleton_one hΛ_nonneg initialNorrosReittuState_infected
      6]
    have hnonneg : 0 ≤ ∑' k : ℕ, if 1 ≤ k then
        (((6 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ)) *
          Real.exp (-(Λ 0 * ∑ j ∈ Finset.Icc 1 k, Λ j / totalCapacity Λ j)) else 0 := by
      refine tsum_nonneg fun k ↦ ?_
      split_ifs
      · exact mul_nonneg (by positivity) (Real.exp_nonneg _)
      · exact le_rfl
    have hmul : 0 ≤ Real.exp (-((6 : ℝ≥0) : ℝ)) *
        ∑' k : ℕ, if 1 ≤ k then
          (((6 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ)) *
            Real.exp (-(Λ 0 * ∑ j ∈ Finset.Icc 1 k, Λ j / totalCapacity Λ j)) else 0 :=
      mul_nonneg (Real.exp_nonneg _) hnonneg
    linarith [Real.exp_pos (-((6 : ℝ≥0) : ℝ))]
  have hrand : ((initialNorrosReittuRandomState Λ).bind
      fun init ↦ norrosReittuClockJointPMF Λ init 6) =
      norrosReittuClockJointPMF Λ initialNorrosReittuState 6 :=
    norrosReittuClockJointPMF_randomInit_eq hΛ_nonneg 6
  have hnr_one : norrosReittuRatioCDF Λ initialNorrosReittuState 6 1 = 1 := by
    rw [norrosReittuRatioCDF_eq_tsum Λ (by simp) 6 1]
    have hinner : ∀ k : ℕ,
        ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊(1 : ℝ) * ((k : ℝ) + 1)⌋),
          ((norrosReittuPathPMF Λ initialNorrosReittuState k).map
            fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {i} = 1 := by
      intro k
      have hfl : ⌊(1 : ℝ) * ((k : ℝ) + 1)⌋ = ((k + 1 : ℕ) : ℤ) := by
        have h1 : (1 : ℝ) * ((k : ℝ) + 1) = (((k + 1 : ℕ) : ℤ) : ℝ) := by push_cast; ring
        rw [h1, Int.floor_intCast]
      rw [hfl, Int.toNat_natCast]
      let pmfK := (norrosReittuPathPMF Λ initialNorrosReittuState k).map
        fun path ↦ (path (Fin.last k)).infected.card
      have hsum1 : ∑ i ∈ Finset.Icc 1 (k + 1), pmfK i = 1 := by
        rw [← pmfK.tsum_coe]
        refine (tsum_eq_sum (s := Finset.Icc 1 (k + 1)) fun i hi ↦ ?_).symm
        simp only [Finset.mem_Icc, not_and, not_le] at hi
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro path
        by_cases hpath : path ∈ (norrosReittuPathPMF Λ initialNorrosReittuState k).support
        · have hge := norrosReittuPathPMF_card_last_ge_one Λ (by simp) k hpath
          have hle := norrosReittuPathPMF_card_last_le_succ (by simp) Λ k hpath
          have hne : i ≠ (path (Fin.last k)).infected.card := by omega
          simp [hne]
        · rw [PMF.mem_support_iff, not_not] at hpath
          simp [hpath]
      have hsum_real : ∑ i ∈ Finset.Icc 1 (k + 1), pmfK.toMeasure.real {i} =
          (∑ i ∈ Finset.Icc 1 (k + 1), pmfK i).toReal := by
        rw [ENNReal.toReal_sum (fun i _ ↦ PMF.apply_ne_top _ _)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton i)]
      rw [hsum_real, hsum1, ENNReal.toReal_one]
    simp_rw [hinner, mul_one]
    have hpois := (TauCeti.Probability.hasSum_pow_poissonMeasure 6 1).tsum_eq
    simp only [one_pow, mul_one, NNReal.coe_ofNat, sub_self, zero_mul, Real.exp_zero] at hpois
    calc
      Real.exp (-((6 : ℝ≥0) : ℝ)) * ∑' k : ℕ, ((6 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) =
          ∑' k : ℕ, Real.exp (-(6 : ℝ)) * (6 : ℝ) ^ k / (k ! : ℝ) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        simp only [NNReal.coe_ofNat]
        ring
      _ = 1 := hpois
  let term : ℕ → ℝ := fun k ↦
    (((6 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ)) *
      ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊(1 / 2 : ℝ) * ((k : ℝ) + 1)⌋),
        ((norrosReittuPathPMF Λ initialNorrosReittuState k).map
          fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {i}
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ term k := fun k ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ measureReal_nonneg)
  have hterm_le : ∀ k : ℕ, term k ≤ ((6 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) := fun k ↦ by
    calc
      term k ≤ (((6 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (sum_Icc_norrosReittuCard_le_one Λ _ k _) (by positivity)
      _ = ((6 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) := mul_one _
  have hterm_summable : Summable term :=
    Summable.of_nonneg_of_le hterm_nonneg hterm_le (summable_pow_div_factorial 6)
  have hnr_half_pos : 0 < norrosReittuRatioCDF Λ initialNorrosReittuState 6 (1 / 2) := by
    rw [norrosReittuRatioCDF_eq_tsum Λ (by simp) 6 (1 / 2)]
    have h1 : 0 < term 1 := by
      dsimp [term]
      have hfl : ⌊(1 / 2 : ℝ) * ((1 : ℕ) + 1)⌋ = 1 := by norm_num
      rw [hfl]
      simp only [Int.toNat_one, Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one,
        div_one]
      have h1prob :
          ((norrosReittuPathPMF Λ initialNorrosReittuState 1).map
            fun path ↦ (path 1).infected.card).toMeasure.real {1} =
          Real.exp (-(Λ 0 * ∑ k ∈ Finset.Icc 1 1, Λ k / totalCapacity Λ k)) :=
        nonPropagation_prob_exact hΛ_nonneg 1
      rw [h1prob]
      exact mul_pos (by norm_num) (Real.exp_pos _)
    exact mul_pos (Real.exp_pos _)
      (lt_of_lt_of_le h1 (hterm_summable.le_tsum 1 fun k _ ↦ hterm_nonneg k))
  have hnr_half_lt : norrosReittuRatioCDF Λ initialNorrosReittuState 6 (1 / 2) < 1 := by
    rw [norrosReittuRatioCDF_eq_tsum Λ (by simp) 6 (1 / 2)]
    have h0 : term 0 = 0 := by
      dsimp [term]
      have hfl : ⌊(1 / 2 : ℝ) * ((0 : ℕ) + 1)⌋ ≤ 0 := Int.floor_le_iff.mpr (by norm_num)
      have htn : Int.toNat ⌊(1 / 2 : ℝ) * ((0 : ℕ) + 1)⌋ = 0 := Int.toNat_of_nonpos hfl
      have hempty : Finset.Icc 1 0 = ∅ := by decide
      rw [htn, hempty, Finset.sum_empty, mul_zero]
    have htail_le : ∑' m : ℕ, term (m + 1) ≤
        ∑' m : ℕ, ((6 : ℝ≥0) : ℝ) ^ (m + 1) / ((m + 1)! : ℝ) :=
      (hterm_summable.comp_injective Nat.succ_injective).tsum_le_tsum
        (fun m ↦ hterm_le (m + 1))
        ((summable_pow_div_factorial 6).comp_injective Nat.succ_injective)
    have hsum_exp : ∑' k : ℕ, ((6 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) = Real.exp 6 := by
      have hpois := (TauCeti.Probability.hasSum_pow_poissonMeasure 6 1).tsum_eq
      simp only [one_pow, mul_one, NNReal.coe_ofNat, sub_self, zero_mul, Real.exp_zero] at hpois
      have hexp := congrArg (Real.exp 6 * ·) hpois
      rw [mul_one, ← tsum_mul_left] at hexp
      calc
        ∑' k : ℕ, ((6 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) =
            ∑' k : ℕ, Real.exp 6 * (Real.exp (-(6 : ℝ)) * (6 : ℝ) ^ k / (k ! : ℝ)) := by
          refine tsum_congr fun k ↦ ?_
          simp only [NNReal.coe_ofNat]
          rw [← mul_div_assoc', ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            one_mul]
        _ = Real.exp 6 := hexp
    have htsum_lt : ∑' k : ℕ, term k ≤ Real.exp 6 - 1 := by
      rw [hterm_summable.tsum_eq_zero_add, h0, zero_add]
      have hsplit := (summable_pow_div_factorial 6).tsum_eq_zero_add
      rw [hsum_exp] at hsplit
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsplit
      linarith
    have hprod_le : Real.exp (-((6 : ℝ≥0) : ℝ)) * ∑' k : ℕ, term k ≤
        Real.exp (-((6 : ℝ≥0) : ℝ)) * (Real.exp 6 - 1) :=
      mul_le_mul_of_nonneg_left htsum_lt (Real.exp_nonneg _)
    have hexp_eq : Real.exp (-((6 : ℝ≥0) : ℝ)) * (Real.exp 6 - 1) = 1 - Real.exp (-6) := by
      simp only [NNReal.coe_ofNat]
      rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith [Real.exp_pos (-6)]
  exact ⟨hΛ_pos, totalCapacity_pos hΛ_pos 2, hp0_bounds.1, hp0_bounds.2, hpsi, hcdf, htail,
    hnotInt, hInt, hspread1, hrand, hnr_one, hnr_half_pos, hnr_half_lt⟩

end

end Papers.arxiv_2505_09713
