module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sergey Foss, Dmitriy Kim, and Andrey Turlikov, "Efficient Remote Monitoring through Noisy Random
Access with Retransmissions", arXiv:2507.12368 (v1), https://arxiv.org/abs/2507.12368v1. Original
paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.ConditionalProbability
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.Equilibrium
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.MarkovChain.Stationary

/-!
# Finite-User Noisy Random Access Model

This module formalizes Section 2 of Foss, Kim, and Turlikov (`arXiv:2507.12368v1`), constructing
the two-state Markov source model for $N \ge 1$ independent users and the noisy slotted multiple
access channel with $K \ge 0$ retransmissions.

## Main definitions

* `Papers.arxiv_2507_12368.userStepPMF` and `Papers.arxiv_2507_12368.userKernel`: the two-state
  Markov transition kernel on `Bool` (`false` = state `0`, `true` = state `1`) with $p_{0,1} = q$,
  $p_{0,0} = 1 - q$, $p_{1,0} = 1$, and $p_{1,1} = 0$.
* `Papers.arxiv_2507_12368.stationaryUserPMF` and `Papers.arxiv_2507_12368.stationaryUserLaw`:
  the unique stationary distribution $(\pi_0, \pi_1) = (\frac{1}{1+q}, \frac{q}{1+q})$.
* `Papers.arxiv_2507_12368.userProcessLaw`: the stationary doubly-infinite two-state Markov
  trajectory law on `ℤ → Bool`.
* `Papers.arxiv_2507_12368.noiseSlotPMF`, `Papers.arxiv_2507_12368.noiseSlotLaw`, and
  `Papers.arxiv_2507_12368.noiseProcessLaw`: the independent slot-noise process on `ℕ → Bool`
  with distortion probability $\varepsilon \in [0, 1)$.
* `Papers.arxiv_2507_12368.FiniteNetworkSample` and
  `Papers.arxiv_2507_12368.networkMeasure`: the joint probability space
  `(Fin N → (ℤ → Bool)) × (ℕ → Bool)` of $N$ independent stationary users and slot noise.
* `Papers.arxiv_2507_12368.userTransmits`, `Papers.arxiv_2507_12368.slotSuccess`, and
  `Papers.arxiv_2507_12368.slotDelivered`: transmission, collision-free slot success ($F_n$), and
  message delivery ($D_n$) events.

## Main results

* `Papers.arxiv_2507_12368.userKernel_invariant` and
  `Papers.arxiv_2507_12368.unique_invariant_userKernel`: invariance and uniqueness of
  $(\pi_0, \pi_1)$.
* `Papers.arxiv_2507_12368.userKernel_isIrreducible`,
  `Papers.arxiv_2507_12368.userKernel_isAperiodic`, and
  `Papers.arxiv_2507_12368.tendsto_tvDist_userKernel`: irreducibility, aperiodicity, and
  convergence in total variation to the stationary law.
* `Papers.arxiv_2507_12368.userProcessLaw_real_pair`,
  `Papers.arxiv_2507_12368.userProcessLaw_real_eval_at`, and
  `Papers.arxiv_2507_12368.userProcessLaw_transition_probs`: stationary one-step transition
  laws and conditional transition probabilities at every time $n \in \mathbb{Z}$.
* `Papers.arxiv_2507_12368.userProcessLaw_real_all_false_Icc` and
  `Papers.arxiv_2507_12368.userProcessLaw_real_zero_true_and_all_false`: exact finite-window
  cylinder probabilities for stationary user trajectories.
* `Papers.arxiv_2507_12368.networkMeasure_real_slotSuccess_pos`,
  `Papers.arxiv_2507_12368.cond_real_slotDelivered_given_slotSuccess`, and
  `Papers.arxiv_2507_12368.cond_real_iInter_slotDelivered_given_slotSuccess`: positivity of
  $\mathbf{P}(F_n)$, conditional delivery probability $\mathbf{P}(D_n \mid F_n) = 1 - \varepsilon$,
  and conditional independence across distinct time slots.

## Source correspondence

* Section 2 (`\label{sec2}`, lines 95–201): two-state Markov transitions, stationary distribution,
  preemptive retransmission rule, events $F_n$ and $D_n$, Eq. `\eqref{eps}`, and Eq. `(2)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2507_12368

/-- One-step transition probability mass function for a single user's two-state Markov chain
(`false` = state `0`, `true` = state `1`) with message arrival probability `q ∈ (0, 1)`. -/
def userStepPMF (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) : Bool → PMF Bool
  | false =>
      PMF.ofFintype
        (fun b : Bool => if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q))
        (by
          simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
          rw [← ENNReal.ofReal_add hq₀.le (by linarith)]
          norm_num)
  | true => PMF.pure false

/-- Defining equation of `userStepPMF`. -/
theorem userStepPMF_def (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    userStepPMF q hq₀ hq₁ = fun b : Bool =>
      match b with
      | false =>
          PMF.ofFintype
            (fun b' : Bool => if b' then ENNReal.ofReal q else ENNReal.ofReal (1 - q))
            (by
              simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
              rw [← ENNReal.ofReal_add hq₀.le (by linarith)]
              norm_num)
      | true => PMF.pure false := by
  funext b
  cases b <;> rfl

/-- The two-state Markov transition kernel on `Bool` for a single user. -/
def userKernel (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) : Kernel Bool Bool :=
  Kernel.ofPMF (userStepPMF q hq₀ hq₁)

/-- Defining equation of `userKernel`. -/
theorem userKernel_def (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    userKernel q hq₀ hq₁ = Kernel.ofPMF (userStepPMF q hq₀ hq₁) := by rfl

instance instIsMarkovKernelUserKernel (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    IsMarkovKernel (userKernel q hq₀ hq₁) := by
  rw [userKernel_def]
  infer_instance

@[simp]
theorem userKernel_apply_false_true (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    userKernel q hq₀ hq₁ false {true} = ENNReal.ofReal q := by
  simp [userKernel_def, userStepPMF]

@[simp]
theorem userKernel_apply_false_false (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    userKernel q hq₀ hq₁ false {false} = ENNReal.ofReal (1 - q) := by
  simp [userKernel_def, userStepPMF]

@[simp]
theorem userKernel_apply_true_false (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    userKernel q hq₀ hq₁ true {false} = 1 := by
  simp [userKernel_def, userStepPMF]

@[simp]
theorem userKernel_apply_true_true (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    userKernel q hq₀ hq₁ true {true} = 0 := by
  simp [userKernel_def, userStepPMF]

@[simp]
theorem userKernel_real_false_true (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (userKernel q hq₀ hq₁ false).real {true} = q := by
  simp [Measure.real, ENNReal.toReal_ofReal hq₀.le]

@[simp]
theorem userKernel_real_false_false (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (userKernel q hq₀ hq₁ false).real {false} = 1 - q := by
  simp [Measure.real, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - q)]

@[simp]
theorem userKernel_real_true_false (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (userKernel q hq₀ hq₁ true).real {false} = 1 := by
  simp [Measure.real]

@[simp]
theorem userKernel_real_true_true (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (userKernel q hq₀ hq₁ true).real {true} = 0 := by
  simp [Measure.real]

/-- Stationary probability mass function `(π₀, π₁) = (1 / (1 + q), q / (1 + q))` on `Bool`. -/
def stationaryUserPMF (q : ℝ) (hq₀ : 0 < q) (_hq₁ : q < 1) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool => if b then ENNReal.ofReal (q / (1 + q)) else ENNReal.ofReal (1 / (1 + q)))
    (by
      have hpos : 0 < 1 + q := by linarith
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hsum : q / (1 + q) + 1 / (1 + q) = 1 := by
        field_simp
        ring
      rw [hsum, ENNReal.ofReal_one])

/-- Defining equation of `stationaryUserPMF`. -/
theorem stationaryUserPMF_def (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    stationaryUserPMF q hq₀ hq₁ =
      PMF.ofFintype
        (fun b : Bool => if b then ENNReal.ofReal (q / (1 + q)) else ENNReal.ofReal (1 / (1 + q)))
        (by
          have : 0 < 1 + q := by linarith
          simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          have hsum : q / (1 + q) + 1 / (1 + q) = 1 := by
            field_simp
            ring
          rw [hsum, ENNReal.ofReal_one]) := by rfl

/-- Stationary probability measure on `Bool` for a single user. -/
def stationaryUserLaw (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) : Measure Bool :=
  (stationaryUserPMF q hq₀ hq₁).toMeasure

/-- Defining equation of `stationaryUserLaw`. -/
theorem stationaryUserLaw_def (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    stationaryUserLaw q hq₀ hq₁ = (stationaryUserPMF q hq₀ hq₁).toMeasure := by rfl

instance instIsProbabilityMeasureStationaryUserLaw (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    IsProbabilityMeasure (stationaryUserLaw q hq₀ hq₁) := by
  rw [stationaryUserLaw_def]
  infer_instance

@[simp]
theorem stationaryUserLaw_apply_false (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    stationaryUserLaw q hq₀ hq₁ {false} = ENNReal.ofReal (1 / (1 + q)) := by
  rw [stationaryUserLaw_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [stationaryUserPMF]

@[simp]
theorem stationaryUserLaw_apply_true (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    stationaryUserLaw q hq₀ hq₁ {true} = ENNReal.ofReal (q / (1 + q)) := by
  rw [stationaryUserLaw_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [stationaryUserPMF]

@[simp]
theorem stationaryUserLaw_real_false (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (stationaryUserLaw q hq₀ hq₁).real {false} = 1 / (1 + q) := by
  have hpos : 0 < 1 + q := by linarith
  rw [Measure.real, stationaryUserLaw_apply_false,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one hpos.le)]

@[simp]
theorem stationaryUserLaw_real_true (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (stationaryUserLaw q hq₀ hq₁).real {true} = q / (1 + q) := by
  have hpos : 0 < 1 + q := by linarith
  simp [Measure.real, ENNReal.toReal_ofReal (div_nonneg hq₀.le hpos.le)]

/-- The distribution `(1 / (1 + q), q / (1 + q))` is invariant under `userKernel`. -/
theorem userKernel_invariant (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (userKernel q hq₀ hq₁).Invariant (stationaryUserLaw q hq₀ hq₁) := by
  rw [Kernel.Invariant]
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.bind_apply (measurableSet_singleton b) (Kernel.aemeasurable _),
    lintegral_fintype, Fintype.sum_bool]
  have hpos : 0 < 1 + q := by linarith
  cases b
  · simp only [stationaryUserLaw_apply_false, stationaryUserLaw_apply_true,
      userKernel_apply_false_false, userKernel_apply_true_false, one_mul]
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  · simp only [stationaryUserLaw_apply_false, stationaryUserLaw_apply_true,
      userKernel_apply_false_true, userKernel_apply_true_true, zero_mul, zero_add]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

/-- The stationary distribution `(1 / (1 + q), q / (1 + q))` is the unique invariant probability
measure of `userKernel`. -/
theorem unique_invariant_userKernel (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (π : Measure Bool) [IsProbabilityMeasure π]
    (hπ : (userKernel q hq₀ hq₁).Invariant π) :
    π = stationaryUserLaw q hq₀ hq₁ := by
  have hsum : π {false} + π {true} = 1 := by
    have huniv : ({false} : Set Bool) ∪ {true} = Set.univ := by
      ext b; cases b <;> simp
    rw [← measure_union (by simp) (measurableSet_singleton _), huniv, measure_univ]
  have htrue : π {true} = ENNReal.ofReal q * π {false} := by
    have h1 := congrArg (fun μ : Measure Bool => μ {true}) hπ
    rw [Measure.bind_apply (measurableSet_singleton true) (Kernel.aemeasurable _),
      lintegral_fintype, Fintype.sum_bool] at h1
    simpa using h1.symm
  have hpos : 0 < 1 + q := by linarith
  have hmul : π {false} * ENNReal.ofReal (1 + q) = 1 := by
    rw [ENNReal.ofReal_add zero_le_one hq₀.le, ENNReal.ofReal_one, mul_add, mul_one,
      mul_comm (π {false}), ← htrue]
    exact hsum
  have hfalse : π {false} = ENNReal.ofReal (1 / (1 + q)) := by
    calc
      π {false} = π {false} * ENNReal.ofReal (1 + q) * ENNReal.ofReal (1 / (1 + q)) := by
        rw [mul_assoc, ← ENNReal.ofReal_mul hpos.le, mul_one_div_cancel hpos.ne',
          ENNReal.ofReal_one, mul_one]
      _ = ENNReal.ofReal (1 / (1 + q)) := by rw [hmul, one_mul]
  have htrue' : π {true} = ENNReal.ofReal (q / (1 + q)) := by
    rw [htrue, hfalse, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine Measure.ext_of_singleton fun b => ?_
  cases b
  · simp [hfalse]
  · simp [htrue']

/-- The two-state user Markov kernel is irreducible with respect to counting measure. -/
theorem userKernel_isIrreducible (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    Kernel.IsIrreducible Measure.count (userKernel q hq₀ hq₁) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have h01 : (userKernel q hq₀ hq₁).Reaches false true :=
    Kernel.reaches_of_pos (by simp [ENNReal.ofReal_pos, hq₀])
  have h10 : (userKernel q hq₀ hq₁).Reaches true false :=
    Kernel.reaches_of_pos (by simp)
  intro x y
  cases x <;> cases y
  · exact Kernel.Reaches.refl false
  · exact h01
  · exact h10
  · exact h10.trans h01

/-- The two-state user Markov kernel is aperiodic. -/
theorem userKernel_isAperiodic (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (userKernel q hq₀ hq₁).IsAperiodic := by
  have := userKernel_isIrreducible q hq₀ hq₁
  rw [Kernel.isAperiodic_iff_period_eq_one (x := false)]
  exact Kernel.period_eq_one_of_pos_apply
    (by simp [ENNReal.ofReal_pos, sub_pos.mpr hq₁])

/-- Starting from any initial probability distribution `ν` on `Bool`, the `n`-step distribution
of the user Markov chain converges in total variation to the stationary distribution. -/
theorem tendsto_tvDist_userKernel (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ν : Measure Bool) [IsProbabilityMeasure ν] :
    Tendsto
      (fun n : ℕ => tvDist (((userKernel q hq₀ hq₁) ^ n : Kernel Bool Bool) ∘ₘ ν)
        (stationaryUserLaw q hq₀ hq₁))
      atTop (𝓝 0) :=
  @Kernel.Invariant.tendsto_tvDist_pow_comp Bool _ _ (userKernel q hq₀ hq₁) _
    (userKernel_isIrreducible q hq₀ hq₁) (stationaryUserLaw q hq₀ hq₁) _
    (userKernel_invariant q hq₀ hq₁) (userKernel_isAperiodic q hq₀ hq₁) ν _

/-- Stitch forward (`t ≥ 0`) and backward (`t < 0`) `ℕ`-indexed trajectories into a two-sided
`ℤ`-indexed trajectory. -/
def stitchTraj (p : (ℕ → Bool) × (ℕ → Bool)) (t : ℤ) : Bool :=
  if 0 ≤ t then p.1 t.toNat else p.2 (-t).toNat

/-- Defining equation of `stitchTraj`. -/
theorem stitchTraj_def (p : (ℕ → Bool) × (ℕ → Bool)) (t : ℤ) :
    stitchTraj p t = if 0 ≤ t then p.1 t.toNat else p.2 (-t).toNat := by rfl

private theorem measurable_stitchTraj : Measurable stitchTraj := by
  refine Measurable.of_eval fun t => ?_
  by_cases ht : 0 ≤ t
  · have h : (fun p : (ℕ → Bool) × (ℕ → Bool) => stitchTraj p t) =
        (fun f : ℕ → Bool => f t.toNat) ∘ Prod.fst := by
      funext p; simp [stitchTraj, ht]
    rw [h]
    exact (measurable_pi_apply t.toNat).comp measurable_fst
  · have h : (fun p : (ℕ → Bool) × (ℕ → Bool) => stitchTraj p t) =
        (fun f : ℕ → Bool => f (-t).toNat) ∘ Prod.snd := by
      funext p; simp [stitchTraj, ht]
    rw [h]
    exact (measurable_pi_apply (-t).toNat).comp measurable_snd

/-- Transition kernel mapping an initial state `x : Bool` at time `0` to the conditionally
independent forward and backward stationary Markov trajectories on `ℤ → Bool`. -/
def twoSidedUserKernel (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    Kernel Bool (ℤ → Bool) :=
  ((userKernel q hq₀ hq₁).markovChainKernel ×ₖ
    (userKernel q hq₀ hq₁).markovChainKernel).map stitchTraj

/-- Defining equation of `twoSidedUserKernel`. -/
theorem twoSidedUserKernel_def (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    twoSidedUserKernel q hq₀ hq₁ =
      ((userKernel q hq₀ hq₁).markovChainKernel ×ₖ
        (userKernel q hq₀ hq₁).markovChainKernel).map stitchTraj := by rfl

instance instIsMarkovKernelTwoSidedUserKernel (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    IsMarkovKernel (twoSidedUserKernel q hq₀ hq₁) := by
  rw [twoSidedUserKernel_def]
  exact Kernel.IsMarkovKernel.map _ measurable_stitchTraj

/-- Stationary probability law on `ℤ → Bool` of a single user's two-state Markov process
$\{T_n, -\infty < n < \infty\}$. -/
def userProcessLaw (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) : Measure (ℤ → Bool) :=
  twoSidedUserKernel q hq₀ hq₁ ∘ₘ stationaryUserLaw q hq₀ hq₁

/-- Defining equation of `userProcessLaw`. -/
theorem userProcessLaw_def (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    userProcessLaw q hq₀ hq₁ =
      twoSidedUserKernel q hq₀ hq₁ ∘ₘ stationaryUserLaw q hq₀ hq₁ := by rfl

instance instIsProbabilityMeasureUserProcessLaw (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    IsProbabilityMeasure (userProcessLaw q hq₀ hq₁) := by
  rw [userProcessLaw_def]
  infer_instance

private theorem markovChainLaw_dirac_false_all_false (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℕ) :
    markovChainLaw (Measure.dirac false) (userKernel q hq₀ hq₁)
      {w : ℕ → Bool | ∀ k : ℕ, k ≤ n → w k = false} =
      ENNReal.ofReal (1 - q) ^ n := by
  have hpre :
      {w : ℕ → Bool | ∀ k : ℕ, k ≤ n → w k = false} =
        (fun (w : ℕ → Bool) (i : Fin (n + 1)) => w i.1) ⁻¹' {fun _ => false} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
    exact ⟨fun h i => h i.1 (Nat.lt_succ_iff.mp i.2), fun h k hk => h ⟨k, Nat.lt_succ_of_le hk⟩⟩
  rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    markovChainLaw_map_prefix_apply_singleton]
  simp

private theorem markovChainLaw_dirac_false_pos_all_false (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℕ) :
    markovChainLaw (Measure.dirac false) (userKernel q hq₀ hq₁)
      {w : ℕ → Bool | ∀ k : ℕ, 1 ≤ k → k ≤ n → w k = false} =
      ENNReal.ofReal (1 - q) ^ n := by
  let S₀ : Set (ℕ → Bool) := {w : ℕ → Bool | ∀ k : ℕ, k ≤ n → w k = false}
  let S₁ : Set (ℕ → Bool) := {w : ℕ → Bool | ∀ k : ℕ, 1 ≤ k → k ≤ n → w k = false}
  let Strue : Set (ℕ → Bool) := (fun w : ℕ → Bool => w 0) ⁻¹' {true}
  have hsub1 : S₀ ⊆ S₁ := fun w hw k _ hk => hw k hk
  have hsub2 : S₁ ⊆ S₀ ∪ Strue := by
    intro w hw
    by_cases h0 : w 0 = false
    · left
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact h0
      · exact hw k hkpos hk
    · right
      cases hval : w 0
      · exact absurd hval h0
      · exact hval
  have hnull : markovChainLaw (Measure.dirac false) (userKernel q hq₀ hq₁) Strue = 0 := by
    dsimp only [Strue]
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      markovChainLaw_map_eval_zero]
    simp
  have hle : markovChainLaw (Measure.dirac false) (userKernel q hq₀ hq₁) S₁ ≤
      markovChainLaw (Measure.dirac false) (userKernel q hq₀ hq₁) S₀ := by
    calc
      markovChainLaw (Measure.dirac false) (userKernel q hq₀ hq₁) S₁
        ≤ markovChainLaw (Measure.dirac false) (userKernel q hq₀ hq₁) (S₀ ∪ Strue) :=
          measure_mono hsub2
      _ ≤ markovChainLaw (Measure.dirac false) (userKernel q hq₀ hq₁) S₀ +
            markovChainLaw (Measure.dirac false) (userKernel q hq₀ hq₁) Strue :=
          measure_union_le S₀ Strue
      _ = markovChainLaw (Measure.dirac false) (userKernel q hq₀ hq₁) S₀ := by
          rw [hnull, add_zero]
  exact (le_antisymm hle (measure_mono hsub1)).trans
    (markovChainLaw_dirac_false_all_false q hq₀ hq₁ n)

private theorem markovChainLaw_dirac_true_zero_and_all_false (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℕ) :
    markovChainLaw (Measure.dirac true) (userKernel q hq₀ hq₁)
      {w : ℕ → Bool | w 0 = true ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → w k = false} =
      if n = 0 then 1 else ENNReal.ofReal (1 - q) ^ (n - 1) := by
  cases n with
  | zero =>
      have hset :
          {w : ℕ → Bool | w 0 = true ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 0 → w k = false} =
            (fun w : ℕ → Bool => w 0) ⁻¹' {true} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
          and_iff_left_iff_imp]
        intro _ k hk1 hk0
        omega
      rw [hset, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true),
        markovChainLaw_map_eval_zero]
      simp
  | succ m =>
      let w₀ : Fin (m + 2) → Bool := fun i => decide (i.1 = 0)
      have hpre :
          {w : ℕ → Bool | w 0 = true ∧ ∀ k : ℕ, 1 ≤ k → k ≤ m + 1 → w k = false} =
            (fun (w : ℕ → Bool) (i : Fin (m + 2)) => w i.1) ⁻¹' {w₀} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, w₀]
        constructor
        · rintro ⟨h0, hrest⟩ i
          rcases Nat.eq_zero_or_pos i.1 with hi | hi
          · simp [hi, h0]
          · simp [hi.ne', hrest i.1 hi (Nat.lt_succ_iff.mp i.2)]
        · intro h
          refine ⟨by simpa using h 0, fun k hk1 hk2 => ?_⟩
          have hk := h ⟨k, Nat.lt_succ_of_le hk2⟩
          have hne : k ≠ 0 := by omega
          simpa [hne] using hk
      rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton w₀),
        markovChainLaw_map_prefix_apply_singleton]
      have hw0 : w₀ 0 = true := by simp [w₀]
      have hprod :
          (∏ i : Fin (m + 1), userKernel q hq₀ hq₁ (w₀ i.castSucc) {w₀ i.succ}) =
            ENNReal.ofReal (1 - q) ^ m := by
        rw [Fin.prod_univ_succ]
        have hhead : userKernel q hq₀ hq₁ (w₀ (0 : Fin (m + 1)).castSucc)
            {w₀ (0 : Fin (m + 1)).succ} = 1 := by
          have h1 : w₀ (0 : Fin (m + 1)).castSucc = true := by simp [w₀]
          have h2 : w₀ (0 : Fin (m + 1)).succ = false := by simp [w₀]
          rw [h1, h2, userKernel_apply_true_false]
        have htail :
            (∏ i : Fin m, userKernel q hq₀ hq₁ (w₀ i.succ.castSucc) {w₀ i.succ.succ}) =
              ENNReal.ofReal (1 - q) ^ m := by
          refine (Finset.prod_congr rfl fun i _ => ?_).trans
            (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
          have h1 : w₀ i.succ.castSucc = false := by simp [w₀]
          have h2 : w₀ i.succ.succ = false := by simp [w₀]
          rw [h1, h2, userKernel_apply_false_false]
        rw [hhead, one_mul, htail]
      simp [hw0, hprod]

private theorem markovChainLaw_stationary_all_false_Icc (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (a b : ℕ) (hab : a ≤ b) :
    markovChainLaw (stationaryUserLaw q hq₀ hq₁) (userKernel q hq₀ hq₁)
      {w : ℕ → Bool | ∀ k : ℕ, a ≤ k → k ≤ b → w k = false} =
      ENNReal.ofReal (1 / (1 + q)) * ENNReal.ofReal (1 - q) ^ (b - a) := by
  have hshift :=
    ((userKernel_invariant q hq₀ hq₁).measurePreserving_shift_markovChainLaw).iterate a
  have hmeas : MeasurableSet {w : ℕ → Bool | ∀ k ≤ b - a, w k = false} := by
    have heq : {w : ℕ → Bool | ∀ k ≤ b - a, w k = false} =
        ⋂ k ∈ (Finset.range (b - a + 1) : Set ℕ), (fun w : ℕ → Bool => w k) ⁻¹' {false} := by
      ext w
      simp
    rw [heq]
    exact MeasurableSet.biInter (Finset.range (b - a + 1)).countable_toSet fun k _ =>
      (measurable_pi_apply k) (measurableSet_singleton false)
  have hpre :
      (shift Bool)^[a] ⁻¹' {w : ℕ → Bool | ∀ k ≤ b - a, w k = false} =
        {w : ℕ → Bool | ∀ k : ℕ, a ≤ k → k ≤ b → w k = false} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, shift_iterate_apply]
    constructor
    · intro h k hka hkb
      simpa [Nat.sub_add_cancel hka] using h (k - a) (by omega)
    · intro h k hk
      exact h (k + a) (by omega) (by omega)
  have h1 := hshift.measure_preimage hmeas.nullMeasurableSet
  rw [hpre] at h1
  rw [h1]
  have hpref :
      {w : ℕ → Bool | ∀ k ≤ b - a, w k = false} =
        (fun (w : ℕ → Bool) (i : Fin (b - a + 1)) => w i.1) ⁻¹' {fun _ => false} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
    exact ⟨fun h i => h i.1 (Nat.lt_succ_iff.mp i.2),
      fun h k hk => h ⟨k, Nat.lt_succ_of_le hk⟩⟩
  rw [hpref, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    markovChainLaw_map_prefix_apply_singleton]
  simp

private theorem userProcessLaw_map_nonneg (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (userProcessLaw q hq₀ hq₁).map (fun (w : ℤ → Bool) (n : ℕ) => w n) =
      markovChainLaw (stationaryUserLaw q hq₀ hq₁) (userKernel q hq₀ hq₁) := by
  have heval : Measurable (fun (w : ℤ → Bool) (n : ℕ) => w n) :=
    Measurable.of_eval fun n => measurable_pi_apply (n : ℤ)
  rw [userProcessLaw_def, Measure.map_comp _ _ heval, Measure.markovChainLaw_eq_comp]
  congr 1
  ext1 x
  rw [Kernel.map_apply _ heval, twoSidedUserKernel, Kernel.map_apply _ measurable_stitchTraj,
    Measure.map_map heval measurable_stitchTraj]
  have hcomp : ((fun (w : ℤ → Bool) (n : ℕ) => w n) ∘ stitchTraj) = Prod.fst := by
    funext p n
    simp [stitchTraj]
  rw [hcomp, Kernel.prod_apply, ← Measure.fst, Measure.fst_prod, Kernel.markovChainKernel_apply]

/-- At any time instant (in particular $n = 0$), a stationary user is in state `1` (`true`) with
probability $q / (1 + q)$. -/
theorem userProcessLaw_real_eval_true (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (userProcessLaw q hq₀ hq₁).real {w : ℤ → Bool | w 0 = true} = q / (1 + q) := by
  have hset : {w : ℤ → Bool | w 0 = true} =
      (fun (w : ℤ → Bool) (n : ℕ) => w n) ⁻¹' ((fun f : ℕ → Bool => f 0) ⁻¹' {true}) := by
    ext w; simp
  have hmeas : MeasurableSet ((fun f : ℕ → Bool => f 0) ⁻¹' ({true} : Set Bool)) :=
    (measurable_pi_apply 0) (measurableSet_singleton true)
  rw [measureReal_def, hset,
    ← Measure.map_apply (f := fun (w : ℤ → Bool) (n : ℕ) => w n)
      (Measurable.of_eval fun n => measurable_pi_apply (n : ℤ)) hmeas,
    userProcessLaw_map_nonneg,
    ← Measure.map_apply (f := fun f : ℕ → Bool => f 0)
      (measurable_pi_apply 0) (measurableSet_singleton _),
    markovChainLaw_map_eval_zero, ← measureReal_def, stationaryUserLaw_real_true]

/-- At time $n = 0$, a stationary user is in state `0` (`false`) with probability $1 / (1 + q)$. -/
theorem userProcessLaw_real_eval_false (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (userProcessLaw q hq₀ hq₁).real {w : ℤ → Bool | w 0 = false} = 1 / (1 + q) := by
  have hset : {w : ℤ → Bool | w 0 = false} =
      (fun (w : ℤ → Bool) (n : ℕ) => w n) ⁻¹' ((fun f : ℕ → Bool => f 0) ⁻¹' {false}) := by
    ext w; simp
  have hmeas : MeasurableSet ((fun f : ℕ → Bool => f 0) ⁻¹' ({false} : Set Bool)) :=
    (measurable_pi_apply 0) (measurableSet_singleton false)
  rw [measureReal_def, hset,
    ← Measure.map_apply (f := fun (w : ℤ → Bool) (n : ℕ) => w n)
      (Measurable.of_eval fun n => measurable_pi_apply (n : ℤ)) hmeas,
    userProcessLaw_map_nonneg,
    ← Measure.map_apply (f := fun f : ℕ → Bool => f 0)
      (measurable_pi_apply 0) (measurableSet_singleton _),
    markovChainLaw_map_eval_zero, ← measureReal_def, stationaryUserLaw_real_false]

private theorem stationaryUserLaw_mul_userKernel_comm (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (a b : Bool) :
    stationaryUserLaw q hq₀ hq₁ {a} * userKernel q hq₀ hq₁ a {b} =
      stationaryUserLaw q hq₀ hq₁ {b} * userKernel q hq₀ hq₁ b {a} := by
  have hpos : 0 < 1 + q := by linarith
  cases a <;> cases b
  · rfl
  · simp only [stationaryUserLaw_apply_false, stationaryUserLaw_apply_true,
      userKernel_apply_false_true, userKernel_apply_true_false, mul_one]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · simp only [stationaryUserLaw_apply_false, stationaryUserLaw_apply_true,
      userKernel_apply_false_true, userKernel_apply_true_false, mul_one]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · rfl

private theorem markovChainLaw_zero_one (ν : Measure Bool) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (a b : Bool) :
    markovChainLaw ν (userKernel q hq₀ hq₁) {f : ℕ → Bool | f 0 = a ∧ f 1 = b} =
      ν {a} * userKernel q hq₀ hq₁ a {b} := by
  let w₀ : Fin 2 → Bool := fun i => if i = 0 then a else b
  have hpre :
      {f : ℕ → Bool | f 0 = a ∧ f 1 = b} =
        (fun (f : ℕ → Bool) (i : Fin 2) => f i.1) ⁻¹' {w₀} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
    constructor
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · simpa [w₀] using h0
      · simpa [w₀] using h1
    · intro h
      exact ⟨by simpa [w₀] using h 0, by simpa [w₀] using h 1⟩
  rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton w₀),
    markovChainLaw_map_prefix_apply_singleton]
  simp [w₀]

private theorem measurableSet_eval_eq {ι : Type*} (i : ι) (b : Bool) :
    MeasurableSet {f : ι → Bool | f i = b} := by
  have heq : {f : ι → Bool | f i = b} = (fun f : ι → Bool => f i) ⁻¹' {b} := rfl
  rw [heq]
  exact (measurable_pi_apply i) (measurableSet_singleton b)

private theorem measurableSet_eval_pair {ι : Type*} (i j : ι) (a b : Bool) :
    MeasurableSet {f : ι → Bool | f i = a ∧ f j = b} := by
  have heq : {f : ι → Bool | f i = a ∧ f j = b} =
      (fun f : ι → Bool => f i) ⁻¹' {a} ∩ (fun f : ι → Bool => f j) ⁻¹' {b} := by
    ext f; simp
  rw [heq]
  exact ((measurable_pi_apply i) (measurableSet_singleton a)).inter
    ((measurable_pi_apply j) (measurableSet_singleton b))

private theorem markovChainLaw_stationary_pair (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (k : ℕ) (a b : Bool) :
    markovChainLaw (stationaryUserLaw q hq₀ hq₁) (userKernel q hq₀ hq₁)
      {f : ℕ → Bool | f k = a ∧ f (k + 1) = b} =
      stationaryUserLaw q hq₀ hq₁ {a} * userKernel q hq₀ hq₁ a {b} := by
  have hshift :=
    ((userKernel_invariant q hq₀ hq₁).measurePreserving_shift_markovChainLaw).iterate k
  have hmeas : MeasurableSet {f : ℕ → Bool | f 0 = a ∧ f 1 = b} :=
    measurableSet_eval_pair 0 1 a b
  have hpre :
      (shift Bool)^[k] ⁻¹' {f : ℕ → Bool | f 0 = a ∧ f 1 = b} =
        {f : ℕ → Bool | f k = a ∧ f (k + 1) = b} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, shift_iterate_apply, zero_add]
    rw [add_comm 1 k]
  have h1 := hshift.measure_preimage hmeas.nullMeasurableSet
  rw [hpre] at h1
  rw [h1, markovChainLaw_zero_one]

private theorem markovChainLaw_dirac_eval_one (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (b a : Bool) :
    markovChainLaw (Measure.dirac b) (userKernel q hq₀ hq₁) {f : ℕ → Bool | f 1 = a} =
      userKernel q hq₀ hq₁ b {a} := by
  let S₀ : Set (ℕ → Bool) := {f : ℕ → Bool | f 0 = b ∧ f 1 = a}
  let S₁ : Set (ℕ → Bool) := {f : ℕ → Bool | f 1 = a}
  let Sne : Set (ℕ → Bool) := (fun f : ℕ → Bool => f 0) ⁻¹' ({b}ᶜ)
  have hsub1 : S₀ ⊆ S₁ := fun _ hf => hf.2
  have hsub2 : S₁ ⊆ S₀ ∪ Sne := by
    intro f hf
    by_cases h0 : f 0 = b
    · exact Or.inl ⟨h0, hf⟩
    · exact Or.inr h0
  have hnull : markovChainLaw (Measure.dirac b) (userKernel q hq₀ hq₁) Sne = 0 := by
    dsimp only [Sne]
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton b).compl,
      markovChainLaw_map_eval_zero]
    simp
  have hle :
      markovChainLaw (Measure.dirac b) (userKernel q hq₀ hq₁) S₁ ≤
        markovChainLaw (Measure.dirac b) (userKernel q hq₀ hq₁) S₀ := by
    calc
      markovChainLaw (Measure.dirac b) (userKernel q hq₀ hq₁) S₁
        ≤ markovChainLaw (Measure.dirac b) (userKernel q hq₀ hq₁) (S₀ ∪ Sne) :=
          measure_mono hsub2
      _ ≤ markovChainLaw (Measure.dirac b) (userKernel q hq₀ hq₁) S₀ +
            markovChainLaw (Measure.dirac b) (userKernel q hq₀ hq₁) Sne :=
          measure_union_le S₀ Sne
      _ = markovChainLaw (Measure.dirac b) (userKernel q hq₀ hq₁) S₀ := by
          rw [hnull, add_zero]
  refine (le_antisymm hle (measure_mono hsub1)).trans ?_
  rw [markovChainLaw_zero_one]
  simp

private theorem userProcessLaw_pair (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℤ) (a b : Bool) :
    userProcessLaw q hq₀ hq₁ {w : ℤ → Bool | w (n - 1) = a ∧ w n = b} =
      stationaryUserLaw q hq₀ hq₁ {a} * userKernel q hq₀ hq₁ a {b} := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · let k : ℕ := (-n).toNat
    set E : Set (ℤ → Bool) := {w : ℤ → Bool | w (n - 1) = a ∧ w n = b}
    have hmeasE : MeasurableSet E := measurableSet_eval_pair (n - 1) n a b
    have hpre_stitch :
        stitchTraj ⁻¹' E =
          Set.univ ×ˢ {f : ℕ → Bool | f k = b ∧ f (k + 1) = a} := by
      ext ⟨fwd, bwd⟩
      simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and]
      have hnt1 : ¬ (1 ≤ n) := by omega
      have hnt2 : ¬ (0 ≤ n) := by omega
      have hidx1 : (1 - n).toNat = k + 1 := by omega
      have hidx2 : (-n).toNat = k := rfl
      simp [stitchTraj_def, hnt1, hnt2, hidx1, hidx2, and_comm]
    have hmeas_bwd : MeasurableSet {f : ℕ → Bool | f k = b ∧ f (k + 1) = a} :=
      measurableSet_eval_pair k (k + 1) b a
    rw [userProcessLaw_def, Measure.bind_apply hmeasE (Kernel.aemeasurable _)]
    have hker : ∀ x : Bool, twoSidedUserKernel q hq₀ hq₁ x E =
        (userKernel q hq₀ hq₁).markovChainKernel x
          {f : ℕ → Bool | f k = b ∧ f (k + 1) = a} := by
      intro x
      rw [twoSidedUserKernel_def, Kernel.map_apply _ measurable_stitchTraj,
        Measure.map_apply measurable_stitchTraj hmeasE, hpre_stitch,
        Kernel.prod_apply, Measure.prod_prod, measure_univ, one_mul]
    simp_rw [hker]
    rw [← Measure.bind_apply hmeas_bwd (Kernel.aemeasurable _),
      ← Measure.markovChainLaw_eq_comp,
      markovChainLaw_stationary_pair q hq₀ hq₁ k b a,
      stationaryUserLaw_mul_userKernel_comm]
  · set E : Set (ℤ → Bool) := {w : ℤ → Bool | w ((0 : ℤ) - 1) = a ∧ w 0 = b}
    have hmeasE : MeasurableSet E := measurableSet_eval_pair ((0 : ℤ) - 1) 0 a b
    have hpre_stitch :
        stitchTraj ⁻¹' E =
          {f : ℕ → Bool | f 0 = b} ×ˢ {f : ℕ → Bool | f 1 = a} := by
      ext ⟨fwd, bwd⟩
      simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_prod]
      simp [stitchTraj_def, and_comm]
    rw [userProcessLaw_def, Measure.bind_apply hmeasE (Kernel.aemeasurable _),
      lintegral_fintype, Fintype.sum_bool]
    have hker : ∀ x : Bool, twoSidedUserKernel q hq₀ hq₁ x E =
        Measure.dirac x {b} * userKernel q hq₀ hq₁ x {a} := by
      intro x
      rw [twoSidedUserKernel_def, Kernel.map_apply _ measurable_stitchTraj,
        Measure.map_apply measurable_stitchTraj hmeasE, hpre_stitch,
        Kernel.prod_apply, Measure.prod_prod, Kernel.markovChainKernel_apply]
      have h0 :
          markovChainLaw (Measure.dirac x) (userKernel q hq₀ hq₁)
            {f : ℕ → Bool | f 0 = b} = Measure.dirac x {b} := by
        have heq : {f : ℕ → Bool | f 0 = b} = (fun f : ℕ → Bool => f 0) ⁻¹' {b} := rfl
        rw [heq, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton b),
          markovChainLaw_map_eval_zero]
      rw [h0, markovChainLaw_dirac_eval_one]
    simp_rw [hker]
    have htf : Measure.dirac true ({false} : Set Bool) = 0 := by simp
    have hft : Measure.dirac false ({true} : Set Bool) = 0 := by simp
    have hff : Measure.dirac false ({false} : Set Bool) = 1 := by simp
    have htt : Measure.dirac true ({true} : Set Bool) = 1 := by simp
    cases b
    · rw [htf, hff, zero_mul, zero_mul, zero_add, one_mul, mul_comm]
      exact stationaryUserLaw_mul_userKernel_comm q hq₀ hq₁ false a
    · rw [hft, htt, zero_mul, zero_mul, add_zero, one_mul, mul_comm]
      exact stationaryUserLaw_mul_userKernel_comm q hq₀ hq₁ true a
  · let k : ℕ := (n - 1).toNat
    have hk1 : (k : ℤ) = n - 1 := by omega
    have hk2 : ((k + 1 : ℕ) : ℤ) = n := by omega
    have hset :
        {w : ℤ → Bool | w (n - 1) = a ∧ w n = b} =
          (fun (w : ℤ → Bool) (m : ℕ) => w m) ⁻¹'
            {f : ℕ → Bool | f k = a ∧ f (k + 1) = b} := by
      ext w
      simp [hk1, hk2]
    have hmeas : MeasurableSet {f : ℕ → Bool | f k = a ∧ f (k + 1) = b} :=
      measurableSet_eval_pair k (k + 1) a b
    rw [hset,
      ← Measure.map_apply (f := fun (w : ℤ → Bool) (m : ℕ) => w m)
        (Measurable.of_eval fun m => measurable_pi_apply (m : ℤ)) hmeas,
      userProcessLaw_map_nonneg, markovChainLaw_stationary_pair]

/-- For every integer `n`, the joint law of consecutive states `(w (n - 1), w n)` under
`userProcessLaw` equals `π(a) * K(a, b)`. -/
theorem userProcessLaw_real_pair (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℤ) (a b : Bool) :
    (userProcessLaw q hq₀ hq₁).real {w : ℤ → Bool | w (n - 1) = a ∧ w n = b} =
      (stationaryUserLaw q hq₀ hq₁).real {a} * (userKernel q hq₀ hq₁ a).real {b} := by
  rw [measureReal_def, userProcessLaw_pair, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def]

/-- For every integer `n`, the one-dimensional marginal of `userProcessLaw` at time `n` is the
stationary distribution `stationaryUserLaw`. -/
theorem userProcessLaw_real_eval_at (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℤ) (b : Bool) :
    (userProcessLaw q hq₀ hq₁).real {w : ℤ → Bool | w n = b} =
      (stationaryUserLaw q hq₀ hq₁).real {b} := by
  let E₀ : Set (ℤ → Bool) := {w : ℤ → Bool | w (n - 1) = false ∧ w n = b}
  let E₁ : Set (ℤ → Bool) := {w : ℤ → Bool | w (n - 1) = true ∧ w n = b}
  have hunion : {w : ℤ → Bool | w n = b} = E₀ ∪ E₁ := by
    ext w
    simp only [E₀, E₁, Set.mem_ofPred_eq, Set.mem_union]
    cases w (n - 1) <;> simp
  have hdisj : Disjoint E₀ E₁ := by
    rw [Set.disjoint_left]
    intro w hw0 hw1
    have : false = true := hw0.1.symm.trans hw1.1
    cases this
  have hmeas₁ : MeasurableSet E₁ := measurableSet_eval_pair (n - 1) n true b
  rw [hunion, measureReal_union hdisj hmeas₁, userProcessLaw_real_pair, userProcessLaw_real_pair]
  have hpos : 0 < 1 + q := by linarith
  cases b
  · simp only [stationaryUserLaw_real_false, stationaryUserLaw_real_true,
      userKernel_real_false_false, userKernel_real_true_false, mul_one]
    field_simp
    ring
  · simp only [stationaryUserLaw_real_false, stationaryUserLaw_real_true,
      userKernel_real_false_true, userKernel_real_true_true, mul_zero, add_zero]
    ring

private theorem cond_real_userProcessLaw_step (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℤ) (a b : Bool) :
    ((userProcessLaw q hq₀ hq₁)[|{w : ℤ → Bool | w (n - 1) = a}]).real
        {w : ℤ → Bool | w n = b} =
      (userKernel q hq₀ hq₁ a).real {b} := by
  let μ := userProcessLaw q hq₀ hq₁
  let A : Set (ℤ → Bool) := {w : ℤ → Bool | w (n - 1) = a}
  let B : Set (ℤ → Bool) := {w : ℤ → Bool | w n = b}
  have hA : MeasurableSet A := measurableSet_eval_eq (n - 1) a
  have hB : MeasurableSet B := measurableSet_eval_eq n b
  have hAB : A ∩ B = {w : ℤ → Bool | w (n - 1) = a ∧ w n = b} := by
    ext w
    simp [A, B]
  have hcond_eq : (μ[|A]).real B = (μ[|A]).real (A ∩ B) := by
    simp only [measureReal_def]
    congr 1
    rw [cond_apply hA, cond_apply hA, ← Set.inter_assoc, Set.inter_self]
  rw [hcond_eq, cond_real_of_subset (hA.inter hB) Set.inter_subset_left, hAB,
    userProcessLaw_real_pair, userProcessLaw_real_eval_at]
  have hpos : 0 < 1 + q := by linarith
  have ha_ne : (stationaryUserLaw q hq₀ hq₁).real {a} ≠ 0 := by
    cases a
    · simp only [stationaryUserLaw_real_false]
      positivity
    · simp only [stationaryUserLaw_real_true]
      positivity
  exact mul_div_cancel_left₀ _ ha_ne

/-- At every integer time `n`, the conditional transition probabilities of `userProcessLaw` given
the state at `n - 1` match the two-state Markov transition matrix (`p_{0,1} = q`,
`p_{0,0} = 1 - q`, `p_{1,0} = 1`, `p_{1,1} = 0`). -/
theorem userProcessLaw_transition_probs (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℤ) :
    ((userProcessLaw q hq₀ hq₁)[|{w : ℤ → Bool | w (n - 1) = false}]).real
        {w : ℤ → Bool | w n = true} = q ∧
      ((userProcessLaw q hq₀ hq₁)[|{w : ℤ → Bool | w (n - 1) = false}]).real
        {w : ℤ → Bool | w n = false} = 1 - q ∧
      ((userProcessLaw q hq₀ hq₁)[|{w : ℤ → Bool | w (n - 1) = true}]).real
        {w : ℤ → Bool | w n = false} = 1 ∧
      ((userProcessLaw q hq₀ hq₁)[|{w : ℤ → Bool | w (n - 1) = true}]).real
        {w : ℤ → Bool | w n = true} = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [cond_real_userProcessLaw_step]

/-- Probability that a stationary user remains in state `0` (`false`) throughout an integer
interval $[a, b]$ with $a \le b$: $\frac{1}{1+q} (1-q)^{b - a}$. -/
theorem userProcessLaw_real_all_false_Icc (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (a b : ℤ) (hab : a ≤ b) :
    (userProcessLaw q hq₀ hq₁).real {w : ℤ → Bool | ∀ t : ℤ, a ≤ t → t ≤ b → w t = false} =
      (1 / (1 + q)) * (1 - q) ^ (b - a).toNat := by
  have hpos : 0 < 1 + q := by linarith
  have hq1_nonneg : 0 ≤ 1 - q := by linarith
  rcases le_or_gt 0 a with ha0 | ha0
  · let F : Set (ℕ → Bool) := {f : ℕ → Bool | ∀ k : ℕ, a.toNat ≤ k → k ≤ b.toNat → f k = false}
    have hset :
        {w : ℤ → Bool | ∀ t : ℤ, a ≤ t → t ≤ b → w t = false} =
          (fun (w : ℤ → Bool) (n : ℕ) => w n) ⁻¹' F := by
      ext w
      simp only [F, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · intro h k hka hkb
        exact h k (by omega) (by omega)
      · intro h t hta htb
        have ht0 : 0 ≤ t := le_trans ha0 hta
        have hk := h t.toNat (by omega) (by omega)
        simpa [Int.toNat_of_nonneg ht0] using hk
    have hmeas : MeasurableSet F := by
      have heq : F = ⋂ k ∈ (Finset.Icc a.toNat b.toNat : Set ℕ),
          (fun f : ℕ → Bool => f k) ⁻¹' {false} := by
        ext f; simp [F]
      rw [heq]
      exact MeasurableSet.biInter (Finset.Icc a.toNat b.toNat).countable_toSet fun k _ =>
        (measurable_pi_apply k) (measurableSet_singleton false)
    rw [measureReal_def, hset,
      ← Measure.map_apply (f := fun (w : ℤ → Bool) (n : ℕ) => w n)
        (Measurable.of_eval fun n => measurable_pi_apply (n : ℤ)) hmeas,
      userProcessLaw_map_nonneg]
    dsimp only [F]
    rw [markovChainLaw_stationary_all_false_Icc q hq₀ hq₁ a.toNat b.toNat (by omega),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hq1_nonneg]
    congr 2
    omega
  · rcases lt_or_ge b 0 with hb0 | hb0
    · set E : Set (ℤ → Bool) := {w : ℤ → Bool | ∀ t : ℤ, a ≤ t → t ≤ b → w t = false}
      have hmeasE : MeasurableSet E := by
        have heq : E = ⋂ k ∈ (Finset.range ((b - a).toNat + 1) : Set ℕ),
            (fun w : ℤ → Bool => w (a + k)) ⁻¹' {false} := by
          ext w
          simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_coe, Finset.mem_range,
            Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · intro h k hk
            exact h (a + k) (by omega) (by omega)
          · intro h t hta htb
            have hk := h (t - a).toNat (by omega)
            have hadd : a + ((t - a).toNat : ℤ) = t := by omega
            rw [hadd] at hk
            exact hk
        rw [heq]
        exact MeasurableSet.biInter (Finset.range ((b - a).toNat + 1)).countable_toSet fun k _ =>
          (measurable_pi_apply (a + k)) (measurableSet_singleton false)
      have hpre_stitch :
          stitchTraj ⁻¹' E =
            Set.univ ×ˢ
              {f : ℕ → Bool | ∀ k : ℕ, (-b).toNat ≤ k → k ≤ (-a).toNat → f k = false} := by
        ext ⟨fwd, bwd⟩
        simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and]
        constructor
        · intro h k hkb hka
          have ht : (-k : ℤ) < 0 := by omega
          have hk := h (-k) (by omega) (by omega)
          rw [stitchTraj, ite_eq_right_iff.mpr (fun h0 => absurd h0 (not_le.mpr ht)),
            neg_neg, Int.toNat_natCast] at hk
          exact hk
        · intro h t hta htb
          have ht : ¬ (0 ≤ t) := by omega
          simpa [stitchTraj, ht] using h (-t).toNat (by omega) (by omega)
      have hmeas_bwd :
          MeasurableSet
            {f : ℕ → Bool | ∀ k : ℕ, (-b).toNat ≤ k → k ≤ (-a).toNat → f k = false} := by
        have heq :
            {f : ℕ → Bool | ∀ k : ℕ, (-b).toNat ≤ k → k ≤ (-a).toNat → f k = false} =
              ⋂ k ∈ (Finset.Icc (-b).toNat (-a).toNat : Set ℕ),
                (fun f : ℕ → Bool => f k) ⁻¹' {false} := by
          ext f; simp
        rw [heq]
        exact MeasurableSet.biInter
          (Finset.Icc (-b).toNat (-a).toNat).countable_toSet fun k _ =>
            (measurable_pi_apply k) (measurableSet_singleton false)
      rw [measureReal_def, userProcessLaw_def,
        Measure.bind_apply hmeasE (Kernel.aemeasurable _)]
      have hker : ∀ x : Bool, twoSidedUserKernel q hq₀ hq₁ x E =
          (userKernel q hq₀ hq₁).markovChainKernel x
            {f : ℕ → Bool | ∀ k : ℕ, (-b).toNat ≤ k → k ≤ (-a).toNat → f k = false} := by
        intro x
        rw [twoSidedUserKernel, Kernel.map_apply _ measurable_stitchTraj,
          Measure.map_apply measurable_stitchTraj hmeasE, hpre_stitch,
          Kernel.prod_apply, Measure.prod_prod, measure_univ, one_mul]
      simp_rw [hker]
      rw [← Measure.bind_apply hmeas_bwd (Kernel.aemeasurable _),
        ← Measure.markovChainLaw_eq_comp,
        markovChainLaw_stationary_all_false_Icc q hq₀ hq₁ (-b).toNat (-a).toNat (by omega),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hq1_nonneg]
      congr 2
      omega
    · set E : Set (ℤ → Bool) := {w : ℤ → Bool | ∀ t : ℤ, a ≤ t → t ≤ b → w t = false}
      have hmeasE : MeasurableSet E := by
        have heq : E = ⋂ k ∈ (Finset.range ((b - a).toNat + 1) : Set ℕ),
            (fun w : ℤ → Bool => w (a + k)) ⁻¹' {false} := by
          ext w
          simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_coe, Finset.mem_range,
            Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · intro h k hk
            exact h (a + k) (by omega) (by omega)
          · intro h t hta htb
            have hk := h (t - a).toNat (by omega)
            have hadd : a + ((t - a).toNat : ℤ) = t := by omega
            rw [hadd] at hk
            exact hk
        rw [heq]
        exact MeasurableSet.biInter (Finset.range ((b - a).toNat + 1)).countable_toSet fun k _ =>
          (measurable_pi_apply (a + k)) (measurableSet_singleton false)
      let Af : Set (ℕ → Bool) := {f : ℕ → Bool | ∀ k : ℕ, k ≤ b.toNat → f k = false}
      let Ab : Set (ℕ → Bool) := {f : ℕ → Bool | ∀ k : ℕ, 1 ≤ k → k ≤ (-a).toNat → f k = false}
      have hpre_stitch : stitchTraj ⁻¹' E = Af ×ˢ Ab := by
        ext ⟨fwd, bwd⟩
        simp only [Set.mem_preimage, E, Af, Ab, Set.mem_ofPred_eq, Set.mem_prod]
        constructor
        · intro h
          refine ⟨fun k hk => ?_, fun k hk1 hk2 => ?_⟩
          · simpa [stitchTraj] using h k (by omega) (by omega)
          · have ht : (-k : ℤ) < 0 := by omega
            have hk' := h (-k) (by omega) (by omega)
            rw [stitchTraj, ite_eq_right_iff.mpr (fun h0 => absurd h0 (not_le.mpr ht)),
              neg_neg, Int.toNat_natCast] at hk'
            exact hk'
        · rintro ⟨hf, hb⟩ t hta htb
          by_cases ht0 : 0 ≤ t
          · simpa [stitchTraj, ht0] using hf t.toNat (by omega)
          · have ht : t < 0 := not_le.mp ht0
            simpa [stitchTraj, ht0] using hb (-t).toNat (by omega) (by omega)
      rw [measureReal_def, userProcessLaw_def,
        Measure.bind_apply hmeasE (Kernel.aemeasurable _), lintegral_fintype, Fintype.sum_bool]
      have hker_true : twoSidedUserKernel q hq₀ hq₁ true E = 0 := by
        rw [twoSidedUserKernel, Kernel.map_apply _ measurable_stitchTraj,
          Measure.map_apply measurable_stitchTraj hmeasE, hpre_stitch,
          Kernel.prod_apply, Measure.prod_prod, Kernel.markovChainKernel_apply]
        have hzero : markovChainLaw (Measure.dirac true) (userKernel q hq₀ hq₁) Af = 0 := by
          refine measure_mono_null (t := (fun f : ℕ → Bool => f 0) ⁻¹' {false})
            (fun f hf => hf 0 (Nat.zero_le _)) ?_
          rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
            markovChainLaw_map_eval_zero]
          simp
        simp [hzero]
      have hker_false : twoSidedUserKernel q hq₀ hq₁ false E =
          ENNReal.ofReal (1 - q) ^ b.toNat * ENNReal.ofReal (1 - q) ^ (-a).toNat := by
        rw [twoSidedUserKernel, Kernel.map_apply _ measurable_stitchTraj,
          Measure.map_apply measurable_stitchTraj hmeasE, hpre_stitch,
          Kernel.prod_apply, Measure.prod_prod, Kernel.markovChainKernel_apply,
          markovChainLaw_dirac_false_all_false q hq₀ hq₁ b.toNat,
          markovChainLaw_dirac_false_pos_all_false q hq₀ hq₁ (-a).toNat]
      rw [hker_true, zero_mul, zero_add, hker_false, stationaryUserLaw_apply_false,
        ← pow_add, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hq1_nonneg,
        ← Int.toNat_add hb0 (by omega : 0 ≤ -a), mul_comm]
      congr 2

/-- Joint probability that a stationary user receives a new message at time $n = 0$ (`w 0 = true`)
and receives no new messages in slots $1, 2, \dots, i$: $\frac{q}{1+q} (1-q)^{i-1}$ for $i \ge 1$,
and $\frac{q}{1+q}$ for $i = 0$. -/
theorem userProcessLaw_real_zero_true_and_all_false (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (i : ℕ) :
    (userProcessLaw q hq₀ hq₁).real
      {w : ℤ → Bool | w 0 = true ∧ ∀ k : ℕ, 1 ≤ k → k ≤ i → w k = false} =
      (q / (1 + q)) * (if i = 0 then 1 else (1 - q) ^ (i - 1)) := by
  have hpos : 0 < 1 + q := by linarith
  have hq1_nonneg : 0 ≤ 1 - q := by linarith
  let B : Set (ℕ → Bool) := {f : ℕ → Bool | f 0 = true ∧ ∀ k : ℕ, 1 ≤ k → k ≤ i → f k = false}
  have hset :
      {w : ℤ → Bool | w 0 = true ∧ ∀ k : ℕ, 1 ≤ k → k ≤ i → w k = false} =
        (fun (w : ℤ → Bool) (n : ℕ) => w n) ⁻¹' B := by
    ext w; simp [B]
  have hmeasB : MeasurableSet B := by
    have heq : B = (fun f : ℕ → Bool => f 0) ⁻¹' {true} ∩
        ⋂ k ∈ (Finset.Icc 1 i : Set ℕ), (fun f : ℕ → Bool => f k) ⁻¹' {false} := by
      ext f; simp [B]
    rw [heq]
    exact ((measurable_pi_apply 0) (measurableSet_singleton true)).inter
      (MeasurableSet.biInter (Finset.Icc 1 i).countable_toSet fun k _ =>
        (measurable_pi_apply k) (measurableSet_singleton false))
  rw [measureReal_def, hset,
    ← Measure.map_apply (f := fun (w : ℤ → Bool) (n : ℕ) => w n)
      (Measurable.of_eval fun n => measurable_pi_apply (n : ℤ)) hmeasB,
    userProcessLaw_map_nonneg, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hmeasB (Kernel.aemeasurable _), lintegral_fintype, Fintype.sum_bool]
  have hfalse : (userKernel q hq₀ hq₁).markovChainKernel false B = 0 := by
    rw [Kernel.markovChainKernel_apply]
    refine measure_mono_null (t := (fun f : ℕ → Bool => f 0) ⁻¹' {true}) (fun f hf => hf.1) ?_
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      markovChainLaw_map_eval_zero]
    simp
  have htrue : (userKernel q hq₀ hq₁).markovChainKernel true B =
      if i = 0 then 1 else ENNReal.ofReal (1 - q) ^ (i - 1) := by
    rw [Kernel.markovChainKernel_apply]
    exact markovChainLaw_dirac_true_zero_and_all_false q hq₀ hq₁ i
  rw [hfalse, zero_mul, add_zero, htrue, stationaryUserLaw_apply_true, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi, ENNReal.toReal_pow, ENNReal.toReal_ofReal hq1_nonneg, mul_comm]

/-- Single-slot channel noise probability mass function (`true` = message not corrupted by noise,
probability $1 - \varepsilon$; `false` = corrupted by noise, probability $\varepsilon$). -/
def noiseSlotPMF (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool => if b then ENNReal.ofReal (1 - ε) else ENNReal.ofReal ε)
    (by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (by linarith) hε₀]
      norm_num)

/-- Defining equation of `noiseSlotPMF`. -/
theorem noiseSlotPMF_def (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    noiseSlotPMF ε hε₀ hε₁ =
      PMF.ofFintype
        (fun b : Bool => if b then ENNReal.ofReal (1 - ε) else ENNReal.ofReal ε)
        (by
          simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
          rw [← ENNReal.ofReal_add (by linarith) hε₀]
          norm_num) := by rfl

/-- Single-slot channel noise probability measure on `Bool`. -/
def noiseSlotLaw (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) : Measure Bool :=
  (noiseSlotPMF ε hε₀ hε₁).toMeasure

/-- Defining equation of `noiseSlotLaw`. -/
theorem noiseSlotLaw_def (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    noiseSlotLaw ε hε₀ hε₁ = (noiseSlotPMF ε hε₀ hε₁).toMeasure := by rfl

instance instIsProbabilityMeasureNoiseSlotLaw (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    IsProbabilityMeasure (noiseSlotLaw ε hε₀ hε₁) := by
  rw [noiseSlotLaw_def]
  infer_instance

@[simp]
theorem noiseSlotLaw_apply_true (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    noiseSlotLaw ε hε₀ hε₁ {true} = ENNReal.ofReal (1 - ε) := by
  rw [noiseSlotLaw_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [noiseSlotPMF]

@[simp]
theorem noiseSlotLaw_apply_false (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    noiseSlotLaw ε hε₀ hε₁ {false} = ENNReal.ofReal ε := by
  rw [noiseSlotLaw_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [noiseSlotPMF]

@[simp]
theorem noiseSlotLaw_real_true (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (noiseSlotLaw ε hε₀ hε₁).real {true} = 1 - ε := by
  simp [Measure.real, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - ε)]

@[simp]
theorem noiseSlotLaw_real_false (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (noiseSlotLaw ε hε₀ hε₁).real {false} = ε := by
  simp [Measure.real, ENNReal.toReal_ofReal hε₀]

/-- Independent slot-noise process measure on `ℕ → Bool`. -/
def noiseProcessLaw (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => noiseSlotLaw ε hε₀ hε₁)

/-- Defining equation of `noiseProcessLaw`. -/
theorem noiseProcessLaw_def (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    noiseProcessLaw ε hε₀ hε₁ = Measure.infinitePi (fun _ : ℕ => noiseSlotLaw ε hε₀ hε₁) := by rfl

instance instIsProbabilityMeasureNoiseProcessLaw (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    IsProbabilityMeasure (noiseProcessLaw ε hε₀ hε₁) := by
  rw [noiseProcessLaw_def]
  infer_instance

/-- On any finite set `S : Finset ℕ` of time slots, the probability that none of the slots in `S`
are corrupted by noise is `(1 - ε) ^ S.card`. -/
theorem noiseProcessLaw_real_all_true (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (S : Finset ℕ) :
    (noiseProcessLaw ε hε₀ hε₁).real {z : ℕ → Bool | ∀ n ∈ S, z n = true} =
      (1 - ε) ^ S.card := by
  have hset : {z : ℕ → Bool | ∀ n ∈ S, z n = true} = (S : Set ℕ).pi (fun _ => {true}) := by
    ext z; simp
  rw [measureReal_def, hset, noiseProcessLaw_def,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton true)]
  simp [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - ε)]

/-- Sample space of the finite-user random access network with `N` users:
the first coordinate gives the two-sided state trajectories `(T_n^{(j)})_{n ∈ ℤ}` for
`j ∈ Fin N`, and the second coordinate gives the slot-noise indicators `(Z_n)_{n ∈ ℕ}`. -/
abbrev FiniteNetworkSample (N : ℕ) : Type :=
  (Fin N → (ℤ → Bool)) × (ℕ → Bool)

/-- Joint probability measure of `N` independent stationary users with message arrival probability
`q ∈ (0, 1)` and independent slot noise with corruption probability `ε ∈ [0, 1)`. -/
def networkMeasure (N : ℕ) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) : Measure (FiniteNetworkSample N) :=
  (Measure.pi (fun _ : Fin N => userProcessLaw q hq₀ hq₁)).prod (noiseProcessLaw ε hε₀ hε₁)

/-- Defining equation of `networkMeasure`. -/
theorem networkMeasure_def (N : ℕ) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    networkMeasure N q hq₀ hq₁ ε hε₀ hε₁ =
      (Measure.pi (fun _ : Fin N => userProcessLaw q hq₀ hq₁)).prod
        (noiseProcessLaw ε hε₀ hε₁) := by rfl

instance instIsProbabilityMeasureNetworkMeasure (N : ℕ) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    IsProbabilityMeasure (networkMeasure N q hq₀ hq₁ ε hε₀ hε₁) := by
  rw [networkMeasure_def]
  infer_instance

/-- Predicate indicating that a user with trajectory `T : ℤ → Bool` transmits in time slot `n`
under a `K`-retransmission protocol: `T m = true` for some `m ∈ [n - K, n]`. -/
def userTransmits (K : ℕ) (T : ℤ → Bool) (n : ℤ) : Prop :=
  ∃ m : ℤ, n - K ≤ m ∧ m ≤ n ∧ T m = true

/-- Defining equation of `userTransmits`. -/
theorem userTransmits_def (K : ℕ) (T : ℤ → Bool) (n : ℤ) :
    userTransmits K T n ↔ ∃ m : ℤ, n - K ≤ m ∧ m ≤ n ∧ T m = true := Iff.rfl

@[simp]
theorem not_userTransmits_iff (K : ℕ) (T : ℤ → Bool) (n : ℤ) :
    ¬ userTransmits K T n ↔ ∀ m : ℤ, n - K ≤ m → m ≤ n → T m = false := by
  simp [userTransmits_def]

theorem measurableSet_userTransmits (K : ℕ) (n : ℤ) :
    MeasurableSet {T : ℤ → Bool | userTransmits K T n} := by
  have heq : {T : ℤ → Bool | userTransmits K T n} =
      ⋃ k ∈ (Finset.range (K + 1) : Set ℕ),
        (fun T : ℤ → Bool => T (n - K + (k : ℤ))) ⁻¹' {true} := by
    ext T
    simp only [Set.mem_ofPred_eq, userTransmits_def, Set.mem_iUnion, Finset.mem_coe,
      Finset.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨m, h1, h2, hm⟩
      refine ⟨(m - (n - K)).toNat, by omega, ?_⟩
      have hadd : n - (K : ℤ) + ((m - (n - K)).toNat : ℤ) = m := by omega
      rw [hadd]
      exact hm
    · rintro ⟨k, hk, hm⟩
      exact ⟨n - K + (k : ℤ), by omega, by omega, hm⟩
  rw [heq]
  exact MeasurableSet.biUnion (Finset.range (K + 1)).countable_toSet fun k _ => by
    have hmeas : Measurable (fun T : ℤ → Bool => T (n - (K : ℤ) + (k : ℤ))) :=
      measurable_pi_apply _
    exact hmeas (measurableSet_singleton true)

/-- Event $F_n$: a successful (collision-free) transmission occurs in time slot `n`, meaning
that a unique user transmits in slot `n`. -/
def slotSuccess (N K : ℕ) (n : ℤ) : Set (FiniteNetworkSample N) :=
  {ω | ∃! j : Fin N, userTransmits K (ω.1 j) n}

/-- Defining equation of `slotSuccess`. -/
theorem slotSuccess_def (N K : ℕ) (n : ℤ) :
    slotSuccess N K n = {ω | ∃! j : Fin N, userTransmits K (ω.1 j) n} := by rfl

theorem measurableSet_slotSuccess (N K : ℕ) (n : ℤ) :
    MeasurableSet (slotSuccess N K n) := by
  have heq : slotSuccess N K n =
      ⋃ j : Fin N, ((fun ω : FiniteNetworkSample N => ω.1 j) ⁻¹'
        {T : ℤ → Bool | userTransmits K T n} ∩
        ⋂ (j' : Fin N) (_ : j' ≠ j),
          ((fun ω : FiniteNetworkSample N => ω.1 j') ⁻¹'
            {T : ℤ → Bool | userTransmits K T n})ᶜ) := by
    ext ω
    simp only [slotSuccess_def, Set.mem_ofPred_eq, ExistsUnique, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
    constructor
    · rintro ⟨j, hj, huniq⟩
      exact ⟨j, hj, fun j' hne hj' => hne (huniq j' hj')⟩
    · rintro ⟨j, hj, hother⟩
      refine ⟨j, hj, fun j' hj' => ?_⟩
      by_contra hne
      exact hother j' hne hj'
  rw [heq]
  refine MeasurableSet.iUnion fun j => ?_
  refine ((measurableSet_userTransmits K n).preimage
    ((measurable_pi_apply j).comp measurable_fst)).inter ?_
  refine MeasurableSet.iInter fun j' => MeasurableSet.iInter fun _ => ?_
  exact ((measurableSet_userTransmits K n).preimage
    ((measurable_pi_apply j').comp measurable_fst)).compl

/-- Event $D_n$: a message is delivered to the base station in slot `n : ℕ`, meaning that a
successful transmission occurs in slot `n` and the slot is not corrupted by noise. -/
def slotDelivered (N K : ℕ) (n : ℕ) : Set (FiniteNetworkSample N) :=
  slotSuccess N K n ∩ {ω | ω.2 n = true}

/-- Defining equation of `slotDelivered`. -/
theorem slotDelivered_def (N K : ℕ) (n : ℕ) :
    slotDelivered N K n = slotSuccess N K n ∩ {ω | ω.2 n = true} := by rfl

theorem measurableSet_slotDelivered (N K : ℕ) (n : ℕ) :
    MeasurableSet (slotDelivered N K n) := by
  rw [slotDelivered_def]
  refine (measurableSet_slotSuccess N K n).inter ?_
  have hmeas : Measurable (fun ω : FiniteNetworkSample N => ω.2 n) :=
    (measurable_pi_apply n).comp measurable_snd
  exact hmeas (measurableSet_singleton true)

/-- For any slot `n : ℕ`, if `F_n` has positive probability, then Eq. `\eqref{eps}` holds:
$\mathbf{P}(D_n \mid F_n) = 1 - \varepsilon$. -/
theorem cond_real_slotDelivered_given_slotSuccess (N K n : ℕ) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hpos : 0 < (networkMeasure N q hq₀ hq₁ ε hε₀ hε₁).real (slotSuccess N K n)) :
    ((networkMeasure N q hq₀ hq₁ ε hε₀ hε₁)[|slotSuccess N K n]).real (slotDelivered N K n) =
      1 - ε := by
  let μ := networkMeasure N q hq₀ hq₁ ε hε₀ hε₁
  have hsub : slotDelivered N K n ⊆ slotSuccess N K n := by
    rw [slotDelivered_def]; exact Set.inter_subset_left
  rw [cond_real_of_subset (measurableSet_slotDelivered N K n) hsub]
  let A : Set (Fin N → (ℤ → Bool)) := {T | ∃! j : Fin N, userTransmits K (T j) n}
  have hF : slotSuccess N K n = A ×ˢ Set.univ := by ext ⟨T, z⟩; simp [A, slotSuccess_def]
  have hD : slotDelivered N K n = A ×ˢ {z : ℕ → Bool | z n = true} := by
    ext ⟨T, z⟩; simp [A, slotDelivered_def, slotSuccess_def]
  have hμF : μ.real (slotSuccess N K n) =
      (Measure.pi (fun _ : Fin N => userProcessLaw q hq₀ hq₁)).real A := by
    dsimp only [μ]
    rw [measureReal_def, hF, networkMeasure_def, Measure.prod_prod, measure_univ, mul_one,
      ← measureReal_def]
  have hμD : μ.real (slotDelivered N K n) =
      (Measure.pi (fun _ : Fin N => userProcessLaw q hq₀ hq₁)).real A * (1 - ε) := by
    have h1 : {z : ℕ → Bool | z n = true} =
        {z : ℕ → Bool | ∀ k ∈ ({n} : Finset ℕ), z k = true} := by
      ext z; simp
    dsimp only [μ]
    rw [measureReal_def, hD, networkMeasure_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, h1, noiseProcessLaw_real_all_true ε hε₀ hε₁ {n}]
    simp
  rw [hμD, hμF]
  rw [hμF] at hpos
  exact mul_div_cancel_left₀ (1 - ε) hpos.ne'

/-- Conditional independence of noise events across distinct time slots (Eq. `(2)`): for any
`m : ℕ` and strictly increasing times `l_0 < l_1 < \dots < l_m`,
$\mathbf{P}(D_{l_0} \cdots D_{l_m} \mid F_{l_0} \cdots F_{l_m}) = (1 - \varepsilon)^{m+1}$. -/
theorem cond_real_iInter_slotDelivered_given_slotSuccess (N K m : ℕ) (l : Fin (m + 1) → ℕ)
    (hl : StrictMono l) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hpos : 0 < (networkMeasure N q hq₀ hq₁ ε hε₀ hε₁).real
      (⋂ s : Fin (m + 1), slotSuccess N K (l s))) :
    ((networkMeasure N q hq₀ hq₁ ε hε₀ hε₁)[|⋂ s : Fin (m + 1), slotSuccess N K (l s)]).real
      (⋂ s : Fin (m + 1), slotDelivered N K (l s)) = (1 - ε) ^ (m + 1) := by
  let μ := networkMeasure N q hq₀ hq₁ ε hε₀ hε₁
  let Fset := ⋂ s : Fin (m + 1), slotSuccess N K (l s)
  let Dset := ⋂ s : Fin (m + 1), slotDelivered N K (l s)
  have hmeasF : MeasurableSet Fset :=
    MeasurableSet.iInter fun s => measurableSet_slotSuccess N K (l s)
  have hmeasD : MeasurableSet Dset :=
    MeasurableSet.iInter fun s => measurableSet_slotDelivered N K (l s)
  have hsub : Dset ⊆ Fset :=
    Set.iInter_mono fun s => by rw [slotDelivered_def]; exact Set.inter_subset_left
  rw [cond_real_of_subset hmeasD hsub]
  let A : Set (Fin N → (ℤ → Bool)) :=
    {T | ∀ s : Fin (m + 1), ∃! j : Fin N, userTransmits K (T j) (l s)}
  let S : Finset ℕ := Finset.univ.image l
  have hcard : S.card = m + 1 := by
    rw [Finset.card_image_of_injective _ hl.injective, Finset.card_univ, Fintype.card_fin]
  have hF : Fset = A ×ˢ Set.univ := by
    ext ⟨T, z⟩; simp [Fset, A, slotSuccess_def]
  have hD : Dset = A ×ˢ {z : ℕ → Bool | ∀ n ∈ S, z n = true} := by
    ext ⟨T, z⟩
    simp only [Dset, S, A, slotDelivered_def, slotSuccess_def, Set.mem_iInter,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Finset.mem_image, Finset.mem_univ,
      true_and, forall_exists_index, forall_apply_eq_imp_iff]
    exact ⟨fun h => ⟨fun s => (h s).1, fun s => (h s).2⟩, fun ⟨h1, h2⟩ s => ⟨h1 s, h2 s⟩⟩
  have hμF : μ.real Fset =
      (Measure.pi (fun _ : Fin N => userProcessLaw q hq₀ hq₁)).real A := by
    dsimp only [μ]
    rw [measureReal_def, hF, networkMeasure_def, Measure.prod_prod, measure_univ, mul_one,
      ← measureReal_def]
  have hμD : μ.real Dset =
      (Measure.pi (fun _ : Fin N => userProcessLaw q hq₀ hq₁)).real A * (1 - ε) ^ (m + 1) := by
    dsimp only [μ]
    rw [measureReal_def, hD, networkMeasure_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, noiseProcessLaw_real_all_true ε hε₀ hε₁ S, hcard]
  rw [hμD, hμF]
  rw [hμF] at hpos
  exact mul_div_cancel_left₀ ((1 - ε) ^ (m + 1)) hpos.ne'

/-- Probability of a product rectangle across the `N` independent stationary users and the
independent slot-noise process. -/
theorem networkMeasure_real_pi_prod (N : ℕ) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (E : Fin N → Set (ℤ → Bool)) (G : Set (ℕ → Bool)) :
    (networkMeasure N q hq₀ hq₁ ε hε₀ hε₁).real
      {ω : FiniteNetworkSample N | (∀ j : Fin N, ω.1 j ∈ E j) ∧ ω.2 ∈ G} =
      (∏ j : Fin N, (userProcessLaw q hq₀ hq₁).real (E j)) *
        (noiseProcessLaw ε hε₀ hε₁).real G := by
  have hset :
      {ω : FiniteNetworkSample N | (∀ j : Fin N, ω.1 j ∈ E j) ∧ ω.2 ∈ G} =
        (Set.univ.pi E) ×ˢ G := by
    ext ⟨T, z⟩
    simp
  rw [measureReal_def, hset, networkMeasure_def, Measure.prod_prod, Measure.pi_pi,
    ENNReal.toReal_mul, ENNReal.toReal_prod]
  rfl

/-- For every `N ≥ 1`, `K ≥ 0`, and slot `n : ℤ`, the single-slot collision-free transmission
event `F_n` has strictly positive probability. -/
theorem networkMeasure_real_slotSuccess_pos (N K : ℕ) (hN : 1 ≤ N) (n : ℤ)
    (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    0 < (networkMeasure N q hq₀ hq₁ ε hε₀ hε₁).real (slotSuccess N K n) := by
  let j₀ : Fin N := ⟨0, hN⟩
  let E : Fin N → Set (ℤ → Bool) := fun j =>
    if j = j₀ then {T : ℤ → Bool | T n = true}
    else {T : ℤ → Bool | ∀ m : ℤ, n - K ≤ m → m ≤ n → T m = false}
  let Cyl : Set (FiniteNetworkSample N) :=
    {ω : FiniteNetworkSample N | (∀ j : Fin N, ω.1 j ∈ E j) ∧ ω.2 ∈ Set.univ}
  have hsub : Cyl ⊆ slotSuccess N K n := by
    rintro ω ⟨hE, -⟩
    rw [slotSuccess_def]
    refine ⟨j₀, ?_, ?_⟩
    · have hj₀ : ω.1 j₀ n = true := by simpa [E] using hE j₀
      exact ⟨n, by omega, le_rfl, hj₀⟩
    · intro j hj
      by_contra hne
      have hfalse : ∀ m : ℤ, n - K ≤ m → m ≤ n → ω.1 j m = false := by
        simpa [E, hne] using hE j
      exact (not_userTransmits_iff K (ω.1 j) n).mpr hfalse hj
  have hpos_all : ∀ j : Fin N, 0 < (userProcessLaw q hq₀ hq₁).real (E j) := by
    intro j
    have h1q : 0 < 1 + q := by linarith
    have hq1 : 0 < 1 - q := by linarith
    by_cases hj : j = j₀
    · simp only [E, hj, ↓reduceIte, userProcessLaw_real_eval_at, stationaryUserLaw_real_true]
      positivity
    · simp only [E, hj, ↓reduceIte]
      rw [userProcessLaw_real_all_false_Icc q hq₀ hq₁ (n - K) n (by omega)]
      positivity
  have hcyl : 0 < (networkMeasure N q hq₀ hq₁ ε hε₀ hε₁).real Cyl := by
    rw [networkMeasure_real_pi_prod, probReal_univ, mul_one]
    exact Finset.prod_pos fun j _ => hpos_all j
  exact lt_of_lt_of_le hcyl (measureReal_mono hsub)

/-- Swap two users `j₀, j : Fin N` in a finite-network sample. -/
def swapUser {N : ℕ} (j₀ j : Fin N) (ω : FiniteNetworkSample N) : FiniteNetworkSample N :=
  (fun i => ω.1 (Equiv.swap j₀ j i), ω.2)

/-- Defining equation of `swapUser`. -/
theorem swapUser_def {N : ℕ} (j₀ j : Fin N) (ω : FiniteNetworkSample N) :
    swapUser j₀ j ω = (fun i => ω.1 (Equiv.swap j₀ j i), ω.2) := by rfl

/-- Swapping two users preserves the joint finite-network probability measure. -/
theorem measurePreserving_swapUser (N : ℕ) (j₀ j : Fin N) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    MeasurePreserving (swapUser j₀ j)
      (networkMeasure N q hq₀ hq₁ ε hε₀ hε₁)
      (networkMeasure N q hq₀ hq₁ ε hε₀ hε₁) := by
  let perm : (Fin N → (ℤ → Bool)) → (Fin N → (ℤ → Bool)) :=
    fun T i => T (Equiv.swap j₀ j i)
  have hperm_meas : Measurable perm :=
    Measurable.of_eval fun i => measurable_pi_apply (Equiv.swap j₀ j i)
  have hpi :
      (Measure.pi (fun _ : Fin N => userProcessLaw q hq₀ hq₁)).map perm =
        Measure.pi (fun _ : Fin N => userProcessLaw q hq₀ hq₁) := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    have hpre : perm ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun i => s (Equiv.swap j₀ j i)) := by
      ext T
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, perm]
      exact ⟨fun h i => by simpa using h (Equiv.swap j₀ j i),
        fun h i => by simpa using h (Equiv.swap j₀ j i)⟩
    rw [Measure.map_apply hperm_meas (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
    exact Equiv.prod_comp (Equiv.swap j₀ j) (fun i => userProcessLaw q hq₀ hq₁ (s i))
  have hswap_eq : swapUser j₀ j = Prod.map perm id := by
    funext ⟨T, z⟩
    rfl
  rw [networkMeasure_def, hswap_eq]
  exact MeasurePreserving.prod ⟨hperm_meas, hpi⟩ (MeasurePreserving.id _)

end Papers.arxiv_2507_12368

