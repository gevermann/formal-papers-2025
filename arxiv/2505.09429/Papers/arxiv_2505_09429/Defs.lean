module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Oscar Morales-Ponce, "Linear
   Search with Probabilistic Detection and Variable Speeds", arXiv:2505.09429,
   https://arxiv.org/abs/2505.09429. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Linear Search with Probabilistic Detection and Variable Speeds: Core Models

Core operational models for arXiv:2505.09429 (*Linear Search with Probabilistic Detection and
Variable Speeds*, Jared Coleman and Oscar Morales-Ponce).

An agent starts at the origin `0` on the real line `ℝ` and searches for a stationary target at an
unknown position `y ∈ ℝ` (at unit minimum distance `1 ≤ |y|`). The agent can move at fast speed
`1` (detecting a target upon passing through its location independently with probability
`p ∈ [0, 1]`) or at slow speed `v ∈ (0, 1]` (detecting a target with certainty upon passing it).

## Main definitions

- `SpeedMode`: movement mode (`.fast` or `.slow`).
- `SearchLeg`: a single directed linear-motion segment between `start` and `finish` in a fixed
  `SpeedMode`.
- `SearchSchedule`: a continuous sequence of search legs starting from `0`.
- `passesLeg`, `legSpeed`, `legDuration`, `legStartTime`, `hitTime`, `legDetectProb`,
  `survivalBefore`, `detectProbAt`, `expectedDetectionTime`, `expectedCompetitiveRatio`:
  unified probabilistic execution semantics for any `SearchSchedule`.
- `VariableSpeedTrajectory`: general continuous-time deterministic search trajectory for the
  `p = 0` model, parameterized by a measurable velocity profile `vel : ℝ → ℝ` bounded by `1`
  everywhere and by `v` on a measurable slow-mode time set `slowTimes ⊆ [0, ∞)`.

## Main results

- `sum_detectProbAt_range`: the cumulative detection probability over the first `n` legs telescopes
  to `1 - survivalBefore p S y n`.
- `expectedDetectionTime_eq_sum_of_slow`: if a slow leg passes `y`, detection terminates by that
  leg and the infinite expectation collapses to a finite sum.
- `hasSum_detectProbAt_of_slow`: total detection probability equals `1` whenever some slow leg
  passes `y`.
-/

namespace Papers.arxiv_2505_09429

open MeasureTheory

public section

/-- Movement mode of the searching agent: fast (speed `1`, probabilistic detection `p`) or slow
(speed `v`, guaranteed detection). -/
public inductive SpeedMode : Type where
  /-- Fast transit mode at speed `1`, detecting with probability `p`. -/
  | fast
  /-- Slow search mode at speed `v`, detecting with probability `1`. -/
  | slow
  deriving DecidableEq, Repr

/-- A single directed linear-motion leg from `start` to `finish` executed in `mode`. -/
@[ext]
public structure SearchLeg : Type where
  /-- Starting coordinate of the leg on `ℝ`. -/
  start : ℝ
  /-- Ending coordinate of the leg on `ℝ`. -/
  finish : ℝ
  /-- Movement mode during this leg. -/
  mode : SpeedMode

/-- A continuous deterministic search schedule consisting of countably many consecutive linear
legs starting at the origin `0`. -/
@[ext]
public structure SearchSchedule : Type where
  /-- The `k`-th motion leg of the schedule. -/
  leg : ℕ → SearchLeg
  /-- The agent starts at the origin `0`. -/
  start_zero : (leg 0).start = 0
  /-- Each leg starts where the previous leg finished. -/
  continuous_leg : ∀ k : ℕ, (leg (k + 1)).start = (leg k).finish

/-- Movement speed associated with `mode` when the slow speed is `v`. -/
public def legSpeed (v : ℝ) : SpeedMode → ℝ
  | .fast => 1
  | .slow => v

/-- Speed in fast mode is `1`. -/
@[simp]
public theorem legSpeed_fast (v : ℝ) : legSpeed v .fast = 1 := by rfl

/-- Speed in slow mode is `v`. -/
@[simp]
public theorem legSpeed_slow (v : ℝ) : legSpeed v .slow = v := by rfl

/-- Positivity of `legSpeed` when `0 < v`. -/
public theorem legSpeed_pos {v : ℝ} (hv : 0 < v) (m : SpeedMode) : 0 < legSpeed v m := by
  cases m <;> simp [hv]

/-- Travel duration of a single `SearchLeg` at slow speed `v`. -/
public noncomputable def legDuration (v : ℝ) (ℓ : SearchLeg) : ℝ :=
  |ℓ.finish - ℓ.start| / legSpeed v ℓ.mode

/-- Characterization of `legDuration` as Euclidean leg length divided by `legSpeed`. -/
public theorem legDuration_eq_abs_div (v : ℝ) (ℓ : SearchLeg) :
    legDuration v ℓ = |ℓ.finish - ℓ.start| / legSpeed v ℓ.mode := by rfl

/-- Duration of a fast leg is the Euclidean distance `|ℓ.finish - ℓ.start|`. -/
@[simp]
public theorem legDuration_fast (v a b : ℝ) :
    legDuration v ⟨a, b, .fast⟩ = |b - a| := by
  simp [legDuration]

/-- Duration of a slow leg is `|ℓ.finish - ℓ.start| / v`. -/
@[simp]
public theorem legDuration_slow (v a b : ℝ) :
    legDuration v ⟨a, b, .slow⟩ = |b - a| / v := by
  simp [legDuration]

/-- Every leg has nonnegative duration when `0 < v`. -/
public theorem legDuration_nonneg {v : ℝ} (hv : 0 < v) (ℓ : SearchLeg) :
    0 ≤ legDuration v ℓ :=
  div_nonneg (abs_nonneg _) (le_of_lt (legSpeed_pos hv ℓ.mode))

/-- Cumulative elapsed time before leg `k` begins. -/
public noncomputable def legStartTime (v : ℝ) (S : SearchSchedule) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, legDuration v (S.leg j)

/-- Leg `0` starts at time `0`. -/
@[simp]
public theorem legStartTime_zero (v : ℝ) (S : SearchSchedule) :
    legStartTime v S 0 = 0 := by
  simp [legStartTime]

/-- Step relation for `legStartTime`. -/
public theorem legStartTime_succ (v : ℝ) (S : SearchSchedule) (k : ℕ) :
    legStartTime v S (k + 1) = legStartTime v S k + legDuration v (S.leg k) := by
  simp [legStartTime, Finset.sum_range_succ]

/-- `legStartTime` is nonnegative for all `k` when `0 < v`. -/
public theorem legStartTime_nonneg {v : ℝ} (hv : 0 < v) (S : SearchSchedule) (k : ℕ) :
    0 ≤ legStartTime v S k :=
  Finset.sum_nonneg fun j _ ↦ legDuration_nonneg hv (S.leg j)

/-- `legStartTime` is monotone in the leg index when `0 < v`. -/
public theorem legStartTime_mono {v : ℝ} (hv : 0 < v) (S : SearchSchedule) :
    Monotone (legStartTime v S) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [legStartTime_succ]
  linarith [legDuration_nonneg hv (S.leg k)]

/-- Predicate asserting that leg `ℓ` passes through point `y`, using the half-open convention
`(start, finish]` (or `[finish, start)` when moving left) so consecutive legs do not double-count
junction points and zero-length legs pass no points. -/
public def passesLeg (ℓ : SearchLeg) (y : ℝ) : Prop :=
  (ℓ.start < y ∧ y ≤ ℓ.finish) ∨ (ℓ.finish ≤ y ∧ y < ℓ.start)

/-- Characterization of `passesLeg` in terms of endpoint inequalities. -/
public theorem passesLeg_iff (ℓ : SearchLeg) (y : ℝ) :
    passesLeg ℓ y ↔ (ℓ.start < y ∧ y ≤ ℓ.finish) ∨ (ℓ.finish ≤ y ∧ y < ℓ.start) := by rfl

/-- A rightward leg passes `y` iff `y ∈ (start, finish]`. -/
public theorem passesLeg_of_le {ℓ : SearchLeg} {y : ℝ} (h : ℓ.start ≤ ℓ.finish) :
    passesLeg ℓ y ↔ ℓ.start < y ∧ y ≤ ℓ.finish := by
  unfold passesLeg
  constructor
  · rintro (h1 | ⟨h2, h3⟩)
    · exact h1
    · linarith
  · exact Or.inl

/-- A leftward leg passes `y` iff `y ∈ [finish, start)`. -/
public theorem passesLeg_of_ge {ℓ : SearchLeg} {y : ℝ} (h : ℓ.finish ≤ ℓ.start) :
    passesLeg ℓ y ↔ ℓ.finish ≤ y ∧ y < ℓ.start := by
  unfold passesLeg
  constructor
  · rintro (⟨h1, h2⟩ | h3)
    · linarith
    · exact h3
  · exact Or.inr

/-- A zero-length leg passes no point. -/
@[simp]
public theorem not_passesLeg_self (a : ℝ) (m : SpeedMode) (y : ℝ) :
    ¬ passesLeg ⟨a, a, m⟩ y := by
  rw [passesLeg_of_le le_rfl]
  rintro ⟨h1, h2⟩
  linarith

/-- Elapsed time at which the agent reaches `y` during leg `k`. -/
public noncomputable def hitTime (v : ℝ) (S : SearchSchedule) (y : ℝ) (k : ℕ) : ℝ :=
  legStartTime v S k + |y - (S.leg k).start| / legSpeed v (S.leg k).mode

/-- Decomposition of `hitTime` into `legStartTime` plus travel time along leg `k`. -/
public theorem hitTime_eq_add_div (v : ℝ) (S : SearchSchedule) (y : ℝ) (k : ℕ) :
    hitTime v S y k = legStartTime v S k + |y - (S.leg k).start| / legSpeed v (S.leg k).mode := by
  rfl

/-- `hitTime` is at least `legStartTime` when `0 < v`. -/
public theorem legStartTime_le_hitTime {v : ℝ} (hv : 0 < v) (S : SearchSchedule) (y : ℝ) (k : ℕ) :
    legStartTime v S k ≤ hitTime v S y k := by
  rw [hitTime_eq_add_div]
  have hnonneg := div_nonneg (abs_nonneg (y - (S.leg k).start))
    (le_of_lt (legSpeed_pos hv (S.leg k).mode))
  linarith

/-- `hitTime` is nonnegative when `0 < v`. -/
public theorem hitTime_nonneg {v : ℝ} (hv : 0 < v) (S : SearchSchedule) (y : ℝ) (k : ℕ) :
    0 ≤ hitTime v S y k :=
  add_nonneg (legStartTime_nonneg hv S k) (div_nonneg (abs_nonneg _) (le_of_lt (legSpeed_pos hv _)))

/-- `hitTime` lies between `legStartTime v S k` and `legStartTime v S (k + 1)` whenever leg `k`
passes `y`. -/
public theorem hitTime_le_legStartTime_succ {v : ℝ} (hv : 0 < v) {S : SearchSchedule} {y : ℝ}
    {k : ℕ} (hp : passesLeg (S.leg k) y) :
    hitTime v S y k ≤ legStartTime v S (k + 1) := by
  rw [hitTime, legStartTime_succ, legDuration]
  have hspeed : 0 < legSpeed v (S.leg k).mode := legSpeed_pos hv _
  have habs : |y - (S.leg k).start| ≤ |(S.leg k).finish - (S.leg k).start| := by
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos (sub_pos.mpr h1), abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg (sub_neg.mpr h2), abs_of_neg (by linarith)]
      linarith
  exact add_le_add_right (div_le_div_of_nonneg_right habs (le_of_lt hspeed)) _

/-- Per-leg detection probability on leg `k` for target `y` under fast detection probability `p`:
`1` if leg `k` is slow and passes `y`, `p` if leg `k` is fast and passes `y`, and `0` otherwise. -/
public noncomputable def legDetectProb (p : ℝ) (S : SearchSchedule) (y : ℝ) (k : ℕ) : ℝ := by
  classical
  exact if passesLeg (S.leg k) y then
    match (S.leg k).mode with
    | .fast => p
    | .slow => 1
  else 0

/-- Detection probability on a fast leg that passes `y` is `p`. -/
public theorem legDetectProb_fast_of_passes {p : ℝ} {S : SearchSchedule} {y : ℝ} {k : ℕ}
    (hm : (S.leg k).mode = .fast) (hp : passesLeg (S.leg k) y) :
    legDetectProb p S y k = p := by
  unfold legDetectProb
  classical
  simp [hp, hm]

/-- Detection probability on a slow leg that passes `y` is `1`. -/
public theorem legDetectProb_slow_of_passes {p : ℝ} {S : SearchSchedule} {y : ℝ} {k : ℕ}
    (hm : (S.leg k).mode = .slow) (hp : passesLeg (S.leg k) y) :
    legDetectProb p S y k = 1 := by
  unfold legDetectProb
  classical
  simp [hp, hm]

/-- Detection probability on a leg that does not pass `y` is `0`. -/
public theorem legDetectProb_of_not_passes {p : ℝ} {S : SearchSchedule} {y : ℝ} {k : ℕ}
    (hp : ¬ passesLeg (S.leg k) y) :
    legDetectProb p S y k = 0 := by
  unfold legDetectProb
  classical
  simp [hp]

/-- For `p ∈ [0, 1]`, `legDetectProb` lies in `[0, 1]`. -/
public theorem legDetectProb_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : SearchSchedule) (y : ℝ) (k : ℕ) :
    0 ≤ legDetectProb p S y k ∧ legDetectProb p S y k ≤ 1 := by
  unfold legDetectProb
  classical
  split_ifs
  · cases (S.leg k).mode <;> simp [hp0, hp1]
  · simp

/-- Probability that target `y` has not been detected during legs `0, ..., k - 1`. -/
public noncomputable def survivalBefore (p : ℝ) (S : SearchSchedule) (y : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (1 - legDetectProb p S y j)

/-- Product formula for `survivalBefore` over the first `k` legs. -/
public theorem survivalBefore_eq_prod_range (p : ℝ) (S : SearchSchedule) (y : ℝ) (k : ℕ) :
    survivalBefore p S y k = ∏ j ∈ Finset.range k, (1 - legDetectProb p S y j) := by rfl

/-- If every leg before `k` has zero detection probability, then `survivalBefore` equals `1`. -/
public theorem survivalBefore_eq_one_of_forall_zero {p : ℝ} {S : SearchSchedule} {y : ℝ} {k : ℕ}
    (h : ∀ j < k, legDetectProb p S y j = 0) :
    survivalBefore p S y k = 1 := by
  rw [survivalBefore_eq_prod_range]
  refine Finset.prod_eq_one fun j hj ↦ ?_
  rw [h j (Finset.mem_range.mp hj), sub_zero]

/-- Before leg `0`, the survival probability is `1`. -/
@[simp]
public theorem survivalBefore_zero (p : ℝ) (S : SearchSchedule) (y : ℝ) :
    survivalBefore p S y 0 = 1 := by
  simp [survivalBefore]

/-- Step relation for `survivalBefore`. -/
public theorem survivalBefore_succ (p : ℝ) (S : SearchSchedule) (y : ℝ) (k : ℕ) :
    survivalBefore p S y (k + 1) =
      survivalBefore p S y k * (1 - legDetectProb p S y k) := by
  simp [survivalBefore, Finset.prod_range_succ]

/-- `survivalBefore` is nonnegative when `p ∈ [0, 1]`. -/
public theorem survivalBefore_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : SearchSchedule) (y : ℝ) (k : ℕ) :
    0 ≤ survivalBefore p S y k :=
  Finset.prod_nonneg fun j _ ↦ by linarith [(legDetectProb_mem_Icc hp0 hp1 S y j).2]

/-- Once leg `k₀` has detection probability `1`, `survivalBefore` vanishes for all `k > k₀`. -/
public theorem survivalBefore_eq_zero_of_lt {p : ℝ} {S : SearchSchedule} {y : ℝ} {k₀ k : ℕ}
    (h1 : legDetectProb p S y k₀ = 1) (hk : k₀ < k) :
    survivalBefore p S y k = 0 := by
  unfold survivalBefore
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by linarith)

/-- Probability that target `y` is first detected during leg `k`. -/
public noncomputable def detectProbAt (p : ℝ) (S : SearchSchedule) (y : ℝ) (k : ℕ) : ℝ :=
  survivalBefore p S y k * legDetectProb p S y k

/-- Factorization of `detectProbAt` as `survivalBefore` times `legDetectProb`. -/
public theorem detectProbAt_eq_mul (p : ℝ) (S : SearchSchedule) (y : ℝ) (k : ℕ) :
    detectProbAt p S y k = survivalBefore p S y k * legDetectProb p S y k := by rfl

/-- `detectProbAt` is nonnegative when `p ∈ [0, 1]`. -/
public theorem detectProbAt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : SearchSchedule) (y : ℝ) (k : ℕ) :
    0 ≤ detectProbAt p S y k :=
  mul_nonneg (survivalBefore_nonneg hp0 hp1 S y k) (legDetectProb_mem_Icc hp0 hp1 S y k).1

/-- `detectProbAt` is zero on any leg that does not pass `y`. -/
public theorem detectProbAt_of_not_passes {p : ℝ} {S : SearchSchedule} {y : ℝ} {k : ℕ}
    (hp : ¬ passesLeg (S.leg k) y) :
    detectProbAt p S y k = 0 := by
  simp [detectProbAt, legDetectProb_of_not_passes hp]

/-- `detectProbAt` vanishes strictly after any leg with detection probability `1`. -/
public theorem detectProbAt_eq_zero_of_lt {p : ℝ} {S : SearchSchedule} {y : ℝ} {k₀ k : ℕ}
    (h1 : legDetectProb p S y k₀ = 1) (hk : k₀ < k) :
    detectProbAt p S y k = 0 := by
  simp [detectProbAt, survivalBefore_eq_zero_of_lt h1 hk]

/-- Telescoping identity: cumulative detection probability over legs `0, ..., n - 1` equals
`1 - survivalBefore p S y n`. -/
public theorem sum_detectProbAt_range (p : ℝ) (S : SearchSchedule) (y : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, detectProbAt p S y k = 1 - survivalBefore p S y n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, survivalBefore_succ, detectProbAt]
    ring

/-- If some leg `k₀` has detection probability `1`, then the probabilities `detectProbAt p S y`
sum to `1`. -/
public theorem hasSum_detectProbAt_of_one {p : ℝ} {S : SearchSchedule} {y : ℝ} {k₀ : ℕ}
    (h1 : legDetectProb p S y k₀ = 1) :
    HasSum (detectProbAt p S y) 1 := by
  have hfin : ∑ k ∈ Finset.range (k₀ + 1), detectProbAt p S y k = 1 := by
    rw [sum_detectProbAt_range, survivalBefore_eq_zero_of_lt h1 (Nat.lt_succ_self k₀), sub_zero]
  rw [← hfin]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hlt : k₀ < k := by
    simp only [Finset.mem_range, not_lt] at hk
    omega
  exact detectProbAt_eq_zero_of_lt h1 hlt

/-- Expected detection time of target `y` under schedule `S` with slow speed `v` and fast
detection probability `p`. -/
public noncomputable def expectedDetectionTime (v p : ℝ) (S : SearchSchedule) (y : ℝ) : ℝ :=
  ∑' k : ℕ, detectProbAt p S y k * hitTime v S y k

/-- Infinite-series representation of `expectedDetectionTime`. -/
public theorem expectedDetectionTime_eq_tsum (v p : ℝ) (S : SearchSchedule) (y : ℝ) :
    expectedDetectionTime v p S y = ∑' k : ℕ, detectProbAt p S y k * hitTime v S y k := by rfl

/-- If leg `k₀` has detection probability `1`, the infinite expectation collapses to a finite sum
over legs `0, ..., k₀`. -/
public theorem expectedDetectionTime_eq_sum_of_one {v p : ℝ} {S : SearchSchedule} {y : ℝ}
    {k₀ : ℕ} (h1 : legDetectProb p S y k₀ = 1) :
    expectedDetectionTime v p S y =
      ∑ k ∈ Finset.range (k₀ + 1), detectProbAt p S y k * hitTime v S y k := by
  unfold expectedDetectionTime
  refine tsum_eq_sum fun k hk ↦ ?_
  have hlt : k₀ < k := by
    simp only [Finset.mem_range, not_lt] at hk
    omega
  simp [detectProbAt_eq_zero_of_lt h1 hlt]

/-- Expected competitive ratio of schedule `S` for a target at position `y` (ratio of expected
detection time to the omniscient travel time `|y|`). -/
public noncomputable def expectedCompetitiveRatio (v p : ℝ) (S : SearchSchedule) (y : ℝ) : ℝ :=
  expectedDetectionTime v p S y / |y|

/-- Ratio formula for `expectedCompetitiveRatio`. -/
public theorem expectedCompetitiveRatio_eq_div (v p : ℝ) (S : SearchSchedule) (y : ℝ) :
    expectedCompetitiveRatio v p S y = expectedDetectionTime v p S y / |y| := by rfl

/-- A general continuous-time deterministic linear search trajectory for the `p = 0` variable-speed
model (fast transit speed at most `1`, slow detecting speed at most `v`). The agent starts at `0`,
moves with measurable velocity `vel : ℝ → ℝ` bounded by `1` everywhere and by `v` on the measurable
slow-mode time set `slowTimes`, and detects every point visited during `slowTimes`. -/
@[ext]
public structure VariableSpeedTrajectory (v : ℝ) : Type where
  /-- Instantaneous velocity of the agent on `ℝ`. -/
  vel : ℝ → ℝ
  /-- Set of times during which the agent moves in slow (detecting) mode. -/
  slowTimes : Set ℝ
  /-- Measurability of the velocity profile. -/
  measurable_vel : Measurable vel
  /-- Measurability of the slow-mode time set. -/
  measurableSet_slowTimes : MeasurableSet slowTimes
  /-- Fast speed bound: `|vel t| ≤ 1` for all `t ≥ 0`. -/
  abs_vel_le_one : ∀ t ≥ 0, |vel t| ≤ 1
  /-- Slow speed bound: `|vel t| ≤ v` for all `t ∈ slowTimes` with `t ≥ 0`. -/
  abs_vel_le_slow : ∀ t ∈ slowTimes, 0 ≤ t → |vel t| ≤ v

/-- Position of a `VariableSpeedTrajectory` at time `t`, obtained by integrating `vel` from `0`. -/
public noncomputable def VariableSpeedTrajectory.pos {v : ℝ}
    (T : VariableSpeedTrajectory v) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, T.vel τ

/-- Interval-integral formula for `VariableSpeedTrajectory.pos`. -/
public theorem VariableSpeedTrajectory.pos_eq_integral {v : ℝ}
    (T : VariableSpeedTrajectory v) (t : ℝ) :
    T.pos t = ∫ τ in (0 : ℝ)..t, T.vel τ := by rfl

/-- The agent starts at the origin `0`. -/
@[simp]
public theorem VariableSpeedTrajectory.pos_zero {v : ℝ} (T : VariableSpeedTrajectory v) :
    T.pos 0 = 0 := by
  simp [VariableSpeedTrajectory.pos]

/-- Set of points on `ℝ` explored (visited in slow mode) by time `t`. -/
public noncomputable def VariableSpeedTrajectory.explored {v : ℝ}
    (T : VariableSpeedTrajectory v) (t : ℝ) : Set ℝ :=
  T.pos '' (T.slowTimes ∩ Set.Icc 0 t)

/-- Membership characterization for `VariableSpeedTrajectory.explored`. -/
public theorem VariableSpeedTrajectory.mem_explored_iff {v : ℝ}
    (T : VariableSpeedTrajectory v) (t y : ℝ) :
    y ∈ T.explored t ↔ ∃ s ∈ T.slowTimes, 0 ≤ s ∧ s ≤ t ∧ T.pos s = y := by
  unfold VariableSpeedTrajectory.explored
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Icc]
  constructor
  · rintro ⟨s, ⟨hs, hs0, hst⟩, hpos⟩; exact ⟨s, hs, hs0, hst, hpos⟩
  · rintro ⟨s, hs, hs0, hst, hpos⟩; exact ⟨s, ⟨hs, hs0, hst⟩, hpos⟩

/-- `explored` is monotone in time. -/
public theorem VariableSpeedTrajectory.explored_mono {v : ℝ} (T : VariableSpeedTrajectory v)
    {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    T.explored t₁ ⊆ T.explored t₂ := by
  rintro y ⟨s, ⟨hs, hs0, hs1⟩, rfl⟩
  exact ⟨s, ⟨hs, hs0, le_trans hs1 h⟩, rfl⟩

/-- A `VariableSpeedTrajectory` has competitive ratio at most `C` (for all targets at unit minimum
distance `1 ≤ |y|`) if every target `y` with `1 ≤ |y|` is detected by time `C * |y|`. -/
public def VariableSpeedTrajectory.HasCompetitiveRatio {v : ℝ}
    (T : VariableSpeedTrajectory v) (C : ℝ) : Prop :=
  ∀ y : ℝ, 1 ≤ |y| → ∃ t ≥ 0, y ∈ T.explored t ∧ t ≤ C * |y|

/-- Characterization of `VariableSpeedTrajectory.HasCompetitiveRatio`. -/
public theorem VariableSpeedTrajectory.hasCompetitiveRatio_iff {v : ℝ}
    (T : VariableSpeedTrajectory v) (C : ℝ) :
    T.HasCompetitiveRatio C ↔ ∀ y : ℝ, 1 ≤ |y| → ∃ t ≥ 0, y ∈ T.explored t ∧ t ≤ C * |y| := by
  rfl

/-- Closed-form competitive ratio of Algorithm 1 (Fast Approach): `8 / p + p / (2 - p)`. -/
public noncomputable abbrev fastCR (p : ℝ) : ℝ :=
  8 / p + p / (2 - p)

/-- Closed-form competitive ratio of Algorithm 2 (Slow Approach) and matching lower bound for
`p = 0`: `3 + 2 * √(2 + 2 / v) + 2 / v`. -/
public noncomputable abbrev slowCR (v : ℝ) : ℝ :=
  3 + 2 * Real.sqrt (2 + 2 / v) + 2 / v

end

end Papers.arxiv_2505_09429
