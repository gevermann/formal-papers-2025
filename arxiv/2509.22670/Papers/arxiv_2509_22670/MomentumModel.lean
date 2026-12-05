module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jackson Graves, Daniel X. Guo, Ridge
   Shepherd, Alexander Young, "Modeling Tennis In-Match Momentum Using Probability Method",
   arXiv:2509.22670 (v1), https://arxiv.org/abs/2509.22670. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22670.Efficiency
public import Papers.arxiv_2509_22670.ScoringProbability
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-Term Momentum, Long-Term Scoring Probability, and Full TMM

This module formalizes Sections 3.1 and 3.2 of Jackson Graves, Daniel X. Guo, Ridge Shepherd,
and Alexander Young, *Modeling Tennis In-Match Momentum Using Probability Method*
(`arXiv:2509.22670v1`) under standard Lean axioms.

In Section 3.1, short-term momentum scales the baseline historical scoring probability `pHist` by a
rally-efficiency response `f eff`, with linear specification `linearShortTermMomentum pHist eff =
pHist * eff`. In Section 3.2, the long-term scoring probability `longTermProb` interpolates
linearly in points played `T_point` from `pHist` toward the instantaneous in-match scoring
probability `pInst` over the match horizon `E_points = E_pts_A + E_pts_B`. Combining both factors
yields the full Tennis Momentum Model `tennisMomentum = longTermProb * efficiency`.

## Main declarations

* `shortTermMomentum`, `linearShortTermMomentum`, `shortTermMomentum_id`,
  `linearShortTermMomentum_ace`, `shortTermMomentum_smul_prob`,
  `linearShortTermMomentum_strictAnti_rally`, `linearShortTermMomentum_mem_unitInterval`:
  short-term momentum definitions, specializations, and unit-interval bounds.
* `longTermProbRate`, `longTermProbScale`, `longTermProbScale_eq_rate`,
  `rate_lt_one_of_one_lt_lam`: constant-rate and inverse-scale formulations of long-term scoring
  probability.
* `totalExpectedPoints`, `totalExpectedPoints_comm`, `totalExpectedPoints_pos`: combined expected
  match points for two competing players.
* `longTermProb`, `longTermProb_eq_scale`, `longTermProb_eq_convex`, `longTermProb_eq_add_step`,
  `longTermProb_zero`, `longTermProb_self`, `longTermProb_mem_unitInterval`,
  `min_le_longTermProb`, `longTermProb_le_max`, `longTermProb_strictMono_of_lt`,
  `longTermProb_strictAnti_of_lt`, `longTermProb_const_of_eq`, `longTermProb_one_sub`,
  `longTermProb_crossing`, `exists_pointsPlayed_longTermProb_neg`: expected-points long-term
  scoring probability, convex-combination bounds, monotonicity, two-player trajectory crossing,
  and over-length extrapolation below zero.
* `tennisMomentum`, `tennisMomentum_eq_expanded`, `tennisMomentum_zero_rally`,
  `tennisMomentum_zero_points`, `tennisMomentum_three_rally`, `tennisMomentum_mem_unitInterval`,
  `tennisMomentum_strictAnti_rally`, `tennisMomentum_le_longTermProb`,
  `tennisMomentum_eq_longTermProb_iff`: full Tennis Momentum Model (`TMM`) equations and
  analytic properties, together with bridge theorems for `ServeRecord` match probabilities.

## Source correspondence

* Section 3.1 (*Prediction Model*), unnumbered display equation `M_{stm} = p_{hist} \cdot f(E)`:
  formalized as `shortTermMomentum` and `linearShortTermMomentum` (`f = id`).
* Section 3.2 (*Full Model*), Equations (6)–(7): formalized as `longTermProbRate` and
  `longTermProbScale`, connected by `longTermProbScale_eq_rate` and `rate_lt_one_of_one_lt_lam`.
* Section 3.2 (*Full Model*), unnumbered display equation for `p_{ltm}` and `E_{points}`:
  formalized as `totalExpectedPoints` and `longTermProb`.
* Section 3.2 (*Full Model*), Equation (8): formalized as `tennisMomentum` and
  `tennisMomentum_eq_expanded`.

## Formalization Notes

None in Sections 3.1–3.2; match-horizon bounds `(pointsPlayed : ℝ) ≤ expectedPoints` and
positivity `0 < expectedPoints` are stated explicitly in unit-interval and monotonicity theorems,
and `exists_pointsPlayed_longTermProb_neg` records that extrapolating `pointsPlayed` past
`expectedPoints` drives `longTermProb` negative whenever `pInst < pHist`.
-/

@[expose] public section

namespace Papers.arxiv_2509_22670

/-! ### Section 3.1: Short-Term Momentum -/

/-- Short-term momentum combining historical scoring probability `pHist` with an efficiency
response function `f` evaluated at rally efficiency `eff`. -/
noncomputable def shortTermMomentum (pHist : ℝ) (f : ℝ → ℝ) (eff : ℝ) : ℝ :=
  pHist * f eff

/-- Definitional unfolding lemma for `shortTermMomentum`. -/
theorem shortTermMomentum_def (pHist : ℝ) (f : ℝ → ℝ) (eff : ℝ) :
    shortTermMomentum pHist f eff = pHist * f eff :=
  rfl

/-- Linear short-term momentum given by the product of historical scoring probability `pHist`
and rally efficiency `eff`. -/
noncomputable def linearShortTermMomentum (pHist eff : ℝ) : ℝ :=
  pHist * eff

/-- Definitional unfolding lemma for `linearShortTermMomentum`. -/
theorem linearShortTermMomentum_def (pHist eff : ℝ) :
    linearShortTermMomentum pHist eff = pHist * eff :=
  rfl

/-- Using the identity response function reduces `shortTermMomentum` to
`linearShortTermMomentum`. -/
@[simp]
theorem shortTermMomentum_id (pHist eff : ℝ) :
    shortTermMomentum pHist id eff = linearShortTermMomentum pHist eff :=
  rfl

/-- Unit efficiency leaves linear short-term momentum equal to `pHist`. -/
@[simp]
theorem linearShortTermMomentum_one (pHist : ℝ) :
    linearShortTermMomentum pHist 1 = pHist := by
  rw [linearShortTermMomentum_def, mul_one]

/-- On an ace (`k = 0` rallies), linear short-term momentum equals the baseline historical
scoring probability `pHist`. -/
theorem linearShortTermMomentum_ace (pHist r : ℝ) :
    linearShortTermMomentum pHist (efficiency r 0) = pHist := by
  rw [linearShortTermMomentum_def, efficiency_zero, mul_one]

/-- Short-term momentum is homogeneous in the historical scoring probability `pHist`. -/
theorem shortTermMomentum_smul_prob (c pHist : ℝ) (f : ℝ → ℝ) (eff : ℝ) :
    shortTermMomentum (c * pHist) f eff = c * shortTermMomentum pHist f eff := by
  rw [shortTermMomentum_def, shortTermMomentum_def, mul_assoc]

/-- For positive historical scoring probability `pHist > 0` and decay base `r > 1`, linear
short-term momentum is strictly decreasing in the rally count `k`. -/
theorem linearShortTermMomentum_strictAnti_rally {pHist r : ℝ} (hp : 0 < pHist) (hr : 1 < r) :
    StrictAnti (fun k ↦ linearShortTermMomentum pHist (efficiency r k)) := by
  intro a b hab
  dsimp only
  rw [linearShortTermMomentum_def, linearShortTermMomentum_def]
  exact mul_lt_mul_of_pos_left (efficiency_strictAnti hr hab) hp

/-- When `pHist ∈ [0, 1]` and `r ≥ 2`, linear short-term momentum lies in `[0, 1]` for every
rally count `k`. -/
theorem linearShortTermMomentum_mem_unitInterval {pHist r : ℝ}
    (hp : pHist ∈ Set.Icc (0 : ℝ) 1) (hr : 2 ≤ r) (k : ℕ) :
    linearShortTermMomentum pHist (efficiency r k) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [linearShortTermMomentum_def]
  have heff : efficiency r k ∈ Set.Icc (0 : ℝ) 1 := efficiency_mem_unitInterval hr k
  exact ⟨mul_nonneg hp.1 heff.1,
    (mul_le_mul hp.2 heff.2 heff.1 zero_le_one).trans_eq (mul_one 1)⟩

/-- When `0 ≤ pHist` and `0 < r`, linear short-term momentum never exceeds `pHist`. -/
theorem linearShortTermMomentum_le_prob {pHist r : ℝ} (hp : 0 ≤ pHist) (hr : 0 < r) (k : ℕ) :
    linearShortTermMomentum pHist (efficiency r k) ≤ pHist := by
  rw [linearShortTermMomentum_def]
  exact mul_le_of_le_one_right hp (efficiency_le_one hr k)

/-- Linear short-term momentum evaluated on a unified historical point-scoring probability
lies in `[0, 1]` whenever `r ≥ 2` and both players have valid serve counts. -/
theorem linearShortTermMomentum_historicalPointProb_mem_unitInterval
    (serving : Bool) {self opp : ServeRecord}
    (hself : self.pointsWon ≤ self.serveAttempts)
    (hopp : opp.pointsWon ≤ opp.serveAttempts) {r : ℝ} (hr : 2 ≤ r) (k : ℕ) :
    linearShortTermMomentum (historicalPointProb serving self opp) (efficiency r k) ∈
      Set.Icc (0 : ℝ) 1 :=
  linearShortTermMomentum_mem_unitInterval
    (historicalPointProb_mem_unitInterval serving hself hopp) hr k

/-! ### Section 3.2: Long-Term Scoring Probability -/

/-- Long-term scoring probability parameterized by a constant progression rate `rate` and
number of points played `pointsPlayed`. -/
noncomputable def longTermProbRate (pHist pInst rate : ℝ) (pointsPlayed : ℕ) : ℝ :=
  pHist - (rate * (pointsPlayed : ℝ) * pHist) + (rate * (pointsPlayed : ℝ) * pInst)

/-- Definitional unfolding lemma for `longTermProbRate`. -/
theorem longTermProbRate_def (pHist pInst rate : ℝ) (pointsPlayed : ℕ) :
    longTermProbRate pHist pInst rate pointsPlayed =
      pHist - (rate * (pointsPlayed : ℝ) * pHist) + (rate * (pointsPlayed : ℝ) * pInst) :=
  rfl

/-- At the start of a match (`pointsPlayed = 0`), the rate-form long-term scoring probability
reduces to `pHist`. -/
@[simp]
theorem longTermProbRate_zero (pHist pInst rate : ℝ) :
    longTermProbRate pHist pInst rate 0 = pHist := by
  rw [longTermProbRate_def]
  ring

/-- Long-term scoring probability parameterized by a match-length scale factor `lam`
(`rate = 1 / lam`) and number of points played `pointsPlayed`. -/
noncomputable def longTermProbScale (pHist pInst lam : ℝ) (pointsPlayed : ℕ) : ℝ :=
  pHist - ((pointsPlayed : ℝ) * pHist / lam) + ((pointsPlayed : ℝ) * pInst / lam)

/-- Definitional unfolding lemma for `longTermProbScale`. -/
theorem longTermProbScale_def (pHist pInst lam : ℝ) (pointsPlayed : ℕ) :
    longTermProbScale pHist pInst lam pointsPlayed =
      pHist - ((pointsPlayed : ℝ) * pHist / lam) + ((pointsPlayed : ℝ) * pInst / lam) :=
  rfl

/-- The scale-parameterized long-term scoring probability with scale `lam` agrees with the
rate-parameterized form at rate `1 / lam`. -/
theorem longTermProbScale_eq_rate (pHist pInst lam : ℝ) (pointsPlayed : ℕ) :
    longTermProbScale pHist pInst lam pointsPlayed =
      longTermProbRate pHist pInst (1 / lam) pointsPlayed := by
  rw [longTermProbScale_def, longTermProbRate_def]
  ring

/-- Whenever the scale parameter satisfies `1 < lam`, the corresponding progression rate
`1 / lam` is strictly less than `1`. -/
theorem rate_lt_one_of_one_lt_lam {lam : ℝ} (hlam : 1 < lam) : 1 / lam < 1 := by
  rw [one_div]
  exact inv_lt_one_of_one_lt₀ hlam

/-- Total expected points in a match, computed as the sum of the two players' historical
expected points played. -/
def totalExpectedPoints (expPtsA expPtsB : ℝ) : ℝ :=
  expPtsA + expPtsB

/-- Definitional unfolding lemma for `totalExpectedPoints`. -/
theorem totalExpectedPoints_def (expPtsA expPtsB : ℝ) :
    totalExpectedPoints expPtsA expPtsB = expPtsA + expPtsB :=
  rfl

/-- Total expected match points is symmetric in the two players. -/
theorem totalExpectedPoints_comm (expPtsA expPtsB : ℝ) :
    totalExpectedPoints expPtsA expPtsB = totalExpectedPoints expPtsB expPtsA :=
  add_comm expPtsA expPtsB

/-- Total expected match points is positive whenever both players have positive expected
points. -/
theorem totalExpectedPoints_pos {expPtsA expPtsB : ℝ} (hA : 0 < expPtsA) (hB : 0 < expPtsB) :
    0 < totalExpectedPoints expPtsA expPtsB :=
  add_pos hA hB

/-- Long-term scoring probability after `pointsPlayed` points in a match with total expected
points `expectedPoints`, interpolating between `pHist` and `pInst`. -/
noncomputable def longTermProb (pHist pInst expectedPoints : ℝ) (pointsPlayed : ℕ) : ℝ :=
  pHist - ((pointsPlayed : ℝ) / expectedPoints) * pHist +
    ((pointsPlayed : ℝ) / expectedPoints) * pInst

/-- Definitional unfolding lemma for `longTermProb`. -/
theorem longTermProb_def (pHist pInst expectedPoints : ℝ) (pointsPlayed : ℕ) :
    longTermProb pHist pInst expectedPoints pointsPlayed =
      pHist - ((pointsPlayed : ℝ) / expectedPoints) * pHist +
        ((pointsPlayed : ℝ) / expectedPoints) * pInst :=
  rfl

/-- `longTermProb` coincides with `longTermProbScale` at scale `expectedPoints`. -/
theorem longTermProb_eq_scale (pHist pInst expectedPoints : ℝ) (pointsPlayed : ℕ) :
    longTermProb pHist pInst expectedPoints pointsPlayed =
      longTermProbScale pHist pInst expectedPoints pointsPlayed := by
  rw [longTermProb_def, longTermProbScale_def]
  ring

/-- Affine-combination form of `longTermProb`:
`(1 - pointsPlayed / expectedPoints) * pHist + (pointsPlayed / expectedPoints) * pInst`. -/
theorem longTermProb_eq_convex (pHist pInst expectedPoints : ℝ) (pointsPlayed : ℕ) :
    longTermProb pHist pInst expectedPoints pointsPlayed =
      (1 - (pointsPlayed : ℝ) / expectedPoints) * pHist +
        ((pointsPlayed : ℝ) / expectedPoints) * pInst := by
  rw [longTermProb_def]
  ring

/-- Incremental drift form of `longTermProb`:
`pHist + (pointsPlayed / expectedPoints) * (pInst - pHist)`. -/
theorem longTermProb_eq_add_step (pHist pInst expectedPoints : ℝ) (pointsPlayed : ℕ) :
    longTermProb pHist pInst expectedPoints pointsPlayed =
      pHist + ((pointsPlayed : ℝ) / expectedPoints) * (pInst - pHist) := by
  rw [longTermProb_def]
  ring

/-- Before any points are played (`pointsPlayed = 0`), `longTermProb` equals the historical
scoring probability `pHist`. -/
@[simp]
theorem longTermProb_zero (pHist pInst expectedPoints : ℝ) :
    longTermProb pHist pInst expectedPoints 0 = pHist := by
  rw [longTermProb_def]
  ring

/-- When the number of points played equals `expectedPoints` (with `expectedPoints ≠ 0`),
`longTermProb` equals the instantaneous scoring probability `pInst`. -/
theorem longTermProb_self {pHist pInst expectedPoints : ℝ} (hE : expectedPoints ≠ 0)
    (n : ℕ) (hn : (n : ℝ) = expectedPoints) :
    longTermProb pHist pInst expectedPoints n = pInst := by
  rw [longTermProb_def, hn, div_self hE]
  ring

private theorem longTermProb_neg (pHist pInst expectedPoints : ℝ) (n : ℕ) :
    longTermProb (-pHist) (-pInst) expectedPoints n =
      -longTermProb pHist pInst expectedPoints n := by
  rw [longTermProb_def, longTermProb_def]
  ring

private theorem le_longTermProb_of_le {a pHist pInst expectedPoints : ℝ}
    (hpH : a ≤ pHist) (hpI : a ≤ pInst) (hE : 0 < expectedPoints) {n : ℕ}
    (hn : (n : ℝ) ≤ expectedPoints) :
    a ≤ longTermProb pHist pInst expectedPoints n := by
  rw [longTermProb_eq_convex]
  set t : ℝ := (n : ℝ) / expectedPoints
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg n) hE.le
  have ht1 : t ≤ 1 := (div_le_one hE).mpr hn
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hle : (1 - t) * a + t * a ≤ (1 - t) * pHist + t * pInst :=
    add_le_add (mul_le_mul_of_nonneg_left hpH h1t) (mul_le_mul_of_nonneg_left hpI ht0)
  linarith

private theorem longTermProb_le_of_le {b pHist pInst expectedPoints : ℝ}
    (hpH : pHist ≤ b) (hpI : pInst ≤ b) (hE : 0 < expectedPoints) {n : ℕ}
    (hn : (n : ℝ) ≤ expectedPoints) :
    longTermProb pHist pInst expectedPoints n ≤ b := by
  have hneg : -b ≤ longTermProb (-pHist) (-pInst) expectedPoints n :=
    le_longTermProb_of_le (neg_le_neg hpH) (neg_le_neg hpI) hE hn
  rw [longTermProb_neg] at hneg
  exact neg_le_neg_iff.mp hneg

/-- While `0 < expectedPoints` and `(n : ℝ) ≤ expectedPoints`, `longTermProb` preserves
membership in the closed unit interval `[0, 1]`. -/
theorem longTermProb_mem_unitInterval {pHist pInst expectedPoints : ℝ}
    (hpH : pHist ∈ Set.Icc (0 : ℝ) 1) (hpI : pInst ∈ Set.Icc (0 : ℝ) 1)
    (hE : 0 < expectedPoints) {n : ℕ} (hn : (n : ℝ) ≤ expectedPoints) :
    longTermProb pHist pInst expectedPoints n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_longTermProb_of_le hpH.1 hpI.1 hE hn, longTermProb_le_of_le hpH.2 hpI.2 hE hn⟩

/-- While `0 < expectedPoints` and `(n : ℝ) ≤ expectedPoints`, `longTermProb` is bounded below
by `min pHist pInst`. -/
theorem min_le_longTermProb {pHist pInst expectedPoints : ℝ}
    (hE : 0 < expectedPoints) {n : ℕ} (hn : (n : ℝ) ≤ expectedPoints) :
    min pHist pInst ≤ longTermProb pHist pInst expectedPoints n :=
  le_longTermProb_of_le (min_le_left pHist pInst) (min_le_right pHist pInst) hE hn

/-- While `0 < expectedPoints` and `(n : ℝ) ≤ expectedPoints`, `longTermProb` is bounded above
by `max pHist pInst`. -/
theorem longTermProb_le_max {pHist pInst expectedPoints : ℝ}
    (hE : 0 < expectedPoints) {n : ℕ} (hn : (n : ℝ) ≤ expectedPoints) :
    longTermProb pHist pInst expectedPoints n ≤ max pHist pInst :=
  longTermProb_le_of_le (le_max_left pHist pInst) (le_max_right pHist pInst) hE hn

/-- When instantaneous scoring probability exceeds historical scoring probability
(`pHist < pInst`) and `0 < expectedPoints`, `longTermProb` is strictly increasing in `n`. -/
theorem longTermProb_strictMono_of_lt {pHist pInst expectedPoints : ℝ}
    (hp : pHist < pInst) (hE : 0 < expectedPoints) :
    StrictMono (longTermProb pHist pInst expectedPoints) := by
  intro a b hab
  rw [longTermProb_eq_add_step, longTermProb_eq_add_step]
  have hdiv : (a : ℝ) / expectedPoints < (b : ℝ) / expectedPoints :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hE
  have hdiff : 0 < pInst - pHist := sub_pos.mpr hp
  linarith [mul_lt_mul_of_pos_right hdiv hdiff]

/-- When instantaneous scoring probability is below historical scoring probability
(`pInst < pHist`) and `0 < expectedPoints`, `longTermProb` is strictly decreasing in `n`. -/
theorem longTermProb_strictAnti_of_lt {pHist pInst expectedPoints : ℝ}
    (hp : pInst < pHist) (hE : 0 < expectedPoints) :
    StrictAnti (longTermProb pHist pInst expectedPoints) := by
  intro a b hab
  rw [longTermProb_eq_add_step, longTermProb_eq_add_step]
  have hdiv : (a : ℝ) / expectedPoints < (b : ℝ) / expectedPoints :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hE
  have hdiff : 0 < pHist - pInst := sub_pos.mpr hp
  have hmul : ((a : ℝ) / expectedPoints) * (pHist - pInst) <
      ((b : ℝ) / expectedPoints) * (pHist - pInst) :=
    mul_lt_mul_of_pos_right hdiv hdiff
  linarith

/-- When instantaneous and historical scoring probabilities coincide, `longTermProb` is
constant across all point counts `n`. -/
theorem longTermProb_const_of_eq (p expectedPoints : ℝ) (n : ℕ) :
    longTermProb p p expectedPoints n = p := by
  rw [longTermProb_def]
  ring

/-- Complement symmetry of `longTermProb`: replacing `(pHist, pInst)` by `(1 - pHist, 1 - pInst)`
reflects `longTermProb` across `1`. -/
theorem longTermProb_one_sub (pHist pInst expectedPoints : ℝ) (n : ℕ) :
    longTermProb (1 - pHist) (1 - pInst) expectedPoints n =
      1 - longTermProb pHist pInst expectedPoints n := by
  rw [longTermProb_def, longTermProb_def]
  ring

/-- Complementary `longTermProb` trajectories sum to `1` at every point count `n`. -/
theorem longTermProb_add_one_sub (pHist pInst expectedPoints : ℝ) (n : ℕ) :
    longTermProb pHist pInst expectedPoints n +
      longTermProb (1 - pHist) (1 - pInst) expectedPoints n = 1 := by
  rw [longTermProb_one_sub, add_sub_cancel]

/-- Explicit threshold characterization for two-player long-term trajectory crossing at
`N = Nat.floor (expectedPoints * (pHistB - pHistA) / ((pInstA - pHistA) - (pInstB - pHistB)))`. -/
theorem longTermProb_crossing_at_floor {pHistA pInstA pHistB pInstB expectedPoints : ℝ}
    (hHist : pHistA < pHistB) (hDrift : pInstB - pHistB < pInstA - pHistA)
    (hE : 0 < expectedPoints) :
    let N : ℕ :=
      Nat.floor (expectedPoints * (pHistB - pHistA) / ((pInstA - pHistA) - (pInstB - pHistB)))
    (∀ n ≤ N, longTermProb pHistA pInstA expectedPoints n ≤
      longTermProb pHistB pInstB expectedPoints n) ∧
    (∀ n, N < n → longTermProb pHistB pInstB expectedPoints n <
      longTermProb pHistA pInstA expectedPoints n) := by
  intro N
  set d₀ : ℝ := pHistB - pHistA
  set Δ : ℝ := (pInstA - pHistA) - (pInstB - pHistB)
  set τ : ℝ := expectedPoints * d₀ / Δ
  have hd₀ : 0 < d₀ := sub_pos.mpr hHist
  have hΔ : 0 < Δ := sub_pos.mpr hDrift
  have hτ : 0 ≤ τ := by positivity
  constructor
  · intro n hn
    have hnτ : (n : ℝ) ≤ τ := le_trans (Nat.cast_le.mpr hn) (Nat.floor_le hτ)
    have hnΔ : (n : ℝ) * Δ ≤ expectedPoints * d₀ := (le_div_iff₀ hΔ).mp hnτ
    have hdiv : ((n : ℝ) / expectedPoints) * Δ ≤ d₀ := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀' hE).mpr hnΔ
    rw [longTermProb_eq_add_step, longTermProb_eq_add_step]
    have hsub : ((n : ℝ) / expectedPoints) * (pInstA - pHistA) -
        ((n : ℝ) / expectedPoints) * (pInstB - pHistB) =
        ((n : ℝ) / expectedPoints) * Δ := by
      ring
    linarith
  · intro n hn
    have hτn : τ < (n : ℝ) := Nat.lt_of_floor_lt hn
    have hΔn : expectedPoints * d₀ < (n : ℝ) * Δ := (div_lt_iff₀ hΔ).mp hτn
    have hdiv : d₀ < ((n : ℝ) / expectedPoints) * Δ := by
      rw [div_mul_eq_mul_div]
      exact (lt_div_iff₀' hE).mpr hΔn
    rw [longTermProb_eq_add_step, longTermProb_eq_add_step]
    have hsub : ((n : ℝ) / expectedPoints) * (pInstA - pHistA) -
        ((n : ℝ) / expectedPoints) * (pInstB - pHistB) =
        ((n : ℝ) / expectedPoints) * Δ := by
      ring
    linarith

/-- Two-player trajectory crossing theorem: if Player A starts with a lower historical
scoring probability (`pHistA < pHistB`) but achieves a strictly larger net positive drift
(`pInstB - pHistB < pInstA - pHistA`) with `0 < expectedPoints`, then there is a threshold
point count `N` up to which Player A trails or ties Player B and beyond which Player A
strictly overtakes Player B. -/
theorem longTermProb_crossing {pHistA pInstA pHistB pInstB expectedPoints : ℝ}
    (hHist : pHistA < pHistB) (hDrift : pInstB - pHistB < pInstA - pHistA)
    (hE : 0 < expectedPoints) :
    ∃ N : ℕ,
      (∀ n ≤ N, longTermProb pHistA pInstA expectedPoints n ≤
        longTermProb pHistB pInstB expectedPoints n) ∧
      (∀ n, N < n → longTermProb pHistB pInstB expectedPoints n <
        longTermProb pHistA pInstA expectedPoints n) :=
  ⟨Nat.floor (expectedPoints * (pHistB - pHistA) / ((pInstA - pHistA) - (pInstB - pHistB))),
    longTermProb_crossing_at_floor hHist hDrift hE⟩

/-- Over-length extrapolation theorem: if `pInst < pHist` and `0 < expectedPoints`, then
extrapolating `longTermProb` to sufficiently many points played `n` produces negative values. -/
theorem exists_pointsPlayed_longTermProb_neg {pHist pInst expectedPoints : ℝ}
    (hp : pInst < pHist) (hE : 0 < expectedPoints) :
    ∃ n : ℕ, longTermProb pHist pInst expectedPoints n < 0 := by
  have hdiff : 0 < pHist - pInst := sub_pos.mpr hp
  obtain ⟨n, hn⟩ := exists_nat_gt (expectedPoints * pHist / (pHist - pInst))
  refine ⟨n, ?_⟩
  have hmul : expectedPoints * pHist < (n : ℝ) * (pHist - pInst) :=
    (div_lt_iff₀ hdiff).mp hn
  have hdiv : pHist < ((n : ℝ) / expectedPoints) * (pHist - pInst) := by
    rw [div_mul_eq_mul_div]
    exact (lt_div_iff₀' hE).mpr hmul
  rw [longTermProb_eq_add_step]
  linarith

/-- Unified `ServeRecord` long-term point-scoring probability lies in `[0, 1]` throughout
the expected match length. -/
theorem longTermProb_pointProb_mem_unitInterval (serving : Bool)
    {histSelf histOpp instSelf instOpp : ServeRecord}
    (hHS : histSelf.pointsWon ≤ histSelf.serveAttempts)
    (hHO : histOpp.pointsWon ≤ histOpp.serveAttempts)
    (hIS : instSelf.pointsWon ≤ instSelf.serveAttempts)
    (hIO : instOpp.pointsWon ≤ instOpp.serveAttempts)
    {expectedPoints : ℝ} (hE : 0 < expectedPoints) {n : ℕ}
    (hn : (n : ℝ) ≤ expectedPoints) :
    longTermProb (historicalPointProb serving histSelf histOpp)
      (instantPointProb serving instSelf instOpp) expectedPoints n ∈ Set.Icc (0 : ℝ) 1 :=
  longTermProb_mem_unitInterval
    (historicalPointProb_mem_unitInterval serving hHS hHO)
    (instantPointProb_mem_unitInterval serving hIS hIO) hE hn

/-- Two opposing players' unified `ServeRecord` long-term point-scoring probabilities sum to `1`
at every point count `n`. -/
theorem longTermProb_pointProb_add_opp (serving : Bool)
    (histSelf histOpp instSelf instOpp : ServeRecord)
    (expectedPoints : ℝ) (n : ℕ) :
    longTermProb (historicalPointProb serving histSelf histOpp)
        (instantPointProb serving instSelf instOpp) expectedPoints n +
      longTermProb (historicalPointProb (!serving) histOpp histSelf)
        (instantPointProb (!serving) instOpp instSelf) expectedPoints n = 1 := by
  have hH : historicalPointProb (!serving) histOpp histSelf =
      1 - historicalPointProb serving histSelf histOpp := by
    linarith [historicalPointProb_add_opp serving histSelf histOpp]
  have hI : instantPointProb (!serving) instOpp instSelf =
      1 - instantPointProb serving instSelf instOpp := by
    linarith [instantPointProb_add_opp serving instSelf instOpp]
  rw [hH, hI, longTermProb_add_one_sub]

/-! ### Section 3.2: Full Tennis Momentum Model (`TMM`) -/

/-- Full Tennis Momentum Model (`TMM`) value for a player at `pointsPlayed` points into a
match with `expectedPoints` expected points, rally decay base `r`, and `rallyCount` rallies on
the current point. -/
noncomputable def tennisMomentum (pHist pInst expectedPoints : ℝ) (pointsPlayed : ℕ)
    (r : ℝ) (rallyCount : ℕ) : ℝ :=
  longTermProb pHist pInst expectedPoints pointsPlayed * efficiency r rallyCount

/-- Definitional unfolding lemma for `tennisMomentum`. -/
theorem tennisMomentum_def (pHist pInst expectedPoints : ℝ) (pointsPlayed : ℕ)
    (r : ℝ) (rallyCount : ℕ) :
    tennisMomentum pHist pInst expectedPoints pointsPlayed r rallyCount =
      longTermProb pHist pInst expectedPoints pointsPlayed * efficiency r rallyCount :=
  rfl

/-- Fully expanded formula for `tennisMomentum` in terms of `pHist`, `pInst`, `pointsPlayed`,
`expectedPoints`, `r`, and `rallyCount`. -/
theorem tennisMomentum_eq_expanded (pHist pInst expectedPoints : ℝ) (pointsPlayed : ℕ)
    (r : ℝ) (rallyCount : ℕ) :
    tennisMomentum pHist pInst expectedPoints pointsPlayed r rallyCount =
      (pHist - ((pointsPlayed : ℝ) / expectedPoints) * pHist +
        ((pointsPlayed : ℝ) / expectedPoints) * pInst) *
        (2 - ∑ n ∈ Finset.range (rallyCount + 1), 1 / r ^ n) := by
  rw [tennisMomentum_def, longTermProb_def, efficiency_def]

/-- On an ace (`rallyCount = 0`), `tennisMomentum` equals the long-term scoring probability
`longTermProb`. -/
@[simp]
theorem tennisMomentum_zero_rally (pHist pInst expectedPoints : ℝ) (pointsPlayed : ℕ) (r : ℝ) :
    tennisMomentum pHist pInst expectedPoints pointsPlayed r 0 =
      longTermProb pHist pInst expectedPoints pointsPlayed := by
  rw [tennisMomentum_def, efficiency_zero, mul_one]

/-- At the start of a match (`pointsPlayed = 0`), `tennisMomentum` reduces to
`linearShortTermMomentum`. -/
@[simp]
theorem tennisMomentum_zero_points (pHist pInst expectedPoints r : ℝ) (rallyCount : ℕ) :
    tennisMomentum pHist pInst expectedPoints 0 r rallyCount =
      linearShortTermMomentum pHist (efficiency r rallyCount) := by
  rw [tennisMomentum_def, longTermProb_zero, linearShortTermMomentum_def]

/-- Specialization of `tennisMomentum` to a three-rally point. -/
theorem tennisMomentum_three_rally (pHist pInst expectedPoints : ℝ) (pointsPlayed : ℕ) (r : ℝ) :
    tennisMomentum pHist pInst expectedPoints pointsPlayed r 3 =
      longTermProb pHist pInst expectedPoints pointsPlayed *
        (1 - 1 / r - 1 / r ^ 2 - 1 / r ^ 3) := by
  rw [tennisMomentum_def, efficiency_three]

/-- When `pHist, pInst ∈ [0, 1]`, `0 < expectedPoints`, `(n : ℝ) ≤ expectedPoints`, and
`2 ≤ r`, `tennisMomentum` lies in the closed unit interval `[0, 1]`. -/
theorem tennisMomentum_mem_unitInterval {pHist pInst expectedPoints r : ℝ}
    (hpH : pHist ∈ Set.Icc (0 : ℝ) 1) (hpI : pInst ∈ Set.Icc (0 : ℝ) 1)
    (hE : 0 < expectedPoints) {n : ℕ} (hn : (n : ℝ) ≤ expectedPoints)
    (hr : 2 ≤ r) (k : ℕ) :
    tennisMomentum pHist pInst expectedPoints n r k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tennisMomentum_def]
  have hltm := longTermProb_mem_unitInterval hpH hpI hE hn
  have heff := efficiency_mem_unitInterval hr k
  exact ⟨mul_nonneg hltm.1 heff.1,
    (mul_le_mul hltm.2 heff.2 heff.1 zero_le_one).trans_eq (mul_one 1)⟩

/-- Whenever `0 < longTermProb pHist pInst expectedPoints pointsPlayed` and `1 < r`,
`tennisMomentum` is strictly decreasing in the rally count `k`. -/
theorem tennisMomentum_strictAnti_rally {pHist pInst expectedPoints r : ℝ}
    (pointsPlayed : ℕ)
    (hLtm : 0 < longTermProb pHist pInst expectedPoints pointsPlayed)
    (hr : 1 < r) :
    StrictAnti (tennisMomentum pHist pInst expectedPoints pointsPlayed r) := by
  intro a b hab
  rw [tennisMomentum_def, tennisMomentum_def]
  exact mul_lt_mul_of_pos_left (efficiency_strictAnti hr hab) hLtm

/-- Whenever `0 ≤ longTermProb pHist pInst expectedPoints pointsPlayed` and `0 < r`,
`tennisMomentum` is bounded above by `longTermProb`. -/
theorem tennisMomentum_le_longTermProb {pHist pInst expectedPoints r : ℝ}
    (pointsPlayed : ℕ)
    (hLtm : 0 ≤ longTermProb pHist pInst expectedPoints pointsPlayed)
    (hr : 0 < r) (k : ℕ) :
    tennisMomentum pHist pInst expectedPoints pointsPlayed r k ≤
      longTermProb pHist pInst expectedPoints pointsPlayed := by
  rw [tennisMomentum_def]
  exact mul_le_of_le_one_right hLtm (efficiency_le_one hr k)

/-- Whenever `longTermProb pHist pInst expectedPoints pointsPlayed ≠ 0` and `1 < r`,
`tennisMomentum` attains `longTermProb` if and only if the point is an ace (`k = 0`). -/
theorem tennisMomentum_eq_longTermProb_iff {pHist pInst expectedPoints r : ℝ}
    (pointsPlayed : ℕ)
    (hLtm : longTermProb pHist pInst expectedPoints pointsPlayed ≠ 0)
    (hr : 1 < r) (k : ℕ) :
    tennisMomentum pHist pInst expectedPoints pointsPlayed r k =
      longTermProb pHist pInst expectedPoints pointsPlayed ↔ k = 0 := by
  rw [tennisMomentum_def]
  constructor
  · intro h
    have heff : efficiency r k = 1 := by
      have h' : longTermProb pHist pInst expectedPoints pointsPlayed * efficiency r k =
          longTermProb pHist pInst expectedPoints pointsPlayed * 1 := by
        simpa using h
      exact mul_left_cancel₀ hLtm h'
    exact (efficiency_eq_one_iff hr k).mp heff
  · rintro rfl
    rw [efficiency_zero, mul_one]

/-- Unified `ServeRecord` full `tennisMomentum` lies in `[0, 1]` throughout the expected match
length whenever `2 ≤ r`. -/
theorem tennisMomentum_pointProb_mem_unitInterval (serving : Bool)
    {histSelf histOpp instSelf instOpp : ServeRecord}
    (hHS : histSelf.pointsWon ≤ histSelf.serveAttempts)
    (hHO : histOpp.pointsWon ≤ histOpp.serveAttempts)
    (hIS : instSelf.pointsWon ≤ instSelf.serveAttempts)
    (hIO : instOpp.pointsWon ≤ instOpp.serveAttempts)
    {expectedPoints : ℝ} (hE : 0 < expectedPoints) {n : ℕ}
    (hn : (n : ℝ) ≤ expectedPoints) {r : ℝ} (hr : 2 ≤ r) (k : ℕ) :
    tennisMomentum (historicalPointProb serving histSelf histOpp)
      (instantPointProb serving instSelf instOpp) expectedPoints n r k ∈
      Set.Icc (0 : ℝ) 1 :=
  tennisMomentum_mem_unitInterval
    (historicalPointProb_mem_unitInterval serving hHS hHO)
    (instantPointProb_mem_unitInterval serving hIS hIO) hE hn hr k

/-! #### Benchmark Sanity Checks -/

private theorem benchmark_totalExpectedPoints :
    totalExpectedPoints 95 92 = 187 := by
  rw [totalExpectedPoints_def]
  norm_num

private theorem benchmark_longTermProb_endpoints :
    longTermProb (3 / 5) (7 / 10) 200 0 = 3 / 5 ∧
      longTermProb (3 / 5) (7 / 10) 200 200 = 7 / 10 := by
  constructor
  · simp
  · exact longTermProb_self (by norm_num) 200 (by norm_num)

private theorem benchmark_tennisMomentum_ace_and_three :
    tennisMomentum (3 / 5) (7 / 10) 200 100 3 0 = 13 / 20 ∧
      tennisMomentum (3 / 5) (7 / 10) 200 100 3 3 = (13 / 20) * (14 / 27) := by
  constructor
  · rw [tennisMomentum_zero_rally, longTermProb_def]
    norm_num
  · rw [tennisMomentum_three_rally, longTermProb_def]
    norm_num

end Papers.arxiv_2509_22670
