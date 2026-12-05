module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Clarkson, Konstantin Avrachenkov,
   Eitan Altman, "Queues with inspection cost: To see or not to see?", arXiv:2503.13232 (v1),
   https://arxiv.org/abs/2503.13232, DOI: https://doi.org/10.1007/s11134-025-09940-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strategic M/M/1 Queue with Inspection Cost: Core Definitions

Core parameters, mixed strategies, Naor's optimal joining threshold, steady-state queue-length
distribution, expected utilities, and symmetric Nash equilibrium for an unobservable M/M/1 queue
with costly queue-length inspection.

## Main declarations

- `IsValidBaseParams`, `IsValidParams`: standing model parameter regimes (`0 < λ < μ`, `c_w > 0`,
  `R * μ > c_w`, and `0 ≤ C_I`).
- `IsValidStrategy`, `balkProb`: mixed strategies `(P_I, P_J)` on the 2-simplex.
- `naorThreshold`: Naor's optimal joining threshold `n_e = max {q ∈ ℕ : q < R * μ / c_w}`.
- `trafficIntensity`, `belowTrafficIntensity`, `aboveTrafficIntensity`: system and state-dependent
  traffic intensities `ρ`, `ρ_L`, `ρ_U`.
- `steadyStateProb0`, `steadyStateProb`: steady-state queue-length distribution `π_0` and `π_i`.
- `probQueueGe`, `probQueueLt`, `expectedQueue`, `condExpectedQueueLt`, `condExpectedQueueGe`:
  queue-length tail probabilities and conditional/unconditional expectations.
- `utilityInspect`, `utilityJoin`, `utilityDiff`: expected utilities `U_I`, `U_J`, and `U_{J-I}`.
- `IsNashEquilibrium`: symmetric Nash equilibrium condition for `(P_I, P_J)`.

## Source correspondence

- `PriceofInfo.tex`, Sections 1–2 (`sec:intro`, `sec:utility`),
  equations `\eqref{eqn:ne_def}`, `\eqref{eqn:VI}`, `\eqref{eqn:VJ}`, `\eqref{eqn:steadystate}`,
  `\eqref{eqn:pi_0}`, and Section 4 (`sec:find_eq`).

## Formalization Notes

- None in this module (see `Papers/arxiv_2503_13232/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2503_13232

noncomputable section

/-- Standing base parameters `(lam, mu, R, c_w)` for an underloaded M/M/1 strategic queue with
positive arrival rate `lam < mu`, positive waiting cost `c_w`, and non-trivial reward
`R * mu > c_w` ensuring `naorThreshold ≥ 1`. -/
def IsValidBaseParams (lam mu R c_w : ℝ) : Prop :=
  0 < lam ∧ lam < mu ∧ 0 < c_w ∧ c_w < R * mu

lemma isValidBaseParams_def (lam mu R c_w : ℝ) :
    IsValidBaseParams lam mu R c_w = (0 < lam ∧ lam < mu ∧ 0 < c_w ∧ c_w < R * mu) := by
  dsimp only [IsValidBaseParams]

@[simp]
lemma isValidBaseParams_iff {lam mu R c_w : ℝ} :
    IsValidBaseParams lam mu R c_w ↔ 0 < lam ∧ lam < mu ∧ 0 < c_w ∧ c_w < R * mu := by
  rw [isValidBaseParams_def]

/-- Standing full parameter tuple `(lam, mu, R, c_w, C_I)` including nonnegative inspection
cost `C_I ≥ 0`. -/
def IsValidParams (lam mu R c_w C_I : ℝ) : Prop :=
  IsValidBaseParams lam mu R c_w ∧ 0 ≤ C_I

lemma isValidParams_def (lam mu R c_w C_I : ℝ) :
    IsValidParams lam mu R c_w C_I = (IsValidBaseParams lam mu R c_w ∧ 0 ≤ C_I) := by
  dsimp only [IsValidParams]

@[simp]
lemma isValidParams_iff {lam mu R c_w C_I : ℝ} :
    IsValidParams lam mu R c_w C_I ↔ IsValidBaseParams lam mu R c_w ∧ 0 ≤ C_I := by
  rw [isValidParams_def]

lemma IsValidParams.toBase {lam mu R c_w C_I : ℝ} (h : IsValidParams lam mu R c_w C_I) :
    IsValidBaseParams lam mu R c_w :=
  h.1

lemma IsValidBaseParams.mu_pos {lam mu R c_w : ℝ} (h : IsValidBaseParams lam mu R c_w) :
    0 < mu :=
  lt_trans h.1 h.2.1

lemma IsValidBaseParams.reward_pos {lam mu R c_w : ℝ} (h : IsValidBaseParams lam mu R c_w) :
    0 < R := by
  have hmu : 0 < mu := h.mu_pos
  have hRmu : 0 < R * mu := lt_trans h.2.2.1 h.2.2.2
  exact pos_of_mul_pos_left hRmu hmu.le

/-- A mixed strategy `(P_I, P_J)` is valid if both probabilities are nonnegative and sum to at
most `1`, leaving balking probability `1 - P_I - P_J ≥ 0`. -/
def IsValidStrategy (P_I P_J : ℝ) : Prop :=
  0 ≤ P_I ∧ 0 ≤ P_J ∧ P_I + P_J ≤ 1

lemma isValidStrategy_def (P_I P_J : ℝ) :
    IsValidStrategy P_I P_J = (0 ≤ P_I ∧ 0 ≤ P_J ∧ P_I + P_J ≤ 1) := by
  dsimp only [IsValidStrategy]

@[simp]
lemma isValidStrategy_iff {P_I P_J : ℝ} :
    IsValidStrategy P_I P_J ↔ 0 ≤ P_I ∧ 0 ≤ P_J ∧ P_I + P_J ≤ 1 := by
  rw [isValidStrategy_def]

/-- Balking probability `P_B = 1 - P_I - P_J` associated with a mixed strategy `(P_I, P_J)`. -/
def balkProb (P_I P_J : ℝ) : ℝ :=
  1 - P_I - P_J

lemma balkProb_def (P_I P_J : ℝ) : balkProb P_I P_J = 1 - P_I - P_J := by
  dsimp only [balkProb]

@[simp]
lemma balkProb_apply (P_I P_J : ℝ) : balkProb P_I P_J = 1 - P_I - P_J := by
  rw [balkProb_def]

/-- Naor's optimal joining threshold `n_e = max {q ∈ ℕ : q < R * mu / c_w}` (`\eqref{eqn:ne_def}`),
represented as `⌈R * mu / c_w⌉₊ - 1`. -/
def naorThreshold (mu R c_w : ℝ) : ℕ :=
  Nat.ceil (R * mu / c_w) - 1

lemma naorThreshold_def (mu R c_w : ℝ) :
    naorThreshold mu R c_w = Nat.ceil (R * mu / c_w) - 1 := by
  dsimp only [naorThreshold]

/-- When `c_w > 0` and `R * mu > c_w`, Naor's threshold satisfies `naorThreshold mu R c_w ≥ 1`. -/
lemma one_le_naorThreshold {mu R c_w : ℝ} (hcw : 0 < c_w) (hR : c_w < R * mu) :
    1 ≤ naorThreshold mu R c_w := by
  have h1 : (1 : ℝ) < R * mu / c_w := (one_lt_div hcw).2 hR
  have hceil : 2 ≤ Nat.ceil (R * mu / c_w) := by
    by_contra hlt
    push Not at hlt
    have hle1 : Nat.ceil (R * mu / c_w) ≤ 1 := Nat.le_of_lt_succ hlt
    have hleR : R * mu / c_w ≤ (1 : ℕ) := Nat.ceil_le.1 hle1
    linarith
  rw [naorThreshold_def]
  omega

/-- Characterization `naorThreshold mu R c_w = n` for `n ≥ 1` and `c_w > 0`. -/
lemma naorThreshold_eq_iff {mu R c_w : ℝ} (hcw : 0 < c_w) {n : ℕ} (hn : 1 ≤ n) :
    naorThreshold mu R c_w = n ↔ (n : ℝ) * c_w < R * mu ∧ R * mu ≤ ((n + 1 : ℕ) : ℝ) * c_w := by
  rw [naorThreshold_def]
  have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
  constructor
  · intro h
    have hceil : Nat.ceil (R * mu / c_w) = n + 1 := by omega
    rw [Nat.ceil_eq_iff hne] at hceil
    simp only [Nat.add_sub_cancel] at hceil
    exact ⟨(lt_div_iff₀ hcw).1 hceil.1, (div_le_iff₀ hcw).1 hceil.2⟩
  · rintro ⟨hlt, hle⟩
    have hceil : Nat.ceil (R * mu / c_w) = n + 1 := by
      rw [Nat.ceil_eq_iff hne]
      simp only [Nat.add_sub_cancel]
      exact ⟨(lt_div_iff₀ hcw).2 hlt, (div_le_iff₀ hcw).2 hle⟩
    omega

/-- Strict lower bound `(naorThreshold mu R c_w : ℝ) * c_w < R * mu` when `c_w > 0` and
`R * mu > c_w`. -/
lemma naorThreshold_mul_lt {mu R c_w : ℝ} (hcw : 0 < c_w) (hR : c_w < R * mu) :
    (naorThreshold mu R c_w : ℝ) * c_w < R * mu := by
  have hn := one_le_naorThreshold hcw hR
  exact ((naorThreshold_eq_iff hcw hn).1 rfl).1

/-- Non-strict upper bound `R * mu ≤ ((naorThreshold mu R c_w + 1 : ℕ) : ℝ) * c_w` when
`c_w > 0` and `R * mu > c_w`. -/
lemma le_naorThreshold_add_one_mul {mu R c_w : ℝ} (hcw : 0 < c_w) (hR : c_w < R * mu) :
    R * mu ≤ ((naorThreshold mu R c_w + 1 : ℕ) : ℝ) * c_w := by
  have hn := one_le_naorThreshold hcw hR
  exact ((naorThreshold_eq_iff hcw hn).1 rfl).2

/-- System traffic intensity `ρ = lam / mu`. -/
def trafficIntensity (lam mu : ℝ) : ℝ :=
  lam / mu

lemma trafficIntensity_def (lam mu : ℝ) : trafficIntensity lam mu = lam / mu := by
  dsimp only [trafficIntensity]

@[simp]
lemma trafficIntensity_apply (lam mu : ℝ) : trafficIntensity lam mu = lam / mu := by
  rw [trafficIntensity_def]

/-- Effective traffic intensity `ρ_L = (P_I + P_J) * ρ` when the queue length is strictly below
`naorThreshold`. -/
def belowTrafficIntensity (lam mu P_I P_J : ℝ) : ℝ :=
  (P_I + P_J) * trafficIntensity lam mu

lemma belowTrafficIntensity_def (lam mu P_I P_J : ℝ) :
    belowTrafficIntensity lam mu P_I P_J = (P_I + P_J) * trafficIntensity lam mu := by
  dsimp only [belowTrafficIntensity]

@[simp]
lemma belowTrafficIntensity_apply (lam mu P_I P_J : ℝ) :
    belowTrafficIntensity lam mu P_I P_J = (P_I + P_J) * (lam / mu) := by
  rw [belowTrafficIntensity_def, trafficIntensity_apply]

/-- Effective traffic intensity `ρ_U = P_J * ρ` when the queue length is at least
`naorThreshold`. -/
def aboveTrafficIntensity (lam mu P_J : ℝ) : ℝ :=
  P_J * trafficIntensity lam mu

lemma aboveTrafficIntensity_def (lam mu P_J : ℝ) :
    aboveTrafficIntensity lam mu P_J = P_J * trafficIntensity lam mu := by
  dsimp only [aboveTrafficIntensity]

@[simp]
lemma aboveTrafficIntensity_apply (lam mu P_J : ℝ) :
    aboveTrafficIntensity lam mu P_J = P_J * (lam / mu) := by
  rw [aboveTrafficIntensity_def, trafficIntensity_apply]

/-- Steady-state empty-queue probability `π_0` (`\eqref{eqn:pi_0}`). -/
def steadyStateProb0 (lam mu R c_w P_I P_J : ℝ) : ℝ :=
  let n := naorThreshold mu R c_w
  let rL := belowTrafficIntensity lam mu P_I P_J
  let rU := aboveTrafficIntensity lam mu P_J
  ((1 - rL ^ n) / (1 - rL) + rL ^ n / (1 - rU))⁻¹

lemma steadyStateProb0_def (lam mu R c_w P_I P_J : ℝ) :
    steadyStateProb0 lam mu R c_w P_I P_J =
      let n := naorThreshold mu R c_w
      let rL := belowTrafficIntensity lam mu P_I P_J
      let rU := aboveTrafficIntensity lam mu P_J
      ((1 - rL ^ n) / (1 - rL) + rL ^ n / (1 - rU))⁻¹ := by
  dsimp only [steadyStateProb0]

/-- Steady-state probability `π_i` of observing queue length `i : ℕ` (`\eqref{eqn:steadystate}`). -/
def steadyStateProb (lam mu R c_w P_I P_J : ℝ) (i : ℕ) : ℝ :=
  let n := naorThreshold mu R c_w
  let rL := belowTrafficIntensity lam mu P_I P_J
  let rU := aboveTrafficIntensity lam mu P_J
  let p0 := steadyStateProb0 lam mu R c_w P_I P_J
  if i < n then rL ^ i * p0 else rL ^ n * rU ^ (i - n) * p0

lemma steadyStateProb_def (lam mu R c_w P_I P_J : ℝ) (i : ℕ) :
    steadyStateProb lam mu R c_w P_I P_J i =
      let n := naorThreshold mu R c_w
      let rL := belowTrafficIntensity lam mu P_I P_J
      let rU := aboveTrafficIntensity lam mu P_J
      let p0 := steadyStateProb0 lam mu R c_w P_I P_J
      if i < n then rL ^ i * p0 else rL ^ n * rU ^ (i - n) * p0 := by
  dsimp only [steadyStateProb]

/-- Steady-state tail probability `P(Q ≥ x)` for `x : ℕ`. -/
def probQueueGe (lam mu R c_w P_I P_J : ℝ) (x : ℕ) : ℝ :=
  ∑' i : ℕ, if x ≤ i then steadyStateProb lam mu R c_w P_I P_J i else 0

lemma probQueueGe_def (lam mu R c_w P_I P_J : ℝ) (x : ℕ) :
    probQueueGe lam mu R c_w P_I P_J x =
      ∑' i : ℕ, if x ≤ i then steadyStateProb lam mu R c_w P_I P_J i else 0 := by
  dsimp only [probQueueGe]

/-- Steady-state lower-tail probability `P(Q < x)` for `x : ℕ`. -/
def probQueueLt (lam mu R c_w P_I P_J : ℝ) (x : ℕ) : ℝ :=
  ∑ i ∈ Finset.range x, steadyStateProb lam mu R c_w P_I P_J i

lemma probQueueLt_def (lam mu R c_w P_I P_J : ℝ) (x : ℕ) :
    probQueueLt lam mu R c_w P_I P_J x =
      ∑ i ∈ Finset.range x, steadyStateProb lam mu R c_w P_I P_J i := by
  dsimp only [probQueueLt]

/-- Unconditional steady-state expected queue length `E[Q] = ∑_{i=0}^∞ i π_i`. -/
def expectedQueue (lam mu R c_w P_I P_J : ℝ) : ℝ :=
  ∑' i : ℕ, (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i

lemma expectedQueue_def (lam mu R c_w P_I P_J : ℝ) :
    expectedQueue lam mu R c_w P_I P_J =
      ∑' i : ℕ, (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i := by
  dsimp only [expectedQueue]

/-- Conditional expected queue length `E[Q | Q < n_e]` given the queue is below Naor's
threshold. -/
def condExpectedQueueLt (lam mu R c_w P_I P_J : ℝ) : ℝ :=
  let n := naorThreshold mu R c_w
  (∑ i ∈ Finset.range n, (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i) /
    probQueueLt lam mu R c_w P_I P_J n

lemma condExpectedQueueLt_def (lam mu R c_w P_I P_J : ℝ) :
    condExpectedQueueLt lam mu R c_w P_I P_J =
      let n := naorThreshold mu R c_w
      (∑ i ∈ Finset.range n, (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i) /
        probQueueLt lam mu R c_w P_I P_J n := by
  dsimp only [condExpectedQueueLt]

/-- Conditional expected queue length `E[Q | Q ≥ n_e]` given the queue is at or above Naor's
threshold. -/
def condExpectedQueueGe (lam mu R c_w P_I P_J : ℝ) : ℝ :=
  let n := naorThreshold mu R c_w
  (∑' i : ℕ, if n ≤ i then (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i else 0) /
    probQueueGe lam mu R c_w P_I P_J n

lemma condExpectedQueueGe_def (lam mu R c_w P_I P_J : ℝ) :
    condExpectedQueueGe lam mu R c_w P_I P_J =
      let n := naorThreshold mu R c_w
      (∑' i : ℕ, if n ≤ i then (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i else 0) /
        probQueueGe lam mu R c_w P_I P_J n := by
  dsimp only [condExpectedQueueGe]

/-- Expected utility `U_I(P_I, P_J)` of paying `C_I` to inspect the queue and then following
Naor's threshold policy (`\eqref{eqn:VI}`). -/
def utilityInspect (lam mu R c_w C_I P_I P_J : ℝ) : ℝ :=
  let n := naorThreshold mu R c_w
  probQueueLt lam mu R c_w P_I P_J n *
    (R - c_w * (condExpectedQueueLt lam mu R c_w P_I P_J + 1) / mu) - C_I

lemma utilityInspect_def (lam mu R c_w C_I P_I P_J : ℝ) :
    utilityInspect lam mu R c_w C_I P_I P_J =
      let n := naorThreshold mu R c_w
      probQueueLt lam mu R c_w P_I P_J n *
        (R - c_w * (condExpectedQueueLt lam mu R c_w P_I P_J + 1) / mu) - C_I := by
  dsimp only [utilityInspect]

/-- Expected utility `U_J(P_I, P_J)` of joining the queue blindly without inspecting
(`\eqref{eqn:VJ}`). -/
def utilityJoin (lam mu R c_w P_I P_J : ℝ) : ℝ :=
  R - c_w * (expectedQueue lam mu R c_w P_I P_J + 1) / mu

lemma utilityJoin_def (lam mu R c_w P_I P_J : ℝ) :
    utilityJoin lam mu R c_w P_I P_J =
      R - c_w * (expectedQueue lam mu R c_w P_I P_J + 1) / mu := by
  dsimp only [utilityJoin]

/-- Utility difference `U_{J-I}(P_I, P_J) = U_J(P_I, P_J) - U_I(P_I, P_J)`. -/
def utilityDiff (lam mu R c_w C_I P_I P_J : ℝ) : ℝ :=
  utilityJoin lam mu R c_w P_I P_J - utilityInspect lam mu R c_w C_I P_I P_J

lemma utilityDiff_def (lam mu R c_w C_I P_I P_J : ℝ) :
    utilityDiff lam mu R c_w C_I P_I P_J =
      utilityJoin lam mu R c_w P_I P_J - utilityInspect lam mu R c_w C_I P_I P_J := by
  dsimp only [utilityDiff]

/-- Symmetric Nash equilibrium condition: `(P_I, P_J)` is a valid mixed strategy and every pure
action played with positive probability achieves at least the payoff of all three pure actions
(`inspect`, `join`, `balk` with payoff `0`). -/
def IsNashEquilibrium (lam mu R c_w C_I P_I P_J : ℝ) : Prop :=
  IsValidStrategy P_I P_J ∧
    (0 < P_I →
      utilityJoin lam mu R c_w P_I P_J ≤ utilityInspect lam mu R c_w C_I P_I P_J ∧
      0 ≤ utilityInspect lam mu R c_w C_I P_I P_J) ∧
    (0 < P_J →
      utilityInspect lam mu R c_w C_I P_I P_J ≤ utilityJoin lam mu R c_w P_I P_J ∧
      0 ≤ utilityJoin lam mu R c_w P_I P_J) ∧
    (0 < balkProb P_I P_J →
      utilityInspect lam mu R c_w C_I P_I P_J ≤ 0 ∧
      utilityJoin lam mu R c_w P_I P_J ≤ 0)

lemma isNashEquilibrium_def (lam mu R c_w C_I P_I P_J : ℝ) :
    IsNashEquilibrium lam mu R c_w C_I P_I P_J =
      (IsValidStrategy P_I P_J ∧
        (0 < P_I →
          utilityJoin lam mu R c_w P_I P_J ≤ utilityInspect lam mu R c_w C_I P_I P_J ∧
          0 ≤ utilityInspect lam mu R c_w C_I P_I P_J) ∧
        (0 < P_J →
          utilityInspect lam mu R c_w C_I P_I P_J ≤ utilityJoin lam mu R c_w P_I P_J ∧
          0 ≤ utilityJoin lam mu R c_w P_I P_J) ∧
        (0 < balkProb P_I P_J →
          utilityInspect lam mu R c_w C_I P_I P_J ≤ 0 ∧
          utilityJoin lam mu R c_w P_I P_J ≤ 0)) := by
  dsimp only [IsNashEquilibrium]

end

end Papers.arxiv_2503_13232
