module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huimin Hu, Ruihong Jiang, Yanqing Xu,
Jiarui Ma, Fang Fang, "Average AoI in Pinching Antenna-assisted WPCNs with Probabilistic
LoS Blockage", arXiv:2511.05947 (v1), https://arxiv.org/abs/2511.05947.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Renewal.Reward.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2511_05947.RenewalMoments

/-!
# Staircase AoI Process and Renewal-Reward Convergence

This module formalizes Section II.D (Eq. (10)), Figure 2 (`PA-aided_AoI.eps`), and Section III
(Eqs. (11)–(14) and the first equality of Eq. (17)) of `arXiv:2511.05947v1` under standard Lean
axioms:

1. **Discrete-slot AoI evolution and per-cycle area**: instantaneous AoI $A(t) = t - U(t)$,
   one-slot reset/increment recursion, per-cycle staircase polygon area
   $Q_m = \frac{S_m(S_m + 1)}{2}\Delta_T^2$, finite-horizon cycle averages, and the reduction of
   $\bar{A} = \frac{\mathbb{E}[Q]}{\Delta_T \mathbb{E}[S]}$ to
   $\frac{\Delta_T}{2}\left(\frac{\mathbb{E}[S^2]}{\mathbb{E}[S]} + 1\right)$.
2. **Continuous-time staircase AoI process and exact interval integration**: the right-continuous
   staircase trajectory $\Delta(\tau, \omega)$ matching Fig. 2, its partial-cycle area
   `partialStaircaseArea`, the cumulative area process `cumulativeStaircaseAoI`, exact equality
   with $\int_0^t \Delta(\tau, \omega)\,d\tau$ along every nonexplosive path, and pathwise
   sandwiching between `completedRenewalReward` and `inclusiveRenewalReward`.
3. **Almost-sure and expected renewal-reward convergence**: almost-sure reception rate
   $\frac{M(t)}{t} \to \frac{1}{\Delta_T \mathbb{E}[S]}$, and almost-sure and expected time-average
   AoI convergence for `cumulativeStaircaseAoI` and $\int_0^t \Delta(\tau, \omega)\,d\tau$.

## Main declarations

* `aoiAt`, `slotAoI`, `cycleSlotAoI`, `cycleAoIArea`, `sum_cycleSlotAoI_area_eq_cycleAoIArea`:
  discrete AoI evolution and exact per-cycle staircase polygon area $Q_m$.
* `finiteHorizonAoI`, `finiteHorizonAoIFromCycles`, `expectedCycleAoIArea`, `timeAverageAoI`,
  `averageAoIFromMoments`, `averageAoIFromMoments_eq`,
  `averageAoIFromMoments_lt_expectedCycleAoIArea`: finite-horizon and steady-state formulas.
* `cycleDuration`, `cycleReward`, `staircaseAoI`, `partialStaircaseArea`,
  `cumulativeStaircaseAoI`, `intervalIntegral_staircaseAoI_eq_cumulativeStaircaseAoI`: continuous-
  time staircase AoI process, sandwich bounds, and exact interval integration.
* `ae_tendsto_renewalCountNat_div_cycleDuration`, `ae_tendsto_cumulativeStaircaseAoI_div`,
  `ae_tendsto_intervalIntegral_staircaseAoI_div`, `tendsto_integral_cumulativeStaircaseAoI_div`,
  `tendsto_integral_intervalIntegral_staircaseAoI_div`: almost-sure and expected renewal-reward
  convergence theorems (all inside `namespace Papers.arxiv_2511_05947`).

## Source correspondence

* §II.D, Eq. (10) (`AoI_PA_WPCN.tex:268-274`): `aoiAt`, `slotAoI`, `cycleSlotAoI`.
* Fig. 2, Eq. (13) (`AoI_PA_WPCN.tex:260-265,301-305`): `cycleAoIArea`,
  `sum_slot_aoi_area_eq_cycleAoIArea`, `sum_cycleSlotAoI_area_eq_cycleAoIArea`, `staircaseAoI`,
  `partialStaircaseArea`, `cumulativeStaircaseAoI`,
  `intervalIntegral_staircaseAoI_eq_cumulativeStaircaseAoI`.
* Eq. (11) (`AoI_PA_WPCN.tex:285-292`): `finiteHorizonAoI`, `finiteHorizonAoIFromCycles`,
  `finiteHorizonAoIFromCycles_eq_mul_mean`.
* §III, Eq. (12) (`AoI_PA_WPCN.tex:294-298`): `timeAverageAoI`,
  `ae_tendsto_renewalCountNat_div_cycleDuration`, `ae_tendsto_cumulativeStaircaseAoI_div`,
  `ae_tendsto_intervalIntegral_staircaseAoI_div`, `tendsto_integral_cumulativeStaircaseAoI_div`,
  `tendsto_integral_intervalIntegral_staircaseAoI_div`.
* Eq. (14), Eq. (17) first equality (`AoI_PA_WPCN.tex:307-311,366`):
  `expectedCycleAoIArea`, `averageAoIFromMoments`, `averageAoIFromMoments_eq`,
  `averageAoIFromMoments_lt_expectedCycleAoIArea`, `integral_cycleReward_eq_expectedCycleAoIArea`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05947

open MeasureTheory ProbabilityTheory Filter Set Topology TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Discrete AoI Evolution and Algebraic Formulas -/

section DiscreteAoI

/-- Instantaneous Age of Information $A(t) = t - U(t)$ for observation time `t` and last received
packet generation time `U_t`. -/
@[nolint defsWithUnderscore]
def aoiAt (t U_t : ℝ) : ℝ := t - U_t

/-- Unfolding equation for `aoiAt`. -/
theorem aoiAt_def (t U_t : ℝ) : aoiAt t U_t = t - U_t := by rfl

/-- At generation time $t = U(t)$, the instantaneous AoI vanishes. -/
@[simp, grind =]
theorem aoiAt_self (t : ℝ) : aoiAt t t = 0 := by rw [aoiAt_def, sub_self]

/-- Single-slot AoI update: resets to $\Delta_T$ on successful reception, else increments by
$\Delta_T$. -/
@[nolint defsWithUnderscore]
def slotAoI (A_prev Δ_T : ℝ) (success : Bool) : ℝ :=
  if success then Δ_T else A_prev + Δ_T

/-- Unfolding equation for `slotAoI`. -/
theorem slotAoI_def (A_prev Δ_T : ℝ) (success : Bool) :
    slotAoI A_prev Δ_T success = if success then Δ_T else A_prev + Δ_T := by rfl

/-- Upon successful reception (`success = true`), the slot AoI resets to `Δ_T`. -/
@[simp, grind =]
theorem slotAoI_true (A_prev Δ_T : ℝ) : slotAoI A_prev Δ_T true = Δ_T := by rw [slotAoI_def]; rfl

/-- Upon a non-reception slot (`success = false`), the slot AoI increases by `Δ_T`. -/
@[simp, grind =]
theorem slotAoI_false (A_prev Δ_T : ℝ) : slotAoI A_prev Δ_T false = A_prev + Δ_T := by
  rw [slotAoI_def]; rfl

/-- AoI sequence across a renewal cycle starting from initial age `A_init`: slot `1` resets to
$\Delta_T$, and each subsequent slot increments by $\Delta_T$. -/
@[nolint defsWithUnderscore]
def cycleSlotAoI (A_init Δ_T : ℝ) : ℕ → ℝ
  | 0 => A_init
  | 1 => slotAoI A_init Δ_T true
  | j + 2 => slotAoI (cycleSlotAoI A_init Δ_T (j + 1)) Δ_T false

/-- At index `0`, `cycleSlotAoI` equals the pre-reset age `A_init`. -/
@[simp, grind =]
theorem cycleSlotAoI_zero (A_init Δ_T : ℝ) : cycleSlotAoI A_init Δ_T 0 = A_init := by rfl

/-- At slot `1` (the reset slot), `cycleSlotAoI` equals `Δ_T`. -/
@[simp, grind =]
theorem cycleSlotAoI_one (A_init Δ_T : ℝ) : cycleSlotAoI A_init Δ_T 1 = Δ_T := by
  rw [cycleSlotAoI, slotAoI_true]

/-- On subsequent slots within a cycle, `cycleSlotAoI` advances by `Δ_T`. -/
@[simp, grind =]
theorem cycleSlotAoI_succ_succ (A_init Δ_T : ℝ) (j : ℕ) :
    cycleSlotAoI A_init Δ_T (j + 2) = cycleSlotAoI A_init Δ_T (j + 1) + Δ_T := by
  rw [cycleSlotAoI, slotAoI_false]

/-- Closed-form slot AoI during a cycle: at the `(j + 1)`-st slot, the AoI is
`((j : ℝ) + 1) * Δ_T`. -/
theorem cycleSlotAoI_eq_mul (A_init Δ_T : ℝ) (j : ℕ) :
    cycleSlotAoI A_init Δ_T (j + 1) = ((j : ℝ) + 1) * Δ_T := by
  induction j with
  | zero => simp
  | succ k ih => rw [cycleSlotAoI_succ_succ, ih]; push_cast; ring

/-- Area $Q_m = \frac{S_m(S_m + 1)}{2}\Delta_T^2$ under the AoI staircase curve over a cycle of
`S_m` slots of duration `Δ_T`. -/
@[nolint defsWithUnderscore]
def cycleAoIArea (S_m : ℕ) (Δ_T : ℝ) : ℝ := (S_m : ℝ) * ((S_m : ℝ) + 1) / 2 * Δ_T ^ 2

/-- Unfolding equation for `cycleAoIArea`. -/
theorem cycleAoIArea_def (S_m : ℕ) (Δ_T : ℝ) :
    cycleAoIArea S_m Δ_T = (S_m : ℝ) * ((S_m : ℝ) + 1) / 2 * Δ_T ^ 2 := by rfl

/-- A zero-slot cycle contributes zero AoI area. -/
@[simp, grind =]
theorem cycleAoIArea_zero (Δ_T : ℝ) : cycleAoIArea 0 Δ_T = 0 := by rw [cycleAoIArea_def]; simp

/-- One-slot increment identity for `cycleAoIArea`. -/
theorem cycleAoIArea_succ (S_m : ℕ) (Δ_T : ℝ) :
    cycleAoIArea (S_m + 1) Δ_T = cycleAoIArea S_m Δ_T + ((S_m : ℝ) + 1) * Δ_T ^ 2 := by
  rw [cycleAoIArea_def, cycleAoIArea_def]; push_cast; ring

/-- The per-cycle AoI area is always nonnegative. -/
theorem cycleAoIArea_nonneg (S_m : ℕ) (Δ_T : ℝ) : 0 ≤ cycleAoIArea S_m Δ_T := by
  rw [cycleAoIArea_def]; positivity

/-- The per-cycle AoI area is monotone nondecreasing in the cycle slot count `S_m`. -/
theorem cycleAoIArea_mono {m n : ℕ} (hmn : m ≤ n) (Δ_T : ℝ) :
    cycleAoIArea m Δ_T ≤ cycleAoIArea n Δ_T := by
  rw [cycleAoIArea_def, cycleAoIArea_def]
  have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hmul : (m : ℝ) * ((m : ℝ) + 1) ≤ (n : ℝ) * ((n : ℝ) + 1) :=
    mul_le_mul hcast (by linarith) (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul (by positivity)) (sq_nonneg Δ_T)

/-- Summing the rectangular areas `((j + 1) * Δ_T) * Δ_T` over `j < S_m` gives `cycleAoIArea`. -/
theorem sum_slot_aoi_area_eq_cycleAoIArea (S_m : ℕ) (Δ_T : ℝ) :
    (∑ j ∈ Finset.range S_m, ((j : ℝ) + 1) * Δ_T * Δ_T) = cycleAoIArea S_m Δ_T := by
  induction S_m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, cycleAoIArea_succ]; ring

/-- Summing `cycleSlotAoI A_init Δ_T (j + 1) * Δ_T` over `S_m` slots yields `cycleAoIArea`. -/
theorem sum_cycleSlotAoI_area_eq_cycleAoIArea (A_init Δ_T : ℝ) (S_m : ℕ) :
    (∑ j ∈ Finset.range S_m, cycleSlotAoI A_init Δ_T (j + 1) * Δ_T) = cycleAoIArea S_m Δ_T := by
  simp_rw [cycleSlotAoI_eq_mul]
  exact sum_slot_aoi_area_eq_cycleAoIArea S_m Δ_T

/-- Finite-horizon discrete time-average AoI $\frac{1}{T} \sum_{t=1}^T A(t)$. -/
@[nolint defsWithUnderscore]
def finiteHorizonAoI (A : ℕ → ℝ) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, A (t + 1)

/-- Unfolding equation for `finiteHorizonAoI`. -/
theorem finiteHorizonAoI_def (A : ℕ → ℝ) (T : ℕ) :
    finiteHorizonAoI A T = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, A (t + 1) := by rfl

/-- Finite-horizon average AoI expressed from `M` cycle areas over horizon `T`. -/
@[nolint defsWithUnderscore]
def finiteHorizonAoIFromCycles (Q : ℕ → ℝ) (M : ℕ) (T : ℝ) : ℝ :=
  (1 / T) * ∑ m ∈ Finset.range M, Q m

/-- Unfolding equation for `finiteHorizonAoIFromCycles`. -/
theorem finiteHorizonAoIFromCycles_def (Q : ℕ → ℝ) (M : ℕ) (T : ℝ) :
    finiteHorizonAoIFromCycles Q M T = (1 / T) * ∑ m ∈ Finset.range M, Q m := by rfl

/-- Algebraic factorization $\frac{1}{T}\sum_{m=1}^M Q_m = \frac{M}{T}\left(\frac{1}{M}\sum_{m=1}^M
Q_m\right)$. -/
theorem finiteHorizonAoIFromCycles_eq_mul_mean (Q : ℕ → ℝ) {M : ℕ} (hM : M ≠ 0) (T : ℝ) :
    finiteHorizonAoIFromCycles Q M T =
      ((M : ℝ) / T) * ((1 / (M : ℝ)) * ∑ m ∈ Finset.range M, Q m) := by
  rw [finiteHorizonAoIFromCycles_def]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  by_cases hT : T = 0
  · simp [hT]
  · field_simp [hM', hT]

/-- Expected per-cycle AoI polygon area $\mathbb{E}[Q] = \frac{\mathbb{E}[S^2] + \mathbb{E}[S]}{2}
\Delta_T^2$. -/
@[nolint defsWithUnderscore]
def expectedCycleAoIArea (ES ES2 Δ_T : ℝ) : ℝ := (ES2 + ES) / 2 * Δ_T ^ 2

/-- Unfolding equation for `expectedCycleAoIArea`. -/
theorem expectedCycleAoIArea_def (ES ES2 Δ_T : ℝ) :
    expectedCycleAoIArea ES ES2 Δ_T = (ES2 + ES) / 2 * Δ_T ^ 2 := by rfl

/-- Steady-state time-average AoI $\bar{A} = \frac{\mathbb{E}[Q]}{\Delta_T \mathbb{E}[S]}$. -/
@[nolint defsWithUnderscore]
def timeAverageAoI (EQ ES Δ_T : ℝ) : ℝ := EQ / (Δ_T * ES)

/-- Unfolding equation for `timeAverageAoI`. -/
theorem timeAverageAoI_def (EQ ES Δ_T : ℝ) :
    timeAverageAoI EQ ES Δ_T = EQ / (Δ_T * ES) := by rfl

/-- Steady-state average AoI obtained by substituting `expectedCycleAoIArea` into
`timeAverageAoI`. -/
@[nolint defsWithUnderscore]
def averageAoIFromMoments (ES ES2 Δ_T : ℝ) : ℝ :=
  timeAverageAoI (expectedCycleAoIArea ES ES2 Δ_T) ES Δ_T

/-- Unfolding equation for `averageAoIFromMoments`. -/
theorem averageAoIFromMoments_def (ES ES2 Δ_T : ℝ) :
    averageAoIFromMoments ES ES2 Δ_T =
      timeAverageAoI (expectedCycleAoIArea ES ES2 Δ_T) ES Δ_T := by rfl

/-- Algebraic reduction of `averageAoIFromMoments` to
$\frac{\Delta_T}{2}\left(\frac{\mathbb{E}[S^2]}{\mathbb{E}[S]} + 1\right)$. -/
theorem averageAoIFromMoments_eq {ES ES2 Δ_T : ℝ} (hΔ : Δ_T ≠ 0) (hES : ES ≠ 0) :
    averageAoIFromMoments ES ES2 Δ_T = (Δ_T / 2) * (ES2 / ES + 1) := by
  rw [averageAoIFromMoments_def, timeAverageAoI_def, expectedCycleAoIArea_def]
  field_simp [hΔ, hES]

/-- Whenever $\Delta_T > 0$, $\mathbb{E}[S] > 0$, $\mathbb{E}[S^2] \ge 0$, and
$\Delta_T \mathbb{E}[S] > 1$, the normalized average AoI `averageAoIFromMoments` is strictly
smaller than the unnormalized expected cycle area `expectedCycleAoIArea` (Eq. (14),
`AoI_PA_WPCN.tex:309`). -/
theorem averageAoIFromMoments_lt_expectedCycleAoIArea {ES ES2 Δ_T : ℝ}
    (hΔ : 0 < Δ_T) (hES : 0 < ES) (hES2 : 0 ≤ ES2) (hnorm : 1 < Δ_T * ES) :
    averageAoIFromMoments ES ES2 Δ_T < expectedCycleAoIArea ES ES2 Δ_T := by
  have hQ : 0 < expectedCycleAoIArea ES ES2 Δ_T := by
    rw [expectedCycleAoIArea_def]
    have hsum : 0 < ES2 + ES := by linarith
    positivity
  rw [averageAoIFromMoments_def, timeAverageAoI_def, div_lt_iff₀ (mul_pos hΔ hES)]
  exact lt_mul_of_one_lt_right hQ hnorm

end DiscreteAoI

/-! ### 2. Continuous-Time Staircase AoI Process and Exact Interval Integration -/

section StaircaseProcess

variable {Ω : Type*}

/-- Physical duration $L_n(\omega) = S_n(\omega) \Delta_T \in \mathbb{R}_{\ge 0}$ of the `n`-th
inter-reception renewal cycle. -/
@[nolint defsWithUnderscore]
def cycleDuration (S : ℕ → Ω → ℕ) (Δ_T : ℝ) (hΔ : 0 ≤ Δ_T) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  ⟨(S n ω : ℝ) * Δ_T, mul_nonneg (Nat.cast_nonneg _) hΔ⟩

/-- Real coercion of `cycleDuration`. -/
@[simp, grind =]
theorem coe_cycleDuration (S : ℕ → Ω → ℕ) (Δ_T : ℝ) (hΔ : 0 ≤ Δ_T) (n : ℕ) (ω : Ω) :
    (cycleDuration S Δ_T hΔ n ω : ℝ) = (S n ω : ℝ) * Δ_T := by rfl

/-- Measurability of `cycleDuration S Δ_T hΔ n` when `S n` is measurable. -/
@[fun_prop]
theorem measurable_cycleDuration [MeasurableSpace Ω] {S : ℕ → Ω → ℕ} {Δ_T : ℝ} (hΔ : 0 ≤ Δ_T)
    {n : ℕ} (hS : Measurable (S n)) :
    Measurable (cycleDuration S Δ_T hΔ n) :=
  Measurable.subtype_mk ((Measurable.of_discrete.comp hS).mul_const Δ_T)

/-- For `Δ_T > 0`, a cycle has zero duration if and only if its slot count vanishes. -/
theorem cycleDuration_eq_zero_iff {S : ℕ → Ω → ℕ} {Δ_T : ℝ} (hΔ : 0 < Δ_T) (n : ℕ) (ω : Ω) :
    cycleDuration S Δ_T hΔ.le n ω = 0 ↔ S n ω = 0 := by
  rw [← NNReal.coe_eq_zero, coe_cycleDuration, mul_eq_zero]
  simp [hΔ.ne']

/-- Per-cycle AoI polygon reward $Q_n(\omega) = \frac{S_n(\omega)(S_n(\omega) + 1)}{2} \Delta_T^2$
associated with the `n`-th inter-reception cycle. -/
@[nolint defsWithUnderscore]
def cycleReward (S : ℕ → Ω → ℕ) (Δ_T : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  cycleAoIArea (S n ω) Δ_T

/-- Unfolding equation for `cycleReward`. -/
theorem cycleReward_def (S : ℕ → Ω → ℕ) (Δ_T : ℝ) (n : ℕ) (ω : Ω) :
    cycleReward S Δ_T n ω = cycleAoIArea (S n ω) Δ_T := by rfl

/-- Measurability of `cycleReward S Δ_T n` when `S n` is measurable. -/
@[fun_prop]
theorem measurable_cycleReward [MeasurableSpace Ω] {S : ℕ → Ω → ℕ} (Δ_T : ℝ) {n : ℕ}
    (hS : Measurable (S n)) :
    Measurable (cycleReward S Δ_T n) :=
  (Measurable.of_discrete (f := fun k : ℕ ↦ cycleAoIArea k Δ_T)).comp hS

/-- Every cycle reward `cycleReward S Δ_T n ω` is nonnegative. -/
theorem cycleReward_nonneg (S : ℕ → Ω → ℕ) (Δ_T : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ cycleReward S Δ_T n ω :=
  cycleAoIArea_nonneg (S n ω) Δ_T

/-- Continuous-time right-continuous staircase AoI process $\Delta(\tau, \omega)$: within the
`m`-th cycle $[t_m, t_{m+1})$ at elapsed time $r = \tau - t_m \ge 0$, the age equals
$(\lfloor r / \Delta_T \rfloor + 1) \Delta_T$ (and `0` for $\tau < 0$). -/
@[nolint defsWithUnderscore]
def staircaseAoI (S : ℕ → Ω → ℕ) (Δ_T : ℝ) (hΔ : 0 < Δ_T) (τ : ℝ) (ω : Ω) : ℝ :=
  if hτ : 0 ≤ τ then
    let L := cycleDuration S Δ_T hΔ.le
    let m := renewalCountNat L ⟨τ, hτ⟩ ω
    let r := τ - (arrival L m ω : ℝ)
    ((⌊r / Δ_T⌋₊ : ℝ) + 1) * Δ_T
  else 0

/-- Unfolding equation for `staircaseAoI`. -/
theorem staircaseAoI_def (S : ℕ → Ω → ℕ) (Δ_T : ℝ) (hΔ : 0 < Δ_T) (τ : ℝ) (ω : Ω) :
    staircaseAoI S Δ_T hΔ τ ω =
      if hτ : 0 ≤ τ then
        let L := cycleDuration S Δ_T hΔ.le
        let m := renewalCountNat L ⟨τ, hτ⟩ ω
        let r := τ - (arrival L m ω : ℝ)
        ((⌊r / Δ_T⌋₊ : ℝ) + 1) * Δ_T
      else 0 := by rfl

/-- Area accumulated under the staircase curve over elapsed within-cycle duration `r ≥ 0`:
`⌊r / Δ_T⌋₊` completed slots plus the current partial slot (and `0` for `r < 0`). -/
@[nolint defsWithUnderscore]
def partialStaircaseArea (Δ_T r : ℝ) : ℝ :=
  if 0 ≤ r then
    let k := ⌊r / Δ_T⌋₊
    cycleAoIArea k Δ_T + ((k : ℝ) + 1) * Δ_T * (r - (k : ℝ) * Δ_T)
  else 0

/-- Unfolding equation for `partialStaircaseArea`. -/
theorem partialStaircaseArea_def (Δ_T r : ℝ) :
    partialStaircaseArea Δ_T r =
      if 0 ≤ r then
        let k := ⌊r / Δ_T⌋₊
        cycleAoIArea k Δ_T + ((k : ℝ) + 1) * Δ_T * (r - (k : ℝ) * Δ_T)
      else 0 := by rfl

/-- Zero elapsed duration contributes zero partial staircase area. -/
@[simp, grind =]
theorem partialStaircaseArea_zero (Δ_T : ℝ) : partialStaircaseArea Δ_T 0 = 0 := by
  rw [partialStaircaseArea_def]; simp

/-- For nonnegative slot duration `Δ_T ≥ 0`, `partialStaircaseArea Δ_T r` is nonnegative. -/
theorem partialStaircaseArea_nonneg {Δ_T : ℝ} (hΔ : 0 ≤ Δ_T) (r : ℝ) :
    0 ≤ partialStaircaseArea Δ_T r := by
  rw [partialStaircaseArea_def]
  split_ifs with hr
  · rcases eq_or_lt_of_le hΔ with rfl | hΔpos
    · simp
    · have hfl : (⌊r / Δ_T⌋₊ : ℝ) * Δ_T ≤ r :=
        (le_div_iff₀ hΔpos).mp (Nat.floor_le (div_nonneg hr hΔpos.le))
      have hsub : 0 ≤ r - (⌊r / Δ_T⌋₊ : ℝ) * Δ_T := sub_nonneg.mpr hfl
      exact add_nonneg (cycleAoIArea_nonneg _ _) (by positivity)
  · exact le_rfl

/-- At an exact integer multiple `r = n * Δ_T` (with `Δ_T > 0`), `partialStaircaseArea` equals
`cycleAoIArea n Δ_T`. -/
theorem partialStaircaseArea_mul_nat {Δ_T : ℝ} (hΔ : 0 < Δ_T) (n : ℕ) :
    partialStaircaseArea Δ_T ((n : ℝ) * Δ_T) = cycleAoIArea n Δ_T := by
  rw [partialStaircaseArea_def, ite_eq_left (mul_nonneg (Nat.cast_nonneg n) hΔ.le)]
  have hdiv : (n : ℝ) * Δ_T / Δ_T = (n : ℝ) := mul_div_cancel_right₀ (n : ℝ) hΔ.ne'
  simp [hdiv]

/-- For `Δ_T > 0` and `0 ≤ r ≤ n * Δ_T`, the partial staircase area does not exceed
`cycleAoIArea n Δ_T`. -/
theorem partialStaircaseArea_le_cycleAoIArea {Δ_T : ℝ} (hΔ : 0 < Δ_T) {n : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hrn : r ≤ (n : ℝ) * Δ_T) :
    partialStaircaseArea Δ_T r ≤ cycleAoIArea n Δ_T := by
  rw [partialStaircaseArea_def, ite_eq_left hr0]
  dsimp only
  set k := ⌊r / Δ_T⌋₊
  have hkn : k ≤ n := Nat.floor_le_of_le ((div_le_iff₀ hΔ).mpr hrn)
  rcases eq_or_lt_of_le hkn with hkeq | hklt
  · have hfl : (k : ℝ) * Δ_T ≤ r := (le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg hr0 hΔ.le))
    have hreq : r = (n : ℝ) * Δ_T := le_antisymm hrn (hkeq ▸ hfl)
    rw [hkeq, hreq, sub_self, mul_zero, add_zero]
  · have hrem : r - (k : ℝ) * Δ_T ≤ Δ_T := by
      have hmul : r < ((k : ℝ) + 1) * Δ_T := (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one (r / Δ_T))
      linarith
    have hterm : ((k : ℝ) + 1) * Δ_T * (r - (k : ℝ) * Δ_T) ≤ ((k : ℝ) + 1) * Δ_T * Δ_T :=
      mul_le_mul_of_nonneg_left hrem (by positivity)
    have hstep :
        cycleAoIArea k Δ_T + ((k : ℝ) + 1) * Δ_T * (r - (k : ℝ) * Δ_T) ≤
          cycleAoIArea (k + 1) Δ_T := by
      rw [cycleAoIArea_succ]; linarith
    exact hstep.trans (cycleAoIArea_mono (Nat.succ_le_of_lt hklt) Δ_T)

/-- Cumulative area under the staircase AoI curve up to horizon `t : ℝ≥0`: all completed cycle
areas plus the partial staircase area in the straddling cycle. -/
@[nolint defsWithUnderscore]
def cumulativeStaircaseAoI (S : ℕ → Ω → ℕ) (Δ_T : ℝ) (hΔ : 0 ≤ Δ_T) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let L := cycleDuration S Δ_T hΔ
  completedRenewalReward L (cycleReward S Δ_T) t ω +
    partialStaircaseArea Δ_T ((t : ℝ) - (arrival L (renewalCountNat L t ω) ω : ℝ))

/-- Unfolding equation for `cumulativeStaircaseAoI`. -/
theorem cumulativeStaircaseAoI_def (S : ℕ → Ω → ℕ) (Δ_T : ℝ) (hΔ : 0 ≤ Δ_T) (t : ℝ≥0) (ω : Ω) :
    cumulativeStaircaseAoI S Δ_T hΔ t ω =
      completedRenewalReward (cycleDuration S Δ_T hΔ) (cycleReward S Δ_T) t ω +
        partialStaircaseArea Δ_T
          ((t : ℝ) -
            (arrival (cycleDuration S Δ_T hΔ)
              (renewalCountNat (cycleDuration S Δ_T hΔ) t ω) ω : ℝ)) := by rfl

/-- Lower sandwich bound: `completedRenewalReward ≤ cumulativeStaircaseAoI` everywhere. -/
theorem completedRenewalReward_le_cumulativeStaircaseAoI (S : ℕ → Ω → ℕ) {Δ_T : ℝ}
    (hΔ : 0 ≤ Δ_T) (t : ℝ≥0) (ω : Ω) :
    completedRenewalReward (cycleDuration S Δ_T hΔ) (cycleReward S Δ_T) t ω ≤
      cumulativeStaircaseAoI S Δ_T hΔ t ω := by
  rw [cumulativeStaircaseAoI_def]
  exact le_add_of_nonneg_right (partialStaircaseArea_nonneg hΔ _)

/-- Upper sandwich bound: along every nonexplosive trajectory,
`cumulativeStaircaseAoI ≤ inclusiveRenewalReward`. -/
theorem cumulativeStaircaseAoI_le_inclusiveRenewalReward {S : ℕ → Ω → ℕ} {Δ_T : ℝ}
    (hΔ : 0 < Δ_T) {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival (cycleDuration S Δ_T hΔ.le) n ω) atTop atTop) (t : ℝ≥0) :
    cumulativeStaircaseAoI S Δ_T hΔ.le t ω ≤
      inclusiveRenewalReward (cycleDuration S Δ_T hΔ.le) (cycleReward S Δ_T) t ω := by
  set L := cycleDuration S Δ_T hΔ.le
  set m := renewalCountNat L t ω
  have hr0 : 0 ≤ (t : ℝ) - (arrival L m ω : ℝ) :=
    sub_nonneg.mpr (NNReal.coe_le_coe.mpr (arrival_renewalCountNat_le hω t))
  have hrn : (t : ℝ) - (arrival L m ω : ℝ) ≤ (S m ω : ℝ) * Δ_T := by
    have hlt' : (t : ℝ) < (arrival L m ω : ℝ) + (S m ω : ℝ) * Δ_T := by
      simpa [arrival_succ, L] using NNReal.coe_lt_coe.mpr (lt_arrival_renewalCountNat_succ hω t)
    linarith
  have hle := partialStaircaseArea_le_cycleAoIArea hΔ hr0 hrn
  rw [cumulativeStaircaseAoI_def, inclusiveRenewalReward_eq_add, cycleReward_def]
  linarith

private lemma ae_ne_const (b : ℝ) : ∀ᵐ τ : ℝ ∂volume, τ ≠ b := by
  rw [ae_iff]
  simpa only [not_not, Set.ofPred_eq_eq_singleton] using
    (measure_singleton b : volume ({b} : Set ℝ) = 0)

private lemma floor_staircase_eq_const_on_Ioo {Δ_T : ℝ} (hΔ : 0 < Δ_T) (a : ℝ) (j : ℕ) {b : ℝ}
    (hb : b ≤ a + ((j : ℝ) + 1) * Δ_T) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (a + (j : ℝ) * Δ_T) b) :
    ((⌊(τ - a) / Δ_T⌋₊ : ℝ) + 1) * Δ_T = ((j : ℝ) + 1) * Δ_T := by
  have hlow : (j : ℝ) ≤ (τ - a) / Δ_T := (le_div_iff₀ hΔ).mpr (by linarith [hτ.1])
  have hhigh : (τ - a) / Δ_T < (j : ℝ) + 1 := (div_lt_iff₀ hΔ).mpr (by linarith [hτ.2, hb])
  rw [(Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) hlow)).mpr ⟨hlow, hhigh⟩]

private lemma intervalIntegrable_and_integral_floor_step {Δ_T : ℝ} (hΔ : 0 < Δ_T) (a : ℝ) (j : ℕ)
    {b : ℝ} (hlo : a + (j : ℝ) * Δ_T ≤ b) (hhi : b ≤ a + ((j : ℝ) + 1) * Δ_T) :
    IntervalIntegrable (fun τ ↦ ((⌊(τ - a) / Δ_T⌋₊ : ℝ) + 1) * Δ_T) volume
        (a + (j : ℝ) * Δ_T) b ∧
      ∫ τ in (a + (j : ℝ) * Δ_T)..b, ((⌊(τ - a) / Δ_T⌋₊ : ℝ) + 1) * Δ_T =
        ((j : ℝ) + 1) * Δ_T * (b - (a + (j : ℝ) * Δ_T)) := by
  have hae : ∀ᵐ τ ∂volume, τ ∈ Set.uIoc (a + (j : ℝ) * Δ_T) b →
      ((⌊(τ - a) / Δ_T⌋₊ : ℝ) + 1) * Δ_T = ((j : ℝ) + 1) * Δ_T := by
    filter_upwards [ae_ne_const b] with τ hτne hτmem
    rw [Set.uIoc_of_le hlo] at hτmem
    exact floor_staircase_eq_const_on_Ioo hΔ a j hhi ⟨hτmem.1, lt_of_le_of_ne hτmem.2 hτne⟩
  refine ⟨intervalIntegrable_const.congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun τ hτ hmem ↦ (hτ hmem).symm)), ?_⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

private lemma intervalIntegrable_and_integral_floor_nat {Δ_T : ℝ} (hΔ : 0 < Δ_T) (a : ℝ) (k : ℕ) :
    IntervalIntegrable (fun τ ↦ ((⌊(τ - a) / Δ_T⌋₊ : ℝ) + 1) * Δ_T) volume
        a (a + (k : ℝ) * Δ_T) ∧
      ∫ τ in a..(a + (k : ℝ) * Δ_T), ((⌊(τ - a) / Δ_T⌋₊ : ℝ) + 1) * Δ_T =
        cycleAoIArea k Δ_T := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := intervalIntegrable_and_integral_floor_step hΔ a k
      (b := a + ((k + 1 : ℕ) : ℝ) * Δ_T) (by push_cast; linarith) (by push_cast; linarith)
    refine ⟨ih.1.trans hstep.1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hstep.1, ih.2, hstep.2,
      cycleAoIArea_succ]
    push_cast
    ring

private lemma intervalIntegrable_and_integral_floor_staircase {Δ_T : ℝ} (hΔ : 0 < Δ_T) (a : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    IntervalIntegrable (fun τ ↦ ((⌊(τ - a) / Δ_T⌋₊ : ℝ) + 1) * Δ_T) volume a (a + r) ∧
      ∫ τ in a..(a + r), ((⌊(τ - a) / Δ_T⌋₊ : ℝ) + 1) * Δ_T = partialStaircaseArea Δ_T r := by
  set k := ⌊r / Δ_T⌋₊
  have hlo : a + (k : ℝ) * Δ_T ≤ a + r := by
    linarith [(le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg hr hΔ.le))]
  have hhi : a + r ≤ a + ((k : ℝ) + 1) * Δ_T := by
    linarith [(div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one (r / Δ_T))]
  have hpref := intervalIntegrable_and_integral_floor_nat hΔ a k
  have htail := intervalIntegrable_and_integral_floor_step hΔ a k hlo hhi
  refine ⟨hpref.1.trans htail.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hpref.1 htail.1, hpref.2, htail.2,
    partialStaircaseArea_def, ite_eq_left hr]
  ring

private lemma intervalIntegrable_and_integral_staircase_subcycle {S : ℕ → Ω → ℕ} {Δ_T : ℝ}
    (hΔ : 0 < Δ_T) {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival (cycleDuration S Δ_T hΔ.le) n ω) atTop atTop)
    (k : ℕ) {u : ℝ}
    (hlo : (arrival (cycleDuration S Δ_T hΔ.le) k ω : ℝ) ≤ u)
    (hhi : u ≤ (arrival (cycleDuration S Δ_T hΔ.le) (k + 1) ω : ℝ)) :
    IntervalIntegrable (fun τ ↦ staircaseAoI S Δ_T hΔ τ ω) volume
        (arrival (cycleDuration S Δ_T hΔ.le) k ω : ℝ) u ∧
      ∫ τ in (arrival (cycleDuration S Δ_T hΔ.le) k ω : ℝ)..u, staircaseAoI S Δ_T hΔ τ ω =
        partialStaircaseArea Δ_T (u - (arrival (cycleDuration S Δ_T hΔ.le) k ω : ℝ)) := by
  set L := cycleDuration S Δ_T hΔ.le
  set a : ℝ := (arrival L k ω : ℝ)
  have hbase := intervalIntegrable_and_integral_floor_staircase hΔ a (sub_nonneg.mpr hlo)
  have hua : a + (u - a) = u := by ring
  rw [hua] at hbase
  have hae : ∀ᵐ τ ∂volume, τ ∈ Set.uIoc a u →
      staircaseAoI S Δ_T hΔ τ ω = ((⌊(τ - a) / Δ_T⌋₊ : ℝ) + 1) * Δ_T := by
    filter_upwards [ae_ne_const u] with τ hτne hτmem
    rw [Set.uIoc_of_le hlo] at hτmem
    have hτpos : 0 ≤ τ := le_trans (arrival L k ω).coe_nonneg hτmem.1.le
    have hcount : renewalCountNat L ⟨τ, hτpos⟩ ω = k :=
      (renewalCountNat_eq_iff hω).mpr
        ⟨NNReal.coe_le_coe.mp hτmem.1.le,
          NNReal.coe_lt_coe.mp (lt_of_lt_of_le (lt_of_le_of_ne hτmem.2 hτne) hhi)⟩
    rw [staircaseAoI_def, dite_eq_left hτpos]
    simp [L, a, hcount]
  refine ⟨hbase.1.congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun τ hτ hmem ↦ (hτ hmem).symm)), ?_⟩
  rw [intervalIntegral.integral_congr_ae hae, hbase.2]

private lemma intervalIntegrable_and_integral_staircase_arrival {S : ℕ → Ω → ℕ} {Δ_T : ℝ}
    (hΔ : 0 < Δ_T) {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival (cycleDuration S Δ_T hΔ.le) n ω) atTop atTop) (m : ℕ) :
    IntervalIntegrable (fun τ ↦ staircaseAoI S Δ_T hΔ τ ω) volume
        0 (arrival (cycleDuration S Δ_T hΔ.le) m ω : ℝ) ∧
      ∫ τ in (0 : ℝ)..(arrival (cycleDuration S Δ_T hΔ.le) m ω : ℝ), staircaseAoI S Δ_T hΔ τ ω =
        ∑ k ∈ Finset.range m, cycleReward S Δ_T k ω := by
  set L := cycleDuration S Δ_T hΔ.le
  induction m with
  | zero => simp
  | succ m ih =>
    have hlo : (arrival L m ω : ℝ) ≤ (arrival L (m + 1) ω : ℝ) := by
      rw [arrival_succ]; push_cast; linarith [(L m ω).coe_nonneg]
    have hstep := intervalIntegrable_and_integral_staircase_subcycle hΔ hω m hlo le_rfl
    have hdiff : (arrival L (m + 1) ω : ℝ) - (arrival L m ω : ℝ) = (S m ω : ℝ) * Δ_T := by
      rw [arrival_succ]; push_cast; simp [L]
    refine ⟨ih.1.trans hstep.1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hstep.1, ih.2, hstep.2, hdiff,
      partialStaircaseArea_mul_nat hΔ (S m ω), Finset.sum_range_succ, cycleReward_def]

/-- **Exact interval integral of the continuous-time staircase AoI process**: along every
nonexplosive sample path and for every horizon `t : ℝ≥0`, the Lebesgue interval integral
$\int_0^t \Delta(\tau, \omega)\,d\tau$ equals `cumulativeStaircaseAoI S Δ_T hΔ.le t ω`. -/
theorem intervalIntegral_staircaseAoI_eq_cumulativeStaircaseAoI {S : ℕ → Ω → ℕ} {Δ_T : ℝ}
    (hΔ : 0 < Δ_T) {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival (cycleDuration S Δ_T hΔ.le) n ω) atTop atTop) (t : ℝ≥0) :
    ∫ τ in (0 : ℝ)..(t : ℝ), staircaseAoI S Δ_T hΔ τ ω =
      cumulativeStaircaseAoI S Δ_T hΔ.le t ω := by
  set L := cycleDuration S Δ_T hΔ.le
  set m := renewalCountNat L t ω
  have hpref := intervalIntegrable_and_integral_staircase_arrival hΔ hω m
  have htail := intervalIntegrable_and_integral_staircase_subcycle hΔ hω m
    (NNReal.coe_le_coe.mpr (arrival_renewalCountNat_le hω t))
    (NNReal.coe_le_coe.mpr (lt_arrival_renewalCountNat_succ hω t).le)
  rw [← intervalIntegral.integral_add_adjacent_intervals hpref.1 htail.1, hpref.2, htail.2,
    cumulativeStaircaseAoI_def, completedRenewalReward_def]

private lemma measurable_eval_nat {α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {f : ℕ → Ω → α} {g : Ω → ℕ} (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    Measurable (fun ω ↦ f (g ω) ω) := by
  intro s hs
  have hpre : (fun ω ↦ f (g ω) ω) ⁻¹' s = ⋃ n : ℕ, (g ⁻¹' {n} ∩ f n ⁻¹' s) := by ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hg (MeasurableSet.singleton n)).inter (hf n hs)

/-- Measurability of `partialStaircaseArea Δ_T` on `ℝ`. -/
@[fun_prop]
theorem measurable_partialStaircaseArea (Δ_T : ℝ) : Measurable (partialStaircaseArea Δ_T) := by
  have heq : partialStaircaseArea Δ_T = fun r ↦
      if 0 ≤ r then
        cycleAoIArea ⌊r / Δ_T⌋₊ Δ_T +
          ((⌊r / Δ_T⌋₊ : ℝ) + 1) * Δ_T * (r - (⌊r / Δ_T⌋₊ : ℝ) * Δ_T)
      else 0 := by ext r; exact partialStaircaseArea_def Δ_T r
  rw [heq]
  refine Measurable.ite (measurableSet_le measurable_const measurable_id) ?_ measurable_const
  have hk : Measurable (fun r : ℝ ↦ ⌊r / Δ_T⌋₊) := (measurable_id.div_const Δ_T).nat_floor
  have hkR : Measurable (fun r : ℝ ↦ (⌊r / Δ_T⌋₊ : ℝ)) := Measurable.of_discrete.comp hk
  have h1 : Measurable (fun r : ℝ ↦ cycleAoIArea ⌊r / Δ_T⌋₊ Δ_T) :=
    (Measurable.of_discrete (f := fun k : ℕ ↦ cycleAoIArea k Δ_T)).comp hk
  exact h1.add (((hkR.add_const 1).mul_const Δ_T).mul (measurable_id.sub (hkR.mul_const Δ_T)))

/-- Measurability of `cumulativeStaircaseAoI S Δ_T hΔ.le t` when every slot count `S n` is
measurable. -/
@[fun_prop]
theorem measurable_cumulativeStaircaseAoI [MeasurableSpace Ω] {S : ℕ → Ω → ℕ} {Δ_T : ℝ}
    (hΔ : 0 < Δ_T) (hS : ∀ n, Measurable (S n)) (t : ℝ≥0) :
    Measurable (cumulativeStaircaseAoI S Δ_T hΔ.le t) := by
  set L := cycleDuration S Δ_T hΔ.le
  have hL : ∀ n, Measurable (L n) := fun n ↦ measurable_cycleDuration hΔ.le (hS n)
  have hR : ∀ n, Measurable (cycleReward S Δ_T n) := fun n ↦ measurable_cycleReward Δ_T (hS n)
  have harr : Measurable (fun ω ↦ arrival L (renewalCountNat L t ω) ω) :=
    measurable_eval_nat (measurable_arrival hL) (measurable_renewalCountNat hL t)
  have hrem : Measurable (fun ω ↦ (t : ℝ) - (arrival L (renewalCountNat L t ω) ω : ℝ)) :=
    measurable_const.sub (measurable_coe_nnreal_real.comp harr)
  have heq : cumulativeStaircaseAoI S Δ_T hΔ.le t = fun ω ↦
      completedRenewalReward L (cycleReward S Δ_T) t ω +
        partialStaircaseArea Δ_T ((t : ℝ) - (arrival L (renewalCountNat L t ω) ω : ℝ)) := by
    ext ω; exact cumulativeStaircaseAoI_def S Δ_T hΔ.le t ω
  rw [heq]
  exact (measurable_completedRenewalReward hL hR t).add
    ((measurable_partialStaircaseArea Δ_T).comp hrem)

end StaircaseProcess

/-! ### 3. Renewal-Reward Convergence Theorems -/

section RenewalRewardLimits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Integrability of `cycleReward S Δ_T n` from integrability of `S n` and `(S n)^2`. -/
theorem integrable_cycleReward {S : ℕ → Ω → ℕ} (Δ_T : ℝ) {n : ℕ}
    (hintS : Integrable (fun ω ↦ (S n ω : ℝ)) P)
    (hintS2 : Integrable (fun ω ↦ (S n ω : ℝ) ^ 2) P) :
    Integrable (cycleReward S Δ_T n) P := by
  refine ((hintS2.add hintS).mul_const (Δ_T ^ 2 / 2)).congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [cycleReward_def, cycleAoIArea_def]
  ring

/-- The expected cycle reward $\mathbb{E}[Q_0]$ equals `expectedCycleAoIArea` evaluated at
$\mathbb{E}[S_0]$ and $\mathbb{E}[S_0^2]$. -/
theorem integral_cycleReward_eq_expectedCycleAoIArea {S : ℕ → Ω → ℕ} (Δ_T : ℝ)
    (hintS : Integrable (fun ω ↦ (S 0 ω : ℝ)) P)
    (hintS2 : Integrable (fun ω ↦ (S 0 ω : ℝ) ^ 2) P) :
    ∫ ω, cycleReward S Δ_T 0 ω ∂P =
      expectedCycleAoIArea (∫ ω, (S 0 ω : ℝ) ∂P) (∫ ω, (S 0 ω : ℝ) ^ 2 ∂P) Δ_T := by
  have heq : (fun ω ↦ cycleReward S Δ_T 0 ω) =
      fun ω ↦ ((S 0 ω : ℝ) ^ 2 + (S 0 ω : ℝ)) * (Δ_T ^ 2 / 2) := by
    ext ω; rw [cycleReward_def, cycleAoIArea_def]; ring
  rw [heq, integral_mul_const, integral_add hintS2 hintS, expectedCycleAoIArea_def]
  ring

private lemma integral_coe_cycleDuration {S : ℕ → Ω → ℕ} {Δ_T : ℝ} (hΔ : 0 ≤ Δ_T) :
    ∫ ω, (cycleDuration S Δ_T hΔ 0 ω : ℝ) ∂P = Δ_T * ∫ ω, (S 0 ω : ℝ) ∂P := by
  simp_rw [coe_cycleDuration]; rw [integral_mul_const, mul_comm]

private lemma toReal_inv_lintegral_cycleDuration {S : ℕ → Ω → ℕ} {Δ_T : ℝ} (hΔ : 0 ≤ Δ_T)
    (hintS : Integrable (fun ω ↦ (S 0 ω : ℝ)) P) :
    (∫⁻ ω, (cycleDuration S Δ_T hΔ 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal =
      1 / (Δ_T * ∫ ω, (S 0 ω : ℝ) ∂P) := by
  have hintL : Integrable (fun ω ↦ (cycleDuration S Δ_T hΔ 0 ω : ℝ)) P := hintS.mul_const Δ_T
  have hμ : ∫ ω, (cycleDuration S Δ_T hΔ 0 ω : ℝ) ∂P =
      (∫⁻ ω, (cycleDuration S Δ_T hΔ 0 ω : ℝ≥0∞) ∂P).toReal := by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun ω ↦ (cycleDuration S Δ_T hΔ 0 ω).coe_nonneg)
        hintL.aestronglyMeasurable
  rw [ENNReal.toReal_inv, ← hμ, integral_coe_cycleDuration hΔ, one_div]

private lemma cycleDuration_hypotheses {S : ℕ → Ω → ℕ} {Δ_T : ℝ} (hΔ : 0 < Δ_T)
    (hindepS : Pairwise fun i j ↦ IndepFun (S i) (S j) P)
    (hidS : ∀ n, IdentDistrib (S n) (S 0) P P) (hzeroS : P {ω | S 0 ω = 0} < 1) :
    (Pairwise fun i j ↦
        IndepFun (cycleDuration S Δ_T hΔ.le i) (cycleDuration S Δ_T hΔ.le j) P) ∧
      (∀ n, IdentDistrib (cycleDuration S Δ_T hΔ.le n) (cycleDuration S Δ_T hΔ.le 0) P P) ∧
      P {ω | cycleDuration S Δ_T hΔ.le 0 ω = 0} < 1 := by
  let φ : ℕ → ℝ≥0 := fun k ↦ ⟨(k : ℝ) * Δ_T, mul_nonneg (Nat.cast_nonneg k) hΔ.le⟩
  refine ⟨fun i j hij ↦ (hindepS hij).comp (Measurable.of_discrete (f := φ))
      (Measurable.of_discrete (f := φ)),
    fun n ↦ (hidS n).comp (Measurable.of_discrete (f := φ)),
    by simpa only [cycleDuration_eq_zero_iff hΔ] using hzeroS⟩

private lemma ae_sandwiched_cumulativeStaircaseAoI [IsProbabilityMeasure P]
    {S : ℕ → Ω → ℕ} {Δ_T : ℝ} (hΔ : 0 < Δ_T)
    (hindepS : Pairwise fun i j ↦ IndepFun (S i) (S j) P)
    (hidS : ∀ n, IdentDistrib (S n) (S 0) P P) (hzeroS : P {ω | S 0 ω = 0} < 1) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      completedRenewalReward (cycleDuration S Δ_T hΔ.le) (cycleReward S Δ_T) t ω ≤
          cumulativeStaircaseAoI S Δ_T hΔ.le t ω ∧
        cumulativeStaircaseAoI S Δ_T hΔ.le t ω ≤
          inclusiveRenewalReward (cycleDuration S Δ_T hΔ.le) (cycleReward S Δ_T) t ω := by
  obtain ⟨hindepL, hidL, hzeroL⟩ := cycleDuration_hypotheses hΔ hindepS hidS hzeroS
  filter_upwards [ae_tendsto_arrival_atTop_of_pairwise hindepL hidL hzeroL] with ω hω t
  exact ⟨completedRenewalReward_le_cumulativeStaircaseAoI S hΔ.le t ω,
    cumulativeStaircaseAoI_le_inclusiveRenewalReward hΔ hω t⟩

/-- **Almost-sure renewal rate of packet receptions**: for pairwise independent identically
distributed inter-reception slot counts `S` with `P {S 0 = 0} < 1` and integrable `S 0`, the
empirical reception rate converges almost surely to $1 / (\Delta_T \mathbb{E}[S])$. -/
theorem ae_tendsto_renewalCountNat_div_cycleDuration [IsProbabilityMeasure P]
    {S : ℕ → Ω → ℕ} {Δ_T : ℝ} (hΔ : 0 < Δ_T)
    (hindepS : Pairwise fun i j ↦ IndepFun (S i) (S j) P)
    (hidS : ∀ n, IdentDistrib (S n) (S 0) P P) (hzeroS : P {ω | S 0 ω = 0} < 1)
    (hintS : Integrable (fun ω ↦ (S 0 ω : ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ≥0 ↦ (renewalCountNat (cycleDuration S Δ_T hΔ.le) t ω : ℝ) / (t : ℝ))
      atTop (𝓝 (1 / (Δ_T * ∫ ω, (S 0 ω : ℝ) ∂P))) := by
  obtain ⟨hindepL, hidL, _⟩ := cycleDuration_hypotheses hΔ hindepS hidS hzeroS
  simpa only [toReal_inv_lintegral_cycleDuration hΔ.le hintS] using
    ae_tendsto_renewalCountNat_div hindepL hidL

/-- **Almost-sure renewal-reward convergence for `cumulativeStaircaseAoI`**: for pairwise
independent identically distributed slot counts `S` with finite second moment and
`P {S 0 = 0} < 1`, almost surely
`cumulativeStaircaseAoI S Δ_T hΔ.le t ω / t → averageAoIFromMoments E[S] E[S^2] Δ_T`. -/
theorem ae_tendsto_cumulativeStaircaseAoI_div [IsProbabilityMeasure P]
    {S : ℕ → Ω → ℕ} {Δ_T : ℝ} (hΔ : 0 < Δ_T)
    (hindepS : Pairwise fun i j ↦ IndepFun (S i) (S j) P)
    (hidS : ∀ n, IdentDistrib (S n) (S 0) P P) (hzeroS : P {ω | S 0 ω = 0} < 1)
    (hintS : Integrable (fun ω ↦ (S 0 ω : ℝ)) P)
    (hintS2 : Integrable (fun ω ↦ (S 0 ω : ℝ) ^ 2) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ cumulativeStaircaseAoI S Δ_T hΔ.le t ω / (t : ℝ)) atTop
      (𝓝 (averageAoIFromMoments (∫ ω, (S 0 ω : ℝ) ∂P) (∫ ω, (S 0 ω : ℝ) ^ 2 ∂P) Δ_T)) := by
  obtain ⟨hindepL, hidL, hzeroL⟩ := cycleDuration_hypotheses hΔ hindepS hidS hzeroS
  let ψ : ℕ → ℝ := fun k ↦ cycleAoIArea k Δ_T
  have hindepR : Pairwise fun i j ↦ IndepFun (cycleReward S Δ_T i) (cycleReward S Δ_T j) P :=
    fun i j hij ↦ (hindepS hij).comp (Measurable.of_discrete (f := ψ))
      (Measurable.of_discrete (f := ψ))
  have hidR : ∀ n, IdentDistrib (cycleReward S Δ_T n) (cycleReward S Δ_T 0) P P :=
    fun n ↦ (hidS n).comp (Measurable.of_discrete (f := ψ))
  have hlim := ae_tendsto_sandwiched_renewalReward_div hindepL hidL hzeroL (hintS.mul_const Δ_T)
    hindepR hidR (integrable_cycleReward Δ_T hintS hintS2)
    (ae_sandwiched_cumulativeStaircaseAoI hΔ hindepS hidS hzeroS)
  rwa [integral_cycleReward_eq_expectedCycleAoIArea Δ_T hintS hintS2,
    integral_coe_cycleDuration hΔ.le, ← timeAverageAoI_def, ← averageAoIFromMoments_def] at hlim

/-- **Almost-sure time-average convergence of the staircase AoI integral**: almost surely
$\frac{1}{t} \int_0^t \Delta(\tau, \omega)\,d\tau \to \bar{A}(\mathbb{E}[S], \mathbb{E}[S^2],
\Delta_T)$ as $t \to \infty$. -/
theorem ae_tendsto_intervalIntegral_staircaseAoI_div [IsProbabilityMeasure P]
    {S : ℕ → Ω → ℕ} {Δ_T : ℝ} (hΔ : 0 < Δ_T)
    (hindepS : Pairwise fun i j ↦ IndepFun (S i) (S j) P)
    (hidS : ∀ n, IdentDistrib (S n) (S 0) P P) (hzeroS : P {ω | S 0 ω = 0} < 1)
    (hintS : Integrable (fun ω ↦ (S 0 ω : ℝ)) P)
    (hintS2 : Integrable (fun ω ↦ (S 0 ω : ℝ) ^ 2) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ≥0 ↦ (∫ τ in (0 : ℝ)..(t : ℝ), staircaseAoI S Δ_T hΔ τ ω) / (t : ℝ)) atTop
      (𝓝 (averageAoIFromMoments (∫ ω, (S 0 ω : ℝ) ∂P) (∫ ω, (S 0 ω : ℝ) ^ 2 ∂P) Δ_T)) := by
  obtain ⟨hindepL, hidL, hzeroL⟩ := cycleDuration_hypotheses hΔ hindepS hidS hzeroS
  filter_upwards [ae_tendsto_arrival_atTop_of_pairwise hindepL hidL hzeroL,
    ae_tendsto_cumulativeStaircaseAoI_div hΔ hindepS hidS hzeroS hintS hintS2] with ω hω hlim
  exact hlim.congr fun t ↦ by rw [intervalIntegral_staircaseAoI_eq_cumulativeStaircaseAoI hΔ hω t]

/-- **Expected renewal-reward convergence for `cumulativeStaircaseAoI`**: for mutually independent
identically distributed measurable slot counts `S` with finite second moment and
`P {S 0 = 0} < 1`,
`(∫ ω, cumulativeStaircaseAoI S Δ_T hΔ.le t ω ∂P) / t → averageAoIFromMoments E[S] E[S^2] Δ_T`. -/
theorem tendsto_integral_cumulativeStaircaseAoI_div
    {S : ℕ → Ω → ℕ} {Δ_T : ℝ} (hΔ : 0 < Δ_T) (hS : ∀ n, Measurable (S n))
    (hindepS : iIndepFun S P) (hidS : ∀ n, IdentDistrib (S n) (S 0) P P)
    (hzeroS : P {ω | S 0 ω = 0} < 1) (hintS : Integrable (fun ω ↦ (S 0 ω : ℝ)) P)
    (hintS2 : Integrable (fun ω ↦ (S 0 ω : ℝ) ^ 2) P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, cumulativeStaircaseAoI S Δ_T hΔ.le t ω ∂P) / (t : ℝ)) atTop
      (𝓝 (averageAoIFromMoments (∫ ω, (S 0 ω : ℝ) ∂P) (∫ ω, (S 0 ω : ℝ) ^ 2 ∂P) Δ_T)) := by
  have := hindepS.isProbabilityMeasure
  obtain ⟨_, hidL, hzeroL⟩ :=
    cycleDuration_hypotheses hΔ (fun i j hij ↦ hindepS.indepFun hij) hidS hzeroS
  let φ : ℕ → ℝ≥0 := fun k ↦ ⟨(k : ℝ) * Δ_T, mul_nonneg (Nat.cast_nonneg k) hΔ.le⟩
  let ψ : ℕ → ℝ := fun k ↦ cycleAoIArea k Δ_T
  have hindepPair : iIndepFun (fun k ω ↦ (cycleDuration S Δ_T hΔ.le k ω, cycleReward S Δ_T k ω))
      P := hindepS.comp (fun _ k ↦ (φ k, ψ k)) (fun _ ↦ Measurable.of_discrete)
  have hidR : ∀ n, IdentDistrib (cycleReward S Δ_T n) (cycleReward S Δ_T 0) P P :=
    fun n ↦ (hidS n).comp (Measurable.of_discrete (f := ψ))
  have hlim := tendsto_integral_sandwiched_renewalReward_div
    (fun n ↦ measurable_cycleDuration hΔ.le (hS n)) (fun n ↦ measurable_cycleReward Δ_T (hS n))
    hindepPair hidL hidR hzeroL (hintS.mul_const Δ_T) (integrable_cycleReward Δ_T hintS hintS2)
    (cycleReward_nonneg S Δ_T)
    (fun t ↦ (measurable_cumulativeStaircaseAoI hΔ hS t).aestronglyMeasurable)
    (ae_sandwiched_cumulativeStaircaseAoI hΔ (fun i j hij ↦ hindepS.indepFun hij) hidS hzeroS)
  rwa [integral_cycleReward_eq_expectedCycleAoIArea Δ_T hintS hintS2,
    integral_coe_cycleDuration hΔ.le, ← timeAverageAoI_def, ← averageAoIFromMoments_def] at hlim

/-- **Expected time-average convergence of the staircase AoI integral**: under the hypotheses of
`tendsto_integral_cumulativeStaircaseAoI_div`,
`(∫ ω, (∫ τ in (0 : ℝ)..(t : ℝ), staircaseAoI S Δ_T hΔ τ ω) ∂P) / t` converges to
`averageAoIFromMoments E[S] E[S^2] Δ_T`. -/
theorem tendsto_integral_intervalIntegral_staircaseAoI_div
    {S : ℕ → Ω → ℕ} {Δ_T : ℝ} (hΔ : 0 < Δ_T) (hS : ∀ n, Measurable (S n))
    (hindepS : iIndepFun S P) (hidS : ∀ n, IdentDistrib (S n) (S 0) P P)
    (hzeroS : P {ω | S 0 ω = 0} < 1) (hintS : Integrable (fun ω ↦ (S 0 ω : ℝ)) P)
    (hintS2 : Integrable (fun ω ↦ (S 0 ω : ℝ) ^ 2) P) :
    Tendsto
      (fun t : ℝ≥0 ↦
        (∫ ω, (∫ τ in (0 : ℝ)..(t : ℝ), staircaseAoI S Δ_T hΔ τ ω) ∂P) / (t : ℝ))
      atTop
      (𝓝 (averageAoIFromMoments (∫ ω, (S 0 ω : ℝ) ∂P) (∫ ω, (S 0 ω : ℝ) ^ 2 ∂P) Δ_T)) := by
  have := hindepS.isProbabilityMeasure
  obtain ⟨hindepL, hidL, hzeroL⟩ :=
    cycleDuration_hypotheses hΔ (fun i j hij ↦ hindepS.indepFun hij) hidS hzeroS
  have hae := ae_tendsto_arrival_atTop_of_pairwise hindepL hidL hzeroL
  refine (tendsto_integral_cumulativeStaircaseAoI_div hΔ hS hindepS hidS hzeroS hintS hintS2).congr
    fun t ↦ ?_
  congr 1
  exact integral_congr_ae (hae.mono fun ω hω ↦
    (intervalIntegral_staircaseAoI_eq_cumulativeStaircaseAoI hΔ hω t).symm)

end RenewalRewardLimits

end Papers.arxiv_2511_05947

end
