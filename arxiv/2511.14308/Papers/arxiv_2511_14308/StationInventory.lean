module

/- Source paper attribution (adapted work):
   Adapted from: Wenqing Ai, Hanyu Cheng, and Wei Qi, "Optimizing Urban Electric Vehicle Charging
   and Battery Swapping Infrastructure: A Location-Inventory-Grid Model", arXiv:2511.14308 (v1),
   https://arxiv.org/abs/2511.14308v1 (submitted 2025-11-18),
   Transportation Research Part E 214 (2026), 104897, DOI: 10.1016/j.tre.2026.104897.
   Copyright (c) 2025 Wenqing Ai, Hanyu Cheng, and Wei Qi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or publisher is implied.
-/

public import Papers.arxiv_2511_14308.ContinuousApproximation
public import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Charging and Swapping Station Inventory Policies

This module formalizes the continuous-approximation inventory control derivations for centralized
and decentralized EV battery swapping systems, together with the calibrated benchmark stockout
probability formula used in numerical experiments.

## Main declarations

### Expected deficits and piecewise variance
* `Papers.arxiv_2511_14308.expectedStationDeficit`: `(TT + TC) * μ + Q - m`, simplifying at
  `m = 0`.
* `Papers.arxiv_2511_14308.expectedChargingDeficit`,
  `Papers.arxiv_2511_14308.expectedChargingDeficit_mul_density`: charging-station deficit and
  aggregate density scaling `ρ_c * E[D] = (TT + TC) * μbar + Q * ρ_s`.
* `Papers.arxiv_2511_14308.phiThreshold`, `Papers.arxiv_2511_14308.phiStation`,
  `Papers.arxiv_2511_14308.phiContinuousLow`, `Papers.arxiv_2511_14308.phiContinuousHigh`,
  `Papers.arxiv_2511_14308.phiContinuous`: crossover threshold `ν` and piecewise variance
  functions.
* `Papers.arxiv_2511_14308.phiStation_branches_eq_iff`,
  `Papers.arxiv_2511_14308.phiStation_branches_eq_at_phiThreshold`,
  `Papers.arxiv_2511_14308.phiContinuous_eq_mul_phiStation`,
  `Papers.arxiv_2511_14308.phiContinuous_pos_at_phiThreshold`: branch intersection, scaling,
  and positivity across all `Q`.

### Result 1, Results 2–3, discrepancy analysis, and calibrated `ε^{BS}`
* `Papers.arxiv_2511_14308.primaryStockLowerBound`,
  `Papers.arxiv_2511_14308.result1_centralized_charging_R_lt_iff`,
  `Papers.arxiv_2511_14308.result1_centralized_charging_R_le_iff`: strict and non-strict
  Gaussian chance-constraint equivalences and equality attainment.
* `Papers.arxiv_2511_14308.swappingReorderPaperRHS`,
  `Papers.arxiv_2511_14308.swappingReorderCorrected`,
  `Papers.arxiv_2511_14308.decentralizedSparePaperRHS`,
  `Papers.arxiv_2511_14308.decentralizedSpareCorrected`,
  `Papers.arxiv_2511_14308.zero_lt_quantile_gaussianReal_zero_one`: per-station-scaled and
  aggregate inventory bounds.
* `Papers.arxiv_2511_14308.result2_aggregate_gaussian_iff`,
  `Papers.arxiv_2511_14308.result3_aggregate_gaussian_iff`,
  `Papers.arxiv_2511_14308.result2_perStation_gaussian_iff`,
  `Papers.arxiv_2511_14308.result3_perStation_gaussian_iff`: aggregate vs per-station
  equivalences.
* `Papers.arxiv_2511_14308.result2_aggregate_violation_of_lt_one`,
  `Papers.arxiv_2511_14308.result3_aggregate_violation_of_lt_one`,
  `Papers.arxiv_2511_14308.swappingReorderCorrected_lt_paperRHS_of_one_lt`,
  `Papers.arxiv_2511_14308.swappingReorderPaperRHS_eq_corrected_iff`,
  `Papers.arxiv_2511_14308.swapping_discrepancy_beijing_witness`,
  `Papers.arxiv_2511_14308.swapping_discrepancy_dense_witness`: sign-separated discrepancy
  theorems, aggregate constraint violations, equality iff `ρ_s = 1`, and concrete witnesses.
* `Papers.arxiv_2511_14308.calibratedEpsilonBS`,
  `Papers.arxiv_2511_14308.integrable_calibratedEpsilonBS_integrand`,
  `Papers.arxiv_2511_14308.calibratedEpsilonBS_nonneg`,
  `Papers.arxiv_2511_14308.calibratedEpsilonBS_pos`: calibrated `ε^{BS}` integrability,
  nonnegativity, and strict positivity.
* `Papers.arxiv_2511_14308.beijing_stationInventory_witness`: concrete Beijing baseline sanity
  check.

## Source correspondence

* `main.tex` lines 298–304: `expectedStationDeficit`,
  `expectedChargingDeficit`, `expectedChargingDeficit_mul_density`.
* `main.tex` lines 305–323 (`\eqref{eq:phi_Q_dis}`, `\eqref{eq:phi_Q}`): `phiThreshold`,
  `phiStation`, `phiContinuousLow`, `phiContinuousHigh`, `phiContinuous`.
* `main.tex` lines 325–335 (`\label{result:centralized_charging_R}`, `\eqref{ieq:R_continuous}`):
  `primaryStockLowerBound`, `result1_centralized_charging_R_lt_iff`,
  `result1_centralized_charging_R_le_iff`.
* `main.tex` lines 337–348 (`\label{sec:swapping_ops}`,
  `\eqref{ieq:r_continuous}`): `swappingReorderPaperRHS`, `swappingReorderCorrected`,
  `result2_aggregate_gaussian_iff`, `result2_perStation_gaussian_iff`.
* `main.tex` lines 352–361: `decentralizedSparePaperRHS`,
  `decentralizedSpareCorrected`, `result3_aggregate_gaussian_iff`,
  `result3_perStation_gaussian_iff`.
* `main.tex` lines 527–533 (`\eqref{eq:epsilon_BS}`): `calibratedEpsilonBS`,
  `integrable_calibratedEpsilonBS_integrand`, `calibratedEpsilonBS_pos`,
  `beijing_stationInventory_witness`.

## Formalization notes

* Swapping-station density factor in swapping reorder and decentralized spare inventory bounds
  (`main.tex` lines 339–360, `\eqref{ieq:r_continuous}`, and
  `\label{result:r^B_continuous}`): the text states the aggregate normal laws
  `N^S(T^T) ~ N(T^T μbar, T^T σbar²)` and `N^S(T^C) ~ N(T^C μbar, T^C σbar²)` with
  stockout events `{N^S(T) ≥ r + ρ_s}`, whose exact Gaussian chance constraints yield safety
  terms `Φ⁻¹(1 - ε) √T σbar` (`swappingReorderCorrected`, `decentralizedSpareCorrected`).
  Instead, `\eqref{ieq:r_continuous}` and `\label{result:r^B_continuous}` include an extra
  `√ρ_s` factor (`swappingReorderPaperRHS`, `decentralizedSparePaperRHS`), which arises from
  applying the chance constraint to a single station's law
  `N_i^S(T) ~ N(T μbar / ρ_s, T σbar² / ρ_s)` at threshold `r / ρ_s + 1` and scaling by `ρ_s`.
  For `0 < T`, `0 < σbar`, and `ε ∈ (0, 1 / 2)`, the two formulas agree if and only if
  `ρ_s = 1`; for `0 < ρ_s < 1` (including Beijing `ρ_s = 1 / 25`), setting `r` or `r^B` to the
  paper's right-hand side strictly violates the stated aggregate chance constraint, while for
  `ρ_s > 1` (e.g. `ρ_s = 4`) it strictly over-buffers relative to the aggregate law.
-/

public section

namespace Papers.arxiv_2511_14308

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped NNReal

noncomputable section

/-! ### Expected battery deficits -/

/-- Expected battery deficit `(T^T + T^C) * μ + Q - m` at a single swapping station with initial
extra primary stock `m`. -/
def expectedStationDeficit (TT TC μ Q m : ℝ) : ℝ :=
  (TT + TC) * μ + Q - m

/-- Definitional expansion of `expectedStationDeficit`. -/
theorem expectedStationDeficit_def (TT TC μ Q m : ℝ) :
    expectedStationDeficit TT TC μ Q m = (TT + TC) * μ + Q - m := (rfl)

@[simp, grind =]
theorem expectedStationDeficit_zero (TT TC μ Q : ℝ) :
    expectedStationDeficit TT TC μ Q 0 = (TT + TC) * μ + Q := by
  simp [expectedStationDeficit_def]

/-- Expected battery deficit `((T^T + T^C) * μ + Q) * (ρ_s / ρ_c)` at a single centralized
charging station serving `ρ_s / ρ_c` swapping stations (taking `m = 0`). -/
def expectedChargingDeficit (TT TC μ Q ρ_s ρ_c : ℝ) : ℝ :=
  ((TT + TC) * μ + Q) * (ρ_s / ρ_c)

/-- Definitional expansion of `expectedChargingDeficit`. -/
theorem expectedChargingDeficit_def (TT TC μ Q ρ_s ρ_c : ℝ) :
    expectedChargingDeficit TT TC μ Q ρ_s ρ_c = ((TT + TC) * μ + Q) * (ρ_s / ρ_c) := (rfl)

/-- Expresses `expectedChargingDeficit` as `ρ_s / ρ_c` times `expectedStationDeficit` at
`m = 0`. -/
theorem expectedChargingDeficit_eq_stationDeficit_mul (TT TC μ Q ρ_s ρ_c : ℝ) :
    expectedChargingDeficit TT TC μ Q ρ_s ρ_c =
      expectedStationDeficit TT TC μ Q 0 * (ρ_s / ρ_c) := by
  rw [expectedChargingDeficit_def, expectedStationDeficit_zero]

/-- Aggregate expected charging deficit per unit area when `ρ_s ≠ 0` and `ρ_c ≠ 0`. -/
theorem expectedChargingDeficit_mul_density {TT TC μbar Q ρ_s ρ_c : ℝ}
    (hρs : ρ_s ≠ 0) (hρc : ρ_c ≠ 0) :
    ρ_c * expectedChargingDeficit TT TC (μbar / ρ_s) Q ρ_s ρ_c = (TT + TC) * μbar + Q * ρ_s := by
  rw [expectedChargingDeficit_def]
  field_simp

/-- Nonnegativity of `expectedChargingDeficit` for nonnegative parameters. -/
theorem expectedChargingDeficit_nonneg {TT TC μ Q ρ_s ρ_c : ℝ}
    (hT : 0 ≤ TT + TC) (hμ : 0 ≤ μ) (hQ : 0 ≤ Q) (hρs : 0 ≤ ρ_s) (hρc : 0 ≤ ρ_c) :
    0 ≤ expectedChargingDeficit TT TC μ Q ρ_s ρ_c := by
  rw [expectedChargingDeficit_def]
  positivity

/-! ### Piecewise deficit variance and crossover threshold -/

/-- Crossover threshold `ν = 3 Δ μ - √(3 (Δ μ)² - 6 Δ σ² + 1)` separating the two regimes of
the piecewise battery-deficit variance approximation. -/
def phiThreshold (Δ σ_sq μ : ℝ) : ℝ :=
  3 * Δ * μ - √(3 * (Δ * μ) ^ 2 - 6 * Δ * σ_sq + 1)

/-- Definitional expansion of `phiThreshold`. -/
theorem phiThreshold_def (Δ σ_sq μ : ℝ) :
    phiThreshold Δ σ_sq μ = 3 * Δ * μ - √(3 * (Δ * μ) ^ 2 - 6 * Δ * σ_sq + 1) := (rfl)

/-- Per-station piecewise battery-deficit variance `φ_i(Q)` as a function of reorder quantity
`Q`. -/
def phiStation (Δ σ_sq μ ν Q : ℝ) : ℝ :=
  if Q ≤ ν then Δ * σ_sq + (Q ^ 2 - 1) / 6 else Q * Δ * μ - (Δ * μ) ^ 2

/-- Definitional expansion of `phiStation`. -/
theorem phiStation_def (Δ σ_sq μ ν Q : ℝ) :
    phiStation Δ σ_sq μ ν Q =
      if Q ≤ ν then Δ * σ_sq + (Q ^ 2 - 1) / 6 else Q * Δ * μ - (Δ * μ) ^ 2 := (rfl)

@[simp, grind =]
theorem phiStation_of_le {Δ σ_sq μ ν Q : ℝ} (hQ : Q ≤ ν) :
    phiStation Δ σ_sq μ ν Q = Δ * σ_sq + (Q ^ 2 - 1) / 6 := by
  rw [phiStation_def, ite_eq_left hQ]

@[simp, grind =]
theorem phiStation_of_gt {Δ σ_sq μ ν Q : ℝ} (hQ : ν < Q) :
    phiStation Δ σ_sq μ ν Q = Q * Δ * μ - (Δ * μ) ^ 2 := by
  rw [phiStation_def, ite_eq_right (not_le.mpr hQ)]

/-- Low-`Q` branch of the continuous-density piecewise variance `φ(Q)`. -/
def phiContinuousLow (q ρ_c TC ρ_s σbar_sq Q : ℝ) : ℝ :=
  σbar_sq / ρ_c * roundTripPlusChargeTime q ρ_c TC + (Q ^ 2 - 1) / 6 * (ρ_s / ρ_c)

/-- Definitional expansion of `phiContinuousLow`. -/
theorem phiContinuousLow_def (q ρ_c TC ρ_s σbar_sq Q : ℝ) :
    phiContinuousLow q ρ_c TC ρ_s σbar_sq Q =
      σbar_sq / ρ_c * roundTripPlusChargeTime q ρ_c TC + (Q ^ 2 - 1) / 6 * (ρ_s / ρ_c) := (rfl)

/-- High-`Q` branch of the continuous-density piecewise variance `φ(Q)`. -/
def phiContinuousHigh (q ρ_c TC ρ_s μbar Q : ℝ) : ℝ :=
  roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_c) * Q -
    roundTripPlusChargeTime q ρ_c TC ^ 2 * (μbar ^ 2 / (ρ_s * ρ_c))

/-- Definitional expansion of `phiContinuousHigh`. -/
theorem phiContinuousHigh_def (q ρ_c TC ρ_s μbar Q : ℝ) :
    phiContinuousHigh q ρ_c TC ρ_s μbar Q =
      roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_c) * Q -
        roundTripPlusChargeTime q ρ_c TC ^ 2 * (μbar ^ 2 / (ρ_s * ρ_c)) := (rfl)

/-- Continuous-density piecewise variance `φ(Q)` of the battery deficit at a charging station. -/
def phiContinuous (q ρ_c TC ρ_s μbar σbar_sq ν Q : ℝ) : ℝ :=
  if Q ≤ ν then phiContinuousLow q ρ_c TC ρ_s σbar_sq Q
  else phiContinuousHigh q ρ_c TC ρ_s μbar Q

/-- Definitional expansion of `phiContinuous`. -/
theorem phiContinuous_def (q ρ_c TC ρ_s μbar σbar_sq ν Q : ℝ) :
    phiContinuous q ρ_c TC ρ_s μbar σbar_sq ν Q =
      if Q ≤ ν then phiContinuousLow q ρ_c TC ρ_s σbar_sq Q
      else phiContinuousHigh q ρ_c TC ρ_s μbar Q := (rfl)

@[simp, grind =]
theorem phiContinuous_of_le {q ρ_c TC ρ_s μbar σbar_sq ν Q : ℝ} (hQ : Q ≤ ν) :
    phiContinuous q ρ_c TC ρ_s μbar σbar_sq ν Q =
      phiContinuousLow q ρ_c TC ρ_s σbar_sq Q := by
  rw [phiContinuous_def, ite_eq_left hQ]

@[simp, grind =]
theorem phiContinuous_of_gt {q ρ_c TC ρ_s μbar σbar_sq ν Q : ℝ} (hQ : ν < Q) :
    phiContinuous q ρ_c TC ρ_s μbar σbar_sq ν Q =
      phiContinuousHigh q ρ_c TC ρ_s μbar Q := by
  rw [phiContinuous_def, ite_eq_right (not_le.mpr hQ)]

/-- The two branches of `phiStation` intersect at `Q` if and only if
`(Q - 3 * Δ * μ) ^ 2 = 3 * (Δ * μ) ^ 2 - 6 * Δ * σ_sq + 1`. -/
theorem phiStation_branches_eq_iff (Δ σ_sq μ Q : ℝ) :
    Δ * σ_sq + (Q ^ 2 - 1) / 6 = Q * Δ * μ - (Δ * μ) ^ 2 ↔
      (Q - 3 * Δ * μ) ^ 2 = 3 * (Δ * μ) ^ 2 - 6 * Δ * σ_sq + 1 := by
  constructor <;> intro h <;> linarith

/-- When the discriminant `12 * (Δ * μ) ^ 2 - 24 * Δ * σ_sq + 4` is nonnegative, the two
branches of `phiStation` agree at `Q = phiThreshold Δ σ_sq μ`. -/
theorem phiStation_branches_eq_at_phiThreshold {Δ σ_sq μ : ℝ}
    (hdisc : 0 ≤ 12 * (Δ * μ) ^ 2 - 24 * Δ * σ_sq + 4) :
    Δ * σ_sq + (phiThreshold Δ σ_sq μ ^ 2 - 1) / 6 =
      phiThreshold Δ σ_sq μ * Δ * μ - (Δ * μ) ^ 2 := by
  rw [phiStation_branches_eq_iff, phiThreshold_def]
  have hnonneg : 0 ≤ 3 * (Δ * μ) ^ 2 - 6 * Δ * σ_sq + 1 := by linarith
  rw [show 3 * Δ * μ - √(3 * (Δ * μ) ^ 2 - 6 * Δ * σ_sq + 1) - 3 * Δ * μ =
    -√(3 * (Δ * μ) ^ 2 - 6 * Δ * σ_sq + 1) by ring, neg_sq, Real.sq_sqrt hnonneg]

/-- Continuity of `phiStation` in `Q` at `ν = phiThreshold Δ σ_sq μ` when the discriminant is
nonnegative. -/
theorem continuous_phiStation_at_phiThreshold {Δ σ_sq μ : ℝ}
    (hdisc : 0 ≤ 12 * (Δ * μ) ^ 2 - 24 * Δ * σ_sq + 4) :
    Continuous (phiStation Δ σ_sq μ (phiThreshold Δ σ_sq μ)) := by
  have heq_fn : phiStation Δ σ_sq μ (phiThreshold Δ σ_sq μ) =
      fun Q ↦ if Q ≤ phiThreshold Δ σ_sq μ then Δ * σ_sq + (Q ^ 2 - 1) / 6
        else Q * Δ * μ - (Δ * μ) ^ 2 :=
    funext (phiStation_def Δ σ_sq μ (phiThreshold Δ σ_sq μ))
  rw [heq_fn]
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro Q hQ
  rw [hQ]
  exact phiStation_branches_eq_at_phiThreshold hdisc

/-- Scaling law relating `phiContinuous` and `phiStation` when `ρ_s ≠ 0`. -/
theorem phiContinuous_eq_mul_phiStation {q ρ_c TC ρ_s μbar σbar_sq ν Q : ℝ} (hρs : ρ_s ≠ 0) :
    phiContinuous q ρ_c TC ρ_s μbar σbar_sq ν Q =
      (ρ_s / ρ_c) * phiStation (roundTripPlusChargeTime q ρ_c TC)
        (σbar_sq / ρ_s) (μbar / ρ_s) ν Q := by
  by_cases hQ : Q ≤ ν
  · rw [phiContinuous_of_le hQ, phiStation_of_le hQ, phiContinuousLow_def]
    field_simp
  · rw [phiContinuous_of_gt (lt_of_not_ge hQ), phiStation_of_gt (lt_of_not_ge hQ),
      phiContinuousHigh_def]
    field_simp

/-- The continuous-density piecewise variance branches intersect at
`Q = phiThreshold (roundTripPlusChargeTime q ρ_c TC) (σbar_sq / ρ_s) (μbar / ρ_s)` whenever the
corresponding discriminant is nonnegative and `ρ_s ≠ 0`. -/
theorem phiContinuous_branches_eq_at_phiThreshold {q ρ_c TC ρ_s μbar σbar_sq : ℝ}
    (hρs : ρ_s ≠ 0)
    (hdisc : 0 ≤ 12 * (roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_s)) ^ 2 -
      24 * roundTripPlusChargeTime q ρ_c TC * (σbar_sq / ρ_s) + 4) :
    let ν := phiThreshold (roundTripPlusChargeTime q ρ_c TC) (σbar_sq / ρ_s) (μbar / ρ_s)
    phiContinuousLow q ρ_c TC ρ_s σbar_sq ν = phiContinuousHigh q ρ_c TC ρ_s μbar ν := by
  intro ν
  have hst := phiStation_branches_eq_at_phiThreshold hdisc
  have h1 : phiContinuousLow q ρ_c TC ρ_s σbar_sq ν =
      (ρ_s / ρ_c) * (roundTripPlusChargeTime q ρ_c TC * (σbar_sq / ρ_s) + (ν ^ 2 - 1) / 6) := by
    rw [phiContinuousLow_def]
    field_simp
  have h2 : phiContinuousHigh q ρ_c TC ρ_s μbar ν =
      (ρ_s / ρ_c) * (ν * roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_s) -
        (roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_s)) ^ 2) := by
    rw [phiContinuousHigh_def]
    field_simp
  rw [h1, h2, hst]

/-- Strict positivity of `phiContinuousLow` for all `Q` when `0 < ρ_s`, `0 < ρ_c`, and
`1 / 6 < roundTripPlusChargeTime q ρ_c TC * (σbar_sq / ρ_s)`. -/
theorem phiContinuousLow_pos {q ρ_c TC ρ_s σbar_sq : ℝ} (hρs : 0 < ρ_s) (hρc : 0 < ρ_c)
    (hσ : 1 / 6 < roundTripPlusChargeTime q ρ_c TC * (σbar_sq / ρ_s)) (Q : ℝ) :
    0 < phiContinuousLow q ρ_c TC ρ_s σbar_sq Q := by
  have h_eq : phiContinuousLow q ρ_c TC ρ_s σbar_sq Q =
      (ρ_s / ρ_c) * (roundTripPlusChargeTime q ρ_c TC * (σbar_sq / ρ_s) + (Q ^ 2 - 1) / 6) := by
    rw [phiContinuousLow_def]; have hρsne : ρ_s ≠ 0 := hρs.ne'; field_simp
  rw [h_eq]
  exact mul_pos (div_pos hρs hρc) (by linarith [sq_nonneg Q])

/-- Strict positivity of `phiContinuousHigh` when `0 < ρ_s`, `0 < ρ_c`,
`0 < roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_s)`, and
`roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_s) < Q`. -/
theorem phiContinuousHigh_pos {q ρ_c TC ρ_s μbar Q : ℝ} (hρs : 0 < ρ_s) (hρc : 0 < ρ_c)
    (hμ : 0 < roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_s))
    (hQ : roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_s) < Q) :
    0 < phiContinuousHigh q ρ_c TC ρ_s μbar Q := by
  have h_eq : phiContinuousHigh q ρ_c TC ρ_s μbar Q =
      (ρ_s / ρ_c) * (Q - roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_s)) *
        (roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_s)) := by
    rw [phiContinuousHigh_def]; have hρsne : ρ_s ≠ 0 := hρs.ne'; field_simp
  rw [h_eq]
  exact mul_pos (mul_pos (div_pos hρs hρc) (sub_pos.mpr hQ)) hμ

/-- Lower bound `Δ * μ < phiThreshold Δ σ_sq μ` when `0 < Δ * μ` and `1 / 6 ≤ Δ * σ_sq`. -/
theorem mul_lt_phiThreshold {Δ σ_sq μ : ℝ} (hμ : 0 < Δ * μ) (hσ : 1 / 6 ≤ Δ * σ_sq) :
    Δ * μ < phiThreshold Δ σ_sq μ := by
  rw [phiThreshold_def]
  have hsqrt_lt : √(3 * (Δ * μ) ^ 2 - 6 * Δ * σ_sq + 1) < 2 * (Δ * μ) := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith [sq_pos_of_pos hμ]
  linarith

/-- Strict positivity of `phiThreshold Δ σ_sq μ` when `0 < Δ * μ` and `1 / 6 ≤ Δ * σ_sq`. -/
theorem phiThreshold_pos {Δ σ_sq μ : ℝ} (hμ : 0 < Δ * μ) (hσ : 1 / 6 ≤ Δ * σ_sq) :
    0 < phiThreshold Δ σ_sq μ :=
  lt_trans hμ (mul_lt_phiThreshold hμ hσ)

/-- Strict positivity of `phiStation` across all `Q` when `0 < Δ * μ`, `1 / 6 < Δ * σ_sq`,
and `Δ * μ ≤ ν`. -/
theorem phiStation_pos {Δ σ_sq μ ν : ℝ} (hμ : 0 < Δ * μ) (hσ : 1 / 6 < Δ * σ_sq)
    (hν : Δ * μ ≤ ν) (Q : ℝ) : 0 < phiStation Δ σ_sq μ ν Q := by
  by_cases hQ : Q ≤ ν
  · rw [phiStation_of_le hQ]
    linarith [sq_nonneg Q]
  · rw [phiStation_of_gt (lt_of_not_ge hQ)]
    have hlt : Δ * μ < Q := hν.trans_lt (lt_of_not_ge hQ)
    nlinarith

/-- Strict positivity of `phiContinuous` across all `Q` when `0 < ρ_s`, `0 < ρ_c`,
`0 < roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_s)`,
`1 / 6 < roundTripPlusChargeTime q ρ_c TC * (σbar_sq / ρ_s)`, and
`roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_s) ≤ ν`. -/
theorem phiContinuous_pos {q ρ_c TC ρ_s μbar σbar_sq ν : ℝ}
    (hρs : 0 < ρ_s) (hρc : 0 < ρ_c)
    (hμ : 0 < roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_s))
    (hσ : 1 / 6 < roundTripPlusChargeTime q ρ_c TC * (σbar_sq / ρ_s))
    (hν : roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_s) ≤ ν) (Q : ℝ) :
    0 < phiContinuous q ρ_c TC ρ_s μbar σbar_sq ν Q := by
  rw [phiContinuous_eq_mul_phiStation hρs.ne']
  exact mul_pos (div_pos hρs hρc) (phiStation_pos hμ hσ hν Q)

/-- Strict positivity of `phiContinuous` across all `Q` at the crossover threshold
`ν = phiThreshold (roundTripPlusChargeTime q ρ_c TC) (σbar_sq / ρ_s) (μbar / ρ_s)`. -/
theorem phiContinuous_pos_at_phiThreshold {q ρ_c TC ρ_s μbar σbar_sq : ℝ}
    (hρs : 0 < ρ_s) (hρc : 0 < ρ_c)
    (hμ : 0 < roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_s))
    (hσ : 1 / 6 < roundTripPlusChargeTime q ρ_c TC * (σbar_sq / ρ_s)) (Q : ℝ) :
    0 < phiContinuous q ρ_c TC ρ_s μbar σbar_sq
      (phiThreshold (roundTripPlusChargeTime q ρ_c TC) (σbar_sq / ρ_s) (μbar / ρ_s)) Q :=
  phiContinuous_pos hρs hρc hμ hσ (mul_lt_phiThreshold hμ hσ.le).le Q

/-! ### Private Gaussian tail-quantile helpers -/

private lemma toNNReal_ne_zero_of_pos {x : ℝ} (hx : 0 < x) : x.toNNReal ≠ 0 := by
  rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le_of_gt hx

private lemma gaussianReal_Ioi_lt_iff {m vReal ε x : ℝ} (hv : 0 < vReal) (hε : ε ∈ Ioo 0 1) :
    (gaussianReal m vReal.toNNReal).real (Ioi x) < ε ↔
      m + √vReal * (gaussianReal 0 1).quantile (1 - ε) < x := by
  have hv_ne : vReal.toNNReal ≠ 0 := toNNReal_ne_zero_of_pos hv
  have hns : NullSingletonClass (gaussianReal m vReal.toNNReal) :=
    nullSingletonClass_gaussianReal hv_ne
  have hcont : Continuous (cdf (gaussianReal m vReal.toNNReal)) :=
    Measure.continuous_cdf_of_noAtoms _
  have hmono := (strictMono_cdf_gaussianReal m hv_ne).strictMonoOn
    (cdf (gaussianReal m vReal.toNNReal) ⁻¹' Ioo 0 1)
  have h1ε : 1 - ε ∈ Ioo 0 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, sub_lt_iff_lt_add, ← sub_lt_iff_lt_add',
    ← Measure.quantile_lt_iff _ hcont hmono h1ε.1 h1ε.2,
    quantile_gaussianReal_eq_add_mul _ _ h1ε, Real.coe_toNNReal vReal hv.le]

private lemma gaussianReal_Ioi_le_iff {m vReal ε x : ℝ} (hv : 0 < vReal) (hε : ε ∈ Ioo 0 1) :
    (gaussianReal m vReal.toNNReal).real (Ioi x) ≤ ε ↔
      m + √vReal * (gaussianReal 0 1).quantile (1 - ε) ≤ x := by
  have h1ε : 1 - ε ∈ Ioo 0 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, sub_le_iff_le_add, ← sub_le_iff_le_add',
    ← Measure.quantile_le_iff _ h1ε.1 h1ε.2,
    quantile_gaussianReal_eq_add_mul _ _ h1ε, Real.coe_toNNReal vReal hv.le]

private lemma gaussianReal_Ici_eq_Ioi {m vReal : ℝ} (hv : 0 < vReal) (x : ℝ) :
    (gaussianReal m vReal.toNNReal).real (Ici x) =
      (gaussianReal m vReal.toNNReal).real (Ioi x) := by
  have hns : NullSingletonClass (gaussianReal m vReal.toNNReal) :=
    nullSingletonClass_gaussianReal (toNNReal_ne_zero_of_pos hv)
  exact measureReal_congr Ioi_ae_eq_Ici.symm

/-! ### Result 1: Primary battery stock lower bound at charging stations -/

/-- Aggregate required primary battery stock lower bound at centralized charging stations per
unit area. -/
def primaryStockLowerBound (q ρ_c TC μbar Q ρ_s φ εC : ℝ) : ℝ :=
  (oneWayTravelTime q ρ_c + TC) * μbar + Q * ρ_s +
    (gaussianReal 0 1).quantile (1 - εC) * √φ * ρ_c

/-- Definitional expansion of `primaryStockLowerBound`. -/
theorem primaryStockLowerBound_def (q ρ_c TC μbar Q ρ_s φ εC : ℝ) :
    primaryStockLowerBound q ρ_c TC μbar Q ρ_s φ εC =
      (oneWayTravelTime q ρ_c + TC) * μbar + Q * ρ_s +
        (gaussianReal 0 1).quantile (1 - εC) * √φ * ρ_c := (rfl)

/-- Closed form of `primaryStockLowerBound` expanding `oneWayTravelTime`. -/
theorem primaryStockLowerBound_eq_sqrt (q ρ_c TC μbar Q ρ_s φ εC : ℝ) :
    primaryStockLowerBound q ρ_c TC μbar Q ρ_s φ εC =
      (√2 / (3 * q * √ρ_c) + TC) * μbar + Q * ρ_s +
        (gaussianReal 0 1).quantile (1 - εC) * √φ * ρ_c := by
  rw [primaryStockLowerBound_def, oneWayTravelTime_def]

/-- Strict stockout chance-constraint equivalence for centralized primary stock `R` under the
normal approximation `gaussianReal ((T^T + T^C) * μbar + Q * ρ_s) (φ * ρ_c ^ 2).toNNReal`. -/
theorem result1_centralized_charging_R_lt_iff
    {q ρ_c TC μbar Q ρ_s φ εC R : ℝ}
    (hφ : 0 < φ) (hρc : 0 < ρ_c) (hε : εC ∈ Ioo 0 1) :
    (gaussianReal ((oneWayTravelTime q ρ_c + TC) * μbar + Q * ρ_s)
        (φ * ρ_c ^ 2).toNNReal).real (Ioi R) < εC ↔
      primaryStockLowerBound q ρ_c TC μbar Q ρ_s φ εC < R := by
  have hv : 0 < φ * ρ_c ^ 2 := mul_pos hφ (sq_pos_of_pos hρc)
  rw [gaussianReal_Ioi_lt_iff hv hε, Real.sqrt_mul hφ.le, Real.sqrt_sq hρc.le,
    primaryStockLowerBound_def]
  have hcomm : √φ * ρ_c * (gaussianReal 0 1).quantile (1 - εC) =
      (gaussianReal 0 1).quantile (1 - εC) * √φ * ρ_c := by ring
  rw [hcomm]

/-- Non-strict stockout chance-constraint equivalence for centralized primary stock `R`. -/
theorem result1_centralized_charging_R_le_iff
    {q ρ_c TC μbar Q ρ_s φ εC R : ℝ}
    (hφ : 0 < φ) (hρc : 0 < ρ_c) (hε : εC ∈ Ioo 0 1) :
    (gaussianReal ((oneWayTravelTime q ρ_c + TC) * μbar + Q * ρ_s)
        (φ * ρ_c ^ 2).toNNReal).real (Ioi R) ≤ εC ↔
      primaryStockLowerBound q ρ_c TC μbar Q ρ_s φ εC ≤ R := by
  have hv : 0 < φ * ρ_c ^ 2 := mul_pos hφ (sq_pos_of_pos hρc)
  rw [gaussianReal_Ioi_le_iff hv hε, Real.sqrt_mul hφ.le, Real.sqrt_sq hρc.le,
    primaryStockLowerBound_def]
  have hcomm : √φ * ρ_c * (gaussianReal 0 1).quantile (1 - εC) =
      (gaussianReal 0 1).quantile (1 - εC) * √φ * ρ_c := by ring
  rw [hcomm]

/-- Equality attainment at `R = primaryStockLowerBound q ρ_c TC μbar Q ρ_s φ εC`. -/
theorem result1_centralized_charging_R_eq_of_lowerBound
    {q ρ_c TC μbar Q ρ_s φ εC : ℝ}
    (hφ : 0 < φ) (hρc : 0 < ρ_c) (hε : εC ∈ Ioo 0 1) :
    (gaussianReal ((oneWayTravelTime q ρ_c + TC) * μbar + Q * ρ_s)
        (φ * ρ_c ^ 2).toNNReal).real
        (Ioi (primaryStockLowerBound q ρ_c TC μbar Q ρ_s φ εC)) = εC := by
  have hle := (result1_centralized_charging_R_le_iff
    (R := primaryStockLowerBound q ρ_c TC μbar Q ρ_s φ εC) hφ hρc hε).mpr le_rfl
  have hnotlt : ¬ (gaussianReal ((oneWayTravelTime q ρ_c + TC) * μbar + Q * ρ_s)
      (φ * ρ_c ^ 2).toNNReal).real
      (Ioi (primaryStockLowerBound q ρ_c TC μbar Q ρ_s φ εC)) < εC := by
    rw [result1_centralized_charging_R_lt_iff hφ hρc hε]
    exact lt_irrefl _
  exact le_antisymm hle (not_lt.mp hnotlt)

/-- Non-strict chance-constraint equivalence instantiated with `φ = phiContinuous` at the
crossover threshold `ν = phiThreshold ...`. -/
theorem result1_centralized_charging_R_le_iff_of_phiContinuous
    {q ρ_c TC ρ_s μbar σbar_sq Q εC R : ℝ}
    (hρs : 0 < ρ_s) (hρc : 0 < ρ_c)
    (hμ : 0 < roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_s))
    (hσ : 1 / 6 < roundTripPlusChargeTime q ρ_c TC * (σbar_sq / ρ_s))
    (hε : εC ∈ Ioo 0 1) :
    let ν := phiThreshold (roundTripPlusChargeTime q ρ_c TC) (σbar_sq / ρ_s) (μbar / ρ_s)
    let φ := phiContinuous q ρ_c TC ρ_s μbar σbar_sq ν Q
    (gaussianReal ((oneWayTravelTime q ρ_c + TC) * μbar + Q * ρ_s)
        (φ * ρ_c ^ 2).toNNReal).real (Ioi R) ≤ εC ↔
      primaryStockLowerBound q ρ_c TC μbar Q ρ_s φ εC ≤ R := by
  intro ν φ
  exact result1_centralized_charging_R_le_iff
    (phiContinuous_pos_at_phiThreshold hρs hρc hμ hσ Q) hρc hε

/-! ### Results 2 & 3: Swapping-station reorder, decentralized spare stock, and discrepancies -/

/-- Paper right-hand side for the centralized swapping-station reorder point `r` carrying the
`√ρ_s` factor. -/
def swappingReorderPaperRHS (TT μbar ρ_s σbar εS : ℝ) : ℝ :=
  TT * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εS) * √(TT * ρ_s) * σbar

/-- Definitional expansion of `swappingReorderPaperRHS`. -/
theorem swappingReorderPaperRHS_def (TT μbar ρ_s σbar εS : ℝ) :
    swappingReorderPaperRHS TT μbar ρ_s σbar εS =
      TT * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εS) * √(TT * ρ_s) * σbar := (rfl)

/-- Aggregate-consistent centralized swapping-station reorder point lower bound without `√ρ_s`. -/
def swappingReorderCorrected (TT μbar ρ_s σbar εS : ℝ) : ℝ :=
  TT * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εS) * √TT * σbar

/-- Definitional expansion of `swappingReorderCorrected`. -/
theorem swappingReorderCorrected_def (TT μbar ρ_s σbar εS : ℝ) :
    swappingReorderCorrected TT μbar ρ_s σbar εS =
      TT * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εS) * √TT * σbar := (rfl)

/-- Paper right-hand side for decentralized spare battery stock `r^B` carrying the `√ρ_s`
factor. -/
def decentralizedSparePaperRHS (TC μbar ρ_s σbar εBS : ℝ) : ℝ :=
  TC * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εBS) * √(TC * ρ_s) * σbar

/-- Definitional expansion of `decentralizedSparePaperRHS`. -/
theorem decentralizedSparePaperRHS_def (TC μbar ρ_s σbar εBS : ℝ) :
    decentralizedSparePaperRHS TC μbar ρ_s σbar εBS =
      TC * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εBS) * √(TC * ρ_s) * σbar := (rfl)

/-- Aggregate-consistent decentralized spare battery stock lower bound without `√ρ_s`. -/
def decentralizedSpareCorrected (TC μbar ρ_s σbar εBS : ℝ) : ℝ :=
  TC * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εBS) * √TC * σbar

/-- Definitional expansion of `decentralizedSpareCorrected`. -/
theorem decentralizedSpareCorrected_def (TC μbar ρ_s σbar εBS : ℝ) :
    decentralizedSpareCorrected TC μbar ρ_s σbar εBS =
      TC * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εBS) * √TC * σbar := (rfl)

/-- Standard normal quantiles above `1 / 2` are strictly positive. -/
theorem zero_lt_quantile_gaussianReal_zero_one {u : ℝ} (hu : u ∈ Ioo (1 / 2) 1) :
    0 < (gaussianReal 0 1).quantile u := by
  rw [Measure.lt_quantile_iff _ (by linarith [hu.1]) hu.2, cdf_gaussianReal_self 0 one_ne_zero]
  exact hu.1

/-- Closed form of `swappingReorderPaperRHS` at `TT = oneWayTravelTime q ρ_c`. -/
theorem swappingReorderPaperRHS_oneWayTravelTime (q ρ_c μbar ρ_s σbar εS : ℝ) :
    swappingReorderPaperRHS (oneWayTravelTime q ρ_c) μbar ρ_s σbar εS =
      √2 * μbar / (3 * q * √ρ_c) - ρ_s +
        (gaussianReal 0 1).quantile (1 - εS) * √(√2 * ρ_s / (3 * q * √ρ_c)) * σbar := by
  rw [swappingReorderPaperRHS_def, oneWayTravelTime_def]
  ring_nf

private lemma aggregate_gaussian_tail_iff {T μbar ρ_s σbar ε r : ℝ}
    (hT : 0 < T) (hσ : 0 < σbar) (hε : ε ∈ Ioo 0 1) :
    (gaussianReal (T * μbar) (T * σbar ^ 2).toNNReal).real (Ici (r + ρ_s)) ≤ ε ↔
      T * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - ε) * √T * σbar ≤ r := by
  have hv : 0 < T * σbar ^ 2 := mul_pos hT (sq_pos_of_pos hσ)
  rw [gaussianReal_Ici_eq_Ioi hv, gaussianReal_Ioi_le_iff hv hε,
    Real.sqrt_mul hT.le, Real.sqrt_sq hσ.le]
  constructor <;> intro h <;> linarith

private lemma perStation_gaussian_tail_iff {T μbar ρ_s σbar ε r : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ_s) (hσ : 0 < σbar) (hε : ε ∈ Ioo 0 1) :
    (gaussianReal (T * μbar / ρ_s) (T * σbar ^ 2 / ρ_s).toNNReal).real (Ici (r / ρ_s + 1)) ≤ ε ↔
      T * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - ε) * √(T * ρ_s) * σbar ≤ r := by
  have hv : 0 < T * σbar ^ 2 / ρ_s := div_pos (mul_pos hT (sq_pos_of_pos hσ)) hρ
  rw [gaussianReal_Ici_eq_Ioi hv, gaussianReal_Ioi_le_iff hv hε, ← mul_le_mul_iff_right₀ hρ]
  have hsqrt : ρ_s * √(T * σbar ^ 2 / ρ_s) = √(T * ρ_s) * σbar := by
    calc
      ρ_s * √(T * σbar ^ 2 / ρ_s)
        = √(ρ_s ^ 2) * √(T * σbar ^ 2 / ρ_s) := by rw [Real.sqrt_sq hρ.le]
      _ = √(ρ_s ^ 2 * (T * σbar ^ 2 / ρ_s)) := (Real.sqrt_mul (sq_nonneg ρ_s) _).symm
      _ = √(T * ρ_s * σbar ^ 2) := by congr 1; field_simp [hρ.ne']
      _ = √(T * ρ_s) * σbar := by rw [Real.sqrt_mul (mul_nonneg hT.le hρ.le), Real.sqrt_sq hσ.le]
  have h_eq_lhs :
      ρ_s * (T * μbar / ρ_s + √(T * σbar ^ 2 / ρ_s) * (gaussianReal 0 1).quantile (1 - ε)) =
        T * μbar + (gaussianReal 0 1).quantile (1 - ε) * √(T * ρ_s) * σbar := by
    calc
      ρ_s * (T * μbar / ρ_s + √(T * σbar ^ 2 / ρ_s) * (gaussianReal 0 1).quantile (1 - ε))
        = ρ_s * (T * μbar / ρ_s) +
            (gaussianReal 0 1).quantile (1 - ε) * (ρ_s * √(T * σbar ^ 2 / ρ_s)) := by ring
      _ = T * μbar + (gaussianReal 0 1).quantile (1 - ε) * √(T * ρ_s) * σbar := by
            rw [mul_div_cancel₀ _ hρ.ne', hsqrt]; ring
  rw [h_eq_lhs, show ρ_s * (r / ρ_s + 1) = r + ρ_s by
    rw [mul_add, mul_div_cancel₀ _ hρ.ne', mul_one]]
  constructor <;> intro h <;> linarith

/-- Under the stated aggregate normal demand law `N^S(T^T) ~ N(T^T μbar, T^T σbar²)`, the
stockout constraint `Prob(N^S(T^T) ≥ r + ρ_s) ≤ εS` is equivalent to
`swappingReorderCorrected ≤ r`. -/
theorem result2_aggregate_gaussian_iff
    {TT μbar ρ_s σbar εS r : ℝ} (hT : 0 < TT) (hσ : 0 < σbar) (hε : εS ∈ Ioo 0 1) :
    (gaussianReal (TT * μbar) (TT * σbar ^ 2).toNNReal).real (Ici (r + ρ_s)) ≤ εS ↔
      swappingReorderCorrected TT μbar ρ_s σbar εS ≤ r := by
  rw [swappingReorderCorrected_def]
  exact aggregate_gaussian_tail_iff hT hσ hε

/-- Travel-time specialization of `result2_aggregate_gaussian_iff` with
`TT = oneWayTravelTime q ρ_c`. -/
theorem result2_aggregate_gaussian_oneWayTravelTime_iff
    {q ρ_c μbar ρ_s σbar εS r : ℝ}
    (hq : 0 < q) (hρc : 0 < ρ_c) (hσ : 0 < σbar) (hε : εS ∈ Ioo 0 1) :
    (gaussianReal (oneWayTravelTime q ρ_c * μbar)
        (oneWayTravelTime q ρ_c * σbar ^ 2).toNNReal).real (Ici (r + ρ_s)) ≤ εS ↔
      swappingReorderCorrected (oneWayTravelTime q ρ_c) μbar ρ_s σbar εS ≤ r :=
  result2_aggregate_gaussian_iff (oneWayTravelTime_pos hq hρc) hσ hε

/-- Under the stated aggregate normal demand law `N^S(T^C) ~ N(T^C μbar, T^C σbar²)`, the
decentralized stockout constraint `Prob(N^S(T^C) ≥ rB + ρ_s) ≤ εBS` is equivalent to
`decentralizedSpareCorrected ≤ rB`. -/
theorem result3_aggregate_gaussian_iff
    {TC μbar ρ_s σbar εBS rB : ℝ} (hT : 0 < TC) (hσ : 0 < σbar) (hε : εBS ∈ Ioo 0 1) :
    (gaussianReal (TC * μbar) (TC * σbar ^ 2).toNNReal).real (Ici (rB + ρ_s)) ≤ εBS ↔
      decentralizedSpareCorrected TC μbar ρ_s σbar εBS ≤ rB := by
  rw [decentralizedSpareCorrected_def]
  exact aggregate_gaussian_tail_iff hT hσ hε

/-- Under the per-station normal demand law `N_i^S(T^T) ~ N(T^T μbar / ρ_s, T^T σbar² / ρ_s)`
and per-station threshold `r / ρ_s + 1`, the chance constraint is equivalent to
`swappingReorderPaperRHS ≤ r`. -/
theorem result2_perStation_gaussian_iff
    {TT μbar ρ_s σbar εS r : ℝ}
    (hT : 0 < TT) (hρs : 0 < ρ_s) (hσ : 0 < σbar) (hε : εS ∈ Ioo 0 1) :
    (gaussianReal (TT * μbar / ρ_s) (TT * σbar ^ 2 / ρ_s).toNNReal).real
        (Ici (r / ρ_s + 1)) ≤ εS ↔
      swappingReorderPaperRHS TT μbar ρ_s σbar εS ≤ r := by
  rw [swappingReorderPaperRHS_def]
  exact perStation_gaussian_tail_iff hT hρs hσ hε

/-- Travel-time specialization of `result2_perStation_gaussian_iff` with
`TT = oneWayTravelTime q ρ_c`. -/
theorem result2_perStation_gaussian_oneWayTravelTime_iff
    {q ρ_c μbar ρ_s σbar εS r : ℝ}
    (hq : 0 < q) (hρc : 0 < ρ_c) (hρs : 0 < ρ_s) (hσ : 0 < σbar) (hε : εS ∈ Ioo 0 1) :
    (gaussianReal (oneWayTravelTime q ρ_c * μbar / ρ_s)
        (oneWayTravelTime q ρ_c * σbar ^ 2 / ρ_s).toNNReal).real (Ici (r / ρ_s + 1)) ≤ εS ↔
      swappingReorderPaperRHS (oneWayTravelTime q ρ_c) μbar ρ_s σbar εS ≤ r :=
  result2_perStation_gaussian_iff (oneWayTravelTime_pos hq hρc) hρs hσ hε

/-- Under the per-station normal demand law `N_i^S(T^C) ~ N(T^C μbar / ρ_s, T^C σbar² / ρ_s)`
and per-station threshold `rB / ρ_s + 1`, the decentralized chance constraint is equivalent to
`decentralizedSparePaperRHS ≤ rB`. -/
theorem result3_perStation_gaussian_iff
    {TC μbar ρ_s σbar εBS rB : ℝ}
    (hT : 0 < TC) (hρs : 0 < ρ_s) (hσ : 0 < σbar) (hε : εBS ∈ Ioo 0 1) :
    (gaussianReal (TC * μbar / ρ_s) (TC * σbar ^ 2 / ρ_s).toNNReal).real
        (Ici (rB / ρ_s + 1)) ≤ εBS ↔
      decentralizedSparePaperRHS TC μbar ρ_s σbar εBS ≤ rB := by
  rw [decentralizedSparePaperRHS_def]
  exact perStation_gaussian_tail_iff hT hρs hσ hε

/-- Exact difference between `swappingReorderCorrected` and `swappingReorderPaperRHS` for
nonnegative `TT`. -/
theorem swappingReorderCorrected_sub_paperRHS {TT μbar ρ_s σbar εS : ℝ}
    (hT : 0 ≤ TT) :
    swappingReorderCorrected TT μbar ρ_s σbar εS - swappingReorderPaperRHS TT μbar ρ_s σbar εS =
      (gaussianReal 0 1).quantile (1 - εS) * √TT * (1 - √ρ_s) * σbar := by
  rw [swappingReorderCorrected_def, swappingReorderPaperRHS_def, Real.sqrt_mul hT]
  ring

/-- Exact difference between `decentralizedSpareCorrected` and `decentralizedSparePaperRHS` for
nonnegative `TC`. -/
theorem decentralizedSpareCorrected_sub_paperRHS {TC μbar ρ_s σbar εBS : ℝ}
    (hT : 0 ≤ TC) :
    decentralizedSpareCorrected TC μbar ρ_s σbar εBS -
        decentralizedSparePaperRHS TC μbar ρ_s σbar εBS =
      (gaussianReal 0 1).quantile (1 - εBS) * √TC * (1 - √ρ_s) * σbar := by
  rw [decentralizedSpareCorrected_def, decentralizedSparePaperRHS_def, Real.sqrt_mul hT]
  ring

/-- For `ρ_s < 1`, `0 < TT`, `0 < σbar`, and `εS ∈ (0, 1 / 2)`,
`swappingReorderPaperRHS` is strictly less than `swappingReorderCorrected`. -/
theorem swappingReorderPaperRHS_lt_corrected_of_lt_one
    {TT μbar ρ_s σbar εS : ℝ}
    (hT : 0 < TT) (hρ1 : ρ_s < 1) (hσ : 0 < σbar) (hε : εS ∈ Ioo 0 (1 / 2)) :
    swappingReorderPaperRHS TT μbar ρ_s σbar εS <
      swappingReorderCorrected TT μbar ρ_s σbar εS := by
  have hz : 0 < (gaussianReal 0 1).quantile (1 - εS) :=
    zero_lt_quantile_gaussianReal_zero_one ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have hsqrt1 : √ρ_s < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hgap : 0 < (gaussianReal 0 1).quantile (1 - εS) * √TT * (1 - √ρ_s) * σbar :=
    mul_pos (mul_pos (mul_pos hz (Real.sqrt_pos.mpr hT)) (sub_pos.mpr hsqrt1)) hσ
  linarith [swappingReorderCorrected_sub_paperRHS (μbar := μbar) (ρ_s := ρ_s) (εS := εS)
    (σbar := σbar) hT.le]

/-- Discrepancy witness for centralized swapping reorder point: when `ρ_s < 1`, `0 < TT`,
`0 < σbar`, and `εS ∈ (0, 1 / 2)`, setting `r = swappingReorderPaperRHS` strictly violates the
stated aggregate normal chance constraint `Prob(N^S(TT) ≥ r + ρ_s) ≤ εS`. -/
theorem result2_aggregate_violation_of_lt_one
    {TT μbar ρ_s σbar εS : ℝ}
    (hT : 0 < TT) (hρ1 : ρ_s < 1) (hσ : 0 < σbar) (hε : εS ∈ Ioo 0 (1 / 2)) :
    let r : ℝ := swappingReorderPaperRHS TT μbar ρ_s σbar εS
    εS < (gaussianReal (TT * μbar) (TT * σbar ^ 2).toNNReal).real (Ici (r + ρ_s)) := by
  intro r
  have hε01 : εS ∈ Ioo 0 1 := ⟨hε.1, hε.2.trans (by norm_num)⟩
  have hlt := swappingReorderPaperRHS_lt_corrected_of_lt_one (μbar := μbar) hT hρ1 hσ hε
  by_contra! hle
  rw [result2_aggregate_gaussian_iff hT hσ hε01] at hle
  exact hlt.not_ge hle

/-- Joint discrepancy for `0 < ρ_s < 1`: `r = swappingReorderPaperRHS` exactly satisfies the
per-station chance constraint while strictly violating the stated aggregate constraint. -/
theorem result2_perStation_satisfies_aggregate_violates
    {TT μbar ρ_s σbar εS : ℝ}
    (hT : 0 < TT) (hρ0 : 0 < ρ_s) (hρ1 : ρ_s < 1) (hσ : 0 < σbar) (hε : εS ∈ Ioo 0 (1 / 2)) :
    let r : ℝ := swappingReorderPaperRHS TT μbar ρ_s σbar εS
    (gaussianReal (TT * μbar / ρ_s) (TT * σbar ^ 2 / ρ_s).toNNReal).real
        (Ici (r / ρ_s + 1)) ≤ εS ∧
      εS < (gaussianReal (TT * μbar) (TT * σbar ^ 2).toNNReal).real (Ici (r + ρ_s)) := by
  intro r
  have hε01 : εS ∈ Ioo 0 1 := ⟨hε.1, hε.2.trans (by norm_num)⟩
  exact ⟨(result2_perStation_gaussian_iff hT hρ0 hσ hε01).mpr le_rfl,
    result2_aggregate_violation_of_lt_one hT hρ1 hσ hε⟩

/-- Discrepancy witness for decentralized spare battery stock: when `ρ_s < 1`, `0 < TC`,
`0 < σbar`, and `εBS ∈ (0, 1 / 2)`, setting `rB = decentralizedSparePaperRHS` strictly violates
the stated aggregate normal chance constraint `Prob(N^S(TC) ≥ rB + ρ_s) ≤ εBS`. -/
theorem result3_aggregate_violation_of_lt_one
    {TC μbar ρ_s σbar εBS : ℝ}
    (hT : 0 < TC) (hρ1 : ρ_s < 1) (hσ : 0 < σbar) (hε : εBS ∈ Ioo 0 (1 / 2)) :
    let rB : ℝ := decentralizedSparePaperRHS TC μbar ρ_s σbar εBS
    εBS < (gaussianReal (TC * μbar) (TC * σbar ^ 2).toNNReal).real (Ici (rB + ρ_s)) := by
  intro rB
  have hε01 : εBS ∈ Ioo 0 1 := ⟨hε.1, hε.2.trans (by norm_num)⟩
  have hlt : decentralizedSparePaperRHS TC μbar ρ_s σbar εBS <
      decentralizedSpareCorrected TC μbar ρ_s σbar εBS := by
    simpa [decentralizedSparePaperRHS_def, decentralizedSpareCorrected_def,
      swappingReorderPaperRHS_def, swappingReorderCorrected_def] using
      swappingReorderPaperRHS_lt_corrected_of_lt_one (μbar := μbar) hT hρ1 hσ hε
  by_contra! hle
  rw [result3_aggregate_gaussian_iff hT hσ hε01] at hle
  exact hlt.not_ge hle

/-- Joint discrepancy for `0 < ρ_s < 1`: `rB = decentralizedSparePaperRHS` satisfies the
per-station chance constraint while strictly violating the stated aggregate constraint. -/
theorem result3_perStation_satisfies_aggregate_violates
    {TC μbar ρ_s σbar εBS : ℝ}
    (hT : 0 < TC) (hρ0 : 0 < ρ_s) (hρ1 : ρ_s < 1) (hσ : 0 < σbar) (hε : εBS ∈ Ioo 0 (1 / 2)) :
    let rB : ℝ := decentralizedSparePaperRHS TC μbar ρ_s σbar εBS
    (gaussianReal (TC * μbar / ρ_s) (TC * σbar ^ 2 / ρ_s).toNNReal).real
        (Ici (rB / ρ_s + 1)) ≤ εBS ∧
      εBS < (gaussianReal (TC * μbar) (TC * σbar ^ 2).toNNReal).real (Ici (rB + ρ_s)) := by
  intro rB
  have hε01 : εBS ∈ Ioo 0 1 := ⟨hε.1, hε.2.trans (by norm_num)⟩
  exact ⟨(result3_perStation_gaussian_iff hT hρ0 hσ hε01).mpr le_rfl,
    result3_aggregate_violation_of_lt_one hT hρ1 hσ hε⟩

/-- Reverse discrepancy for dense station networks (`1 < ρ_s`): `swappingReorderCorrected` is
strictly less than `swappingReorderPaperRHS`. -/
theorem swappingReorderCorrected_lt_paperRHS_of_one_lt
    {TT μbar ρ_s σbar εS : ℝ}
    (hT : 0 < TT) (hρ1 : 1 < ρ_s) (hσ : 0 < σbar) (hε : εS ∈ Ioo 0 (1 / 2)) :
    swappingReorderCorrected TT μbar ρ_s σbar εS <
      swappingReorderPaperRHS TT μbar ρ_s σbar εS := by
  have hz : 0 < (gaussianReal 0 1).quantile (1 - εS) :=
    zero_lt_quantile_gaussianReal_zero_one ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have h1sqrt : 1 < √ρ_s := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  have hneg : (gaussianReal 0 1).quantile (1 - εS) * √TT * (1 - √ρ_s) * σbar < 0 := by
    have hpos : 0 < (gaussianReal 0 1).quantile (1 - εS) * √TT * (√ρ_s - 1) * σbar :=
      mul_pos (mul_pos (mul_pos hz (Real.sqrt_pos.mpr hT)) (sub_pos.mpr h1sqrt)) hσ
    linarith
  linarith [swappingReorderCorrected_sub_paperRHS (μbar := μbar) (ρ_s := ρ_s) (εS := εS)
    (σbar := σbar) hT.le]

/-- Reverse discrepancy for dense station networks (`1 < ρ_s`): `decentralizedSpareCorrected` is
strictly less than `decentralizedSparePaperRHS`. -/
theorem decentralizedSpareCorrected_lt_paperRHS_of_one_lt
    {TC μbar ρ_s σbar εBS : ℝ}
    (hT : 0 < TC) (hρ1 : 1 < ρ_s) (hσ : 0 < σbar) (hε : εBS ∈ Ioo 0 (1 / 2)) :
    decentralizedSpareCorrected TC μbar ρ_s σbar εBS <
      decentralizedSparePaperRHS TC μbar ρ_s σbar εBS := by
  simpa [decentralizedSparePaperRHS_def, decentralizedSpareCorrected_def,
    swappingReorderPaperRHS_def, swappingReorderCorrected_def] using
    swappingReorderCorrected_lt_paperRHS_of_one_lt (μbar := μbar) hT hρ1 hσ hε

/-- Under positive lead time, positive demand standard deviation, `0 ≤ ρ_s`, and
`εS ∈ (0, 1 / 2)`, `swappingReorderPaperRHS` equals `swappingReorderCorrected` if and only if
`ρ_s = 1`. -/
theorem swappingReorderPaperRHS_eq_corrected_iff
    {TT μbar ρ_s σbar εS : ℝ}
    (hT : 0 < TT) (hρ : 0 ≤ ρ_s) (hσ : 0 < σbar) (hε : εS ∈ Ioo 0 (1 / 2)) :
    swappingReorderPaperRHS TT μbar ρ_s σbar εS = swappingReorderCorrected TT μbar ρ_s σbar εS ↔
      ρ_s = 1 := by
  have hz : 0 < (gaussianReal 0 1).quantile (1 - εS) :=
    zero_lt_quantile_gaussianReal_zero_one ⟨by linarith [hε.2], by linarith [hε.1]⟩
  rw [eq_comm, ← sub_eq_zero, swappingReorderCorrected_sub_paperRHS hT.le]
  have hmul : (gaussianReal 0 1).quantile (1 - εS) * √TT * σbar ≠ 0 :=
    (mul_pos (mul_pos hz (Real.sqrt_pos.mpr hT)) hσ).ne'
  rw [show (gaussianReal 0 1).quantile (1 - εS) * √TT * (1 - √ρ_s) * σbar =
      ((gaussianReal 0 1).quantile (1 - εS) * √TT * σbar) * (1 - √ρ_s) by ring,
    mul_eq_zero, or_iff_right hmul, sub_eq_zero, eq_comm]
  constructor
  · intro hsqrt
    have hsq := congrArg (· ^ 2) hsqrt
    rw [Real.sq_sqrt hρ, one_pow] at hsq
    exact hsq
  · rintro rfl
    exact Real.sqrt_one

/-- Under positive charging time, positive demand standard deviation, `0 ≤ ρ_s`, and
`εBS ∈ (0, 1 / 2)`, `decentralizedSparePaperRHS` equals `decentralizedSpareCorrected` if and
only if `ρ_s = 1`. -/
theorem decentralizedSparePaperRHS_eq_corrected_iff
    {TC μbar ρ_s σbar εBS : ℝ}
    (hT : 0 < TC) (hρ : 0 ≤ ρ_s) (hσ : 0 < σbar) (hε : εBS ∈ Ioo 0 (1 / 2)) :
    decentralizedSparePaperRHS TC μbar ρ_s σbar εBS =
        decentralizedSpareCorrected TC μbar ρ_s σbar εBS ↔ ρ_s = 1 := by
  simpa [decentralizedSparePaperRHS_def, decentralizedSpareCorrected_def,
    swappingReorderPaperRHS_def, swappingReorderCorrected_def] using
    swappingReorderPaperRHS_eq_corrected_iff (μbar := μbar) hT hρ hσ hε

/-- Concrete Beijing baseline witness (`ρ_s = 1 / 25`, `μbar = 142 / 625`,
`σbar = 371 / 500`, `TC = 39 / 50`, `TT = 2 / 45`, `ε = 3 / 100`) exhibiting strict aggregate
chance-constraint violations for both `swappingReorderPaperRHS` and `decentralizedSparePaperRHS`. -/
theorem swapping_discrepancy_beijing_witness :
    let ρ_s : ℝ := 1 / 25
    let μbar : ℝ := 142 / 625
    let σbar : ℝ := 371 / 500
    let TC : ℝ := 39 / 50
    let TT : ℝ := 2 / 45
    let ε : ℝ := 3 / 100
    let r : ℝ := swappingReorderPaperRHS TT μbar ρ_s σbar ε
    let rB : ℝ := decentralizedSparePaperRHS TC μbar ρ_s σbar ε
    r < swappingReorderCorrected TT μbar ρ_s σbar ε ∧
      ε < (gaussianReal (TT * μbar) (TT * σbar ^ 2).toNNReal).real (Ici (r + ρ_s)) ∧
      rB < decentralizedSpareCorrected TC μbar ρ_s σbar ε ∧
      ε < (gaussianReal (TC * μbar) (TC * σbar ^ 2).toNNReal).real (Ici (rB + ρ_s)) := by
  intro ρ_s μbar σbar TC TT ε r rB
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact swappingReorderPaperRHS_lt_corrected_of_lt_one (by norm_num [TT])
      (by norm_num [ρ_s]) (by norm_num [σbar]) ⟨by norm_num [ε], by norm_num [ε]⟩
  · exact result2_aggregate_violation_of_lt_one (by norm_num [TT])
      (by norm_num [ρ_s]) (by norm_num [σbar]) ⟨by norm_num [ε], by norm_num [ε]⟩
  · simpa [rB, decentralizedSparePaperRHS_def, decentralizedSpareCorrected_def,
      swappingReorderPaperRHS_def, swappingReorderCorrected_def] using
      swappingReorderPaperRHS_lt_corrected_of_lt_one (μbar := μbar) (by norm_num [TC])
        (by norm_num [ρ_s]) (by norm_num [σbar]) ⟨by norm_num [ε], by norm_num [ε]⟩
  · exact result3_aggregate_violation_of_lt_one (by norm_num [TC])
      (by norm_num [ρ_s]) (by norm_num [σbar]) ⟨by norm_num [ε], by norm_num [ε]⟩

/-- Concrete dense-station witness (`ρ_s = 4`) where the corrected aggregate bounds are
strictly smaller than the paper's `√ρ_s`-scaled right-hand sides. -/
theorem swapping_discrepancy_dense_witness :
    let ρ_s : ℝ := 4
    let μbar : ℝ := 142 / 625
    let σbar : ℝ := 371 / 500
    let TC : ℝ := 39 / 50
    let TT : ℝ := 2 / 45
    let ε : ℝ := 3 / 100
    swappingReorderCorrected TT μbar ρ_s σbar ε < swappingReorderPaperRHS TT μbar ρ_s σbar ε ∧
      decentralizedSpareCorrected TC μbar ρ_s σbar ε <
        decentralizedSparePaperRHS TC μbar ρ_s σbar ε := by
  intro ρ_s μbar σbar TC TT ε
  exact ⟨swappingReorderCorrected_lt_paperRHS_of_one_lt (by norm_num [TT]) (by norm_num [ρ_s])
      (by norm_num [σbar]) ⟨by norm_num [ε], by norm_num [ε]⟩,
    decentralizedSpareCorrected_lt_paperRHS_of_one_lt (by norm_num [TC]) (by norm_num [ρ_s])
      (by norm_num [σbar]) ⟨by norm_num [ε], by norm_num [ε]⟩⟩

/-! ### Calibrated decentralized stockout probability `ε^{BS}` -/

/-- Calibrated stockout probability `ε^{BS}` equating expected shortage across the centralized
and decentralized models. -/
def calibratedEpsilonBS (Δ TT μbar σbar ρ_c ρ_s R r Q : ℝ) : ℝ :=
  (∫ x : ℝ × ℝ, max (max (x.1 - (ρ_c / ρ_s) * R) 0 + x.2 - r) 0
    ∂((gaussianReal (Δ * μbar) (Δ * σbar ^ 2).toNNReal).prod
      (gaussianReal (TT * μbar) (TT * σbar ^ 2).toNNReal))) / Q

/-- Definitional expansion of `calibratedEpsilonBS`. -/
theorem calibratedEpsilonBS_def (Δ TT μbar σbar ρ_c ρ_s R r Q : ℝ) :
    calibratedEpsilonBS Δ TT μbar σbar ρ_c ρ_s R r Q =
      (∫ x : ℝ × ℝ, max (max (x.1 - (ρ_c / ρ_s) * R) 0 + x.2 - r) 0
        ∂((gaussianReal (Δ * μbar) (Δ * σbar ^ 2).toNNReal).prod
          (gaussianReal (TT * μbar) (TT * σbar ^ 2).toNNReal))) / Q := (rfl)

/-- Integrability of the shortage integrand in `calibratedEpsilonBS` with respect to the product
Gaussian measure. -/
theorem integrable_calibratedEpsilonBS_integrand (Δ TT μbar σbar ρ_c ρ_s R r : ℝ) :
    Integrable (fun x : ℝ × ℝ ↦ max (max (x.1 - (ρ_c / ρ_s) * R) 0 + x.2 - r) 0)
      ((gaussianReal (Δ * μbar) (Δ * σbar ^ 2).toNNReal).prod
        (gaussianReal (TT * μbar) (TT * σbar ^ 2).toNNReal)) := by
  set μ₁ := gaussianReal (Δ * μbar) (Δ * σbar ^ 2).toNNReal
  set μ₂ := gaussianReal (TT * μbar) (TT * σbar ^ 2).toNNReal
  set a : ℝ := (ρ_c / ρ_s) * R
  have h1 : Integrable (fun x : ℝ × ℝ ↦ |x.1|) (μ₁.prod μ₂) :=
    ((memLp_id_gaussianReal (μ := Δ * μbar) (v := (Δ * σbar ^ 2).toNNReal) 1).integrable
      le_rfl).abs.comp_fst μ₂
  have h2 : Integrable (fun x : ℝ × ℝ ↦ |x.2|) (μ₁.prod μ₂) :=
    ((memLp_id_gaussianReal (μ := TT * μbar) (v := (TT * σbar ^ 2).toNNReal) 1).integrable
      le_rfl).abs.comp_snd μ₁
  have hdom : Integrable (fun x : ℝ × ℝ ↦ |x.1| + |x.2| + (|a| + |r|)) (μ₁.prod μ₂) :=
    (h1.add h2).add (integrable_const (|a| + |r|))
  have hcont : Continuous fun x : ℝ × ℝ ↦ max (max (x.1 - a) 0 + x.2 - r) 0 := by fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  have hfst : max (x.1 - a) 0 ≤ |x.1| + |a| :=
    max_le (by linarith [le_abs_self x.1, neg_le_abs a]) (by positivity)
  have hsnd : x.2 - r ≤ |x.2| + |r| := by linarith [le_abs_self x.2, neg_le_abs r]
  exact max_le (by linarith) (by positivity)

/-- Nonnegativity of `calibratedEpsilonBS` when `0 < Q`. -/
theorem calibratedEpsilonBS_nonneg {Δ TT μbar σbar ρ_c ρ_s R r Q : ℝ} (hQ : 0 < Q) :
    0 ≤ calibratedEpsilonBS Δ TT μbar σbar ρ_c ρ_s R r Q := by
  rw [calibratedEpsilonBS_def]
  refine div_nonneg (integral_nonneg fun x ↦ le_max_right _ _) hQ.le

/-- Strict positivity of `calibratedEpsilonBS` when `0 < Δ`, `0 < TT`, `0 < σbar`, and `0 < Q`. -/
theorem calibratedEpsilonBS_pos {Δ TT μbar σbar ρ_c ρ_s R r Q : ℝ}
    (hΔ : 0 < Δ) (hTT : 0 < TT) (hσ : 0 < σbar) (hQ : 0 < Q) :
    0 < calibratedEpsilonBS Δ TT μbar σbar ρ_c ρ_s R r Q := by
  rw [calibratedEpsilonBS_def]
  refine div_pos ?_ hQ
  set μ₁ := gaussianReal (Δ * μbar) (Δ * σbar ^ 2).toNNReal
  set μ₂ := gaussianReal (TT * μbar) (TT * σbar ^ 2).toNNReal
  set a : ℝ := (ρ_c / ρ_s) * R
  set f : ℝ × ℝ → ℝ := fun x ↦ max (max (x.1 - a) 0 + x.2 - r) 0
  set S : Set (ℝ × ℝ) := Ioi (a + 1) ×ˢ Ioi (r + 1)
  have hv₁ : (Δ * σbar ^ 2).toNNReal ≠ 0 :=
    toNNReal_ne_zero_of_pos (mul_pos hΔ (sq_pos_of_pos hσ))
  have hv₂ : (TT * σbar ^ 2).toNNReal ≠ 0 :=
    toNNReal_ne_zero_of_pos (mul_pos hTT (sq_pos_of_pos hσ))
  have hm₁ : 0 < μ₁.real (Ioi (a + 1)) :=
    measureReal_gaussianReal_pos (Δ * μbar) hv₁ (l := ((a + 1 : ℝ) : EReal)) (r := ⊤)
      (EReal.coe_lt_top (a + 1)) fun _ hx ↦ EReal.coe_lt_coe_iff.mp hx.1
  have hm₂ : 0 < μ₂.real (Ioi (r + 1)) :=
    measureReal_gaussianReal_pos (TT * μbar) hv₂ (l := ((r + 1 : ℝ) : EReal)) (r := ⊤)
      (EReal.coe_lt_top (r + 1)) fun _ hx ↦ EReal.coe_lt_coe_iff.mp hx.1
  have hS_pos : 0 < (μ₁.prod μ₂).real S := by
    rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
    exact mul_pos hm₁ hm₂
  have hf_int : Integrable f (μ₁.prod μ₂) :=
    integrable_calibratedEpsilonBS_integrand Δ TT μbar σbar ρ_c ρ_s R r
  have hS_le : (μ₁.prod μ₂).real S ≤ ∫ x in S, f x ∂(μ₁.prod μ₂) := by
    rw [← show ∫ _ in S, (1 : ℝ) ∂(μ₁.prod μ₂) = (μ₁.prod μ₂).real S by simp]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top (μ₁.prod μ₂) S))
      hf_int.integrableOn (measurableSet_Ioi.prod measurableSet_Ioi) fun x hx ↦ ?_
    have hx1 : a + 1 < x.1 := hx.1
    have hx2 : r + 1 < x.2 := hx.2
    have hf1 : 1 ≤ max (x.1 - a) 0 := le_trans (by linarith) (le_max_left _ _)
    exact le_trans (by linarith) (le_max_left _ _)
  exact lt_of_lt_of_le hS_pos
    (hS_le.trans (setIntegral_le_integral hf_int (ae_of_all _ fun x ↦ le_max_right _ _)))

/-! ### Beijing-scale concrete non-vacuity witness -/

/-- Concrete intended-domain non-vacuity check at the Beijing baseline parameters
(`q = 30`, `ρ_c = 1 / 8`, `ρ_s = 1 / 25`, `TC = 39 / 50`, `μbar = 142 / 625`,
`σbar = 371 / 500`, `Q = 30`, `ε = 3 / 100`). -/
theorem beijing_stationInventory_witness :
    let q : ℝ := 30
    let ρ_c : ℝ := 1 / 8
    let ρ_s : ℝ := 1 / 25
    let TC : ℝ := 39 / 50
    let μbar : ℝ := 142 / 625
    let σbar : ℝ := 371 / 500
    let σbar_sq : ℝ := σbar ^ 2
    let Q : ℝ := 30
    let ε : ℝ := 3 / 100
    let TT : ℝ := oneWayTravelTime q ρ_c
    let Δ : ℝ := roundTripPlusChargeTime q ρ_c TC
    let ν : ℝ := phiThreshold Δ (σbar_sq / ρ_s) (μbar / ρ_s)
    let φ : ℝ := phiContinuous q ρ_c TC ρ_s μbar σbar_sq ν Q
    let R₀ : ℝ := primaryStockLowerBound q ρ_c TC μbar Q ρ_s φ ε
    let r₀ : ℝ := swappingReorderCorrected TT μbar ρ_s σbar ε
    TT = 2 / 45 ∧
      Δ = 391 / 450 ∧
      ρ_c * expectedChargingDeficit TT TC (μbar / ρ_s) Q ρ_s ρ_c = 195091 / 140625 ∧
      0 ≤ 12 * (Δ * (μbar / ρ_s)) ^ 2 - 24 * Δ * (σbar_sq / ρ_s) + 4 ∧
      phiContinuousLow q ρ_c TC ρ_s σbar_sq ν = phiContinuousHigh q ρ_c TC ρ_s μbar ν ∧
      Δ * (μbar / ρ_s) < ν ∧
      ν < Q ∧
      0 < φ ∧
      (gaussianReal ((TT + TC) * μbar + Q * ρ_s) (φ * ρ_c ^ 2).toNNReal).real (Ioi R₀) = ε ∧
      0 < calibratedEpsilonBS Δ TT μbar σbar ρ_c ρ_s R₀ r₀ Q := by
  intro q ρ_c ρ_s TC μbar σbar σbar_sq Q ε TT Δ ν φ R₀ r₀
  have htt : TT = 2 / 45 := beijing_continuousApproximation_witness.2.2.2.2.1
  have hdelta : Δ = 391 / 450 := beijing_continuousApproximation_witness.2.2.2.2.2.2.1
  have hdef : ρ_c * expectedChargingDeficit TT TC (μbar / ρ_s) Q ρ_s ρ_c = 195091 / 140625 := by
    rw [expectedChargingDeficit_mul_density (by norm_num [ρ_s]) (by norm_num [ρ_c]), htt]
    norm_num [TC, μbar, Q, ρ_s]
  have hdisc : 0 ≤ 12 * (Δ * (μbar / ρ_s)) ^ 2 - 24 * Δ * (σbar_sq / ρ_s) + 4 := by
    rw [hdelta]; norm_num [μbar, ρ_s, σbar_sq, σbar]
  have hbranch := phiContinuous_branches_eq_at_phiThreshold (q := q) (ρ_c := ρ_c) (TC := TC)
    (μbar := μbar) (σbar_sq := σbar_sq) (by norm_num [ρ_s]) hdisc
  have hμ : 0 < Δ * (μbar / ρ_s) := by rw [hdelta]; norm_num [μbar, ρ_s]
  have hσ : 1 / 6 < Δ * (σbar_sq / ρ_s) := by rw [hdelta]; norm_num [σbar_sq, σbar, ρ_s]
  have hlt_ν : Δ * (μbar / ρ_s) < ν := mul_lt_phiThreshold hμ hσ.le
  have hν_lt : ν < Q := by
    dsimp [ν]; rw [phiThreshold_def, hdelta]
    have hsqrt0 : 0 ≤ √(3 * (391 / 450 * (μbar / ρ_s)) ^ 2 -
        6 * (391 / 450) * (σbar_sq / ρ_s) + 1) := Real.sqrt_nonneg _
    norm_num [μbar, ρ_s, σbar_sq, σbar, Q] at hsqrt0 ⊢; linarith
  have hφ : 0 < φ := phiContinuous_pos_at_phiThreshold (by norm_num [ρ_s]) (by norm_num [ρ_c])
    hμ hσ Q
  have hprob : (gaussianReal ((TT + TC) * μbar + Q * ρ_s) (φ * ρ_c ^ 2).toNNReal).real
      (Ioi R₀) = ε :=
    result1_centralized_charging_R_eq_of_lowerBound hφ (by norm_num [ρ_c])
      ⟨by norm_num [ε], by norm_num [ε]⟩
  have heps : 0 < calibratedEpsilonBS Δ TT μbar σbar ρ_c ρ_s R₀ r₀ Q :=
    calibratedEpsilonBS_pos (by rw [hdelta]; norm_num) (by rw [htt]; norm_num)
      (by norm_num [σbar]) (by norm_num [Q])
  exact ⟨htt, hdelta, hdef, hdisc, hbranch, hlt_ν, hν_lt, hφ, hprob, heps⟩

end

end Papers.arxiv_2511_14308
