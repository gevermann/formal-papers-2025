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

public import Papers.arxiv_2511_14308.CostOptimization

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Deployment Optimization Structure, Asymptotic Scaling, and Beijing Baseline

This module formalizes the 1D and 2D optimization structure of Section 6 and the managerial metrics,
demand-scaling asymptotics, technological-advancement limits, and Beijing baseline witnesses of
Section 7 (`\label{sec:numerical_analysis}`, lines 519–776) of Ai, Cheng, and Qi
(`arXiv:2511.14308v1`).

## Main declarations

### 1D trade-off and 2D optimization structure
* `Papers.arxiv_2511_14308.stationTradeoff`,
  `Papers.arxiv_2511_14308.stationTradeoffOptDensity`,
  `Papers.arxiv_2511_14308.stationTradeoff_sub_min_eq`,
  `Papers.arxiv_2511_14308.stationTradeoff_isMinOn`,
  `Papers.arxiv_2511_14308.stationTradeoff_eq_min_iff`,
  `Papers.arxiv_2511_14308.stationTradeoff_minVal_eq`,
  `Papers.arxiv_2511_14308.stationTradeoff_relative_deviation`: closed-form 1D charging-density
  optimality, uniqueness, minimum value, and exact relative quadratic flatness.
* `Papers.arxiv_2511_14308.continuousOn_phiContinuous_at_phiThreshold`: global continuity of
  `phiContinuous` across the crossover threshold `Q = ν` on `Ioi 0 ×ˢ univ`.
* `Papers.arxiv_2511_14308.netRegUnitMargin`,
  `Papers.arxiv_2511_14308.reducedCentralizedCost_exists_isMinOn_box`,
  `Papers.arxiv_2511_14308.reducedCentralizedCost_noReg_exists_isMinOn`,
  `Papers.arxiv_2511_14308.reducedCentralizedCost_tendsto_atBot_of_regMargin_pos`: box minimizer
  existence, coercive global minimizer existence without frequency regulation, and unboundedness
  (`→ -∞`) as `Q → +∞` under positive net regulation margin.

### Section 7 metrics, scaling, technological advances, and Beijing witness
* `Papers.arxiv_2511_14308.avgRegCapacityPerPeriodScenario`,
  `Papers.arxiv_2511_14308.avgRegCapacity`,
  `Papers.arxiv_2511_14308.integral_availableRegCapacity_inTransit`,
  `Papers.arxiv_2511_14308.avgRegCapacity_eq_of_sum_kappa_one`: average frequency regulation
  capacity `\eqref{eq:B_x}` and expectation identity under `bernoulliMeasure (ρ_s * Q) 0 hp`.
* `Papers.arxiv_2511_14308.centralizedCostDensity_withReg_lt_noReg`,
  `Papers.arxiv_2511_14308.reducedCentralizedCost_withReg_lt_noReg`: cost-reduction
  characterization for frequency regulation participation at fixed `(ρ_c, Q)`.
* `Papers.arxiv_2511_14308.demandScaling_safetyRatio_tendsto_zero`: economies-of-scale limits
  under joint scaling `ρ_s(k) = k * ρ_s₀`, `μbar(k) = k^2 * μbar₀`, `σbar(k) = k * σbar₀`
  (`O(1/k)`, `O(1/√k)`, and `O(k^{-2/3})`).
* `Papers.arxiv_2511_14308.decentralizedSpare_tendsto_as_TC_zero`,
  `Papers.arxiv_2511_14308.centralized_stock_floor_as_TC_zero`,
  `Papers.arxiv_2511_14308.batteryCostReduction_gap_tendsto_zero`: fast-charging limit `TC → 0`
  and vanishing battery-cost gap as `cBat → 0`.
* `Papers.arxiv_2511_14308.beijing_costOptimization_witness`: concrete non-vacuity witness on the
  Beijing baseline parameters.

## Source correspondence

* `main.tex` lines 497–504, 739–776:
  1D trade-off flatness, coercive existence without regulation, unboundedness under high
  regulation margins, and bounded-`Q` box optimization.
* `main.tex` lines 549–557 (`\eqref{eq:B_x}`): `avgRegCapacityPerPeriodScenario`,
  `avgRegCapacity`, `integral_availableRegCapacity_inTransit`, `avgRegCapacity_eq_of_sum_kappa_one`.
* `main.tex` lines 560–691:
  `demandScaling_safetyRatio_tendsto_zero`, `decentralizedSpare_tendsto_as_TC_zero`,
  `centralized_stock_floor_as_TC_zero`, `batteryCostReduction_gap_tendsto_zero`.
* `main.tex` lines 527–546: `beijing_costOptimization_witness`.

## Formalization notes

* Uses the aggregate-consistent `swappingReorderCorrected`, `decentralizedSpareCorrected`, and
  `correctedInTransitVariance` expressions; `demandScaling_safetyRatio_tendsto_zero` contrasts the
  `O(1 / k)` scaling of `swappingReorderCorrected` against the `O(1 / √k)` scaling of the
  `√ρ_s`-weighted safety term in `swappingReorderPaperRHS` (`arXiv:2511.14308`).
-/

public section

namespace Papers.arxiv_2511_14308

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped NNReal Topology

noncomputable section

/-! ### 1D Charging-Station Density Trade-off -/

/-- One-dimensional charging-station density trade-off `a * ρ_c + b / √ρ_c`. -/
def stationTradeoff (a b ρ_c : ℝ) : ℝ := a * ρ_c + b / √ρ_c

/-- Definitional expansion of `stationTradeoff`. -/
theorem stationTradeoff_def (a b ρ_c : ℝ) :
    stationTradeoff a b ρ_c = a * ρ_c + b / √ρ_c := by rfl

/-- Optimal charging-station density `(b / (2 * a)) ^ (2 / 3)` minimizing `stationTradeoff`. -/
def stationTradeoffOptDensity (a b : ℝ) : ℝ := (b / (2 * a)) ^ (2 / 3 : ℝ)

/-- Definitional expansion of `stationTradeoffOptDensity`. -/
theorem stationTradeoffOptDensity_def (a b : ℝ) :
    stationTradeoffOptDensity a b = (b / (2 * a)) ^ (2 / 3 : ℝ) := by rfl

private lemma stationTradeoff_core {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let t₀ := (b / (2 * a)) ^ (1 / 3 : ℝ)
    0 < t₀ ∧ b = 2 * a * t₀ ^ 3 ∧ stationTradeoffOptDensity a b = t₀ ^ 2 ∧
      √(stationTradeoffOptDensity a b) = t₀ ∧
      stationTradeoff a b (stationTradeoffOptDensity a b) = 3 * a * t₀ ^ 2 := by
  intro t₀
  have hratio : 0 ≤ b / (2 * a) := by positivity
  have ht0_pos : 0 < t₀ := Real.rpow_pos_of_pos (by positivity) _
  have hb_eq : b = 2 * a * t₀ ^ 3 := by
    have hc : t₀ ^ 3 = b / (2 * a) := by
      dsimp [t₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hratio]
      norm_num
    field_simp [ha.ne'] at hc ⊢
    linarith
  have hopt_eq : stationTradeoffOptDensity a b = t₀ ^ 2 := by
    rw [stationTradeoffOptDensity_def, ← Real.rpow_natCast t₀ 2]
    dsimp [t₀]
    rw [← Real.rpow_mul hratio]
    norm_num
  have hsqrt_opt : √(stationTradeoffOptDensity a b) = t₀ := by
    rw [hopt_eq, Real.sqrt_sq ht0_pos.le]
  have hmin : stationTradeoff a b (stationTradeoffOptDensity a b) = 3 * a * t₀ ^ 2 := by
    rw [stationTradeoff_def, hsqrt_opt, hopt_eq, hb_eq]
    field_simp [ht0_pos.ne']
    ring
  exact ⟨ht0_pos, hb_eq, hopt_eq, hsqrt_opt, hmin⟩

/-- Elementary algebraic factorization of `stationTradeoff a b ρ_c` minus its minimum value via
`t = √ρ_c` and `t₀ = (b / (2 * a)) ^ (1 / 3 : ℝ)`. -/
theorem stationTradeoff_sub_min_eq {a b ρ_c : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ_c) :
    let t₀ := (b / (2 * a)) ^ (1 / 3 : ℝ)
    stationTradeoff a b ρ_c - stationTradeoff a b (stationTradeoffOptDensity a b) =
      (a / √ρ_c) * (√ρ_c - t₀) ^ 2 * (√ρ_c + 2 * t₀) := by
  intro t₀
  obtain ⟨_, hb_eq, _, _, hmin⟩ := stationTradeoff_core ha hb
  have hsqrt_ne : √ρ_c ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  have haρ : a * ρ_c = a * √ρ_c ^ 2 := by rw [Real.sq_sqrt hρ.le]
  dsimp only [t₀] at *
  rw [hmin, stationTradeoff_def, haρ]
  generalize (b / (2 * a)) ^ (1 / 3 : ℝ) = s at hb_eq ⊢
  rw [hb_eq]
  field_simp [hsqrt_ne]
  ring

/-- Global optimality of `stationTradeoffOptDensity a b` for `stationTradeoff a b` on `Ioi 0`. -/
theorem stationTradeoff_isMinOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    stationTradeoffOptDensity a b ∈ Ioi (0 : ℝ) ∧
      IsMinOn (stationTradeoff a b) (Ioi (0 : ℝ)) (stationTradeoffOptDensity a b) := by
  have hopt_pos : stationTradeoffOptDensity a b ∈ Ioi (0 : ℝ) := by
    rw [mem_Ioi, stationTradeoffOptDensity_def]
    exact Real.rpow_pos_of_pos (by positivity) _
  refine ⟨hopt_pos, fun ρ_c hρ ↦ ?_⟩
  change stationTradeoff a b (stationTradeoffOptDensity a b) ≤ stationTradeoff a b ρ_c
  have ht0_pos : 0 < (b / (2 * a)) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hsub := stationTradeoff_sub_min_eq ha hb hρ
  dsimp only at hsub
  have hnonneg : 0 ≤ (a / √ρ_c) * (√ρ_c - (b / (2 * a)) ^ (1 / 3 : ℝ)) ^ 2 *
      (√ρ_c + 2 * (b / (2 * a)) ^ (1 / 3 : ℝ)) := by
    have h1 : 0 < a / √ρ_c := div_pos ha (Real.sqrt_pos.mpr hρ)
    have h2 : 0 ≤ (√ρ_c - (b / (2 * a)) ^ (1 / 3 : ℝ)) ^ 2 := sq_nonneg _
    have h3 : 0 < √ρ_c + 2 * (b / (2 * a)) ^ (1 / 3 : ℝ) :=
      add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
    exact mul_nonneg (mul_nonneg h1.le h2) h3.le
  linarith

/-- Uniqueness of the minimizer `stationTradeoffOptDensity a b` on `Ioi 0`. -/
theorem stationTradeoff_eq_min_iff {a b ρ_c : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ_c) :
    stationTradeoff a b ρ_c = stationTradeoff a b (stationTradeoffOptDensity a b) ↔
      ρ_c = stationTradeoffOptDensity a b := by
  constructor
  · intro heq
    have hsub := stationTradeoff_sub_min_eq ha hb hρ
    dsimp only at hsub
    rw [heq, sub_self, eq_comm, mul_eq_zero, mul_eq_zero] at hsub
    have h1 : a / √ρ_c ≠ 0 := (div_pos ha (Real.sqrt_pos.mpr hρ)).ne'
    have ht0_pos : 0 < (b / (2 * a)) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have h3 : √ρ_c + 2 * (b / (2 * a)) ^ (1 / 3 : ℝ) ≠ 0 :=
      (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)).ne'
    rcases hsub with (h_a | h_sq) | h_b
    · exact absurd h_a h1
    · have hsqrt : √ρ_c = (b / (2 * a)) ^ (1 / 3 : ℝ) := sub_eq_zero.mp (sq_eq_zero_iff.mp h_sq)
      obtain ⟨_, _, hopt_eq, _, _⟩ := stationTradeoff_core ha hb
      rw [← Real.sq_sqrt hρ.le, hsqrt, hopt_eq]
    · exact absurd h_b h3
  · rintro rfl
    rfl

/-- Closed-form minimum value `3 * a ^ (1 / 3) * (b / 2) ^ (2 / 3)` of `stationTradeoff`. -/
theorem stationTradeoff_minVal_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    stationTradeoff a b (stationTradeoffOptDensity a b) =
      3 * a ^ (1 / 3 : ℝ) * (b / 2) ^ (2 / 3 : ℝ) := by
  obtain ⟨ht0_pos, hb_eq, _, _, hmin⟩ := stationTradeoff_core ha hb
  set t₀ : ℝ := (b / (2 * a)) ^ (1 / 3 : ℝ)
  have hb2 : b / 2 = a * t₀ ^ 3 := by linarith
  have h_t : (t₀ ^ (3 : ℕ)) ^ (2 / 3 : ℝ) = t₀ ^ 2 := by
    rw [← Real.rpow_natCast t₀ 3, ← Real.rpow_mul ht0_pos.le]
    norm_num
  have h_a : a ^ (1 / 3 : ℝ) * a ^ (2 / 3 : ℝ) = a := by
    rw [← Real.rpow_add ha]
    norm_num
  rw [hmin, hb2, Real.mul_rpow ha.le (by positivity : 0 ≤ t₀ ^ 3), h_t]
  calc
    3 * a * t₀ ^ 2 = 3 * (a ^ (1 / 3 : ℝ) * a ^ (2 / 3 : ℝ)) * t₀ ^ 2 := by rw [h_a]
    _ = 3 * a ^ (1 / 3 : ℝ) * (a ^ (2 / 3 : ℝ) * t₀ ^ 2) := by ring

/-- Exact relative cost deviation `(f(ρ_c) - f_min) / f_min` showing quadratic flatness around
`t₀ = (b / (2 * a)) ^ (1 / 3 : ℝ)`. -/
theorem stationTradeoff_relative_deviation {a b ρ_c : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ_c) :
    let t₀ := (b / (2 * a)) ^ (1 / 3 : ℝ)
    (stationTradeoff a b ρ_c - stationTradeoff a b (stationTradeoffOptDensity a b)) /
        stationTradeoff a b (stationTradeoffOptDensity a b) =
      (√ρ_c - t₀) ^ 2 * (√ρ_c + 2 * t₀) / (3 * √ρ_c * t₀ ^ 2) := by
  intro t₀
  obtain ⟨ht0_pos, _, _, _, hmin⟩ := stationTradeoff_core ha hb
  have hsub := stationTradeoff_sub_min_eq ha hb hρ
  have hsqrt_ne : √ρ_c ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  dsimp only [t₀] at *
  rw [hsub, hmin]
  field_simp [ha.ne', ht0_pos.ne', hsqrt_ne]

/-! ### 2D Continuity, Coercive Existence, High-FR Unboundedness, and Box Existence -/

private lemma disc_nonneg_of_TC_le {Δ TC a b : ℝ} (hTC : TC ≤ Δ)
    (hle : b ≤ TC * a ^ 2) (hdisc : 0 ≤ 12 * (TC * a) ^ 2 - 24 * TC * b + 4) :
    0 ≤ 12 * (Δ * a) ^ 2 - 24 * Δ * b + 4 := by
  have hdiff : (12 * (Δ * a) ^ 2 - 24 * Δ * b + 4) - (12 * (TC * a) ^ 2 - 24 * TC * b + 4) =
      12 * (Δ - TC) * (a ^ 2 * (Δ + TC) - 2 * b) := by ring
  have hnonneg : 0 ≤ 12 * (Δ - TC) * (a ^ 2 * (Δ + TC) - 2 * b) := by
    refine mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hTC)) ?_
    have ha2 : a ^ 2 * (2 * TC) ≤ a ^ 2 * (Δ + TC) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a)
    linarith
  linarith

/-- Continuity of `phiContinuous` across `(ρ_c, Q) ∈ Ioi 0 ×ˢ univ` at `ν = phiThreshold` under
the baseline discriminant and variance-to-mean conditions at `TC`. -/
theorem continuousOn_phiContinuous_at_phiThreshold {q TC ρ_s μbar σbar_sq : ℝ}
    (hq : 0 < q) (hρs : 0 < ρ_s) (hle : σbar_sq / ρ_s ≤ TC * (μbar / ρ_s) ^ 2)
    (hdisc : 0 ≤ 12 * (TC * (μbar / ρ_s)) ^ 2 - 24 * TC * (σbar_sq / ρ_s) + 4) :
    ContinuousOn (fun x : ℝ × ℝ ↦
      phiContinuous q x.1 TC ρ_s μbar σbar_sq
        (phiThreshold (roundTripPlusChargeTime q x.1 TC) (σbar_sq / ρ_s) (μbar / ρ_s)) x.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  set S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  have hfst_ne : ∀ y : S, y.1.1 ≠ 0 := fun y ↦ (mem_Ioi.mp y.2.1).ne'
  have hΔ_cont : Continuous fun y : S ↦ roundTripPlusChargeTime q y.1.1 TC := by
    simp only [roundTripPlusChargeTime_def, oneWayTravelTime_def]
    refine Continuous.add (continuous_const.mul (Continuous.div continuous_const ?_ ?_))
      continuous_const
    · fun_prop
    · intro y; have hy : 0 < y.1.1 := mem_Ioi.mp y.2.1; positivity
  have hν_cont : Continuous fun y : S ↦
      phiThreshold (roundTripPlusChargeTime q y.1.1 TC) (σbar_sq / ρ_s) (μbar / ρ_s) := by
    simp only [phiThreshold_def]
    exact (Continuous.mul (continuous_const.mul hΔ_cont) continuous_const).sub
      (Real.continuous_sqrt.comp (by fun_prop))
  have hlow_cont : Continuous fun y : S ↦ phiContinuousLow q y.1.1 TC ρ_s σbar_sq y.1.2 := by
    simp only [phiContinuousLow_def]
    exact Continuous.add
      ((Continuous.div continuous_const (by fun_prop) hfst_ne).mul hΔ_cont)
      ((by fun_prop : Continuous fun y : S ↦ (y.1.2 ^ 2 - 1) / 6).mul
        (Continuous.div continuous_const (by fun_prop) hfst_ne))
  have hhigh_cont : Continuous fun y : S ↦ phiContinuousHigh q y.1.1 TC ρ_s μbar y.1.2 := by
    simp only [phiContinuousHigh_def]
    have hden : ∀ y : S, ρ_s * y.1.1 ≠ 0 := fun y ↦ mul_ne_zero hρs.ne' (hfst_ne y)
    exact ((hΔ_cont.mul (Continuous.div continuous_const (by fun_prop) hfst_ne)).mul
      (by fun_prop)).sub ((hΔ_cont.pow 2).mul (Continuous.div continuous_const (by fun_prop) hden))
  change Continuous fun y : S ↦ phiContinuous q y.1.1 TC ρ_s μbar σbar_sq
    (phiThreshold (roundTripPlusChargeTime q y.1.1 TC) (σbar_sq / ρ_s) (μbar / ρ_s)) y.1.2
  have h_eq : (fun y : S ↦ phiContinuous q y.1.1 TC ρ_s μbar σbar_sq
      (phiThreshold (roundTripPlusChargeTime q y.1.1 TC) (σbar_sq / ρ_s) (μbar / ρ_s)) y.1.2) =
      fun y : S ↦ if y.1.2 ≤ phiThreshold (roundTripPlusChargeTime q y.1.1 TC)
          (σbar_sq / ρ_s) (μbar / ρ_s)
        then phiContinuousLow q y.1.1 TC ρ_s σbar_sq y.1.2
        else phiContinuousHigh q y.1.1 TC ρ_s μbar y.1.2 :=
    funext fun _ ↦ phiContinuous_def _ _ _ _ _ _ _ _
  rw [h_eq]
  refine Continuous.if_le hlow_cont hhigh_cont (by fun_prop) hν_cont fun y hy ↦ ?_
  have hTC_le : TC ≤ roundTripPlusChargeTime q y.1.1 TC := by
    rw [roundTripPlusChargeTime_def]; linarith [oneWayTravelTime_pos hq (mem_Ioi.mp y.2.1)]
  rw [hy]
  exact phiContinuous_branches_eq_at_phiThreshold hρs.ne'
    (disc_nonneg_of_TC_le hTC_le hle hdisc)

/-- Net frequency-regulation margin per unit of battery inventory `2 * ρ_s * Q`:
`(lamC + lamS) * ∑ z, p z / η z - 2 * cBat`. -/
def netRegUnitMargin {𝒵 : Type*} [Fintype 𝒵] (lamC lamS cBat : ℝ) (p η : 𝒵 → ℝ) : ℝ :=
  (lamC + lamS) * (∑ z : 𝒵, p z / η z) - 2 * cBat

/-- Definitional expansion of `netRegUnitMargin`. -/
theorem netRegUnitMargin_def {𝒵 : Type*} [Fintype 𝒵] (lamC lamS cBat : ℝ) (p η : 𝒵 → ℝ) :
    netRegUnitMargin lamC lamS cBat p η =
      (lamC + lamS) * (∑ z : 𝒵, p z / η z) - 2 * cBat := by rfl

private lemma continuousOn_reducedCentralizedCost {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT : ℝ)
    {q TC ρ_s : ℝ} (μbar σbar εC εS lamC lamS εB : ℝ)
    (p μbarZ η : 𝒵 → ℝ) (hq : 0 < q) (hρs : 0 < ρ_s)
    (hle : σbar ^ 2 / ρ_s ≤ TC * (μbar / ρ_s) ^ 2)
    (hdisc : 0 ≤ 12 * (TC * (μbar / ρ_s)) ^ 2 - 24 * TC * (σbar ^ 2 / ρ_s) + 4) :
    ContinuousOn (fun x : ℝ × ℝ ↦
      reducedCentralizedCost cE κ μbarZN BC cC cBat cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η x.1 x.2)
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  have hφ_on := (continuousOn_phiContinuous_at_phiThreshold hq hρs hle hdisc).mono
    (Set.prod_mono_right (Set.subset_univ (Ioi (0 : ℝ))))
  rw [continuousOn_iff_continuous_domRestrict] at hφ_on ⊢
  set D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  have hx1_pos : ∀ x : D, 0 < x.1.1 := fun x ↦ mem_Ioi.mp x.2.1
  have hx2_pos : ∀ x : D, 0 < x.1.2 := fun x ↦ mem_Ioi.mp x.2.2
  have hTT : Continuous fun x : D ↦ oneWayTravelTime q x.1.1 := by
    simp only [oneWayTravelTime_def]
    refine Continuous.div continuous_const (by fun_prop) fun x ↦ ?_
    have hx := hx1_pos x; positivity
  have hR : Continuous fun x : D ↦
      primaryStockLowerBound q x.1.1 TC μbar x.1.2 ρ_s
        (phiContinuous q x.1.1 TC ρ_s μbar (σbar ^ 2)
          (phiThreshold (roundTripPlusChargeTime q x.1.1 TC) (σbar ^ 2 / ρ_s) (μbar / ρ_s))
          x.1.2) εC := by
    simp only [primaryStockLowerBound_def]
    exact (((hTT.add continuous_const).mul continuous_const).add (by fun_prop)).add
      ((continuous_const.mul (Real.continuous_sqrt.comp hφ_on)).mul (by fun_prop))
  have hr : Continuous fun x : D ↦
      swappingReorderCorrected (oneWayTravelTime q x.1.1) μbar ρ_s σbar εS := by
    simp only [swappingReorderCorrected_def]
    exact ((hTT.mul continuous_const).sub continuous_const).add
      ((continuous_const.mul (Real.continuous_sqrt.comp hTT)).mul continuous_const)
  have htr : Continuous fun x : D ↦ roundTripTransportCost cT κ μbarZN x.1.1 x.1.2 := by
    simp only [roundTripTransportCost_def]
    refine (Continuous.div continuous_const (by fun_prop) fun x ↦ ?_).mul continuous_const
    have hx1 := hx1_pos x; have hx2 := hx2_pos x; positivity
  have hrev : Continuous fun x : D ↦ regulationRevenue p (fun z ↦
      reducedCentralizedRegBidWithVar q TC ρ_s μbar σbar εC εS lamC lamS εB
        (μbarZ z) (η z)
        (phiContinuous q x.1.1 TC ρ_s μbar (σbar ^ 2)
          (phiThreshold (roundTripPlusChargeTime q x.1.1 TC) (σbar ^ 2 / ρ_s) (μbar / ρ_s))
          x.1.2)
        x.1.1 x.1.2) := by
    simp only [regulationRevenue_def]
    have hterm : ∀ z : 𝒵, Continuous fun x : D ↦
        p z * reducedCentralizedRegBidWithVar q TC ρ_s μbar σbar εC εS lamC lamS εB
          (μbarZ z) (η z)
          (phiContinuous q x.1.1 TC ρ_s μbar (σbar ^ 2)
            (phiThreshold (roundTripPlusChargeTime q x.1.1 TC) (σbar ^ 2 / ρ_s) (μbar / ρ_s))
            x.1.2)
          x.1.1 x.1.2 := by
      intro z
      refine continuous_const.mul ?_
      simp only [reducedCentralizedRegBidWithVar_def, centralizedRegUpperBound_def,
        correctedInTransitVariance_def]
      have hvar : Continuous fun x : D ↦
          oneWayTravelTime q x.1.1 * μbarZ z *
            (ρ_s * x.1.2 - oneWayTravelTime q x.1.1 * μbarZ z) :=
        (hTT.mul continuous_const).mul
          ((continuous_const.mul (by fun_prop)).sub (hTT.mul continuous_const))
      exact (((continuous_const.mul hR).add (continuous_const.mul
        (hr.add (continuous_const.mul (by fun_prop))))).sub
        (continuous_const.mul ((hTT.mul continuous_const).add
          (continuous_const.mul (Real.continuous_sqrt.comp hvar))))).div_const _
    have hsum_cont : Continuous (∑ z : 𝒵, fun x : D ↦
        p z * reducedCentralizedRegBidWithVar q TC ρ_s μbar σbar εC εS lamC lamS εB
          (μbarZ z) (η z)
          (phiContinuous q x.1.1 TC ρ_s μbar (σbar ^ 2)
            (phiThreshold (roundTripPlusChargeTime q x.1.1 TC) (σbar ^ 2 / ρ_s) (μbar / ρ_s))
            x.1.2)
          x.1.1 x.1.2) :=
      Finset.univ.sum_induction _ (fun f ↦ Continuous f) (fun _ _ hf hg ↦ hf.add hg)
        continuous_const fun z _ ↦ hterm z
    rw [← Finset.sum_fn]
    exact hsum_cont
  change Continuous fun x : D ↦ reducedCentralizedCost cE κ μbarZN BC cC cBat cT
    q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η x.1.1 x.1.2
  simp only [reducedCentralizedCost_def, reducedCentralizedCostWithVar_def,
    centralizedCostDensity_def, centralizedBatteryDensity_def]
  exact (((continuous_const.add (continuous_const.mul (by fun_prop))).add
    (continuous_const.mul ((hR.add hr).add (by fun_prop)))).add htr).sub hrev

/-- Existence of a global minimizer on any nonempty compact box `Icc ρ_min ρ_max ×ˢ Icc Q_min Qbar`
contained in the strictly positive orthant `Ioi 0 ×ˢ Ioi 0`. -/
theorem reducedCentralizedCost_exists_isMinOn_box {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT : ℝ)
    {q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ}
    (p μbarZ η : 𝒵 → ℝ) {ρ_min ρ_max Q_min Qbar : ℝ}
    (hρmin : 0 < ρ_min) (hρle : ρ_min ≤ ρ_max) (hQmin : 0 < Q_min) (hQle : Q_min ≤ Qbar)
    (hq : 0 < q) (hρs : 0 < ρ_s)
    (hle : σbar ^ 2 / ρ_s ≤ TC * (μbar / ρ_s) ^ 2)
    (hdisc : 0 ≤ 12 * (TC * (μbar / ρ_s)) ^ 2 - 24 * TC * (σbar ^ 2 / ρ_s) + 4) :
    ∃ x ∈ Icc ρ_min ρ_max ×ˢ Icc Q_min Qbar,
      IsMinOn (fun y : ℝ × ℝ ↦
        reducedCentralizedCost cE κ μbarZN BC cC cBat cT
          q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η y.1 y.2)
        (Icc ρ_min ρ_max ×ˢ Icc Q_min Qbar) x := by
  have hsub : Icc ρ_min ρ_max ×ˢ Icc Q_min Qbar ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
    Set.prod_mono (fun _ hx ↦ hρmin.trans_le hx.1) (fun _ hx ↦ hQmin.trans_le hx.1)
  have hcont := (continuousOn_reducedCentralizedCost cE κ μbarZN BC cC cBat cT
    μbar σbar εC εS lamC lamS εB p μbarZ η hq hρs hle hdisc).mono hsub
  exact (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨(ρ_min, Q_min), ⟨le_rfl, hρle⟩, ⟨le_rfl, hQle⟩⟩ hcont

private lemma quad_lower_bound {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    -(b ^ 2 / (4 * a)) ≤ a * t ^ 2 + b * t := by
  rw [← sub_nonneg]
  have ha4 : 4 * a ≠ 0 := by positivity
  have hid : a * t ^ 2 + b * t - -(b ^ 2 / (4 * a)) = a * (t + b / (2 * a)) ^ 2 := by
    field_simp [ha.ne', ha4]
    ring
  rw [hid]
  exact mul_nonneg ha.le (sq_nonneg _)

private lemma reducedCentralizedCost_noReg_lower_bound {𝒵 𝒩 : Type*}
    [Fintype 𝒵] [Fintype 𝒩] (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT : ℝ)
    {q TC ρ_s μbar σbar εC : ℝ} (εS lamC lamS εB : ℝ) (μbarZ η : 𝒵 → ℝ)
    (hcBat : 0 < cBat) (hq : 0 < q) (hTC : 0 ≤ TC) (hρs : 0 < ρ_s) (hμ : 0 < μbar)
    (hσ : 1 / 6 < TC * (σbar ^ 2 / ρ_s))
    (hzC : 0 ≤ (gaussianReal 0 1).quantile (1 - εC)) {ρ_c : ℝ} (hρc : 0 < ρ_c) (Q : ℝ) :
    let zS := (gaussianReal 0 1).quantile (1 - εS)
    let K₀ := electricityCost cE κ μbarZN BC +
      cBat * (TC * μbar - ρ_s - (zS * σbar) ^ 2 / (4 * μbar))
    let KT := 2 * √2 * cT / 3 * scenarioWeightedDemand κ μbarZN
    K₀ + cC * ρ_c + 2 * cBat * ρ_s * Q + KT / (√ρ_c * Q) ≤
      reducedCentralizedCost cE κ μbarZN BC cC cBat cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB 0 μbarZ η ρ_c Q := by
  intro zS K₀ KT
  have hTT_pos := oneWayTravelTime_pos hq hρc
  have hΔ : TC ≤ roundTripPlusChargeTime q ρ_c TC := by
    rw [roundTripPlusChargeTime_def]
    linarith
  have hΔμ : 0 < roundTripPlusChargeTime q ρ_c TC * (μbar / ρ_s) :=
    mul_pos (roundTripPlusChargeTime_pos hq hρc hTC) (div_pos hμ hρs)
  have hΔσ : 1 / 6 < roundTripPlusChargeTime q ρ_c TC * (σbar ^ 2 / ρ_s) :=
    lt_of_lt_of_le hσ (mul_le_mul_of_nonneg_right hΔ (div_nonneg (sq_nonneg _) hρs.le))
  let ν := phiThreshold (roundTripPlusChargeTime q ρ_c TC) (σbar ^ 2 / ρ_s) (μbar / ρ_s)
  have hφ_pos := phiContinuous_pos_at_phiThreshold hρs hρc hΔμ hΔσ Q
  have hsqrtφ : 0 ≤ √(phiContinuous q ρ_c TC ρ_s μbar (σbar ^ 2) ν Q) :=
    (Real.sqrt_pos.mpr hφ_pos).le
  have hR_lb : TC * μbar + Q * ρ_s ≤
      primaryStockLowerBound q ρ_c TC μbar Q ρ_s
        (phiContinuous q ρ_c TC ρ_s μbar (σbar ^ 2) ν Q) εC := by
    rw [primaryStockLowerBound_def]
    have h1 : 0 ≤ oneWayTravelTime q ρ_c * μbar := mul_nonneg hTT_pos.le hμ.le
    have h2 : 0 ≤ (gaussianReal 0 1).quantile (1 - εC) * _ * ρ_c :=
      mul_nonneg (mul_nonneg hzC hsqrtφ) hρc.le
    linarith
  have hr_lb : -ρ_s - (zS * σbar) ^ 2 / (4 * μbar) ≤
      swappingReorderCorrected (oneWayTravelTime q ρ_c) μbar ρ_s σbar εS := by
    rw [swappingReorderCorrected_def]
    have hqlb := quad_lower_bound hμ (zS * σbar) (√(oneWayTravelTime q ρ_c))
    rw [Real.sq_sqrt hTT_pos.le] at hqlb
    linarith
  have htr_eq : roundTripTransportCost cT κ μbarZN ρ_c Q = KT / (√ρ_c * Q) := by
    rw [roundTripTransportCost_def]
    dsimp [KT]
    ring
  rw [reducedCentralizedCost_def, reducedCentralizedCostWithVar_def, centralizedCostDensity_def,
    centralizedBatteryDensity_def, regulationRevenue_zero_left, sub_zero, htr_eq]
  have hbat_lb : cBat * (TC * μbar - ρ_s - (zS * σbar) ^ 2 / (4 * μbar) + 2 * ρ_s * Q) ≤
      cBat * (primaryStockLowerBound q ρ_c TC μbar Q ρ_s _ εC +
        swappingReorderCorrected (oneWayTravelTime q ρ_c) μbar ρ_s σbar εS + Q * ρ_s) :=
    mul_le_mul_of_nonneg_left (by linarith) hcBat.le
  dsimp [K₀]
  linarith

/-- Without frequency regulation (`p = 0`), `reducedCentralizedCost` is coercive on
`Ioi 0 ×ˢ Ioi 0` and attains a global minimum. -/
theorem reducedCentralizedCost_noReg_exists_isMinOn {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT : ℝ)
    {q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ} (μbarZ η : 𝒵 → ℝ)
    (hcC : 0 < cC) (hcBat : 0 < cBat) (hcT : 0 < cT)
    (hM : 0 < scenarioWeightedDemand κ μbarZN)
    (hq : 0 < q) (hTC : 0 ≤ TC) (hρs : 0 < ρ_s) (hμ : 0 < μbar)
    (hσ : 1 / 6 < TC * (σbar ^ 2 / ρ_s))
    (hle : σbar ^ 2 / ρ_s ≤ TC * (μbar / ρ_s) ^ 2)
    (hdisc : 0 ≤ 12 * (TC * (μbar / ρ_s)) ^ 2 - 24 * TC * (σbar ^ 2 / ρ_s) + 4)
    (hzC : 0 ≤ (gaussianReal 0 1).quantile (1 - εC)) :
    ∃ x ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      IsMinOn (fun y : ℝ × ℝ ↦
        reducedCentralizedCost cE κ μbarZN BC cC cBat cT
          q TC ρ_s μbar σbar εC εS lamC lamS εB 0 μbarZ η y.1 y.2)
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) x := by
  let f : ℝ × ℝ → ℝ := fun y ↦
    reducedCentralizedCost cE κ μbarZN BC cC cBat cT
      q TC ρ_s μbar σbar εC εS lamC lamS εB 0 μbarZ η y.1 y.2
  let zS : ℝ := (gaussianReal 0 1).quantile (1 - εS)
  let K₀ : ℝ := electricityCost cE κ μbarZN BC +
    cBat * (TC * μbar - ρ_s - (zS * σbar) ^ 2 / (4 * μbar))
  let KT : ℝ := 2 * √2 * cT / 3 * scenarioWeightedDemand κ μbarZN
  have hKT : 0 < KT := by positivity
  let V₀ : ℝ := f (1, 1)
  let D : ℝ := max (V₀ - K₀) 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ρ_max : ℝ := D / cC
  let Q_max : ℝ := D / (2 * cBat * ρ_s)
  let ρ_min : ℝ := (KT / (D * Q_max)) ^ 2
  let Q_min : ℝ := KT / (D * √ρ_max)
  have hρmax_pos : 0 < ρ_max := div_pos hD hcC
  have hQmax_pos : 0 < Q_max := div_pos hD (by positivity)
  have hρmin_pos : 0 < ρ_min := sq_pos_of_pos (div_pos hKT (mul_pos hD hQmax_pos))
  have hQmin_pos : 0 < Q_min := div_pos hKT (mul_pos hD (Real.sqrt_pos.mpr hρmax_pos))
  have htrap : ∀ y ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f y ≤ V₀ →
      y ∈ Icc ρ_min ρ_max ×ˢ Icc Q_min Q_max := by
    rintro ⟨ρ_c, Q⟩ ⟨hρc, hQ⟩ hleV
    change 0 < ρ_c at hρc
    change 0 < Q at hQ
    have hlb := reducedCentralizedCost_noReg_lower_bound cE κ μbarZN BC cC cBat cT
      εS lamC lamS εB μbarZ η hcBat hq hTC hρs hμ hσ hzC hρc Q
    dsimp only at hlb
    have h1 : 0 < cC * ρ_c := mul_pos hcC hρc
    have h2 : 0 < 2 * cBat * ρ_s * Q := by positivity
    have h3 : 0 < KT / (√ρ_c * Q) := div_pos hKT (mul_pos (Real.sqrt_pos.mpr hρc) hQ)
    have hρc_le : ρ_c ≤ ρ_max := (le_div_iff₀ hcC).mpr (by
      have hc : cC * ρ_c ≤ V₀ - K₀ := by linarith
      linarith [le_max_left (V₀ - K₀) 1])
    have hQ_le : Q ≤ Q_max := (le_div_iff₀ (by positivity : 0 < 2 * cBat * ρ_s)).mpr (by
      have hq' : 2 * cBat * ρ_s * Q ≤ V₀ - K₀ := by linarith
      linarith [le_max_left (V₀ - K₀) 1])
    have hKT_le : KT / (√ρ_c * Q) ≤ D :=
      le_trans (by linarith) (le_max_left (V₀ - K₀) 1)
    have hKT_prod : KT ≤ D * (√ρ_c * Q) :=
      (div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hρc) hQ)).mp hKT_le
    have hρc_ge : ρ_min ≤ ρ_c := by
      have hsqrt_ge : KT / (D * Q_max) ≤ √ρ_c := by
        rw [div_le_iff₀ (mul_pos hD hQmax_pos)]
        have hm1 : √ρ_c * Q ≤ √ρ_c * Q_max := mul_le_mul_of_nonneg_left hQ_le (Real.sqrt_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_left hm1 hD.le]
      rw [← Real.sq_sqrt hρc.le]
      exact pow_le_pow_left₀ (by positivity) hsqrt_ge 2
    have hQ_ge : Q_min ≤ Q := by
      rw [div_le_iff₀ (mul_pos hD (Real.sqrt_pos.mpr hρmax_pos))]
      have hm1 : √ρ_c * Q ≤ √ρ_max * Q :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hρc_le) hQ.le
      nlinarith [mul_le_mul_of_nonneg_left hm1 hD.le]
    exact ⟨⟨hρc_ge, hρc_le⟩, ⟨hQ_ge, hQ_le⟩⟩
  have h11 : (1, 1) ∈ Icc ρ_min ρ_max ×ˢ Icc Q_min Q_max :=
    htrap (1, 1) ⟨zero_lt_one, zero_lt_one⟩ le_rfl
  obtain ⟨x, hx_box, hx_min⟩ := reducedCentralizedCost_exists_isMinOn_box cE κ μbarZN BC cC cBat cT
    0 μbarZ η hρmin_pos (h11.1.1.trans h11.1.2) hQmin_pos (h11.2.1.trans h11.2.2)
    hq hρs hle hdisc
  refine ⟨x, ⟨hρmin_pos.trans_le hx_box.1.1, hQmin_pos.trans_le hx_box.2.1⟩, fun y hy ↦ ?_⟩
  by_cases hyle : f y ≤ V₀
  · exact hx_min (htrap y hy hyle)
  · exact (hx_min h11).trans (le_of_lt (lt_of_not_ge hyle))

private lemma reducedCentralizedCost_high_upper_bound {𝒵 𝒩 : Type*}
    [Fintype 𝒵] [Fintype 𝒩] (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT : ℝ)
    {q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ} (p μbarZ η : 𝒵 → ℝ) {ρ_c Q : ℝ}
    (hρs : 0 < ρ_s) (hp : ∀ z, 0 ≤ p z) (hη : ∀ z, 0 < η z) (hρc : 0 < ρ_c)
    (hQ : max (phiThreshold (roundTripPlusChargeTime q ρ_c TC) (σbar ^ 2 / ρ_s)
      (μbar / ρ_s)) 1 < Q) :
    let TT := oneWayTravelTime q ρ_c
    let Δ := roundTripPlusChargeTime q ρ_c TC
    let r₀ := swappingReorderCorrected TT μbar ρ_s σbar εS
    let zC := (gaussianReal 0 1).quantile (1 - εC)
    let zB := (gaussianReal 0 1).quantile (1 - εB)
    let m := netRegUnitMargin lamC lamS cBat p η * ρ_s
    let C_φ := √(|Δ * (μbar / ρ_c)|)
    let A := (|cBat * zC * ρ_c| + |lamC * zC * ρ_c| * (∑ z : 𝒵, p z / η z)) * C_φ +
      ∑ z : 𝒵, (p z / η z) * (|lamC + lamS| * |zB| * √(|TT * μbarZ z| * ρ_s))
    let B₀ := electricityCost cE κ μbarZN BC + cC * ρ_c + cBat * ((TT + TC) * μbar + r₀) +
      |2 * √2 * cT / (3 * √ρ_c) * scenarioWeightedDemand κ μbarZN| -
      ∑ z : 𝒵, (p z / η z) *
        (lamC * ((TT + TC) * μbar) + lamS * r₀ - (lamC + lamS) * (TT * μbarZ z))
    reducedCentralizedCost cE κ μbarZN BC cC cBat cT
      q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η ρ_c Q ≤ -m * Q + A * √Q + B₀ := by
  intro TT Δ r₀ zC zB m C_φ A B₀
  have hνQ : phiThreshold Δ (σbar ^ 2 / ρ_s) (μbar / ρ_s) < Q :=
    lt_of_le_of_lt (le_max_left _ _) hQ
  have h1Q : 1 < Q := lt_of_le_of_lt (le_max_right _ _) hQ
  have hQpos : 0 < Q := zero_lt_one.trans h1Q
  have hφ_le : phiContinuousHigh q ρ_c TC ρ_s μbar Q ≤ |Δ * (μbar / ρ_c)| * Q := by
    rw [phiContinuousHigh_def]
    have hsub : 0 ≤ Δ ^ 2 * (μbar ^ 2 / (ρ_s * ρ_c)) := by positivity
    have hle1 : Δ * (μbar / ρ_c) * Q ≤ |Δ * (μbar / ρ_c)| * Q :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hQpos.le
    linarith
  have hsqrtφ_le : √(phiContinuousHigh q ρ_c TC ρ_s μbar Q) ≤ C_φ * √Q :=
    (Real.sqrt_le_sqrt hφ_le).trans_eq (Real.sqrt_mul (abs_nonneg _) Q)
  have htr_le : roundTripTransportCost cT κ μbarZN ρ_c Q ≤
      |2 * √2 * cT / (3 * √ρ_c) * scenarioWeightedDemand κ μbarZN| := by
    rw [roundTripTransportCost_def]
    rw [show 2 * √2 * cT / (3 * √ρ_c * Q) * scenarioWeightedDemand κ μbarZN =
      (2 * √2 * cT / (3 * √ρ_c) * scenarioWeightedDemand κ μbarZN) / Q by ring]
    exact (div_le_div_of_nonneg_right (le_abs_self _) hQpos.le).trans
      (div_le_self (abs_nonneg _) h1Q.le)
  have hrev_lb : ∀ z : 𝒵,
      (p z / η z) * ((lamC + lamS) * ρ_s * Q +
        (lamC * ((TT + TC) * μbar) + lamS * r₀ - (lamC + lamS) * (TT * μbarZ z)) -
        |lamC * zC * ρ_c| * (C_φ * √Q) -
        |lamC + lamS| * |zB| * √(|TT * μbarZ z| * ρ_s) * √Q) ≤
      p z * reducedCentralizedRegBidWithVar q TC ρ_s μbar σbar εC εS lamC lamS εB
        (μbarZ z) (η z) (phiContinuousHigh q ρ_c TC ρ_s μbar Q) ρ_c Q := by
    intro z
    rw [reducedCentralizedRegBidWithVar_def, centralizedRegUpperBound_def,
      primaryStockLowerBound_def]
    have hmul_eq : p z * ((lamC * ((TT + TC) * μbar + Q * ρ_s +
        zC * √(phiContinuousHigh q ρ_c TC ρ_s μbar Q) * ρ_c) + lamS * (r₀ + ρ_s * Q) -
        (lamC + lamS) * (TT * μbarZ z + zB *
          √(correctedInTransitVariance TT (μbarZ z) ρ_s Q))) / η z) =
        (p z / η z) * ((lamC + lamS) * ρ_s * Q +
          (lamC * ((TT + TC) * μbar) + lamS * r₀ - (lamC + lamS) * (TT * μbarZ z)) +
          (lamC * zC * ρ_c) * √(phiContinuousHigh q ρ_c TC ρ_s μbar Q) -
          (lamC + lamS) * zB * √(correctedInTransitVariance TT (μbarZ z) ρ_s Q)) := by ring
    rw [hmul_eq]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hp z) (hη z).le)
    have hterm1 : -(|lamC * zC * ρ_c| * (C_φ * √Q)) ≤
        (lamC * zC * ρ_c) * √(phiContinuousHigh q ρ_c TC ρ_s μbar Q) := by
      have habs : |(lamC * zC * ρ_c) * √(phiContinuousHigh q ρ_c TC ρ_s μbar Q)| ≤
          |lamC * zC * ρ_c| * (C_φ * √Q) := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left hsqrtφ_le (abs_nonneg _)
      linarith [neg_abs_le ((lamC * zC * ρ_c) * √(phiContinuousHigh q ρ_c TC ρ_s μbar Q))]
    have hvar_le : correctedInTransitVariance TT (μbarZ z) ρ_s Q ≤ |TT * μbarZ z| * ρ_s * Q := by
      rw [correctedInTransitVariance_def]
      have hsq : 0 ≤ (TT * μbarZ z) ^ 2 := sq_nonneg _
      have h1 : TT * μbarZ z * ρ_s * Q ≤ |TT * μbarZ z| * ρ_s * Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hρs.le) hQpos.le
      linarith
    have hsqrt_var : √(correctedInTransitVariance TT (μbarZ z) ρ_s Q) ≤
        √(|TT * μbarZ z| * ρ_s) * √Q :=
      (Real.sqrt_le_sqrt hvar_le).trans_eq (Real.sqrt_mul (by positivity) Q)
    have hterm2 : (lamC + lamS) * zB * √(correctedInTransitVariance TT (μbarZ z) ρ_s Q) ≤
        |lamC + lamS| * |zB| * √(|TT * μbarZ z| * ρ_s) * √Q := by
      calc
        (lamC + lamS) * zB * √(correctedInTransitVariance TT (μbarZ z) ρ_s Q)
          ≤ |(lamC + lamS) * zB * √(correctedInTransitVariance TT (μbarZ z) ρ_s Q)| :=
            le_abs_self _
        _ = |lamC + lamS| * |zB| * √(correctedInTransitVariance TT (μbarZ z) ρ_s Q) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ |lamC + lamS| * |zB| * (√(|TT * μbarZ z| * ρ_s) * √Q) :=
            mul_le_mul_of_nonneg_left hsqrt_var (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |lamC + lamS| * |zB| * √(|TT * μbarZ z| * ρ_s) * √Q := by ring
    linarith
  have hsum_lb := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦ hrev_lb z
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_lb
  have hs1 : ∑ z : 𝒵, p z / η z * ((lamC + lamS) * ρ_s * Q) =
      (lamC + lamS) * (∑ z : 𝒵, p z / η z) * ρ_s * Q := by rw [← Finset.sum_mul]; ring
  have hs3 : ∑ z : 𝒵, p z / η z * (|lamC * zC * ρ_c| * (C_φ * √Q)) =
      |lamC * zC * ρ_c| * (∑ z : 𝒵, p z / η z) * C_φ * √Q := by rw [← Finset.sum_mul]; ring
  have hs4 : ∑ z : 𝒵, p z / η z * (|lamC + lamS| * |zB| * √(|TT * μbarZ z| * ρ_s) * √Q) =
      (∑ z : 𝒵, p z / η z * (|lamC + lamS| * |zB| * √(|TT * μbarZ z| * ρ_s))) * √Q := by
    simp_rw [← mul_assoc, ← Finset.sum_mul]
  rw [reducedCentralizedCost_eq_high_of_gt cE κ μbarZN BC cC cBat cT
      q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η hνQ,
    reducedCentralizedCostWithVar_def, centralizedCostDensity_def,
    centralizedBatteryDensity_def, regulationRevenue_def]
  have hcBat_ub : cBat * (primaryStockLowerBound q ρ_c TC μbar Q ρ_s
      (phiContinuousHigh q ρ_c TC ρ_s μbar Q) εC + r₀ + Q * ρ_s) ≤
      cBat * ((TT + TC) * μbar + r₀) + 2 * cBat * ρ_s * Q + |cBat * zC * ρ_c| * (C_φ * √Q) := by
    rw [primaryStockLowerBound_def]
    have hlin : cBat * ((TT + TC) * μbar + Q * ρ_s +
        zC * √(phiContinuousHigh q ρ_c TC ρ_s μbar Q) * ρ_c + r₀ + Q * ρ_s) =
        cBat * ((TT + TC) * μbar + r₀) + 2 * cBat * ρ_s * Q +
          (cBat * zC * ρ_c) * √(phiContinuousHigh q ρ_c TC ρ_s μbar Q) := by ring
    have habs : (cBat * zC * ρ_c) * √(phiContinuousHigh q ρ_c TC ρ_s μbar Q) ≤
        |cBat * zC * ρ_c| * (C_φ * √Q) := by
      calc
        (cBat * zC * ρ_c) * √(phiContinuousHigh q ρ_c TC ρ_s μbar Q)
          ≤ |(cBat * zC * ρ_c) * √(phiContinuousHigh q ρ_c TC ρ_s μbar Q)| := le_abs_self _
        _ = |cBat * zC * ρ_c| * √(phiContinuousHigh q ρ_c TC ρ_s μbar Q) := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ |cBat * zC * ρ_c| * (C_φ * √Q) := mul_le_mul_of_nonneg_left hsqrtφ_le (abs_nonneg _)
    linarith
  have hm_eq : m * Q = (lamC + lamS) * (∑ z : 𝒵, p z / η z) * ρ_s * Q - 2 * cBat * ρ_s * Q := by
    dsimp [m]; rw [netRegUnitMargin_def]; ring
  have hA_eq : A * √Q = |cBat * zC * ρ_c| * (C_φ * √Q) +
      |lamC * zC * ρ_c| * (∑ z : 𝒵, p z / η z) * C_φ * √Q +
      (∑ z : 𝒵, p z / η z * (|lamC + lamS| * |zB| * √(|TT * μbarZ z| * ρ_s))) * √Q := by
    dsimp [A]; ring
  have hB0_eq : B₀ = electricityCost cE κ μbarZN BC + cC * ρ_c + cBat * ((TT + TC) * μbar + r₀) +
      |2 * √2 * cT / (3 * √ρ_c) * scenarioWeightedDemand κ μbarZN| -
      ((∑ z : 𝒵, p z / η z * (lamC * ((TT + TC) * μbar) + lamS * r₀)) -
        ∑ z : 𝒵, p z / η z * ((lamC + lamS) * (TT * μbarZ z))) := by
    dsimp [B₀]; congr 1; simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith [htr_le, hsum_lb, hcBat_ub, hs1, hs3, hs4, hm_eq, hA_eq, hB0_eq]

/-- When the net regulation margin per unit of battery inventory is strictly positive, for any
fixed `0 < ρ_c`, `reducedCentralizedCost ... ρ_c Q` diverges to `-∞` as `Q → +∞`. -/
theorem reducedCentralizedCost_tendsto_atBot_of_regMargin_pos {𝒵 𝒩 : Type*}
    [Fintype 𝒵] [Fintype 𝒩] (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT : ℝ)
    {q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ} (p μbarZ η : 𝒵 → ℝ) {ρ_c : ℝ}
    (hmargin : 0 < netRegUnitMargin lamC lamS cBat p η)
    (hρs : 0 < ρ_s) (hp : ∀ z, 0 ≤ p z) (hη : ∀ z, 0 < η z) (hρc : 0 < ρ_c) :
    Tendsto (fun Q ↦ reducedCentralizedCost cE κ μbarZN BC cC cBat cT
      q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η ρ_c Q) atTop atBot := by
  let TT := oneWayTravelTime q ρ_c
  let Δ := roundTripPlusChargeTime q ρ_c TC
  let ν := phiThreshold Δ (σbar ^ 2 / ρ_s) (μbar / ρ_s)
  let r₀ := swappingReorderCorrected TT μbar ρ_s σbar εS
  let zC := (gaussianReal 0 1).quantile (1 - εC)
  let zB := (gaussianReal 0 1).quantile (1 - εB)
  let m := netRegUnitMargin lamC lamS cBat p η * ρ_s
  let C_φ := √(|Δ * (μbar / ρ_c)|)
  let A := (|cBat * zC * ρ_c| + |lamC * zC * ρ_c| * (∑ z : 𝒵, p z / η z)) * C_φ +
    ∑ z : 𝒵, (p z / η z) * (|lamC + lamS| * |zB| * √(|TT * μbarZ z| * ρ_s))
  let B₀ := electricityCost cE κ μbarZN BC + cC * ρ_c + cBat * ((TT + TC) * μbar + r₀) +
    |2 * √2 * cT / (3 * √ρ_c) * scenarioWeightedDemand κ μbarZN| -
    ∑ z : 𝒵, (p z / η z) *
      (lamC * ((TT + TC) * μbar) + lamS * r₀ - (lamC + lamS) * (TT * μbarZ z))
  have hm : 0 < m := mul_pos hmargin hρs
  have h_dom : ∀ᶠ Q in atTop,
      reducedCentralizedCost cE κ μbarZN BC cC cBat cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η ρ_c Q ≤ -m * Q + A * √Q + B₀ := by
    filter_upwards [eventually_gt_atTop (max ν 1)] with Q hQ
    exact reducedCentralizedCost_high_upper_bound cE κ μbarZN BC cC cBat cT p μbarZ η
      hρs hp hη hρc hQ
  have hquad : Tendsto (fun Q : ℝ ↦ -m * Q + A * √Q + B₀) atTop atBot := by
    have hsqrt_atTop : Tendsto (fun Q : ℝ ↦ √Q) atTop atTop := by
      have heq : (fun Q : ℝ ↦ √Q) = fun Q ↦ Q ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
      rw [heq]; exact tendsto_rpow_atTop (by norm_num)
    have h_lin : Tendsto (fun Q : ℝ ↦ m * √Q + (-A)) atTop atTop :=
      (hsqrt_atTop.const_mul_atTop hm).atTop_add tendsto_const_nhds
    have h_neg : Tendsto (fun Q : ℝ ↦ -(√Q * (m * √Q + (-A))) + B₀) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (hsqrt_atTop.atTop_mul_atTop₀ h_lin)).atBot_add
        tendsto_const_nhds
    refine h_neg.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Q hQ
    have hsq : √Q * √Q = Q := Real.mul_self_sqrt hQ
    calc
      -(√Q * (m * √Q + (-A))) + B₀ = -(m * (√Q * √Q)) + A * √Q + B₀ := by ring
      _ = -m * Q + A * √Q + B₀ := by rw [hsq]; ring
  exact tendsto_atBot_mono' _ h_dom hquad

/-! ### Section 7: Metrics, Demand Scaling, Technological Advances, and Beijing Witness -/

/-- Expected frequency regulation capacity per unit area in period `z` and scenario `n`:
`lamC * R + lamS * (r + Q * ρ_s) - (lamC + lamS) * EL`. -/
def avgRegCapacityPerPeriodScenario (lamC lamS R r ρ_s Q EL : ℝ) : ℝ :=
  lamC * R + lamS * (r + Q * ρ_s) - (lamC + lamS) * EL

/-- Definitional expansion of `avgRegCapacityPerPeriodScenario`. -/
theorem avgRegCapacityPerPeriodScenario_def (lamC lamS R r ρ_s Q EL : ℝ) :
    avgRegCapacityPerPeriodScenario lamC lamS R r ρ_s Q EL =
      lamC * R + lamS * (r + Q * ρ_s) - (lamC + lamS) * EL := by rfl

/-- Average frequency regulation capacity `(∑ z, ∑ n, κ n * Bzn z n) / |𝒵|`. -/
def avgRegCapacity {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (κ : 𝒩 → ℝ) (Bzn : 𝒵 → 𝒩 → ℝ) : ℝ :=
  (∑ z : 𝒵, ∑ n : 𝒩, κ n * Bzn z n) / Fintype.card 𝒵

/-- Definitional expansion of `avgRegCapacity`. -/
theorem avgRegCapacity_def {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (κ : 𝒩 → ℝ) (Bzn : 𝒵 → 𝒩 → ℝ) :
    avgRegCapacity κ Bzn = (∑ z : 𝒵, ∑ n : 𝒩, κ n * Bzn z n) / Fintype.card 𝒵 := by rfl

/-- Expected available regulation capacity under the two-point Bernoulli in-transit law on
`{0, ρ_s * Q}` with parameter `p = T^T * μbar_zn / (ρ_s * Q)` equals
`avgRegCapacityPerPeriodScenario lamC lamS R r ρ_s Q (TT * μbar_zn)`. -/
theorem integral_availableRegCapacity_inTransit {lamC lamS R r ρ_s Q TT μbar_zn : ℝ}
    (ha : ρ_s * Q ≠ 0) (hp : unitInterval) (hpeq : (hp : ℝ) = TT * μbar_zn / (ρ_s * Q)) :
    ∫ L, availableRegCapacity lamC lamS R r ρ_s Q L ∂bernoulliMeasure (ρ_s * Q) 0 hp =
      avgRegCapacityPerPeriodScenario lamC lamS R r ρ_s Q (TT * μbar_zn) := by
  have hρs : ρ_s ≠ 0 := left_ne_zero_of_mul ha
  have hQ : Q ≠ 0 := right_ne_zero_of_mul ha
  simp_rw [availableRegCapacity_def]
  rw [integral_bernoulliMeasure (ρ_s * Q) 0 hp
      (fun L ↦ lamC * R + lamS * (r + ρ_s * Q) - (lamC + lamS) * L),
    hpeq, avgRegCapacityPerPeriodScenario_def]
  simp only [smul_eq_mul]
  field_simp [hρs, hQ]
  ring

/-- When scenario proportions sum to `1`, `avgRegCapacity` simplifies to
`lamC * R + lamS * (r + Q * ρ_s) - (lamC + lamS) * TT * (scenarioWeightedDemand κ μbarZN / |𝒵|)`.
-/
theorem avgRegCapacity_eq_of_sum_kappa_one {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    [Nonempty 𝒵] {κ : 𝒩 → ℝ} (hκ : ∑ n : 𝒩, κ n = 1)
    (lamC lamS R r ρ_s Q TT : ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) :
    avgRegCapacity κ (fun z n ↦
        avgRegCapacityPerPeriodScenario lamC lamS R r ρ_s Q (TT * μbarZN z n)) =
      lamC * R + lamS * (r + Q * ρ_s) -
        (lamC + lamS) * TT * (scenarioWeightedDemand κ μbarZN / Fintype.card 𝒵) := by
  rw [avgRegCapacity_def, scenarioWeightedDemand_def]
  have hinner : ∀ z : 𝒵, ∑ n : 𝒩, κ n *
      avgRegCapacityPerPeriodScenario lamC lamS R r ρ_s Q (TT * μbarZN z n) =
      (lamC * R + lamS * (r + Q * ρ_s)) - (lamC + lamS) * TT * ∑ n : 𝒩, κ n * μbarZN z n := by
    intro z
    simp_rw [avgRegCapacityPerPeriodScenario_def, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hκ, one_mul]
    simp_rw [show ∀ n, κ n * ((lamC + lamS) * (TT * μbarZN z n)) =
        (lamC + lamS) * TT * (κ n * μbarZN z n) by intro n; ring, ← Finset.mul_sum]
  simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hcard : (Fintype.card 𝒵 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]

/-- At fixed inventories `(R, r, Q)` and charging density `ρ_c`, frequency regulation lowers cost
density iff regulation revenue exceeds the added battery degradation cost `(cR - cB) * B`. -/
theorem centralizedCostDensity_withReg_lt_noReg {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cR cB cT R r Q ρ_s ρ_c : ℝ)
    (p Bbar : 𝒵 → ℝ) :
    centralizedCostDensity cE κ μbarZN BC cC cR cT R r Q ρ_s ρ_c p Bbar <
        centralizedCostDensity cE κ μbarZN BC cC cB cT R r Q ρ_s ρ_c 0 0 ↔
      (cR - cB) * centralizedBatteryDensity R r Q ρ_s < regulationRevenue p Bbar := by
  simp only [centralizedCostDensity_def, regulationRevenue_zero_left, sub_zero]
  constructor <;> intro h <;> linarith

/-- Specialization of `centralizedCostDensity_withReg_lt_noReg` to `reducedCentralizedCost` at
fixed `(ρ_c, Q)`. -/
theorem reducedCentralizedCost_withReg_lt_noReg {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cR cB cT : ℝ)
    (q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ) (p μbarZ η : 𝒵 → ℝ) (ρ_c Q : ℝ) :
    reducedCentralizedCost cE κ μbarZN BC cC cR cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η ρ_c Q <
      reducedCentralizedCost cE κ μbarZN BC cC cB cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB 0 μbarZ η ρ_c Q ↔
      (cR - cB) * reducedCentralizedBattery q TC ρ_s μbar σbar εC εS ρ_c Q <
        regulationRevenue p (fun z ↦
          reducedCentralizedRegBid q TC ρ_s μbar σbar εC εS lamC lamS εB
            (μbarZ z) (η z) ρ_c Q) := by
  simp only [reducedCentralizedCost_def, reducedCentralizedCostWithVar_def,
    reducedCentralizedBattery_def, reducedCentralizedRegBid_def,
    centralizedCostDensity_def, regulationRevenue_zero_left, sub_zero]
  constructor <;> intro h <;> linarith

/-- Under joint linear scaling `ρ_s(k) = k * ρ_s₀`, `μbar(k) = k^2 * μbar₀`, `σbar(k) = k * σbar₀`
as `k → +∞`, the safety-stock-to-mean ratio scales as `O(1 / k) → 0` for
`swappingReorderCorrected`, as `O(1 / √k) → 0` for `swappingReorderPaperRHS`, and the optimal
1D trade-off cost per unit demand scales as `O(k ^ (-2 / 3)) → 0`. -/
theorem demandScaling_safetyRatio_tendsto_zero {TT ρ_s₀ μbar₀ σbar₀ a b₀ εS : ℝ}
    (hTT : 0 < TT) (hρ : 0 < ρ_s₀) (hμ : 0 < μbar₀) (ha : 0 < a) (hb : 0 < b₀) :
    let zS := (gaussianReal 0 1).quantile (1 - εS)
    Tendsto (fun k : ℝ ↦
        (swappingReorderCorrected TT (k ^ 2 * μbar₀) (k * ρ_s₀) (k * σbar₀) εS -
          TT * (k ^ 2 * μbar₀)) / (TT * (k ^ 2 * μbar₀))) atTop (𝓝 0) ∧
      Tendsto (fun k : ℝ ↦
        (zS * √(TT * (k * ρ_s₀)) * (k * σbar₀)) / (TT * (k ^ 2 * μbar₀))) atTop (𝓝 0) ∧
      Tendsto (fun k : ℝ ↦
        stationTradeoff a (k ^ 2 * b₀) (stationTradeoffOptDensity a (k ^ 2 * b₀)) / k ^ 2)
        atTop (𝓝 0) := by
  intro zS
  refine ⟨?_, ?_, ?_⟩
  · have hc : Tendsto (fun k : ℝ ↦
        ((-ρ_s₀ + zS * √TT * σbar₀) / (TT * μbar₀)) * k ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop zero_lt_one)
    refine hc.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    rw [swappingReorderCorrected_def, Real.rpow_neg_one]
    field_simp [hk.ne', hTT.ne', hμ.ne']
    ring
  · have hc : Tendsto (fun k : ℝ ↦
        (zS * √(TT * ρ_s₀) * σbar₀ / (TT * μbar₀)) * k ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num))
    refine hc.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    have hsqrt : √(TT * (k * ρ_s₀)) = √(TT * ρ_s₀) * √k := by
      rw [show TT * (k * ρ_s₀) = TT * ρ_s₀ * k by ring,
        Real.sqrt_mul (mul_nonneg hTT.le hρ.le)]
    rw [hsqrt, Real.rpow_neg hk.le, ← Real.sqrt_eq_rpow]
    have hks : √k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
    field_simp [hk.ne', hTT.ne', hμ.ne', hks]
    rw [Real.sq_sqrt hk.le]
  · have hc : Tendsto (fun k : ℝ ↦
        (3 * a ^ (1 / 3 : ℝ) * (b₀ / 2) ^ (2 / 3 : ℝ)) * k ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num))
    refine hc.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    rw [stationTradeoff_minVal_eq ha (mul_pos (sq_pos_of_pos hk) hb)]
    have h1 : k ^ 2 * b₀ / 2 = k ^ 2 * (b₀ / 2) := by ring
    have hexp : k ^ ((2 : ℝ) * (2 / 3 : ℝ)) / k ^ (2 : ℕ) = k ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast k 2, ← Real.rpow_sub hk]
      congr 1
      norm_num
    rw [h1, Real.mul_rpow (sq_nonneg k) (by positivity : 0 ≤ b₀ / 2), ← Real.rpow_natCast k 2,
      ← Real.rpow_mul hk.le, Real.rpow_natCast]
    calc
      3 * a ^ (1 / 3 : ℝ) * (b₀ / 2) ^ (2 / 3 : ℝ) * k ^ (-(2 / 3 : ℝ))
        = 3 * a ^ (1 / 3 : ℝ) * (b₀ / 2) ^ (2 / 3 : ℝ) *
            (k ^ (((2 : ℕ) : ℝ) * (2 / 3 : ℝ)) / k ^ (2 : ℕ)) := by rw [← hexp]; norm_num
      _ = 3 * a ^ (1 / 3 : ℝ) *
            (k ^ (((2 : ℕ) : ℝ) * (2 / 3 : ℝ)) * (b₀ / 2) ^ (2 / 3 : ℝ)) / k ^ (2 : ℕ) := by ring

/-- As charging time `TC → 0`, the decentralized spare stock `decentralizedSpareCorrected` tends to
`-ρ_s`. -/
theorem decentralizedSpare_tendsto_as_TC_zero (μbar ρ_s σbar εBS : ℝ) :
    Tendsto (fun TC ↦ decentralizedSpareCorrected TC μbar ρ_s σbar εBS) (𝓝 0) (𝓝 (-ρ_s)) := by
  have hcont : Continuous fun TC ↦ decentralizedSpareCorrected TC μbar ρ_s σbar εBS := by
    simp only [decentralizedSpareCorrected_def]
    exact ((continuous_id.mul continuous_const).sub continuous_const).add
      ((continuous_const.mul Real.continuous_sqrt).mul continuous_const)
  simpa [decentralizedSpareCorrected_def] using hcont.tendsto 0

/-- Regardless of charging time `TC ≥ 0`, centralized primary plus reorder inventory `R + r`
retains a strictly positive transportation-time floor `2 * oneWayTravelTime q ρ_c * μbar > 0`
above `Q * ρ_s - ρ_s`. -/
theorem centralized_stock_floor_as_TC_zero {q ρ_c TC μbar ρ_s σbar Q φ εC εS : ℝ}
    (hq : 0 < q) (hρc : 0 < ρ_c) (hμ : 0 < μbar) (hTC : 0 ≤ TC)
    (hσ : 0 ≤ σbar) (hzC : 0 ≤ (gaussianReal 0 1).quantile (1 - εC))
    (hzS : 0 ≤ (gaussianReal 0 1).quantile (1 - εS)) :
    0 < 2 * oneWayTravelTime q ρ_c * μbar ∧
      2 * oneWayTravelTime q ρ_c * μbar + Q * ρ_s - ρ_s ≤
        primaryStockLowerBound q ρ_c TC μbar Q ρ_s φ εC +
          swappingReorderCorrected (oneWayTravelTime q ρ_c) μbar ρ_s σbar εS := by
  have hTT := oneWayTravelTime_pos hq hρc
  refine ⟨by positivity, ?_⟩
  rw [primaryStockLowerBound_def, swappingReorderCorrected_def]
  have h1 : 0 ≤ TC * μbar := mul_nonneg hTC hμ.le
  have h2 : 0 ≤ (gaussianReal 0 1).quantile (1 - εC) * √φ * ρ_c :=
    mul_nonneg (mul_nonneg hzC (Real.sqrt_nonneg _)) hρc.le
  have h3 : 0 ≤ (gaussianReal 0 1).quantile (1 - εS) * √(oneWayTravelTime q ρ_c) * σbar :=
    mul_nonneg (mul_nonneg hzS (Real.sqrt_nonneg _)) hσ
  linarith

/-- As battery depreciation cost `cBat → 0`, the battery-inventory cost advantage
`cBat * (BB - B)` vanishes. -/
theorem batteryCostReduction_gap_tendsto_zero (BB B : ℝ) :
    Tendsto (fun cBat : ℝ ↦ cBat * (BB - B)) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous fun cBat : ℝ ↦ cBat * (BB - B) := by fun_prop
  simpa using hcont.tendsto 0

/-! ### Beijing-Scale Concrete Non-Vacuity Witness -/

/-- Concrete intended-domain non-vacuity check on the Beijing baseline parameters (`q = 30`,
`ρ_c = 1 / 8`, `ρ_s = 1 / 25`, `cS = 446 / 100`, `cC = 111 / 10`, `cI = 464 / 100`,
`cT = 113 / 100`, `cB = 1 / 10`, `cR = 27 / 100`, `TC = 39 / 50`, `lamC = 41`, `lamS = 7`,
`Q = 30`, `BC = 60`, `ε = 3 / 100`, peak station demand `μ = 1451 / 100`, `σ = 39 / 10` giving
`μbar = 1451 / 2500`, `σbar = 39 / 50`, electricity prices `68 / 1000` and `223 / 1000`).
Verifies existence of a global 2D minimizer without frequency regulation, strict positivity of
average regulation capacity, 1D trade-off optimality, aggregate decentralized
regulation-capacity consistency, and high-FR unboundedness as `Q → ∞`. -/
theorem beijing_costOptimization_witness :
    let q : ℝ := 30
    let ρ_c : ℝ := 1 / 8
    let ρ_s : ℝ := 1 / 25
    let cS : ℝ := 446 / 100
    let cC : ℝ := 111 / 10
    let cI : ℝ := 464 / 100
    let cT : ℝ := 113 / 100
    let cB : ℝ := 1 / 10
    let cR : ℝ := 27 / 100
    let TC : ℝ := 39 / 50
    let lamC : ℝ := 41
    let lamS : ℝ := 7
    let Q : ℝ := 30
    let BC : ℝ := 60
    let ε : ℝ := 3 / 100
    let μbar : ℝ := 1451 / 2500
    let σbar : ℝ := 39 / 50
    let cE : Fin 2 → ℝ := ![68 / 1000, 223 / 1000]
    let κ : Fin 2 → ℝ := ![17 / 24, 7 / 24]
    let μbarZN : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![μbar, μbar]
    let μbarZ : Fin 1 → ℝ := fun _ ↦ μbar
    let η : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let p_hi : Fin 1 → ℝ := fun _ ↦ 1 / 50
    let TT := oneWayTravelTime q ρ_c
    let Δ := roundTripPlusChargeTime q ρ_c TC
    let ν := phiThreshold Δ (σbar ^ 2 / ρ_s) (μbar / ρ_s)
    let φ := phiContinuous q ρ_c TC ρ_s μbar (σbar ^ 2) ν Q
    let R₀ := primaryStockLowerBound q ρ_c TC μbar Q ρ_s φ ε
    let r₀ := swappingReorderCorrected TT μbar ρ_s σbar ε
    0 < cS ∧ 0 < cI ∧
      (∃ x ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        IsMinOn (fun y : ℝ × ℝ ↦
          reducedCentralizedCost cE κ μbarZN BC cC cB cT
            q TC ρ_s μbar σbar ε ε lamC lamS ε 0 μbarZ η y.1 y.2)
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) x) ∧
      0 < avgRegCapacity κ (fun (_ : Fin 1) (_ : Fin 2) ↦
        avgRegCapacityPerPeriodScenario lamC lamS R₀ r₀ ρ_s Q (TT * μbar)) ∧
      IsMinOn (stationTradeoff cC (2 * √2 * cT / 3 * scenarioWeightedDemand κ μbarZN))
        (Ioi (0 : ℝ))
        (stationTradeoffOptDensity cC (2 * √2 * cT / 3 * scenarioWeightedDemand κ μbarZN)) ∧
      (decentralizedRegUpperBoundAggregate lamS TC μbar ρ_s σbar (η 0) ε =
        lamS * decentralizedSpareCorrected TC μbar ρ_s σbar ε / η 0 ∧
        0 < decentralizedSpareCorrected TC μbar ρ_s σbar ε ∧
        reducedDecentralizedCost cE κ μbarZN BC cI cR TC μbar ρ_s σbar ε lamS p_hi η <
          reducedDecentralizedCost cE κ μbarZN BC cI cB TC μbar ρ_s σbar ε lamS 0 η) ∧
      Tendsto (fun Q' ↦ reducedCentralizedCost cE κ μbarZN BC cC cR cT
        q TC ρ_s μbar σbar ε ε lamC lamS ε p_hi μbarZ η ρ_c Q') atTop atBot := by
  intro q ρ_c ρ_s cS cC cI cT cB cR TC lamC lamS Q BC ε μbar σbar cE κ μbarZN μbarZ η p_hi
    TT Δ ν φ R₀ r₀
  have hM : 0 < scenarioWeightedDemand κ μbarZN := by
    rw [scenarioWeightedDemand_def, Fin.sum_univ_one, Fin.sum_univ_two]
    norm_num [κ, μbarZN, μbar]
  have hσ : 1 / 6 < TC * (σbar ^ 2 / ρ_s) := by norm_num [TC, σbar, ρ_s]
  have hle : σbar ^ 2 / ρ_s ≤ TC * (μbar / ρ_s) ^ 2 := by norm_num [TC, μbar, σbar, ρ_s]
  have hdisc : 0 ≤ 12 * (TC * (μbar / ρ_s)) ^ 2 - 24 * TC * (σbar ^ 2 / ρ_s) + 4 := by
    norm_num [TC, μbar, σbar, ρ_s]
  have hz : 0 < (gaussianReal 0 1).quantile (1 - ε) :=
    zero_lt_quantile_gaussianReal_zero_one ⟨by norm_num [ε], by norm_num [ε]⟩
  have hmin := reducedCentralizedCost_noReg_exists_isMinOn cE κ μbarZN BC cC cB cT
    (q := q) (TC := TC) (ρ_s := ρ_s) (μbar := μbar) (σbar := σbar)
    (εC := ε) (εS := ε) (lamC := lamC) (lamS := lamS) (εB := ε) μbarZ η
    (by norm_num [cC]) (by norm_num [cB]) (by norm_num [cT]) hM
    (by norm_num [q]) (by norm_num [TC]) (by norm_num [ρ_s]) (by norm_num [μbar])
    hσ hle hdisc hz.le
  have hκ1 : ∑ n : Fin 2, κ n = 1 := by rw [Fin.sum_univ_two]; norm_num [κ]
  have hTT_pos : 0 < TT := oneWayTravelTime_pos (by norm_num [q]) (by norm_num [ρ_c])
  have hreg_pos : 0 < avgRegCapacity κ (fun (_ : Fin 1) (_ : Fin 2) ↦
      avgRegCapacityPerPeriodScenario lamC lamS R₀ r₀ ρ_s Q (TT * μbar)) := by
    rw [avgRegCapacity_eq_of_sum_kappa_one hκ1 (μbarZN := fun _ _ ↦ μbar),
      scenarioWeightedDemand_def, Fin.sum_univ_one, Fin.sum_univ_two, Fintype.card_fin,
      Nat.cast_one, div_one]
    have hsum_μ : κ 0 * μbar + κ 1 * μbar = μbar := by norm_num [κ, μbar]
    have hR0_gt : (TT + TC) * μbar + Q * ρ_s ≤ R₀ := by
      dsimp [R₀]; rw [primaryStockLowerBound_def]
      have h1 : 0 ≤ (gaussianReal 0 1).quantile (1 - ε) * √φ * ρ_c :=
        mul_nonneg (mul_nonneg hz.le (Real.sqrt_nonneg _)) (by norm_num [ρ_c])
      linarith
    have hr0_gt : TT * μbar - ρ_s ≤ r₀ := by
      dsimp [r₀]; rw [swappingReorderCorrected_def]
      have h1 : 0 ≤ (gaussianReal 0 1).quantile (1 - ε) * √TT * σbar :=
        mul_nonneg (mul_nonneg hz.le (Real.sqrt_nonneg _)) (by norm_num [σbar])
      linarith
    rw [hsum_μ]
    have hbase : 0 < lamC * ((TT + TC) * μbar + Q * ρ_s) +
        lamS * (TT * μbar - ρ_s + Q * ρ_s) - (lamC + lamS) * TT * μbar := by
      have hsimp : lamC * ((TT + TC) * μbar + Q * ρ_s) +
          lamS * (TT * μbar - ρ_s + Q * ρ_s) - (lamC + lamS) * TT * μbar =
          lamC * (TC * μbar) + (lamC + lamS) * (Q * ρ_s) - lamS * ρ_s := by ring
      rw [hsimp]; norm_num [lamC, lamS, TC, μbar, Q, ρ_s]
    have h1 : lamC * ((TT + TC) * μbar + Q * ρ_s) ≤ lamC * R₀ :=
      mul_le_mul_of_nonneg_left hR0_gt (by norm_num [lamC])
    have h2 : lamS * (TT * μbar - ρ_s + Q * ρ_s) ≤ lamS * (r₀ + Q * ρ_s) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num [lamS])
    linarith [hTT_pos]
  have hcT_pos : 0 < cT := by norm_num [cT]
  have hb_pos : 0 < 2 * √2 * cT / 3 * scenarioWeightedDemand κ μbarZN := by positivity
  have h1d := (stationTradeoff_isMinOn (a := cC)
    (b := 2 * √2 * cT / 3 * scenarioWeightedDemand κ μbarZN)
    (by norm_num [cC]) hb_pos).2
  have hdec_eq : decentralizedRegUpperBoundAggregate lamS TC μbar ρ_s σbar (η 0) ε =
      lamS * decentralizedSpareCorrected TC μbar ρ_s σbar ε / η 0 :=
    decentralizedRegUpperBoundAggregate_eq_mul_spare
  have hrB_pos : 0 < decentralizedSpareCorrected TC μbar ρ_s σbar ε := by
    rw [decentralizedSpareCorrected_def]
    have hbase : 0 < TC * μbar - ρ_s := by norm_num [TC, μbar, ρ_s]
    have hq : 0 ≤ (gaussianReal 0 1).quantile (1 - ε) * √TC * σbar :=
      mul_nonneg (mul_nonneg hz.le (Real.sqrt_nonneg _)) (by norm_num [σbar])
    linarith
  have hdec_lt : reducedDecentralizedCost cE κ μbarZN BC cI cR TC μbar ρ_s σbar ε lamS p_hi η <
      reducedDecentralizedCost cE κ μbarZN BC cI cB TC μbar ρ_s σbar ε lamS 0 η := by
    rw [reducedDecentralizedCost_def, reducedDecentralizedCost_def,
      decentralizedCostDensity_def, decentralizedCostDensity_def,
      decentralizedBatteryDensity_def, regulationRevenue_zero_left, sub_zero,
      regulationRevenue_def, Fin.sum_univ_one, hdec_eq]
    have hcoeff : cR - cB < p_hi 0 * lamS / η 0 := by norm_num [cR, cB, p_hi, lamS, η]
    have hmul := mul_lt_mul_of_pos_right hcoeff hrB_pos
    have hrhs : (p_hi 0 * lamS / η 0) * decentralizedSpareCorrected TC μbar ρ_s σbar ε =
        p_hi 0 * (lamS * decentralizedSpareCorrected TC μbar ρ_s σbar ε / η 0) := by ring
    linarith
  have hmargin : 0 < netRegUnitMargin lamC lamS cR p_hi η := by
    rw [netRegUnitMargin_def, Fin.sum_univ_one]; norm_num [lamC, lamS, cR, p_hi, η]
  have hbot : Tendsto (fun Q' ↦ reducedCentralizedCost cE κ μbarZN BC cC cR cT
      q TC ρ_s μbar σbar ε ε lamC lamS ε p_hi μbarZ η ρ_c Q') atTop atBot :=
    reducedCentralizedCost_tendsto_atBot_of_regMargin_pos cE κ μbarZN BC cC cR cT
      p_hi μbarZ η hmargin (by norm_num [ρ_s]) (fun _ ↦ by norm_num [p_hi])
      (fun _ ↦ by norm_num [η]) (by norm_num [ρ_c])
  exact ⟨by norm_num [cS], by norm_num [cI], hmin, hreg_pos, h1d, ⟨hdec_eq, hrB_pos, hdec_lt⟩,
    hbot⟩

end

end Papers.arxiv_2511_14308
