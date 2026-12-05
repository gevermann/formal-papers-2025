module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Awais, Abu Safyan Ali, Giacomo
   Dimarco, Federica Ferrarese, Lorenzo Pareschi, "A data augmentation strategy for deep neural
   networks with application to epidemic modelling", arXiv:2502.21033v2,
   https://arxiv.org/abs/2502.21033v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Order.Interval.Set.ProjIcc
public import Papers.arxiv_2502_21033.NeuralForecasting
public import Papers.arxiv_2502_21033.SocialSIR

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Data-Driven Social-SIR Parameter and Incidence Estimation

This module formalizes the two-phase parameter and incidence estimation methodology of Section 3
and the fine-grid synthetic data augmentation pipeline of Section 4.1 in `arXiv:2502.21033` under
standard Lean axioms, linking the continuous and discrete social-SIR epidemic dynamics directly to
multilayer `Real.tanh` nonlinear autoregressive (`NAR`) neural network forecasting.

## Main declarations

In `namespace Papers.arxiv_2502_21033`:

- **Continuous `L^2` objective & pre-lockdown calibration**: `pointwiseError`, `l2Objective`,
  `l2Objective_eq_zero_iff`, `l2Objective_sum_subintervals`, `preLockdownParamBox`,
  `italyPreLockdownParams`, `spainPreLockdownParams`, `italy_reproduction_gt_one`,
  `spain_reproduction_gt_one`, `IsAdmissibleIncidence`, `isMinOn_preLockdown_of_exact_fit`,
  `isMinOn_lockdownIncidence_of_exact_fit`.
- **Unit-interval projection & explicit-Euler social-SIR rollout**: `projUnitInterval`,
  `lipschitzWith_one_projUnitInterval`, `projUnitInterval_strong_convexity`,
  `projUnitInterval_sq_sub_le`, `projUnitInterval_sq_eq_iff`, `socialSIREulerStep`,
  `socialSIREulerRollout`, `inNormalizedSimplex_socialSIREulerStep`,
  `inNormalizedSimplex_socialSIREulerRollout`, `socialSIREulerStep_diffQuotient`,
  `socialSIREulerStep_localTruncation_tendsto`, `printedSocialSIREulerStepS`,
  `erratum_discr_eqs_italy_counterexample`.
- **Closed-form discrete optimal incidence control**: `infectedEulerNext`, `discreteStepLossSq`,
  `instantaneousIncidence`, `discreteStepLossSq_strong_convexity`,
  `isMinOn_instantaneousIncidence`, `discreteStepLossSq_eq_min_iff`,
  `infectedEulerNext_instantaneousIncidence_eq_iff`,
  `discreteStepLossSq_instantaneousIncidence_eq_zero_iff`, `printedDiscreteStepLoss`,
  `printedInstantaneousIncidence`, `erratum_H_instaneous_italy_counterexample`,
  `erratum_discr_functional_italy_counterexample`.
- **Logistic smoothing & piecewise linear grid interpolation**: `smoothProjection`,
  `smoothProjection_eq_sigmoid`, `contDiff_smoothProjection`, `deriv_smoothProjection`,
  `abs_smoothProjection_sub_le`, `abs_smoothProjection_eight_fifths_sub_le`, `linearInterpGrid`,
  `linearInterpGrid_node`, `linearInterpGrid_mem_Icc`, `linearInterpGrid_subgrid_five`,
  `continuous_linearInterpGrid`.
- **Hybrid social-SIR data augmentation & `Real.tanh` NAR forecasting**:
  `dataDrivenCoarseRollout`, `dataDrivenCoarseIncidence`, `fineSyntheticRollout`,
  `fineSyntheticInfected`, `hybrid_socialSIR_nar_forecast_bound`,
  `italy_hybrid_pipeline_nonvacuous`.

## Source correspondence

From `draft_arxiv_SIRNN.tex` (`arXiv:2502.21033v2`):

- Section 3 and Section 3.1 (lines 130–200): pre-lockdown minimization (Eq. (3.1)), continuous
  `L^2` objective (Eq. (3.2)), box constraints (Eq. (3.3)), calibrated estimates for Italy
  (Eq. (3.4)) and Spain (Eq. (3.5)), pointwise trajectory error (Eq. (3.6)), lockdown incidence
  minimization (Eqs. (3.7)–(3.8)), and sub-interval decomposition (Eq. (3.9)).
- Section 3.1 discrete optimal control and regularization (lines 201–235): explicit-Euler step
  (Eq. (3.10)), rectangle-rule objective (Eq. (3.11)), projected instantaneous incidence
  (Eq. (3.12)), and logistic smoothing projection (Eq. (3.13)). Notes on the minor typographical
  discrepancies in Eqs. (3.10)–(3.12) and their repaired formulations are documented in
  `README.md` (`## Formalization Notes`).
- Section 4.1 (lines 283–326): piecewise linear extension `linearInterpGrid` from `Δt_r = 1` to
  `Δt_s = 0.2`, synthetic-only loss weights `(ω_r, ω_s) = (0, 1)`, and closed-loop `Real.tanh`
  `NAR` forecast bound `hybrid_socialSIR_nar_forecast_bound`.
-/

@[expose] public section

open scoped BigOperators NNReal

namespace Papers.arxiv_2502_21033

/-! ### Pointwise Error, Continuous `L^2` Objective, and Pre-Lockdown Parameter Box -/

section ContinuousEstimation

/-- Pointwise absolute discrepancy `|Ihat t - I t|` between reported infected fraction `Ihat` and
model infected trajectory `I` at time `t`. -/
def pointwiseError (Ihat I : ℝ → ℝ) (t : ℝ) : ℝ := |Ihat t - I t|

theorem pointwiseError_def (Ihat I : ℝ → ℝ) : pointwiseError Ihat I = fun t ↦ |Ihat t - I t| := rfl

@[simp, grind =]
theorem pointwiseError_apply (Ihat I : ℝ → ℝ) (t : ℝ) : pointwiseError Ihat I t = |Ihat t - I t| :=
  rfl

theorem pointwiseError_nonneg (Ihat I : ℝ → ℝ) (t : ℝ) : 0 ≤ pointwiseError Ihat I t :=
  abs_nonneg _

theorem pointwiseError_self (I : ℝ → ℝ) (t : ℝ) : pointwiseError I I t = 0 := by simp

theorem pointwiseError_comm (Ihat I : ℝ → ℝ) (t : ℝ) :
    pointwiseError Ihat I t = pointwiseError I Ihat t := abs_sub_comm (Ihat t) (I t)

theorem pointwiseError_triangle (Ihat J I : ℝ → ℝ) (t : ℝ) :
    pointwiseError Ihat I t ≤ pointwiseError Ihat J t + pointwiseError J I t :=
  abs_sub_le (Ihat t) (J t) (I t)

theorem pointwiseError_eq_zero_iff (Ihat I : ℝ → ℝ) (t : ℝ) :
    pointwiseError Ihat I t = 0 ↔ Ihat t = I t := by
  rw [pointwiseError_apply, abs_eq_zero, sub_eq_zero]

/-- Continuous `L^2` squared-error objective `∫ t in t₀..t₁, (Ihat t - I t) ^ 2` between reported
infected cases `Ihat` and model trajectory `I` over `[t₀, t₁]`. -/
noncomputable def l2Objective (t₀ t₁ : ℝ) (Ihat I : ℝ → ℝ) : ℝ :=
  ∫ t in t₀..t₁, (Ihat t - I t) ^ 2

theorem l2Objective_def (t₀ t₁ : ℝ) (Ihat I : ℝ → ℝ) :
    l2Objective t₀ t₁ Ihat I = ∫ t in t₀..t₁, (Ihat t - I t) ^ 2 := rfl

/-- Representation of `l2Objective` as the interval integral of `pointwiseError ^ 2`. -/
theorem l2Objective_eq_integral_pointwiseError_sq (t₀ t₁ : ℝ) (Ihat I : ℝ → ℝ) :
    l2Objective t₀ t₁ Ihat I = ∫ t in t₀..t₁, pointwiseError Ihat I t ^ 2 := by
  rw [l2Objective_def]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [pointwiseError_apply, sq_abs]

/-- Nonnegativity of `l2Objective` when `t₀ ≤ t₁`. -/
theorem l2Objective_nonneg {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (Ihat I : ℝ → ℝ) :
    0 ≤ l2Objective t₀ t₁ Ihat I :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem l2Objective_self (t₀ t₁ : ℝ) (I : ℝ → ℝ) : l2Objective t₀ t₁ I I = 0 := by
  simp [l2Objective_def]

@[simp, grind =]
theorem l2Objective_same (t : ℝ) (Ihat I : ℝ → ℝ) : l2Objective t t Ihat I = 0 := by
  simp [l2Objective_def]

/-- Symmetry of `l2Objective` in `Ihat` and `I`. -/
theorem l2Objective_comm (t₀ t₁ : ℝ) (Ihat I : ℝ → ℝ) :
    l2Objective t₀ t₁ Ihat I = l2Objective t₀ t₁ I Ihat := by
  rw [l2Objective_def, l2Objective_def]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Exact-fit characterization on `[t₀, t₁]` (`t₀ < t₁`): for continuous `Ihat` and `I`,
`l2Objective t₀ t₁ Ihat I = 0` if and only if `Ihat` and `I` agree pointwise on `Set.Icc t₀ t₁`. -/
theorem l2Objective_eq_zero_iff {t₀ t₁ : ℝ} (ht : t₀ < t₁) {Ihat I : ℝ → ℝ}
    (hIhat : ContinuousOn Ihat (Set.Icc t₀ t₁)) (hI : ContinuousOn I (Set.Icc t₀ t₁)) :
    l2Objective t₀ t₁ Ihat I = 0 ↔ ∀ t ∈ Set.Icc t₀ t₁, Ihat t = I t := by
  refine ⟨fun hzero t ht_mem ↦ ?_, fun heq ↦ ?_⟩
  · by_contra hne
    let g : ℝ → ℝ := fun s ↦ (Ihat s - I s) ^ 2
    have hg_cont : ContinuousOn g (Set.Icc t₀ t₁) := (hIhat.sub hI).pow 2
    have hgt_pos : 0 < g t := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hnhds : ∀ᶠ s in nhdsWithin t (Set.Icc t₀ t₁), g t / 2 < g s :=
      (hg_cont t ht_mem).eventually (lt_mem_nhds (half_lt_self hgt_pos))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ, hball⟩ := hnhds
    let a := max t₀ (t - δ / 2)
    let b := min t₁ (t + δ / 2)
    have ht₀a : t₀ ≤ a := le_max_left _ _
    have hbt₁ : b ≤ t₁ := min_le_left _ _
    have hab : a < b :=
      max_lt (lt_min ht (by linarith [ht_mem.1])) (lt_min (by linarith [ht_mem.2]) (by linarith))
    have hint : ∀ u v, t₀ ≤ u → u ≤ v → v ≤ t₁ →
        IntervalIntegrable g MeasureTheory.volume u v := fun u v hu huv hv ↦
      (hg_cont.mono (Set.uIcc_of_le huv ▸ Set.Icc_subset_Icc hu hv)).intervalIntegrable
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hint t₀ a le_rfl ht₀a (hab.le.trans hbt₁)) (hint a b ht₀a hab.le hbt₁)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hint t₀ b le_rfl (ht₀a.trans hab.le) hbt₁) (hint b t₁ (ht₀a.trans hab.le) hbt₁ le_rfl)
    have hI1 : 0 ≤ ∫ s in t₀..a, g s := intervalIntegral.integral_nonneg ht₀a fun _ _ ↦ sq_nonneg _
    have hI3 : 0 ≤ ∫ s in b..t₁, g s := intervalIntegral.integral_nonneg hbt₁ fun _ _ ↦ sq_nonneg _
    have hI2 : (b - a) * (g t / 2) ≤ ∫ s in a..b, g s := by
      have hconst : (∫ _ in a..b, g t / 2) = (b - a) * (g t / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
        (hint a b ht₀a hab.le hbt₁) fun s hs ↦ (hball ?_ ⟨ht₀a.trans hs.1, hs.2.trans hbt₁⟩).le
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right t₀ (t - δ / 2), hs.1],
        by linarith [min_le_right t₁ (t + δ / 2), hs.2]⟩
    have htot : ∫ s in t₀..t₁, g s = 0 := hzero
    linarith [mul_pos (sub_pos.mpr hab) (half_pos hgt_pos)]
  · rw [l2Objective_def]
    refine (intervalIntegral.integral_congr fun t ht_mem ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le ht.le] at ht_mem
    rw [heq t ht_mem, sub_self, sq, mul_zero]

private theorem intervalIntegrable_grid_prefix {g : ℝ → ℝ} {t_l Δt : ℝ} :
    ∀ m : ℕ, (∀ n < m, IntervalIntegrable g MeasureTheory.volume
      (t_l + (n : ℝ) * Δt) (t_l + ((n + 1 : ℕ) : ℝ) * Δt)) →
      IntervalIntegrable g MeasureTheory.volume t_l (t_l + (m : ℝ) * Δt)
  | 0, _ => by simp
  | k + 1, h => (intervalIntegrable_grid_prefix k fun n hn ↦ h n (by omega)).trans
      (h k (Nat.lt_succ_self k))

/-- Sub-interval partition decomposition of `l2Objective` across `N` uniform steps of size `Δt`
starting at `t_l`, assuming interval integrability on each step. -/
theorem l2Objective_sum_subintervals_of_integrable {t_l Δt : ℝ} {N : ℕ} {Ihat I : ℝ → ℝ}
    (hInt : ∀ n < N, IntervalIntegrable (fun s ↦ (Ihat s - I s) ^ 2) MeasureTheory.volume
      (t_l + (n : ℝ) * Δt) (t_l + ((n + 1 : ℕ) : ℝ) * Δt)) :
    l2Objective t_l (t_l + (N : ℝ) * Δt) Ihat I =
      ∑ n ∈ Finset.range N,
        l2Objective (t_l + (n : ℝ) * Δt) (t_l + ((n + 1 : ℕ) : ℝ) * Δt) Ihat I := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hprev := intervalIntegrable_grid_prefix m fun n hn ↦ hInt n (Nat.lt_succ_of_lt hn)
    rw [Finset.sum_range_succ, ← ih fun n hn ↦ hInt n (Nat.lt_succ_of_lt hn)]
    exact (intervalIntegral.integral_add_adjacent_intervals hprev
      (hInt m (Nat.lt_succ_self m))).symm

/-- Sub-interval partition decomposition of `l2Objective` across `N` uniform steps of length
`0 ≤ Δt` when `(Ihat s - I s) ^ 2` is continuous on `[t_l, t_l + N * Δt]`. -/
theorem l2Objective_sum_subintervals {t_l Δt : ℝ} (hΔt : 0 ≤ Δt) (N : ℕ) {Ihat I : ℝ → ℝ}
    (hcont : ContinuousOn (fun s ↦ (Ihat s - I s) ^ 2) (Set.Icc t_l (t_l + (N : ℝ) * Δt))) :
    l2Objective t_l (t_l + (N : ℝ) * Δt) Ihat I =
      ∑ n ∈ Finset.range N,
        l2Objective (t_l + (n : ℝ) * Δt) (t_l + ((n + 1 : ℕ) : ℝ) * Δt) Ihat I := by
  refine l2Objective_sum_subintervals_of_integrable fun n hn ↦ ?_
  have hn_le : ((n + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hn)
  have hle : t_l + (n : ℝ) * Δt ≤ t_l + ((n + 1 : ℕ) : ℝ) * Δt :=
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) hΔt) t_l
  exact (hcont.mono (Set.uIcc_of_le hle ▸ Set.Icc_subset_Icc
    (by linarith [mul_nonneg (Nat.cast_nonneg n) hΔt])
    (by linarith [mul_le_mul_of_nonneg_right hn_le hΔt]))).intervalIntegrable

/-- Admissible pre-lockdown parameter box `[0, 3 / 5] × [0, 3 / 50]` (`[0, 0.6] × [0, 0.06]`) for
the transmission and recovery rates `(β, γ)`. -/
noncomputable def preLockdownParamBox : Set (ℝ × ℝ) := Set.Icc 0 (3 / 5) ×ˢ Set.Icc 0 (3 / 50)

theorem preLockdownParamBox_def :
    preLockdownParamBox = Set.Icc 0 (3 / 5) ×ˢ Set.Icc 0 (3 / 50) := rfl

@[simp, grind =]
theorem mem_preLockdownParamBox_iff {p : ℝ × ℝ} :
    p ∈ preLockdownParamBox ↔ 0 ≤ p.1 ∧ p.1 ≤ 3 / 5 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3 / 50 := by
  simp only [preLockdownParamBox, Set.mem_prod, Set.mem_Icc, and_assoc]

theorem isCompact_preLockdownParamBox : IsCompact preLockdownParamBox :=
  isCompact_Icc.prod isCompact_Icc

theorem convex_preLockdownParamBox : Convex ℝ preLockdownParamBox :=
  (convex_Icc (0 : ℝ) (3 / 5)).prod (convex_Icc (0 : ℝ) (3 / 50))

theorem nonempty_preLockdownParamBox : preLockdownParamBox.Nonempty :=
  ⟨(0, 0), by norm_num [mem_preLockdownParamBox_iff]⟩

/-- Calibrated pre-lockdown transmission and recovery rates `(0.3107, 0.0328)` for Italy. -/
noncomputable def italyPreLockdownParams : ℝ × ℝ := (3107 / 10000, 328 / 10000)

theorem italyPreLockdownParams_def : italyPreLockdownParams = (3107 / 10000, 328 / 10000) := rfl

/-- Calibrated pre-lockdown transmission and recovery rates `(0.2340, 0.0224)` for Spain. -/
noncomputable def spainPreLockdownParams : ℝ × ℝ := (2340 / 10000, 224 / 10000)

theorem spainPreLockdownParams_def : spainPreLockdownParams = (2340 / 10000, 224 / 10000) := rfl

/-- Italy's calibrated parameters lie strictly inside the interior of `preLockdownParamBox`. -/
theorem italyPreLockdownParams_interior :
    0 < italyPreLockdownParams.1 ∧ italyPreLockdownParams.1 < 3 / 5 ∧
      0 < italyPreLockdownParams.2 ∧ italyPreLockdownParams.2 < 3 / 50 := by
  norm_num [italyPreLockdownParams]

theorem italyPreLockdownParams_mem_box : italyPreLockdownParams ∈ preLockdownParamBox := by
  norm_num [italyPreLockdownParams]

/-- Italy's calibrated basic reproduction ratio `β / γ = 3107 / 328` strictly exceeds `1`. -/
theorem italy_reproduction_gt_one : 1 < italyPreLockdownParams.1 / italyPreLockdownParams.2 := by
  norm_num [italyPreLockdownParams]

/-- Spain's calibrated parameters lie strictly inside the interior of `preLockdownParamBox`. -/
theorem spainPreLockdownParams_interior :
    0 < spainPreLockdownParams.1 ∧ spainPreLockdownParams.1 < 3 / 5 ∧
      0 < spainPreLockdownParams.2 ∧ spainPreLockdownParams.2 < 3 / 50 := by
  norm_num [spainPreLockdownParams]

theorem spainPreLockdownParams_mem_box : spainPreLockdownParams ∈ preLockdownParamBox := by
  norm_num [spainPreLockdownParams]

/-- Spain's calibrated basic reproduction ratio `β / γ = 2340 / 224` strictly exceeds `1`. -/
theorem spain_reproduction_gt_one : 1 < spainPreLockdownParams.1 / spainPreLockdownParams.2 := by
  norm_num [spainPreLockdownParams]

/-- Admissibility constraint `0 ≤ H t ≤ 1` for all `t ∈ [t_l, T]` on the macroscopic contact
incidence function during the lockdown and post-lockdown phases. -/
def IsAdmissibleIncidence (t_l T : ℝ) (H : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc t_l T, H t ∈ Set.Icc (0 : ℝ) 1

theorem isAdmissibleIncidence_def (t_l T : ℝ) (H : ℝ → ℝ) :
    IsAdmissibleIncidence t_l T H = ∀ t ∈ Set.Icc t_l T, H t ∈ Set.Icc (0 : ℝ) 1 := rfl

@[simp, grind =]
theorem isAdmissibleIncidence_iff {t_l T : ℝ} {H : ℝ → ℝ} :
    IsAdmissibleIncidence t_l T H ↔ ∀ t ∈ Set.Icc t_l T, H t ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The constant pre-lockdown incidence `H ≡ 1` satisfies `IsAdmissibleIncidence` on `[t_l, T]`. -/
theorem isAdmissibleIncidence_const_one (t_l T : ℝ) :
    IsAdmissibleIncidence t_l T (fun _ ↦ (1 : ℝ)) := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩

/-- `cumulativeIncidence β ν I` satisfies `IsAdmissibleIncidence` on `[t_l, T]` whenever `0 < β`,
`0 < ν`, `0 ≤ t_l`, and `I` is nonnegative on `[0, T]`. -/
theorem isAdmissibleIncidence_cumulativeIncidence {β ν t_l T : ℝ} {I : ℝ → ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (ht_l : 0 ≤ t_l) (hI : ∀ s ∈ Set.Icc 0 T, 0 ≤ I s) :
    IsAdmissibleIncidence t_l T (cumulativeIncidence β ν I) := fun _ ht ↦
  cumulativeIncidence_mem_Icc hβ hν (ht_l.trans ht.1) fun s hs ↦
    hI s ⟨hs.1, hs.2.trans ht.2⟩

/-- Feasibility and global optimality (`IsMinOn`) of any exact pre-lockdown ODE fit
(`l2Objective = 0`) over the ODE-constrained parameter-and-trajectory set with `H ≡ 1` and
`(β, γ) ∈ preLockdownParamBox`. -/
theorem isMinOn_preLockdown_of_exact_fit {t₀ t_l : ℝ} (ht : t₀ ≤ t_l) {Ihat : ℝ → ℝ}
    {u₀ : ℝ × ℝ × ℝ} {pStar : ℝ × ℝ} {SStar IStar RStar : ℝ → ℝ}
    (hp : pStar ∈ preLockdownParamBox)
    (hsol : IsSocialSIRSolution pStar.1 pStar.2 (fun _ ↦ 1) SStar IStar RStar (Set.Icc t₀ t_l))
    (hinit : (SStar t₀, IStar t₀, RStar t₀) = u₀) (hfit : l2Objective t₀ t_l Ihat IStar = 0) :
    let feasible : Set ((ℝ × ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) :=
      {q | q.1 ∈ preLockdownParamBox ∧
        IsSocialSIRSolution q.1.1 q.1.2 (fun _ ↦ 1) q.2.1 q.2.2.1 q.2.2.2 (Set.Icc t₀ t_l) ∧
        (q.2.1 t₀, q.2.2.1 t₀, q.2.2.2 t₀) = u₀}
    (pStar, SStar, IStar, RStar) ∈ feasible ∧
      IsMinOn (fun q ↦ l2Objective t₀ t_l Ihat q.2.2.1) feasible (pStar, SStar, IStar, RStar) :=
  ⟨⟨hp, hsol, hinit⟩, fun q _ ↦ by
    change l2Objective t₀ t_l Ihat IStar ≤ l2Objective t₀ t_l Ihat q.2.2.1
    rw [hfit]; exact l2Objective_nonneg ht Ihat q.2.2.1⟩

/-- Feasibility and global optimality (`IsMinOn`) of any exact lockdown/post-lockdown ODE fit
(`l2Objective = 0`) over the ODE-constrained admissible-incidence set `IsAdmissibleIncidence t_l T`.
-/
theorem isMinOn_lockdownIncidence_of_exact_fit {β γ t_l T : ℝ} (ht : t_l ≤ T) {Ihat : ℝ → ℝ}
    {u_l : ℝ × ℝ × ℝ} {HStar SStar IStar RStar : ℝ → ℝ}
    (hH : IsAdmissibleIncidence t_l T HStar)
    (hsol : IsSocialSIRSolution β γ HStar SStar IStar RStar (Set.Icc t_l T))
    (hinit : (SStar t_l, IStar t_l, RStar t_l) = u_l) (hfit : l2Objective t_l T Ihat IStar = 0) :
    let feasible : Set ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) :=
      {q | IsAdmissibleIncidence t_l T q.1 ∧
        IsSocialSIRSolution β γ q.1 q.2.1 q.2.2.1 q.2.2.2 (Set.Icc t_l T) ∧
        (q.2.1 t_l, q.2.2.1 t_l, q.2.2.2 t_l) = u_l}
    (HStar, SStar, IStar, RStar) ∈ feasible ∧
      IsMinOn (fun q ↦ l2Objective t_l T Ihat q.2.2.1) feasible (HStar, SStar, IStar, RStar) :=
  ⟨⟨hH, hsol, hinit⟩, fun q _ ↦ by
    change l2Objective t_l T Ihat IStar ≤ l2Objective t_l T Ihat q.2.2.1
    rw [hfit]; exact l2Objective_nonneg ht Ihat q.2.2.1⟩

end ContinuousEstimation

/-! ### Unit-Interval Projection and Explicit-Euler Social-SIR Step -/

section EulerDiscretization

/-- Metric projection `ℙ_{[0, 1]}(x)` of a real scalar onto `[0, 1]`, realized via `Set.projIcc`. -/
noncomputable def projUnitInterval (x : ℝ) : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)

theorem projUnitInterval_def (x : ℝ) :
    projUnitInterval x = (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) := rfl

theorem projUnitInterval_eq_max_min (x : ℝ) : projUnitInterval x = max 0 (min 1 x) := rfl

theorem projUnitInterval_mem_Icc (x : ℝ) : projUnitInterval x ∈ Set.Icc (0 : ℝ) 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one x).2

theorem projUnitInterval_nonneg (x : ℝ) : 0 ≤ projUnitInterval x := (projUnitInterval_mem_Icc x).1

theorem projUnitInterval_le_one (x : ℝ) : projUnitInterval x ≤ 1 := (projUnitInterval_mem_Icc x).2

theorem projUnitInterval_eq_self {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : projUnitInterval x = x :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx)

theorem projUnitInterval_eq_self_iff {x : ℝ} : projUnitInterval x = x ↔ x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨fun h ↦ h ▸ projUnitInterval_mem_Icc x, projUnitInterval_eq_self⟩

theorem projUnitInterval_of_le_zero {x : ℝ} (hx : x ≤ 0) : projUnitInterval x = 0 :=
  congrArg Subtype.val (Set.projIcc_of_le_left zero_le_one hx)

theorem projUnitInterval_of_one_le {x : ℝ} (hx : 1 ≤ x) : projUnitInterval x = 1 :=
  congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one hx)

theorem monotone_projUnitInterval : Monotone projUnitInterval :=
  fun _ _ hxy ↦ Set.monotone_projIcc zero_le_one hxy

/-- Variational inequality characterizing metric projection onto `[0, 1]`. -/
theorem projUnitInterval_variational {x y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (projUnitInterval x - x) * (y - projUnitInterval x) := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [projUnitInterval_of_le_zero hx0]; exact mul_nonneg (by linarith) (by linarith [hy.1])
  · rcases le_or_gt 1 x with hx1 | hx1
    · rw [projUnitInterval_of_one_le hx1]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hy.2])
    · rw [projUnitInterval_eq_self ⟨hx0.le, hx1.le⟩, sub_self, zero_mul]

/-- Strong convexity of the squared distance to `x` relative to `projUnitInterval x` on `[0, 1]`. -/
theorem projUnitInterval_strong_convexity {x y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (projUnitInterval x - x) ^ 2 + (y - projUnitInterval x) ^ 2 ≤ (y - x) ^ 2 := by
  nlinarith [projUnitInterval_variational (x := x) hy]

/-- Nearest-point optimality of `projUnitInterval x` on `[0, 1]`. -/
theorem projUnitInterval_sq_sub_le {x y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (projUnitInterval x - x) ^ 2 ≤ (y - x) ^ 2 := by
  linarith [projUnitInterval_strong_convexity (x := x) hy, sq_nonneg (y - projUnitInterval x)]

/-- Unique nearest-point characterization on `[0, 1]`. -/
theorem projUnitInterval_sq_eq_iff {x y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (y - x) ^ 2 = (projUnitInterval x - x) ^ 2 ↔ y = projUnitInterval x := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq : (y - projUnitInterval x) ^ 2 ≤ 0 := by
    linarith [projUnitInterval_strong_convexity (x := x) hy]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- Non-expansiveness `|projUnitInterval x - projUnitInterval y| ≤ |x - y|` on `ℝ`. -/
theorem abs_projUnitInterval_sub_le (x y : ℝ) :
    |projUnitInterval x - projUnitInterval y| ≤ |x - y| := by
  have h1 := projUnitInterval_variational (x := x) (projUnitInterval_mem_Icc y)
  have h2 := projUnitInterval_variational (x := y) (projUnitInterval_mem_Icc x)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs (x - y)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((x - y) - (projUnitInterval x -
    projUnitInterval y))])

/-- `projUnitInterval` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_projUnitInterval : LipschitzWith 1 projUnitInterval :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using abs_projUnitInterval_sub_le x y

/-- Explicit-Euler one-step update `(S^{n+1}, I^{n+1}, R^{n+1})` for the social-SIR system with
susceptible depletion `-Δt β I^n S^n H^n`, consistent with `dS/dt = -β S I H`. -/
noncomputable def socialSIREulerStep (β γ Δt : ℝ) (u : ℝ × ℝ × ℝ) (H : ℝ) : ℝ × ℝ × ℝ :=
  (u.1 - Δt * β * u.2.1 * u.1 * H,
   u.2.1 + Δt * (β * u.2.1 * u.1 * H - γ * u.2.1),
   u.2.2 + Δt * γ * u.2.1)

theorem socialSIREulerStep_def (β γ Δt : ℝ) (u : ℝ × ℝ × ℝ) (H : ℝ) :
    socialSIREulerStep β γ Δt u H =
      (u.1 - Δt * β * u.2.1 * u.1 * H,
       u.2.1 + Δt * (β * u.2.1 * u.1 * H - γ * u.2.1),
       u.2.2 + Δt * γ * u.2.1) := rfl

@[simp, grind =]
theorem socialSIREulerStep_fst (β γ Δt : ℝ) (u : ℝ × ℝ × ℝ) (H : ℝ) :
    (socialSIREulerStep β γ Δt u H).1 = u.1 - Δt * β * u.2.1 * u.1 * H := rfl

@[simp, grind =]
theorem socialSIREulerStep_snd_fst (β γ Δt : ℝ) (u : ℝ × ℝ × ℝ) (H : ℝ) :
    (socialSIREulerStep β γ Δt u H).2.1 = u.2.1 + Δt * (β * u.2.1 * u.1 * H - γ * u.2.1) := rfl

@[simp, grind =]
theorem socialSIREulerStep_snd_snd (β γ Δt : ℝ) (u : ℝ × ℝ × ℝ) (H : ℝ) :
    (socialSIREulerStep β γ Δt u H).2.2 = u.2.2 + Δt * γ * u.2.1 := rfl

/-- Multi-step explicit-Euler trajectory rollout `(S^n, I^n, R^n)` from `u₀` driven by `H : ℕ → ℝ`.
-/
noncomputable def socialSIREulerRollout (β γ Δt : ℝ) (u₀ : ℝ × ℝ × ℝ) (H : ℕ → ℝ) :
    ℕ → ℝ × ℝ × ℝ
  | 0 => u₀
  | n + 1 => socialSIREulerStep β γ Δt (socialSIREulerRollout β γ Δt u₀ H n) (H n)

@[simp, grind =]
theorem socialSIREulerRollout_zero (β γ Δt : ℝ) (u₀ : ℝ × ℝ × ℝ) (H : ℕ → ℝ) :
    socialSIREulerRollout β γ Δt u₀ H 0 = u₀ := rfl

@[simp, grind =]
theorem socialSIREulerRollout_succ (β γ Δt : ℝ) (u₀ : ℝ × ℝ × ℝ) (H : ℕ → ℝ) (n : ℕ) :
    socialSIREulerRollout β γ Δt u₀ H (n + 1) =
      socialSIREulerStep β γ Δt (socialSIREulerRollout β γ Δt u₀ H n) (H n) := rfl

/-- Exact one-step discrete conservation of total population `S + I + R`. -/
theorem socialSIREulerStep_sum (β γ Δt : ℝ) (u : ℝ × ℝ × ℝ) (H : ℝ) :
    (socialSIREulerStep β γ Δt u H).1 + (socialSIREulerStep β γ Δt u H).2.1 +
      (socialSIREulerStep β γ Δt u H).2.2 = u.1 + u.2.1 + u.2.2 := by
  simp only [socialSIREulerStep_fst, socialSIREulerStep_snd_fst, socialSIREulerStep_snd_snd]; ring

/-- Exact multi-step conservation of total population across `socialSIREulerRollout`. -/
theorem socialSIREulerRollout_sum (β γ Δt : ℝ) (u₀ : ℝ × ℝ × ℝ) (H : ℕ → ℝ) (n : ℕ) :
    (socialSIREulerRollout β γ Δt u₀ H n).1 + (socialSIREulerRollout β γ Δt u₀ H n).2.1 +
      (socialSIREulerRollout β γ Δt u₀ H n).2.2 = u₀.1 + u₀.2.1 + u₀.2.2 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [socialSIREulerRollout_succ, socialSIREulerStep_sum, ih]

/-- Forward invariance of `InNormalizedSimplex` under one explicit-Euler step when `H ∈ [0, 1]`,
`0 ≤ β`, `0 ≤ γ`, `0 ≤ Δt`, `Δt * β ≤ 1`, and `Δt * γ ≤ 1`. -/
theorem inNormalizedSimplex_socialSIREulerStep {β γ Δt : ℝ} {u : ℝ × ℝ × ℝ} {H : ℝ}
    (hu : InNormalizedSimplex u.1 u.2.1 u.2.2) (hH : H ∈ Set.Icc (0 : ℝ) 1)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hΔt : 0 ≤ Δt) (hCFL_β : Δt * β ≤ 1) (hCFL_γ : Δt * γ ≤ 1) :
    InNormalizedSimplex (socialSIREulerStep β γ Δt u H).1
      (socialSIREulerStep β γ Δt u H).2.1 (socialSIREulerStep β γ Δt u H).2.2 := by
  have hi_le : u.2.1 ≤ 1 := hu.i_le_one
  rcases inNormalizedSimplex_iff.mp hu with ⟨hs0, hi0, hr0, hsum⟩
  rw [inNormalizedSimplex_iff]
  refine ⟨?_, ?_, add_nonneg hr0 (mul_nonneg (mul_nonneg hΔt hγ) hi0),
    (socialSIREulerStep_sum β γ Δt u H).trans hsum⟩
  · rw [socialSIREulerStep_fst,
      show u.1 - Δt * β * u.2.1 * u.1 * H = u.1 * (1 - Δt * β * u.2.1 * H) by ring]
    have h1 : Δt * β * u.2.1 ≤ 1 := (mul_le_mul hCFL_β hi_le hi0 zero_le_one).trans (by norm_num)
    have h2 : Δt * β * u.2.1 * H ≤ 1 := (mul_le_mul h1 hH.2 hH.1 zero_le_one).trans (by norm_num)
    exact mul_nonneg hs0 (sub_nonneg.mpr h2)
  · rw [socialSIREulerStep_snd_fst,
      show u.2.1 + Δt * (β * u.2.1 * u.1 * H - γ * u.2.1) =
        u.2.1 * (1 - Δt * γ) + Δt * β * u.2.1 * u.1 * H by ring]
    exact add_nonneg (mul_nonneg hi0 (sub_nonneg.mpr hCFL_γ))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hΔt hβ) hi0) hs0) hH.1)

/-- Inductive normalized-simplex invariance of `socialSIREulerRollout` for all `n : ℕ`. -/
theorem inNormalizedSimplex_socialSIREulerRollout {β γ Δt : ℝ} {u₀ : ℝ × ℝ × ℝ} {H : ℕ → ℝ}
    (hu₀ : InNormalizedSimplex u₀.1 u₀.2.1 u₀.2.2) (hH : ∀ k : ℕ, H k ∈ Set.Icc (0 : ℝ) 1)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hΔt : 0 ≤ Δt)
    (hCFL_β : Δt * β ≤ 1) (hCFL_γ : Δt * γ ≤ 1) (n : ℕ) :
    InNormalizedSimplex (socialSIREulerRollout β γ Δt u₀ H n).1
      (socialSIREulerRollout β γ Δt u₀ H n).2.1
      (socialSIREulerRollout β γ Δt u₀ H n).2.2 := by
  induction n with
  | zero => exact hu₀
  | succ k ih => exact inNormalizedSimplex_socialSIREulerStep ih (hH k) hβ hγ hΔt hCFL_β hCFL_γ

/-- Both coarse (`Δt = 1`) and fine (`Δt = 1 / 5`) time steps satisfy the explicit-Euler CFL
conditions at `italyPreLockdownParams` and `spainPreLockdownParams`. -/
theorem italy_spain_cfl_coarse_and_fine :
    (1 : ℝ) * italyPreLockdownParams.1 ≤ 1 ∧ (1 : ℝ) * italyPreLockdownParams.2 ≤ 1 ∧
      (1 / 5 : ℝ) * italyPreLockdownParams.1 ≤ 1 ∧ (1 / 5 : ℝ) * italyPreLockdownParams.2 ≤ 1 ∧
      (1 : ℝ) * spainPreLockdownParams.1 ≤ 1 ∧ (1 : ℝ) * spainPreLockdownParams.2 ≤ 1 ∧
      (1 / 5 : ℝ) * spainPreLockdownParams.1 ≤ 1 ∧ (1 / 5 : ℝ) * spainPreLockdownParams.2 ≤ 1 := by
  norm_num [italyPreLockdownParams, spainPreLockdownParams]

/-- Exact algebraic consistency of explicit-Euler difference quotients with the social-SIR vector
field for every nonzero step `Δt ≠ 0`. -/
theorem socialSIREulerStep_diffQuotient {β γ Δt : ℝ} (hΔt : Δt ≠ 0) (S I R Hfn : ℝ → ℝ) (t : ℝ) :
    ((socialSIREulerStep β γ Δt (S t, I t, R t) (Hfn t)).1 - S t) / Δt =
        -β * S t * I t * Hfn t ∧
      ((socialSIREulerStep β γ Δt (S t, I t, R t) (Hfn t)).2.1 - I t) / Δt =
        β * S t * I t * Hfn t - γ * I t ∧
      ((socialSIREulerStep β γ Δt (S t, I t, R t) (Hfn t)).2.2 - R t) / Δt = γ * I t := by
  simp only [socialSIREulerStep_fst, socialSIREulerStep_snd_fst, socialSIREulerStep_snd_snd]
  exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

private theorem hasDerivWithinAt_euler_residual_tendsto {f : ℝ → ℝ} {f' t : ℝ} {Ω : Set ℝ}
    (hf : HasDerivWithinAt f f' Ω t) :
    Filter.Tendsto (fun Δt : ℝ ↦ (f (t + Δt) - (f t + Δt * f')) / Δt)
      (nhdsWithin 0 {h : ℝ | t + h ∈ Ω}) (nhds 0) := by
  have hcont : Continuous (fun h : ℝ ↦ t + h) := by fun_prop
  have hshift : Filter.Tendsto (fun h : ℝ ↦ t + h)
      (nhdsWithin 0 {h : ℝ | t + h ∈ Ω}) (nhdsWithin t Ω) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [add_zero] using
        (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hh ↦ hh)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (((hasDerivWithinAt_iff_tendsto.mp hf).comp hshift).congr fun Δt ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [add_sub_cancel_left, smul_eq_mul, sub_sub, norm_div, div_eq_inv_mul]

/-- First-order local truncation consistency of `socialSIREulerStep` with `IsSocialSIRSolution`:
along any solution `(S, I, R)` of `IsSocialSIRSolution β γ Hfn S I R Ω` at `t ∈ Ω`, the step-divided
local truncation errors of all three compartments tend to `0` as `Δt → 0` within `{h | t + h ∈ Ω}`.
-/
theorem socialSIREulerStep_localTruncation_tendsto {β γ : ℝ} {Hfn S I R : ℝ → ℝ} {Ω : Set ℝ}
    (hsol : IsSocialSIRSolution β γ Hfn S I R Ω) {t : ℝ} (ht : t ∈ Ω) :
    Filter.Tendsto
        (fun Δt ↦ (S (t + Δt) - (socialSIREulerStep β γ Δt (S t, I t, R t) (Hfn t)).1) / Δt)
        (nhdsWithin 0 {h : ℝ | t + h ∈ Ω}) (nhds 0) ∧
      Filter.Tendsto
        (fun Δt ↦ (I (t + Δt) - (socialSIREulerStep β γ Δt (S t, I t, R t) (Hfn t)).2.1) / Δt)
        (nhdsWithin 0 {h : ℝ | t + h ∈ Ω}) (nhds 0) ∧
      Filter.Tendsto
        (fun Δt ↦ (R (t + Δt) - (socialSIREulerStep β γ Δt (S t, I t, R t) (Hfn t)).2.2) / Δt)
        (nhdsWithin 0 {h : ℝ | t + h ∈ Ω}) (nhds 0) := by
  obtain ⟨hS, hI, hR⟩ := (isSocialSIRSolution_iff.mp hsol) t ht
  exact ⟨(hasDerivWithinAt_euler_residual_tendsto hS).congr fun _ ↦ by
      simp only [socialSIREulerStep_fst]; ring,
    (hasDerivWithinAt_euler_residual_tendsto hI).congr fun _ ↦ by
      simp only [socialSIREulerStep_snd_fst]; ring,
    (hasDerivWithinAt_euler_residual_tendsto hR).congr fun _ ↦ by
      simp only [socialSIREulerStep_snd_snd]; ring⟩

/-- Literally printed susceptible explicit-Euler update `s + Δt β i s H` (with `+` instead of `-`).
-/
noncomputable def printedSocialSIREulerStepS (β Δt s i H : ℝ) : ℝ := s + Δt * β * i * s * H

theorem printedSocialSIREulerStepS_def (β Δt s i H : ℝ) :
    printedSocialSIREulerStepS β Δt s i H = s + Δt * β * i * s * H := rfl

/-- Adding `printedSocialSIREulerStepS` to the infected and recovered updates shifts total
population by `+2 Δt β i s H > 0` whenever `0 < β`, `0 < Δt`, `0 < s`, `0 < i`, and `0 < H`. -/
theorem printedSocialSIREulerStepS_sum_eq {β γ Δt s i r H : ℝ}
    (hβ : 0 < β) (hΔt : 0 < Δt) (hs : 0 < s) (hi : 0 < i) (hH : 0 < H) :
    printedSocialSIREulerStepS β Δt s i H + (i + Δt * (β * i * s * H - γ * i)) +
        (r + Δt * γ * i) = (s + i + r) + 2 * Δt * β * i * s * H ∧
      s + i + r < printedSocialSIREulerStepS β Δt s i H + (i + Δt * (β * i * s * H - γ * i)) +
        (r + Δt * γ * i) := by
  have heq : printedSocialSIREulerStepS β Δt s i H + (i + Δt * (β * i * s * H - γ * i)) +
      (r + Δt * γ * i) = (s + i + r) + 2 * Δt * β * i * s * H := by
    rw [printedSocialSIREulerStepS_def]; ring
  exact ⟨heq, by rw [heq]; linarith [mul_pos (mul_pos (mul_pos (mul_pos hΔt hβ) hi) hs) hH]⟩

/-- Concrete Italy counterexample at `Δt = 1`, `u = (9 / 10, 1 / 20, 1 / 20)`, and `H = 1 / 2`:
total population strictly exceeds `1` under `printedSocialSIREulerStepS`, while remaining `1` in
`InNormalizedSimplex` under `socialSIREulerStep`. -/
theorem erratum_discr_eqs_italy_counterexample :
    let β := italyPreLockdownParams.1
    let γ := italyPreLockdownParams.2
    let u : ℝ × ℝ × ℝ := (9 / 10, 1 / 20, 1 / 20)
    italyPreLockdownParams ∈ preLockdownParamBox ∧
      InNormalizedSimplex u.1 u.2.1 u.2.2 ∧
      (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      1 < printedSocialSIREulerStepS β 1 u.1 u.2.1 (1 / 2) +
          (u.2.1 + 1 * (β * u.2.1 * u.1 * (1 / 2) - γ * u.2.1)) + (u.2.2 + 1 * γ * u.2.1) ∧
      InNormalizedSimplex (socialSIREulerStep β γ 1 u (1 / 2)).1
        (socialSIREulerStep β γ 1 u (1 / 2)).2.1
        (socialSIREulerStep β γ 1 u (1 / 2)).2.2 :=
  ⟨italyPreLockdownParams_mem_box, by rw [inNormalizedSimplex_iff]; norm_num, by norm_num,
    by norm_num [italyPreLockdownParams, printedSocialSIREulerStepS],
    by rw [inNormalizedSimplex_iff]; norm_num [italyPreLockdownParams, socialSIREulerStep]⟩

end EulerDiscretization

/-! ### Instantaneous Discrete Optimal Control Formula -/

section DiscreteOptimalControl

/-- One-step explicit-Euler infected compartment update `i + Δt (β i s H - γ i)`. -/
noncomputable def infectedEulerNext (β γ Δt s i H : ℝ) : ℝ := i + Δt * (β * i * s * H - γ * i)

theorem infectedEulerNext_def (β γ Δt s i H : ℝ) :
    infectedEulerNext β γ Δt s i H = i + Δt * (β * i * s * H - γ * i) := rfl

theorem infectedEulerNext_eq_step_snd_fst (β γ Δt s i r H : ℝ) :
    (socialSIREulerStep β γ Δt (s, i, r) H).2.1 = infectedEulerNext β γ Δt s i H := rfl

/-- Squared rectangle-rule discrete one-step objective `Δt * (IhatNext - INext) ^ 2`. -/
noncomputable def discreteStepLossSq (Δt IhatNext INext : ℝ) : ℝ := Δt * (IhatNext - INext) ^ 2

theorem discreteStepLossSq_def (Δt IhatNext INext : ℝ) :
    discreteStepLossSq Δt IhatNext INext = Δt * (IhatNext - INext) ^ 2 := rfl

theorem discreteStepLossSq_nonneg {Δt : ℝ} (hΔt : 0 ≤ Δt) (IhatNext INext : ℝ) :
    0 ≤ discreteStepLossSq Δt IhatNext INext := mul_nonneg hΔt (sq_nonneg _)

/-- Exact agreement of `discreteStepLossSq` with `l2Objective` on constants over `[t, t + Δt]`. -/
theorem discreteStepLossSq_eq_l2Objective_const (t Δt IhatNext INext : ℝ) :
    discreteStepLossSq Δt IhatNext INext =
      l2Objective t (t + Δt) (fun _ ↦ IhatNext) (fun _ ↦ INext) := by
  rw [l2Objective_def, intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    discreteStepLossSq_def]

/-- Closed-form projected instantaneous discrete optimal incidence
`ℙ_{[0, 1]}((IhatNext - i + i γ Δt) / (i s β Δt))` matching next-step data `IhatNext`. -/
noncomputable def instantaneousIncidence (β γ Δt s i IhatNext : ℝ) : ℝ :=
  projUnitInterval ((IhatNext - i + i * γ * Δt) / (i * s * β * Δt))

theorem instantaneousIncidence_def (β γ Δt s i IhatNext : ℝ) :
    instantaneousIncidence β γ Δt s i IhatNext =
      projUnitInterval ((IhatNext - i + i * γ * Δt) / (i * s * β * Δt)) := rfl

theorem instantaneousIncidence_mem_Icc (β γ Δt s i IhatNext : ℝ) :
    instantaneousIncidence β γ Δt s i IhatNext ∈ Set.Icc (0 : ℝ) 1 := projUnitInterval_mem_Icc _

private theorem discreteStepLossSq_factor {β γ Δt s i IhatNext H : ℝ}
    (hβ : 0 < β) (hΔt : 0 < Δt) (hs : 0 < s) (hi : 0 < i) :
    discreteStepLossSq Δt IhatNext (infectedEulerNext β γ Δt s i H) =
      Δt * (i * s * β * Δt) ^ 2 *
        (H - (IhatNext - i + i * γ * Δt) / (i * s * β * Δt)) ^ 2 := by
  have ha : i * s * β * Δt ≠ 0 := (mul_pos (mul_pos (mul_pos hi hs) hβ) hΔt).ne'
  have hres : IhatNext - infectedEulerNext β γ Δt s i H =
      -(i * s * β * Δt) * (H - (IhatNext - i + i * γ * Δt) / (i * s * β * Δt)) := by
    rw [infectedEulerNext_def]; field_simp; ring
  rw [discreteStepLossSq_def, hres]; ring

/-- **Strong Convexity of the One-Step Discrete Incidence Objective**: for `0 < β`, `0 < Δt`,
`0 < s`, `0 < i`, and `H ∈ [0, 1]`, `H* = instantaneousIncidence β γ Δt s i IhatNext` satisfies
`discreteStepLossSq ... H* + Δt * (i * s * β * Δt) ^ 2 * (H - H*) ^ 2 ≤ discreteStepLossSq ... H`.
-/
theorem discreteStepLossSq_strong_convexity {β γ Δt s i IhatNext H : ℝ}
    (hβ : 0 < β) (hΔt : 0 < Δt) (hs : 0 < s) (hi : 0 < i) (hH : H ∈ Set.Icc (0 : ℝ) 1) :
    let HStar := instantaneousIncidence β γ Δt s i IhatNext
    discreteStepLossSq Δt IhatNext (infectedEulerNext β γ Δt s i HStar) +
        Δt * (i * s * β * Δt) ^ 2 * (H - HStar) ^ 2 ≤
      discreteStepLossSq Δt IhatNext (infectedEulerNext β γ Δt s i H) := by
  intro HStar
  rw [discreteStepLossSq_factor hβ hΔt hs hi (H := HStar),
    discreteStepLossSq_factor hβ hΔt hs hi (H := H)]
  have hsc := projUnitInterval_strong_convexity
    (x := (IhatNext - i + i * γ * Δt) / (i * s * β * Δt)) hH
  have hmul := mul_le_mul_of_nonneg_left hsc (mul_nonneg hΔt.le (sq_nonneg (i * s * β * Δt)))
  dsimp only [HStar, instantaneousIncidence] at *; linarith

/-- Global optimality (`IsMinOn`) of `instantaneousIncidence` on `[0, 1]`. -/
theorem isMinOn_instantaneousIncidence {β γ Δt s i : ℝ} (IhatNext : ℝ)
    (hβ : 0 < β) (hΔt : 0 < Δt) (hs : 0 < s) (hi : 0 < i) :
    IsMinOn (fun H ↦ discreteStepLossSq Δt IhatNext (infectedEulerNext β γ Δt s i H))
      (Set.Icc (0 : ℝ) 1) (instantaneousIncidence β γ Δt s i IhatNext) := by
  intro H hH
  have hsc := discreteStepLossSq_strong_convexity (γ := γ) (IhatNext := IhatNext) hβ hΔt hs hi hH
  have hnn : 0 ≤ Δt * (i * s * β * Δt) ^ 2 *
      (H - instantaneousIncidence β γ Δt s i IhatNext) ^ 2 :=
    mul_nonneg (mul_nonneg hΔt.le (sq_nonneg _)) (sq_nonneg _)
  change discreteStepLossSq Δt IhatNext
      (infectedEulerNext β γ Δt s i (instantaneousIncidence β γ Δt s i IhatNext)) ≤
    discreteStepLossSq Δt IhatNext (infectedEulerNext β γ Δt s i H)
  linarith

/-- **Unique Minimizer Characterization on `[0, 1]`** for `instantaneousIncidence`. -/
theorem discreteStepLossSq_eq_min_iff {β γ Δt s i IhatNext H : ℝ}
    (hβ : 0 < β) (hΔt : 0 < Δt) (hs : 0 < s) (hi : 0 < i) (hH : H ∈ Set.Icc (0 : ℝ) 1) :
    discreteStepLossSq Δt IhatNext (infectedEulerNext β γ Δt s i H) =
        discreteStepLossSq Δt IhatNext
          (infectedEulerNext β γ Δt s i (instantaneousIncidence β γ Δt s i IhatNext)) ↔
      H = instantaneousIncidence β γ Δt s i IhatNext := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsc := discreteStepLossSq_strong_convexity (γ := γ) (IhatNext := IhatNext) hβ hΔt hs hi hH
  have hc : 0 < Δt * (i * s * β * Δt) ^ 2 :=
    mul_pos hΔt (sq_pos_of_pos (mul_pos (mul_pos (mul_pos hi hs) hβ) hΔt))
  have hsq_zero : (H - instantaneousIncidence β γ Δt s i IhatNext) ^ 2 = 0 := by
    nlinarith [sq_nonneg (H - instantaneousIncidence β γ Δt s i IhatNext)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

/-- **Exact One-Step Data Interpolation Criterion**: `infectedEulerNext` at `instantaneousIncidence`
equals `IhatNext` iff `i * (1 - γ * Δt) ≤ IhatNext ≤ i * (1 + (β * s - γ) * Δt)`. -/
theorem infectedEulerNext_instantaneousIncidence_eq_iff {β γ Δt s i IhatNext : ℝ}
    (hβ : 0 < β) (hΔt : 0 < Δt) (hs : 0 < s) (hi : 0 < i) :
    infectedEulerNext β γ Δt s i (instantaneousIncidence β γ Δt s i IhatNext) = IhatNext ↔
      i * (1 - γ * Δt) ≤ IhatNext ∧ IhatNext ≤ i * (1 + (β * s - γ) * Δt) := by
  have ha_pos : 0 < i * s * β * Δt := mul_pos (mul_pos (mul_pos hi hs) hβ) hΔt
  have hres : infectedEulerNext β γ Δt s i (instantaneousIncidence β γ Δt s i IhatNext) - IhatNext =
      (i * s * β * Δt) * (instantaneousIncidence β γ Δt s i IhatNext -
        (IhatNext - i + i * γ * Δt) / (i * s * β * Δt)) := by
    rw [infectedEulerNext_def]; field_simp [ha_pos.ne']; ring
  rw [← sub_eq_zero, hres, mul_eq_zero, or_iff_right ha_pos.ne', sub_eq_zero,
    instantaneousIncidence_def, projUnitInterval_eq_self_iff, Set.mem_Icc,
    div_nonneg_iff, div_le_one ha_pos]
  exact ⟨fun ⟨h1, h2⟩ ↦
      h1.elim (fun ⟨h, _⟩ ↦ ⟨by linarith, by linarith⟩) (fun ⟨_, h⟩ ↦ by linarith),
    fun ⟨h1, h2⟩ ↦ ⟨Or.inl ⟨by linarith, ha_pos.le⟩, by linarith⟩⟩

/-- Vanishing of `discreteStepLossSq` at `instantaneousIncidence` is equivalent to
`i * (1 - γ * Δt) ≤ IhatNext ≤ i * (1 + (β * s - γ) * Δt)`. -/
theorem discreteStepLossSq_instantaneousIncidence_eq_zero_iff {β γ Δt s i IhatNext : ℝ}
    (hβ : 0 < β) (hΔt : 0 < Δt) (hs : 0 < s) (hi : 0 < i) :
    discreteStepLossSq Δt IhatNext
        (infectedEulerNext β γ Δt s i (instantaneousIncidence β γ Δt s i IhatNext)) = 0 ↔
      i * (1 - γ * Δt) ≤ IhatNext ∧ IhatNext ≤ i * (1 + (β * s - γ) * Δt) := by
  rw [discreteStepLossSq_def, mul_eq_zero, or_iff_right hΔt.ne', sq_eq_zero_iff, sub_eq_zero,
    eq_comm, infectedEulerNext_instantaneousIncidence_eq_iff hβ hΔt hs hi]

/-- Literally printed unsquared discrete functional `Δt * (IhatNext - INext)`. -/
noncomputable def printedDiscreteStepLoss (Δt IhatNext INext : ℝ) : ℝ := Δt * (IhatNext - INext)

theorem printedDiscreteStepLoss_def (Δt IhatNext INext : ℝ) :
    printedDiscreteStepLoss Δt IhatNext INext = Δt * (IhatNext - INext) := rfl

/-- Literally printed instantaneous incidence formula using current-step data `IhatCurr`. -/
noncomputable def printedInstantaneousIncidence (β γ Δt s i IhatCurr : ℝ) : ℝ :=
  projUnitInterval ((IhatCurr - i + i * γ * Δt) / (i * s * β * Δt))

theorem printedInstantaneousIncidence_def (β γ Δt s i IhatCurr : ℝ) :
    printedInstantaneousIncidence β γ Δt s i IhatCurr =
      projUnitInterval ((IhatCurr - i + i * γ * Δt) / (i * s * β * Δt)) := rfl

/-- Concrete Italy counterexample for `printedInstantaneousIncidence`: at `Δt = 1`, `(s, i, r) =
(9 / 10, 1 / 20, 1 / 20)`, `IhatCurr = 1 / 20`, and `IhatNext = 11 / 200`, the printed incidence
lies in `[0, 1]` yet fails to minimize `discreteStepLossSq` (which vanishes at
`instantaneousIncidence`). -/
theorem erratum_H_instaneous_italy_counterexample :
    let β := italyPreLockdownParams.1
    let γ := italyPreLockdownParams.2
    let H_printed := printedInstantaneousIncidence β γ 1 (9 / 10) (1 / 20) (1 / 20)
    let H_opt := instantaneousIncidence β γ 1 (9 / 10) (1 / 20) (11 / 200)
    italyPreLockdownParams ∈ preLockdownParamBox ∧
      InNormalizedSimplex (9 / 10) (1 / 20) (1 / 20) ∧
      (11 / 200 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      H_printed ∈ Set.Icc (0 : ℝ) 1 ∧
      discreteStepLossSq 1 (11 / 200) (infectedEulerNext β γ 1 (9 / 10) (1 / 20) H_opt) = 0 ∧
      0 < discreteStepLossSq 1 (11 / 200) (infectedEulerNext β γ 1 (9 / 10) (1 / 20) H_printed) ∧
      ¬ IsMinOn (fun H ↦ discreteStepLossSq 1 (11 / 200)
          (infectedEulerNext β γ 1 (9 / 10) (1 / 20) H)) (Set.Icc (0 : ℝ) 1) H_printed := by
  intro β γ H_printed H_opt
  have hHp : H_printed = 3280 / 27963 := by
    dsimp only [H_printed, printedInstantaneousIncidence]
    rw [projUnitInterval_eq_self (by norm_num [β, γ, italyPreLockdownParams])]
    norm_num [β, γ, italyPreLockdownParams]
  have hHo : H_opt = 13280 / 27963 := by
    dsimp only [H_opt, instantaneousIncidence]
    rw [projUnitInterval_eq_self (by norm_num [β, γ, italyPreLockdownParams])]
    norm_num [β, γ, italyPreLockdownParams]
  have hloss_opt :
      discreteStepLossSq 1 (11 / 200) (infectedEulerNext β γ 1 (9 / 10) (1 / 20) H_opt) = 0 := by
    rw [hHo]; norm_num [discreteStepLossSq, infectedEulerNext, β, γ, italyPreLockdownParams]
  have hloss_pr : 0 < discreteStepLossSq 1 (11 / 200)
      (infectedEulerNext β γ 1 (9 / 10) (1 / 20) H_printed) := by
    rw [hHp]; norm_num [discreteStepLossSq, infectedEulerNext, β, γ, italyPreLockdownParams]
  refine ⟨italyPreLockdownParams_mem_box, by rw [inNormalizedSimplex_iff]; norm_num, by norm_num,
    projUnitInterval_mem_Icc _, hloss_opt, hloss_pr, fun hmin ↦ ?_⟩
  have hle : discreteStepLossSq 1 (11 / 200) (infectedEulerNext β γ 1 (9 / 10) (1 / 20) H_printed) ≤
      discreteStepLossSq 1 (11 / 200) (infectedEulerNext β γ 1 (9 / 10) (1 / 20) H_opt) :=
    hmin (instantaneousIncidence_mem_Icc β γ 1 (9 / 10) (1 / 20) (11 / 200))
  linarith

/-- Concrete Italy counterexample for `printedDiscreteStepLoss`: on `[0, 1]`, the unsquared linear
objective is uniquely minimized at `H = 1`, strictly below its values at both
`printedInstantaneousIncidence` and `instantaneousIncidence`. -/
theorem erratum_discr_functional_italy_counterexample :
    let β := italyPreLockdownParams.1
    let γ := italyPreLockdownParams.2
    let H_printed := printedInstantaneousIncidence β γ 1 (9 / 10) (1 / 20) (1 / 20)
    let H_opt := instantaneousIncidence β γ 1 (9 / 10) (1 / 20) (11 / 200)
    let Jlin : ℝ → ℝ :=
      fun H ↦ printedDiscreteStepLoss 1 (11 / 200) (infectedEulerNext β γ 1 (9 / 10) (1 / 20) H)
    IsMinOn Jlin (Set.Icc (0 : ℝ) 1) 1 ∧
      (∀ H ∈ Set.Icc (0 : ℝ) 1, Jlin H = Jlin 1 ↔ H = 1) ∧
      Jlin 1 < Jlin H_printed ∧ Jlin 1 < Jlin H_opt := by
  intro β γ H_printed H_opt Jlin
  have hJ_diff : ∀ H : ℝ, Jlin H - Jlin 1 = (27963 / 2000000 : ℝ) * (1 - H) := fun H ↦ by
    dsimp only [Jlin]; norm_num [printedDiscreteStepLoss, infectedEulerNext, β, γ,
      italyPreLockdownParams]; ring
  have hHp_lt : H_printed < 1 := by
    dsimp only [H_printed, printedInstantaneousIncidence]
    rw [projUnitInterval_eq_self (by norm_num [β, γ, italyPreLockdownParams])]
    norm_num [β, γ, italyPreLockdownParams]
  have hHo_lt : H_opt < 1 := by
    dsimp only [H_opt, instantaneousIncidence]
    rw [projUnitInterval_eq_self (by norm_num [β, γ, italyPreLockdownParams])]
    norm_num [β, γ, italyPreLockdownParams]
  refine ⟨fun H hH ↦ ?_, fun H _ ↦ ⟨fun heq ↦ by linarith [hJ_diff H], fun h ↦ by rw [h]⟩,
    by linarith [hJ_diff H_printed], by linarith [hJ_diff H_opt]⟩
  change Jlin 1 ≤ Jlin H; linarith [hJ_diff H, hH.2]

end DiscreteOptimalControl

/-! ### Logistic Smoothing Operator and Fine-Grid Piecewise Linear Interpolation -/

section SmoothingAndInterpolation

/-- Smooth logistic projection operator `𝕊_k(x) = 1 / (1 + exp(-k * x))`. -/
noncomputable def smoothProjection (k x : ℝ) : ℝ := 1 / (1 + Real.exp (-k * x))

theorem smoothProjection_def (k x : ℝ) : smoothProjection k x = 1 / (1 + Real.exp (-k * x)) := rfl

/-- Bridge expressing `smoothProjection k x` via Mathlib's `Real.sigmoid (k * x)`. -/
theorem smoothProjection_eq_sigmoid (k x : ℝ) : smoothProjection k x = Real.sigmoid (k * x) := by
  rw [smoothProjection_def, Real.sigmoid_def, neg_mul, one_div]

@[simp, grind =]
theorem smoothProjection_zero (k : ℝ) : smoothProjection k 0 = 1 / 2 := by
  rw [smoothProjection_eq_sigmoid, mul_zero, Real.sigmoid_zero]; norm_num

theorem smoothProjection_pos (k x : ℝ) : 0 < smoothProjection k x := by
  rw [smoothProjection_eq_sigmoid]; exact Real.sigmoid_pos (k * x)

theorem smoothProjection_lt_one (k x : ℝ) : smoothProjection k x < 1 := by
  rw [smoothProjection_eq_sigmoid]; exact Real.sigmoid_lt_one (k * x)

theorem smoothProjection_mem_Icc (k x : ℝ) : smoothProjection k x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(smoothProjection_pos k x).le, (smoothProjection_lt_one k x).le⟩

theorem smoothProjection_neg (k x : ℝ) : smoothProjection k (-x) = 1 - smoothProjection k x := by
  rw [smoothProjection_eq_sigmoid, smoothProjection_eq_sigmoid, mul_neg, Real.sigmoid_neg]

/-- `smoothProjection k` is `C^∞` (`ContDiff ℝ ⊤`) on `ℝ` for every `k : ℝ`. -/
theorem contDiff_smoothProjection (k : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (smoothProjection k) := by
  rw [funext (smoothProjection_eq_sigmoid k)]
  exact (_root_.contDiff_sigmoid.of_le le_top).comp (contDiff_const.mul contDiff_id)

/-- For `0 < k`, `smoothProjection k` is strictly monotone increasing on `ℝ`. -/
theorem strictMono_smoothProjection {k : ℝ} (hk : 0 < k) : StrictMono (smoothProjection k) :=
  fun _ _ hxy ↦ by
    rw [smoothProjection_eq_sigmoid, smoothProjection_eq_sigmoid]
    exact Real.sigmoid_strictMono (mul_lt_mul_of_pos_left hxy hk)

/-- Exact pointwise derivative `HasDerivAt` of `smoothProjection k`. -/
theorem hasDerivAt_smoothProjection (k x : ℝ) :
    HasDerivAt (smoothProjection k)
      (k * smoothProjection k x * (1 - smoothProjection k x)) x := by
  have hlin : HasDerivAt (fun u : ℝ ↦ k * u) k x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul k
  have hcomp := (Real.hasDerivAt_sigmoid (k * x)).comp x hlin
  change HasDerivAt (fun u ↦ Real.sigmoid (k * u)) _ x at hcomp
  rw [← funext (smoothProjection_eq_sigmoid k), ← smoothProjection_eq_sigmoid k x] at hcomp
  convert hcomp using 1; ring

/-- Logistic differential identity `deriv (smoothProjection k) x = k * S(x) * (1 - S(x))`. -/
theorem deriv_smoothProjection (k x : ℝ) :
    deriv (smoothProjection k) x = k * smoothProjection k x * (1 - smoothProjection k x) :=
  (hasDerivAt_smoothProjection k x).deriv

theorem deriv_smoothProjection_nonneg {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    0 ≤ deriv (smoothProjection k) x := by
  rw [deriv_smoothProjection]
  exact mul_nonneg (mul_nonneg hk (smoothProjection_pos k x).le)
    (sub_nonneg.mpr (smoothProjection_lt_one k x).le)

/-- Sharp global slope bound `deriv (smoothProjection k) x ≤ k / 4` for `0 ≤ k`. -/
theorem deriv_smoothProjection_le {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    deriv (smoothProjection k) x ≤ k / 4 := by
  rw [deriv_smoothProjection]
  have hq : smoothProjection k x * (1 - smoothProjection k x) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (smoothProjection k x - 1 / 2)]
  linarith [mul_le_mul_of_nonneg_left hq hk]

/-- Global `(k / 4)`-Lipschitz regularity of `smoothProjection k` for `0 ≤ k`. -/
theorem lipschitzWith_smoothProjection {k : ℝ} (hk : 0 ≤ k) :
    LipschitzWith (⟨k / 4, div_nonneg hk (by norm_num)⟩ : NNReal) (smoothProjection k) := by
  let K : NNReal := ⟨k / 4, div_nonneg hk (by norm_num)⟩
  refine lipschitzWith_of_nnNorm_deriv_le (C := K)
    (fun x ↦ (hasDerivAt_smoothProjection k x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    abs_of_nonneg (deriv_smoothProjection_nonneg hk x)]
  exact deriv_smoothProjection_le hk x

/-- **Global Oscillation-Damping Bound**: `|smoothProjection k x - smoothProjection k y| ≤ (k / 4) *
|x - y|` for `0 ≤ k`. -/
theorem abs_smoothProjection_sub_le {k : ℝ} (hk : 0 ≤ k) (x y : ℝ) :
    |smoothProjection k x - smoothProjection k y| ≤ (k / 4) * |x - y| := by
  have h := (lipschitzWith_smoothProjection hk).dist_le_mul x y
  rwa [Real.dist_eq, Real.dist_eq] at h

/-- Strict contraction with factor `2 / 5 < 1` at the smoothing parameter `k = 8 / 5` (`1.6`). -/
theorem abs_smoothProjection_eight_fifths_sub_le (x y : ℝ) :
    |smoothProjection (8 / 5) x - smoothProjection (8 / 5) y| ≤ (2 / 5) * |x - y| := by
  linarith [abs_smoothProjection_sub_le (k := 8 / 5) (by norm_num) x y]

/-- Accuracy-regularization tradeoff at `k = 8 / 5`: contraction factor `2 / 5 < 1` paired with
midpoint bias `smoothProjection (8 / 5) 0 = 1 / 2 ≠ 0 = projUnitInterval 0`. -/
theorem smoothProjection_eight_fifths_bias_at_zero :
    (2 / 5 : ℝ) < 1 ∧ smoothProjection (8 / 5) 0 = 1 / 2 ∧ projUnitInterval 0 = 0 ∧
      smoothProjection (8 / 5) 0 ≠ projUnitInterval 0 := by
  refine ⟨by norm_num, smoothProjection_zero (8 / 5), projUnitInterval_of_le_zero le_rfl, ?_⟩
  rw [smoothProjection_zero, projUnitInterval_of_le_zero le_rfl]; norm_num

/-- Piecewise linear grid interpolation extending a discrete sequence `H : ℕ → ℝ` defined at coarse
nodes `t₀ + n * Δt` continuously to `ℝ` (clamped constantly to `H 0` for `t ≤ t₀`). -/
noncomputable def linearInterpGrid (t₀ Δt : ℝ) (H : ℕ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ t₀ then H 0
  else
    let s := (t - t₀) / Δt
    let n := ⌊s⌋₊
    let α := s - (n : ℝ)
    (1 - α) * H n + α * H (n + 1)

theorem linearInterpGrid_def (t₀ Δt : ℝ) (H : ℕ → ℝ) (t : ℝ) :
    linearInterpGrid t₀ Δt H t =
      if t ≤ t₀ then H 0
      else
        let s := (t - t₀) / Δt
        let n := ⌊s⌋₊
        let α := s - (n : ℝ)
        (1 - α) * H n + α * H (n + 1) := rfl

theorem linearInterpGrid_of_le {t₀ Δt : ℝ} (H : ℕ → ℝ) {t : ℝ} (ht : t ≤ t₀) :
    linearInterpGrid t₀ Δt H t = H 0 := by
  rw [linearInterpGrid_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Nodal exactness: for `0 < Δt` and `n : ℕ`, `linearInterpGrid` recovers `H n` at `t₀ + n * Δt`.
-/
@[simp, grind =]
theorem linearInterpGrid_node {t₀ Δt : ℝ} (hΔt : 0 < Δt) (H : ℕ → ℝ) (n : ℕ) :
    linearInterpGrid t₀ Δt H (t₀ + (n : ℝ) * Δt) = H n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [linearInterpGrid_def]
  · have hgt : ¬ t₀ + (n : ℝ) * Δt ≤ t₀ :=
      not_le.mpr (by linarith [mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hΔt])
    rw [linearInterpGrid_def, ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
    have hs : (t₀ + (n : ℝ) * Δt - t₀) / Δt = (n : ℝ) := by
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hΔt.ne']
    simp only [hs, Nat.floor_natCast, sub_self, sub_zero, one_mul, zero_mul, add_zero]

/-- On every coarse cell `[t₀ + n * Δt, t₀ + (n + 1) * Δt]` (`0 < Δt`), `linearInterpGrid` agrees
with the affine interpolant between `H n` and `H (n + 1)`. -/
theorem linearInterpGrid_eq_cellAffine {t₀ Δt : ℝ} (hΔt : 0 < Δt) (H : ℕ → ℝ) (n : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (t₀ + (n : ℝ) * Δt) (t₀ + ((n + 1 : ℕ) : ℝ) * Δt)) :
    linearInterpGrid t₀ Δt H t =
      (1 - ((t - t₀) / Δt - (n : ℝ))) * H n + ((t - t₀) / Δt - (n : ℝ)) * H (n + 1) := by
  rcases ht.1.eq_or_lt with rfl | hlt1
  · rw [linearInterpGrid_node hΔt H n, add_sub_cancel_left, mul_div_cancel_right₀ _ hΔt.ne']; ring
  · rcases ht.2.eq_or_lt with rfl | hlt2
    · rw [linearInterpGrid_node hΔt H (n + 1), add_sub_cancel_left,
        mul_div_cancel_right₀ _ hΔt.ne']
      push_cast; ring
    · have ht_gt : t₀ < t := by linarith [mul_nonneg (Nat.cast_nonneg n) hΔt.le]
      rw [linearInterpGrid_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht_gt)]
      have hs_ge : (n : ℝ) ≤ (t - t₀) / Δt := (le_div_iff₀ hΔt).mpr (by linarith)
      have hs_lt : (t - t₀) / Δt < (n : ℝ) + 1 := by
        rw [div_lt_iff₀ hΔt]; push_cast at hlt2; linarith
      have hfloor : ⌊(t - t₀) / Δt⌋₊ = n :=
        (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hs_ge)).mpr ⟨hs_ge, hs_lt⟩
      simp only [hfloor]

/-- Range preservation in `[0, 1]` whenever `0 < Δt` and `∀ n, H n ∈ [0, 1]`. -/
theorem linearInterpGrid_mem_Icc {t₀ Δt : ℝ} (hΔt : 0 < Δt) {H : ℕ → ℝ}
    (hH : ∀ n : ℕ, H n ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    linearInterpGrid t₀ Δt H t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases ht : t ≤ t₀
  · rw [linearInterpGrid_of_le H ht]; exact hH 0
  · rw [linearInterpGrid_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    let s := (t - t₀) / Δt
    let n := ⌊s⌋₊
    have hα0 : 0 ≤ s - (n : ℝ) := sub_nonneg.mpr (Nat.floor_le (div_nonneg (by linarith) hΔt.le))
    have hα1 : s - (n : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one s]
    refine ⟨add_nonneg (mul_nonneg (by linarith) (hH n).1) (mul_nonneg hα0 (hH (n + 1)).1), ?_⟩
    calc
      (1 - (s - (n : ℝ))) * H n + (s - (n : ℝ)) * H (n + 1)
          ≤ (1 - (s - (n : ℝ))) * 1 + (s - (n : ℝ)) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hH n).2 (by linarith))
          (mul_le_mul_of_nonneg_left (hH (n + 1)).2 hα0)
      _ = 1 := by ring

/-- `linearInterpGrid t₀ Δt H` satisfies `IsAdmissibleIncidence t_l T` for every `[t_l, T]`. -/
theorem isAdmissibleIncidence_linearInterpGrid {t₀ Δt : ℝ} (hΔt : 0 < Δt) {H : ℕ → ℝ}
    (hH : ∀ n : ℕ, H n ∈ Set.Icc (0 : ℝ) 1) (t_l T : ℝ) :
    IsAdmissibleIncidence t_l T (linearInterpGrid t₀ Δt H) :=
  fun t _ ↦ linearInterpGrid_mem_Icc hΔt hH t

/-- Sub-grid refinement identity between daily step `Δt_r = 1` and fine step `Δt_s = 1 / 5` (`0.2`)
for `n : ℕ` and `j : Fin 5`. -/
theorem linearInterpGrid_subgrid_five (t₀ : ℝ) (H : ℕ → ℝ) (n : ℕ) (j : Fin 5) :
    linearInterpGrid t₀ 1 H (t₀ + ((5 * n + j.val : ℕ) : ℝ) * (1 / 5 : ℝ)) =
      (1 - (j.val : ℝ) / 5) * H n + ((j.val : ℝ) / 5) * H (n + 1) := by
  have hj_lt : (j.val : ℝ) < 5 := by exact_mod_cast j.isLt
  have hj_nn : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
  have hmem : t₀ + ((5 * n + j.val : ℕ) : ℝ) * (1 / 5 : ℝ) ∈
      Set.Icc (t₀ + (n : ℝ) * 1) (t₀ + ((n + 1 : ℕ) : ℝ) * 1) := by
    push_cast; exact ⟨by linarith, by linarith⟩
  rw [linearInterpGrid_eq_cellAffine zero_lt_one H n hmem]; push_cast; ring_nf

private theorem continuousAt_of_Icc_glue {f g₁ g₂ : ℝ → ℝ} {a x b : ℝ}
    (hax : a < x) (hxb : x < b) (hg₁ : ContinuousAt g₁ x) (hg₂ : ContinuousAt g₂ x)
    (h₁ : ∀ t ∈ Set.Icc a x, f t = g₁ t) (h₂ : ∀ t ∈ Set.Icc x b, f t = g₂ t) :
    ContinuousAt f x := by
  rw [Metric.continuousAt_iff] at hg₁ hg₂ ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, H₁⟩ := hg₁ ε hε
  obtain ⟨δ₂, hδ₂, H₂⟩ := hg₂ ε hε
  refine ⟨min (min δ₁ δ₂) (min (x - a) (b - x)),
    lt_min (lt_min hδ₁ hδ₂) (lt_min (sub_pos.mpr hax) (sub_pos.mpr hxb)), fun t ht ↦ ?_⟩
  have hlt := abs_lt.mp (Real.dist_eq t x ▸ ht)
  have hm1 := min_le_left (min δ₁ δ₂) (min (x - a) (b - x))
  have hm2 := min_le_right (min δ₁ δ₂) (min (x - a) (b - x))
  rcases le_total t x with htx | hxt
  · rw [h₁ t ⟨by linarith [min_le_left (x - a) (b - x)], htx⟩, h₁ x ⟨hax.le, le_rfl⟩]
    exact H₁ (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [min_le_left δ₁ δ₂],
      by linarith [min_le_left δ₁ δ₂]⟩)
  · rw [h₂ t ⟨hxt, by linarith [min_le_right (x - a) (b - x)]⟩, h₂ x ⟨le_rfl, hxb.le⟩]
    exact H₂ (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [min_le_right δ₁ δ₂],
      by linarith [min_le_right δ₁ δ₂]⟩)

/-- Global continuity of `linearInterpGrid t₀ Δt H` on `ℝ` for every `0 < Δt` and `H : ℕ → ℝ`. -/
theorem continuous_linearInterpGrid {t₀ Δt : ℝ} (hΔt : 0 < Δt) (H : ℕ → ℝ) :
    Continuous (linearInterpGrid t₀ Δt H) := by
  let cell : ℕ → ℝ → ℝ := fun n t ↦
    (1 - ((t - t₀) / Δt - (n : ℝ))) * H n + ((t - t₀) / Δt - (n : ℝ)) * H (n + 1)
  have hcell_cont : ∀ n : ℕ, Continuous (cell n) := fun n ↦ by dsimp only [cell]; fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x t₀ with hlt | rfl | hgt
  · refine (continuousAt_const (y := H 0)).congr ?_
    filter_upwards [isOpen_gt' t₀ |>.mem_nhds hlt] with t ht
    exact (linearInterpGrid_of_le H ht.le).symm
  · refine continuousAt_of_Icc_glue (a := x - 1) (b := x + ((0 + 1 : ℕ) : ℝ) * Δt)
      (by linarith) (by push_cast; linarith) (continuousAt_const (y := H 0))
      (hcell_cont 0).continuousAt (fun t ht ↦ linearInterpGrid_of_le H ht.2)
      (fun t ht ↦ linearInterpGrid_eq_cellAffine hΔt H 0 (by simpa using ht))
  · let s := (x - t₀) / Δt
    have hs_pos : 0 < s := div_pos (sub_pos.mpr hgt) hΔt
    have hn_le : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs_pos.le
    have hs_lt : s < (⌊s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s
    rcases hn_le.eq_or_lt with heq | hn_lt
    · have hn_ne : ⌊s⌋₊ ≠ 0 := fun h0 ↦ by simp only [h0, Nat.cast_zero] at heq; linarith
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
      rw [Nat.succ_eq_add_one] at hm
      have hx_eq : x = t₀ + ((m + 1 : ℕ) : ℝ) * Δt := by
        have h1 : (x - t₀) / Δt = ((m + 1 : ℕ) : ℝ) := by rw [← hm]; exact heq.symm
        rw [div_eq_iff hΔt.ne'] at h1; linarith
      refine continuousAt_of_Icc_glue (a := t₀ + (m : ℝ) * Δt)
        (b := t₀ + ((m + 2 : ℕ) : ℝ) * Δt)
        (by rw [hx_eq]; push_cast; linarith) (by rw [hx_eq]; push_cast; linarith)
        (hcell_cont m).continuousAt (hcell_cont (m + 1)).continuousAt
        (fun t ht ↦ linearInterpGrid_eq_cellAffine hΔt H m ⟨ht.1, hx_eq ▸ ht.2⟩)
        (fun t ht ↦ linearInterpGrid_eq_cellAffine hΔt H (m + 1)
          ⟨hx_eq ▸ ht.1, by push_cast; have := ht.2; push_cast at this; linarith⟩)
    · have hx_gt : t₀ + (⌊s⌋₊ : ℝ) * Δt < x := by linarith [(lt_div_iff₀ hΔt).mp hn_lt]
      have hx_lt : x < t₀ + ((⌊s⌋₊ + 1 : ℕ) : ℝ) * Δt := by
        push_cast; linarith [(div_lt_iff₀ hΔt).mp hs_lt]
      refine (hcell_cont ⌊s⌋₊).continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds hx_gt hx_lt] with t ht
      exact (linearInterpGrid_eq_cellAffine hΔt H ⌊s⌋₊ ⟨ht.1.le, ht.2.le⟩).symm

end SmoothingAndInterpolation

/-! ### End-to-End Hybrid Social-SIR Data Augmentation and `Real.tanh` NAR Forecasting -/

section HybridPipeline

/-- Step-by-step data-driven coarse social-SIR trajectory coupled self-consistently with
`instantaneousIncidence` against observed infected data `Ihat : ℕ → ℝ`. -/
noncomputable def dataDrivenCoarseRollout (β γ Δt_r : ℝ) (u₀ : ℝ × ℝ × ℝ) (Ihat : ℕ → ℝ) :
    ℕ → ℝ × ℝ × ℝ
  | 0 => u₀
  | n + 1 =>
      let u := dataDrivenCoarseRollout β γ Δt_r u₀ Ihat n
      socialSIREulerStep β γ Δt_r u (instantaneousIncidence β γ Δt_r u.1 u.2.1 (Ihat (n + 1)))

/-- Coarse discrete incidence sequence generated along `dataDrivenCoarseRollout`. -/
noncomputable def dataDrivenCoarseIncidence (β γ Δt_r : ℝ) (u₀ : ℝ × ℝ × ℝ) (Ihat : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  let u := dataDrivenCoarseRollout β γ Δt_r u₀ Ihat n
  instantaneousIncidence β γ Δt_r u.1 u.2.1 (Ihat (n + 1))

theorem dataDrivenCoarseIncidence_mem_Icc (β γ Δt_r : ℝ) (u₀ : ℝ × ℝ × ℝ) (Ihat : ℕ → ℝ)
    (n : ℕ) : dataDrivenCoarseIncidence β γ Δt_r u₀ Ihat n ∈ Set.Icc (0 : ℝ) 1 :=
  instantaneousIncidence_mem_Icc _ _ _ _ _ _

theorem dataDrivenCoarseRollout_eq_eulerRollout (β γ Δt_r : ℝ) (u₀ : ℝ × ℝ × ℝ) (Ihat : ℕ → ℝ)
    (n : ℕ) :
    dataDrivenCoarseRollout β γ Δt_r u₀ Ihat n =
      socialSIREulerRollout β γ Δt_r u₀ (dataDrivenCoarseIncidence β γ Δt_r u₀ Ihat) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change socialSIREulerStep β γ Δt_r (dataDrivenCoarseRollout β γ Δt_r u₀ Ihat k)
        (dataDrivenCoarseIncidence β γ Δt_r u₀ Ihat k) = _
    rw [socialSIREulerRollout_succ, ih]

/-- Fine-grid synthetic social-SIR compartment trajectory generated at step `Δt_s` by linearly
interpolating a coarse `[0, 1]`-valued incidence sequence `H` from grid step `Δt_r`. -/
noncomputable def fineSyntheticRollout (β γ t_l Δt_r Δt_s : ℝ) (u₀ : ℝ × ℝ × ℝ) (H : ℕ → ℝ)
    (k : ℕ) : ℝ × ℝ × ℝ :=
  socialSIREulerRollout β γ Δt_s u₀
    (fun j ↦ linearInterpGrid t_l Δt_r H (t_l + (j : ℝ) * Δt_s)) k

theorem fineSyntheticRollout_def (β γ t_l Δt_r Δt_s : ℝ) (u₀ : ℝ × ℝ × ℝ) (H : ℕ → ℝ) (k : ℕ) :
    fineSyntheticRollout β γ t_l Δt_r Δt_s u₀ H k =
      socialSIREulerRollout β γ Δt_s u₀
        (fun j ↦ linearInterpGrid t_l Δt_r H (t_l + (j : ℝ) * Δt_s)) k := rfl

/-- Fine-grid synthetic infected fraction sequence `I_syn k = (fineSyntheticRollout ... k).2.1`. -/
noncomputable def fineSyntheticInfected (β γ t_l Δt_r Δt_s : ℝ) (u₀ : ℝ × ℝ × ℝ) (H : ℕ → ℝ)
    (k : ℕ) : ℝ := (fineSyntheticRollout β γ t_l Δt_r Δt_s u₀ H k).2.1

theorem fineSyntheticInfected_def (β γ t_l Δt_r Δt_s : ℝ) (u₀ : ℝ × ℝ × ℝ) (H : ℕ → ℝ) (k : ℕ) :
    fineSyntheticInfected β γ t_l Δt_r Δt_s u₀ H k =
      (fineSyntheticRollout β γ t_l Δt_r Δt_s u₀ H k).2.1 := rfl

/-- **End-to-End Hybrid Social-SIR Data Augmentation & `Real.tanh` NAR Forecasting Theorem**:
given calibrated rates `(β, γ) ∈ preLockdownParamBox`, coarse and fine CFL-stable steps `0 < Δt_r`
and `0 < Δt_s`, normalized initial state `u₀`, coarse `[0, 1]`-valued incidence `H`, and an
order-`d` (`0 < d`) `Real.tanh`-activated `NeuralNetwork.ANN` trained on `Ns` synthetic open-loop
windows with synthetic-only combined loss `combinedLoss 0 1 Ir predR Is_target Is_pred ≤ ε_train`,
every coarse and fine synthetic compartment triple stays in `InNormalizedSimplex`, the interpolated
incidence is continuous, and the closed-loop `Real.tanh` NAR forecast error over `m ≤ Ns` steps is
bounded by `√(Ns * ε_train) * ∑ j ∈ Finset.range m, narGrowthFactor (annLipConst net 1) ^ j`. -/
theorem hybrid_socialSIR_nar_forecast_bound {β γ t_l Δt_r Δt_s ε_train : ℝ}
    {u₀ : ℝ × ℝ × ℝ} {H : ℕ → ℝ} {d Nr Ns : ℕ}
    (hp : (β, γ) ∈ preLockdownParamBox)
    (hΔt_r : 0 < Δt_r) (hCFL_r_β : Δt_r * β ≤ 1) (hCFL_r_γ : Δt_r * γ ≤ 1)
    (hΔt_s : 0 < Δt_s) (hCFL_s_β : Δt_s * β ≤ 1) (hCFL_s_γ : Δt_s * γ ≤ 1)
    (hu₀ : InNormalizedSimplex u₀.1 u₀.2.1 u₀.2.2) (hH : ∀ n : ℕ, H n ∈ Set.Icc (0 : ℝ) 1)
    (hd : 0 < d) (net : NeuralNetwork.ANN) (hin : net.inDim = d) (hout : net.outDim = 1)
    (Ir predR : Fin Nr → ℝ)
    (hloss :
      let I_syn := fineSyntheticInfected β γ t_l Δt_r Δt_s u₀ H
      combinedLoss 0 1 Ir predR (fun m : Fin Ns ↦ I_syn (m.val + d))
        (fun m : Fin Ns ↦ narOpenLoop (narStepEval net Real.tanh hin hout) I_syn m.val) ≤ ε_train) :
    let u_syn := fineSyntheticRollout β γ t_l Δt_r Δt_s u₀ H
    let I_syn := fineSyntheticInfected β γ t_l Δt_r Δt_s u₀ H
    (∀ n : ℕ, InNormalizedSimplex (socialSIREulerRollout β γ Δt_r u₀ H n).1
      (socialSIREulerRollout β γ Δt_r u₀ H n).2.1
      (socialSIREulerRollout β γ Δt_r u₀ H n).2.2) ∧
    Continuous (linearInterpGrid t_l Δt_r H) ∧
    StrictMono (fun k : ℕ ↦ t_l + (k : ℝ) * Δt_s) ∧
    (∀ k : ℕ, InNormalizedSimplex (u_syn k).1 (u_syn k).2.1 (u_syn k).2.2 ∧
      I_syn k ∈ Set.Icc (0 : ℝ) 1 ∧ (u_syn k).1 + (u_syn k).2.1 + (u_syn k).2.2 = 1) ∧
    (∀ m ≤ Ns,
      |narClosedLoop (narStepEval net Real.tanh hin hout) (lagWindow d I_syn 0) (m + d - 1) -
          I_syn (m + d - 1)| ≤
        Real.sqrt ((Ns : ℝ) * ε_train) *
          ∑ j ∈ Finset.range m, narGrowthFactor (annLipConst net 1 : ℝ) ^ j) := by
  rcases mem_preLockdownParamBox_iff.mp hp with ⟨hβ0, -, hγ0, -⟩
  let u_syn := fineSyntheticRollout β γ t_l Δt_r Δt_s u₀ H
  let I_syn := fineSyntheticInfected β γ t_l Δt_r Δt_s u₀ H
  have hH_fine : ∀ j : ℕ, linearInterpGrid t_l Δt_r H (t_l + (j : ℝ) * Δt_s) ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ ↦ linearInterpGrid_mem_Icc hΔt_r hH _
  have hu_syn : ∀ k : ℕ, InNormalizedSimplex (u_syn k).1 (u_syn k).2.1 (u_syn k).2.2 := fun k ↦
    inNormalizedSimplex_socialSIREulerRollout hu₀ hH_fine hβ0 hγ0 hΔt_s.le hCFL_s_β hCFL_s_γ k
  refine ⟨fun n ↦ inNormalizedSimplex_socialSIREulerRollout hu₀ hH hβ0 hγ0 hΔt_r.le
      hCFL_r_β hCFL_r_γ n,
    continuous_linearInterpGrid hΔt_r H,
    fun i j hij ↦ by linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hΔt_s],
    fun k ↦ ?_, fun m hm ↦ ?_⟩
  · have hk := hu_syn k
    have hi_le : (u_syn k).2.1 ≤ 1 := hk.i_le_one
    rcases inNormalizedSimplex_iff.mp hk with ⟨-, hi0, -, hsum⟩
    exact ⟨hk, ⟨hi0, hi_le⟩, hsum⟩
  · let Is_target : Fin Ns → ℝ := fun idx ↦ I_syn (idx.val + d)
    let Is_pred : Fin Ns → ℝ :=
      fun idx ↦ narOpenLoop (narStepEval net Real.tanh hin hout) I_syn idx.val
    have hmse : empiricalMSE Is_target Is_pred ≤ ε_train :=
      (combinedLoss_syntheticOnly Ir predR Is_target Is_pred) ▸ hloss
    have hres : ∀ j < Ns, |narOpenLoop (narStepEval net Real.tanh hin hout) I_syn j -
        I_syn (j + d)| ≤ Real.sqrt ((Ns : ℝ) * ε_train) := fun j hj ↦ by
      rw [abs_sub_comm]
      exact (abs_sub_le_sqrt_mul_empiricalMSE Is_target Is_pred ⟨j, hj⟩).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmse (Nat.cast_nonneg Ns)))
    exact narClosedLoop_tanh_ann_error_le net hd hin hout hres hm

private noncomputable def italyHybridLayer1 : NeuralNetwork.AffineLayer 2 10 where
  weight := Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (1 / 4 : ℝ) else 1 / 4) else 0
  bias := 0

private def italyHybridHidden : NeuralNetwork.AffineLayer 10 10 where
  weight := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0
  bias := 0

private noncomputable def italyHybridReadout : NeuralNetwork.AffineLayer 10 1 where
  weight := Matrix.of fun _ j ↦ if j = 0 then (1 / 2 : ℝ) else 0
  bias := fun _ ↦ 1 / 2

/-- **Joint Intended-Domain Non-Vacuity on Calibrated Italy Parameters**: simultaneous inhabitation
of all hypotheses and conclusions of `hybrid_socialSIR_nar_forecast_bound` at
`italyPreLockdownParams`, `t_l = 14`, `Δt_r = 1`, `Δt_s = 1 / 5`, `u₀ = (9 / 10, 1 / 20, 1 / 20)`,
`dataDrivenCoarseIncidence`, `d = 2`, `Ns = 10`, and a nonzero-weight `threeLayerNAR2` network in
the non-expansive regime `annLipConst net 1 ≤ 1 / 2`. -/
theorem italy_hybrid_pipeline_nonvacuous :
    ∃ (L₁ : NeuralNetwork.AffineLayer 2 10) (L₂ L₃ : NeuralNetwork.AffineLayer 10 10)
      (L₄ : NeuralNetwork.AffineLayer 10 1) (H : ℕ → ℝ) (ε_train : ℝ),
      let β := italyPreLockdownParams.1
      let γ := italyPreLockdownParams.2
      let u₀ : ℝ × ℝ × ℝ := (9 / 10, 1 / 20, 1 / 20)
      let net := threeLayerNAR2 L₁ L₂ L₃ L₄
      let u_syn := fineSyntheticRollout β γ 14 1 (1 / 5) u₀ H
      let I_syn := fineSyntheticInfected β γ 14 1 (1 / 5) u₀ H
      italyPreLockdownParams ∈ preLockdownParamBox ∧
      0 < β ∧ 0 < γ ∧ 1 < β / γ ∧
      (1 : ℝ) * β ≤ 1 ∧ (1 : ℝ) * γ ≤ 1 ∧ (1 / 5 : ℝ) * β ≤ 1 ∧ (1 / 5 : ℝ) * γ ≤ 1 ∧
      InNormalizedSimplex u₀.1 u₀.2.1 u₀.2.2 ∧ (∀ n : ℕ, H n ∈ Set.Icc (0 : ℝ) 1) ∧
      L₁.weight ≠ 0 ∧ L₂.weight ≠ 0 ∧ L₃.weight ≠ 0 ∧ L₄.weight ≠ 0 ∧
      net.paramCount = 261 ∧ (annLipConst net 1 : ℝ) ≤ 1 / 2 ∧ 0 ≤ ε_train ∧
      (∀ k : ℕ, InNormalizedSimplex (u_syn k).1 (u_syn k).2.1 (u_syn k).2.2 ∧
        I_syn k ∈ Set.Icc (0 : ℝ) 1 ∧ (u_syn k).1 + (u_syn k).2.1 + (u_syn k).2.2 = 1) ∧
      (∀ m ≤ 10,
        |narClosedLoop (narStepEval net Real.tanh rfl rfl) (lagWindow 2 I_syn 0) (m + 2 - 1) -
            I_syn (m + 2 - 1)| ≤
          Real.sqrt ((10 : ℝ) * ε_train) *
            ∑ j ∈ Finset.range m, narGrowthFactor (annLipConst net 1 : ℝ) ^ j) := by
  let β := italyPreLockdownParams.1
  let γ := italyPreLockdownParams.2
  let u₀ : ℝ × ℝ × ℝ := (9 / 10, 1 / 20, 1 / 20)
  let H : ℕ → ℝ := dataDrivenCoarseIncidence β γ 1 u₀ (fun _ ↦ (1 / 25 : ℝ))
  let net := threeLayerNAR2 italyHybridLayer1 italyHybridHidden italyHybridHidden italyHybridReadout
  let I_syn := fineSyntheticInfected β γ 14 1 (1 / 5) u₀ H
  let Ir : Fin 1 → ℝ := fun _ ↦ 1 / 20
  let Is_target : Fin 10 → ℝ := fun m ↦ I_syn (m.val + 2)
  let Is_pred : Fin 10 → ℝ := fun m ↦ narOpenLoop (narStepEval net Real.tanh rfl rfl) I_syn m.val
  let ε_train : ℝ := combinedLoss 0 1 Ir Ir Is_target Is_pred
  have hu₀ : InNormalizedSimplex u₀.1 u₀.2.1 u₀.2.2 := by
    rw [inNormalizedSimplex_iff]; norm_num [u₀]
  have hH : ∀ n : ℕ, H n ∈ Set.Icc (0 : ℝ) 1 := dataDrivenCoarseIncidence_mem_Icc β γ 1 u₀ _
  have hcfl := italy_spain_cfl_coarse_and_fine
  have hint := italyPreLockdownParams_interior
  have hhyb := hybrid_socialSIR_nar_forecast_bound (t_l := 14)
    italyPreLockdownParams_mem_box zero_lt_one hcfl.1 hcfl.2.1 (by norm_num) hcfl.2.2.1 hcfl.2.2.2.1
    hu₀ hH (by decide : 0 < 2) net rfl rfl Ir Ir
    (le_rfl : combinedLoss 0 1 Ir Ir Is_target Is_pred ≤ ε_train)
  refine ⟨italyHybridLayer1, italyHybridHidden, italyHybridHidden, italyHybridReadout, H, ε_train,
    italyPreLockdownParams_mem_box, hint.1, hint.2.2.1, italy_reproduction_gt_one,
    hcfl.1, hcfl.2.1, hcfl.2.2.1, hcfl.2.2.2.1, hu₀, hH, ?_, ?_, ?_, ?_,
    paramCount_threeLayerNAR2 _ _ _ _, ?_,
    combinedLoss_nonneg le_rfl zero_le_one Ir Ir Is_target Is_pred,
    hhyb.2.2.2.1, hhyb.2.2.2.2⟩
  · intro h; simpa [italyHybridLayer1] using congrFun (congrFun h 0) 0
  · intro h; simpa [italyHybridHidden] using congrFun (congrFun h 0) 0
  · intro h; simpa [italyHybridHidden] using congrFun (congrFun h 0) 0
  · intro h; simpa [italyHybridReadout] using congrFun (congrFun h 0) 0
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    let c12 : NNReal := ⟨1 / 2, by norm_num⟩
    have hL1 : affineLayerLipConst italyHybridLayer1 ≤ c12 := by
      rw [affineLayerLipConst_def]; refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_sum, Fin.sum_univ_two]
      change (‖italyHybridLayer1.weight i 0‖₊ : ℝ) + ‖italyHybridLayer1.weight i 1‖₊ ≤ 1 / 2
      by_cases hi : i = 0
      · subst hi; simp only [italyHybridLayer1, Matrix.of_apply, ↓reduceIte, Fin.isValue, h10,
          coe_nnNorm, Real.norm_eq_abs]; norm_num
      · simp [italyHybridLayer1, hi]
    have hLH : affineLayerLipConst italyHybridHidden ≤ 1 := by
      rw [affineLayerLipConst_def]; refine Finset.sup_le fun i _ ↦ ?_
      by_cases hi : i = 0
      · subst hi; rw [Finset.sum_eq_single (0 : Fin 10)]
        · simp [italyHybridHidden]
        · intro j _ hj; simp [italyHybridHidden, hj]
        · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
      · simp [italyHybridHidden, hi]
    have hLR : affineLayerLipConst italyHybridReadout ≤ c12 := by
      rw [affineLayerLipConst_def]; refine Finset.sup_le fun _ _ ↦ ?_
      rw [Finset.sum_eq_single (0 : Fin 10)]
      · rw [← NNReal.coe_le_coe]
        simp only [italyHybridReadout, Matrix.of_apply, ↓reduceIte, coe_nnNorm, Real.norm_eq_abs]
        change |(1 / 2 : ℝ)| ≤ 1 / 2; norm_num
      · intro j _ hj; simp [italyHybridReadout, hj]
      · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
    have htot : annLipConst net 1 ≤ c12 := by
      simp only [net, annLipConst_def, threeLayerNAR2_def, chainLipConst_cons,
        chainLipConst_single, one_mul]
      calc
        affineLayerLipConst italyHybridReadout * affineLayerLipConst italyHybridHidden *
            affineLayerLipConst italyHybridHidden * affineLayerLipConst italyHybridLayer1
            ≤ c12 * 1 * 1 * c12 := by gcongr
        _ ≤ c12 := by
          rw [← NNReal.coe_le_coe]; push_cast
          change (1 / 2 : ℝ) * 1 * 1 * (1 / 2) ≤ 1 / 2; norm_num
    exact NNReal.coe_le_coe.mpr htot

end HybridPipeline

end Papers.arxiv_2502_21033
