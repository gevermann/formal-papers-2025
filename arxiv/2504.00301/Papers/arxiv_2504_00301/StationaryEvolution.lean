module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301v2,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2504_00301.CarTrajectories
public import Papers.arxiv_2504_00301.ContractionMap

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential Convergence, Eternal Stationary Evolutions, and Finite-Time Stationarity

This module establishes the car-trajectory convergence and eternal stationary evolution results of
`arXiv:2504.00301v2` under standard Lean axioms (liquid bin stationarity and exponential
convergence appear in `BinConvergence.lean`):
1. Uniform exponential convergence & dynamic recurrence graph
   (`abs_shiftedCarTraj_sub_stationaryTraj_le`, `shiftedCarTrajDiffBCF`,
   `norm_shiftedCarTrajDiffBCF_le`, `existsUnique_stationaryTraj_and_exp_convergence`,
   `carStepGraph`, `trajInv_shiftedCarTraj_loc_eq_stepMap`).
2. Canonical eternal stationary evolutions on $\mathbb{R}$ (`stationaryPeriod`,
   `canonicalStationaryCarEvol`, `carDyn_canonicalStationaryCarEvol`, `canonicalStationaryBinEvol`,
   `binDyn_canonicalStationaryBinEvol`, `isStationaryBinConfig_canonicalStationaryBinEvol`,
   `isStationaryBinEvolution_canonicalStationaryBinEvol`), together with arbitrary-trajectory
   canonical stationary configurations (`canonicalStationaryCarConfigOf`,
   `carTraj_canonicalStationaryCarConfigOf`,
   `canonicalStationaryCarConfigOf_eq_canonicalStationaryCarEvol`, `IsStationaryCarConfigFor`,
   `isStationaryCarConfigFor_canonicalStationaryCarEvol`,
   `isStationaryCarConfigFor_iff_of_isStationaryTrajectory`,
   `IsStationaryCarConfigFor.isStationaryCarConfig`).
3. Finite-time stationarity & completeness conjecture
   (`shiftedCarTraj_eq_stationaryTraj_of_carPassTime_le`,
   `shiftedCarTraj_succ_succ_eq_stationaryTraj_of_clear`,
   `exists_forall_ge_shiftedCarTraj_eq_stationaryTraj_of_complete`,
   `FiniteTimeStationaryOnlyCompleteConjecture`).

## Source correspondence

- `main.tex` (`arXiv:2504.00301v2`):
  - `\label{theorem:mainstatio}` (lines 210–213),
  - `\label{def:stationarytrajectory}`, `\label{def:stationaryconfiguration}`
    (lines 552–689),
  - `\label{theorem:convergenceOfDynamics}`,
    `\label{eq:convergenceOfDyn1}` (lines 821–855, 960–986),
  - `\label{rem:finitetime}` (lines 1055–1059),
  - `\label{rem:speedz1}` (lines 1074, 1110–1113).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function Set Topology
open scoped ENNReal NNReal

private lemma cum_last_eq_sum {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    w.cum ⟨N - 1, by omega⟩ = ∑ j : Fin N, w.rate j := by
  rw [← w.pref_succ_eq_cum ⟨N - 1, by omega⟩]; exact w.pref_of_le (by dsimp; omega)

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
    linarith [neg_le_abs (a - b)]
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
    linarith [le_abs_self (a - b)]
  · rw [max_eq_left ha, max_eq_left hb]

private lemma abs_min_sub_min_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_le]
    exact ⟨by linarith [neg_le_abs (a - b)], by linarith [abs_nonneg (a - b)]⟩
  · rw [min_eq_right ha, min_eq_left hb, abs_le]
    exact ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
  · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _

/-! ### 1. Exponential convergence of shifted car trajectories and dynamic recurrence graph -/

section CarExponentialConvergence

/-- Uniform pointwise exponential convergence of shifted car trajectories: whenever
$y_{k_0}(0) = 0$, every $k \in \mathbb{N}$ and $t \ge 0$ satisfy
$|\bar{y}_{k_0 + k}(t) - \widetilde{y}_\infty(t)| \le \kappa (1 - q_1/q_N)^k$. -/
theorem abs_shiftedCarTraj_sub_stationaryTraj_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) {k₀ : ℤ} (hk₀ : y₀.pos k₀ = 0) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |shiftedCarTraj w hN y₀ (k₀ + k) t - stationaryTraj w hN t| ≤
      contractionConst w hN * (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) ^ k := by
  obtain ⟨hlo, hhi⟩ := lowerTrajSeq_le_and_shiftedCarTraj_le_upperTrajSeq w hN y₀ hk₀ k ht
  have hst := isStationaryTrajectory_stationaryTraj w hN
  exact (abs_le.mpr ⟨by linarith [le_upperTrajSeq_of_isStationaryTrajectory hst k ht],
    by linarith [lowerTrajSeq_le_of_isStationaryTrajectory hst k ht]⟩).trans
    (upperTrajSeq_sub_lowerTrajSeq_le w hN k ht)

/-- Integer-index uniform exponential convergence of shifted car trajectories for $k_0 \le k$ when
$y_{k_0}(0) = 0$. -/
theorem abs_shiftedCarTraj_sub_stationaryTraj_le_of_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) {k₀ k : ℤ} (hk₀ : y₀.pos k₀ = 0) (hk : k₀ ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    |shiftedCarTraj w hN y₀ k t - stationaryTraj w hN t| ≤
      contractionConst w hN *
        (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) ^ (k - k₀).toNat := by
  have heq : k₀ + ((k - k₀).toNat : ℤ) = k := by omega
  have h := abs_shiftedCarTraj_sub_stationaryTraj_le w hN y₀ hk₀ (k - k₀).toNat ht
  rwa [heq] at h

private lemma abs_rampStep_sub_rampStep_le' {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (s₀ s₁ : Fin N → ℝ) (t : ℝ) :
    |rampStep w hN s₀ t - rampStep w hN s₁ t| ≤ 2 * w.cum ⟨N - 1, by omega⟩ * ‖s₁ - s₀‖ := by
  rw [rampStep_def, rampStep_def, ← Finset.sum_sub_distrib, cum_last_eq_sum w hN]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun j ↦ w.rate j * (2 * ‖s₁ - s₀‖)) fun j _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul]; ring))
  rw [← mul_sub, abs_mul, abs_of_pos (w.rate_pos j)]
  refine mul_le_mul_of_nonneg_left ((abs_max_zero_sub_le _ _).trans ?_) (w.rate_pos j).le
  rw [show (t - s₀ j + s₀ ⟨0, hN⟩) - (t - s₁ j + s₁ ⟨0, hN⟩) =
      (s₁ - s₀) j - (s₁ - s₀) ⟨0, hN⟩ by simp only [Pi.sub_apply]; ring]
  have hn : ∀ i : Fin N, |(s₁ - s₀) i| ≤ ‖s₁ - s₀‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (s₁ - s₀) i
  exact (abs_sub _ _).trans (by linarith [hn j, hn ⟨0, hN⟩])

private lemma abs_shiftedCarTraj_sub_stationaryTraj_bdd {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) (k : ℤ) (t : Ici (0 : ℝ)) :
    ‖shiftedCarTraj w hN y₀ k t.1 - stationaryTraj w hN t.1‖ ≤
      y₀.pos k + 2 * w.cum ⟨N - 1, by omega⟩ *
        ‖(fun j ↦ stationaryInv w hN (w.loc j)) -
          (fun j ↦ shiftedCarPassTime w hN y₀ (k - 1) (w.loc j))‖ := by
  rw [Real.norm_eq_abs, shiftedCarTraj_eq_pos_add_rampStep w hN y₀ k t.2,
    stationaryTraj_eq_rampStep w hN t.2, add_sub_assoc]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (y₀.pos_nonneg k)]
  linarith [abs_rampStep_sub_rampStep_le' w hN
    (fun j ↦ shiftedCarPassTime w hN y₀ (k - 1) (w.loc j))
    (fun j ↦ stationaryInv w hN (w.loc j)) t.1]

/-- Bounded continuous difference $t \mapsto \bar{y}_k(t) - \widetilde{y}_\infty(t)$ on
$[0, \infty)$ as a `BoundedContinuousFunction (Ici (0 : ℝ)) ℝ`. -/
noncomputable def shiftedCarTrajDiffBCF {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Ici (0 : ℝ) ↦ shiftedCarTraj w hN y₀ k t.1 - stationaryTraj w hN t.1)
    (((continuous_shiftedCarTraj w hN y₀ k).sub (continuous_stationaryTraj w hN)).comp
      continuous_subtype_val)
    (y₀.pos k + 2 * w.cum ⟨N - 1, by omega⟩ *
      ‖(fun j ↦ stationaryInv w hN (w.loc j)) -
        (fun j ↦ shiftedCarPassTime w hN y₀ (k - 1) (w.loc j))‖)
    (abs_shiftedCarTraj_sub_stationaryTraj_bdd w hN y₀ k)

/-- Pointwise evaluation of `shiftedCarTrajDiffBCF w hN y₀ k`. -/
@[simp]
theorem shiftedCarTrajDiffBCF_apply {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) (t : Ici (0 : ℝ)) :
    shiftedCarTrajDiffBCF w hN y₀ k t = shiftedCarTraj w hN y₀ k t.1 - stationaryTraj w hN t.1 := by
  unfold shiftedCarTrajDiffBCF
  exact congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _) t

/-- Sup-norm exponential convergence bound
$\|\bar{y}_{k_0 + k} - \widetilde{y}_\infty\|_\infty \le \kappa (1 - q_1/q_N)^k$ on $[0, \infty)$
whenever $y_{k_0}(0) = 0$. -/
theorem norm_shiftedCarTrajDiffBCF_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    {k₀ : ℤ} (hk₀ : y₀.pos k₀ = 0) (k : ℕ) :
    ‖shiftedCarTrajDiffBCF w hN y₀ (k₀ + k)‖ ≤
      contractionConst w hN * (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) ^ k := by
  refine (BoundedContinuousFunction.norm_le (mul_nonneg (contractionConst_pos w hN).le
    (pow_nonneg (w.contractionFactor_nonneg hN) k))).mpr fun t ↦ ?_
  rw [shiftedCarTrajDiffBCF_apply, Real.norm_eq_abs]
  exact abs_shiftedCarTraj_sub_stationaryTraj_le w hN y₀ hk₀ k t.2

/-- Integer-index sup-norm exponential convergence bound on $[0, \infty)$ for $k_0 \le k$ when
$y_{k_0}(0) = 0$. -/
theorem norm_shiftedCarTrajDiffBCF_le_of_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) {k₀ k : ℤ} (hk₀ : y₀.pos k₀ = 0) (hk : k₀ ≤ k) :
    ‖shiftedCarTrajDiffBCF w hN y₀ k‖ ≤
      contractionConst w hN *
        (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) ^ (k - k₀).toNat := by
  have heq : k₀ + ((k - k₀).toNat : ℤ) = k := by omega
  have h := norm_shiftedCarTrajDiffBCF_le w hN y₀ hk₀ (k - k₀).toNat
  rwa [heq] at h

/-- Existence and uniqueness of the stationary trajectory $\widetilde{y}_\infty$, together with
uniform exponential sup-norm convergence of $\bar{y}_{k_0 + k}$ to $\widetilde{y}_\infty$ at rate
$1 - q_1 / q_N \in [0, 1)$. -/
theorem existsUnique_stationaryTraj_and_exp_convergence {N : ℕ} (w : ParamSpace N)
    (hN : 0 < N) :
    (∃! y_inf : ℝ → ℝ, (∀ t < 0, y_inf t = 0) ∧ IsStationaryTrajectory w hN y_inf) ∧
      ∃ κ > 0, (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) ∈ Ico (0 : ℝ) 1 ∧
        ∀ (y₀ : CarConfig) (k₀ : ℤ), y₀.pos k₀ = 0 → ∀ (k : ℕ),
          ‖shiftedCarTrajDiffBCF w hN y₀ (k₀ + k)‖ ≤
            κ * (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) ^ k :=
  ⟨existsUnique_isStationaryTrajectory w hN, contractionConst w hN, contractionConst_pos w hN,
    ⟨w.contractionFactor_nonneg hN, w.contractionFactor_lt_one hN⟩,
    fun y₀ _ hk₀ k ↦ norm_shiftedCarTrajDiffBCF_le w hN y₀ hk₀ k⟩

/-- Dynamic downward closed graph $G_{k_0 + m}$ along the shifted car trajectories starting at
$y_{k_0}(0) = 0$ (totalized to $\perp$ at $m = 0$). -/
noncomputable def carStepGraph {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k₀ : ℤ) (hk₀ : y₀.pos k₀ = 0) : ℕ → DCGraph N
  | 0 => ⊥
  | m + 1 => recurrenceGraph (isRecurrenceR_shiftedCarTraj w hN y₀ hk₀) m

/-- Value of `carStepGraph` at index $0$. -/
@[simp]
theorem carStepGraph_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k₀ : ℤ)
    (hk₀ : y₀.pos k₀ = 0) : carStepGraph w hN y₀ k₀ hk₀ 0 = ⊥ := by unfold carStepGraph; rfl

/-- Value of `carStepGraph` at successor index $m + 1$. -/
@[simp]
theorem carStepGraph_succ {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k₀ : ℤ)
    (hk₀ : y₀.pos k₀ = 0) (m : ℕ) :
    carStepGraph w hN y₀ k₀ hk₀ (m + 1) =
      recurrenceGraph (isRecurrenceR_shiftedCarTraj w hN y₀ hk₀) m := by
  unfold carStepGraph; rfl

/-- Directed adjacency in `carStepGraph w hN y₀ k₀ hk₀ (m + 1)` is characterized by
$\bar{t}_{k_0 + m + 1}(a_i) - \bar{t}_{k_0 + m}(a_j) + \bar{t}_{k_0 + m}(a_1) > 0$ for $i < j$. -/
theorem adj_carStepGraph_succ {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k₀ : ℤ)
    (hk₀ : y₀.pos k₀ = 0) (m : ℕ) (i j : Fin N) :
    (carStepGraph w hN y₀ k₀ hk₀ (m + 1)).adj i j ↔
      i < j ∧
        0 < trajInv (shiftedCarTraj w hN y₀ (k₀ + (m + 1))) (w.loc i) -
          trajInv (shiftedCarTraj w hN y₀ (k₀ + m)) (w.loc j) +
          trajInv (shiftedCarTraj w hN y₀ (k₀ + m)) (w.loc ⟨0, hN⟩) := by
  rw [carStepGraph_succ, adj_recurrenceGraph]; rfl

/-- Dynamic recurrence graph step equation
$\bar{t}_{k_0 + m + 1}(a_i) = T(G_{k_0 + m + 1})((\bar{t}_{k_0 + m}(a_j))_j)(i)$ for all
$m \in \mathbb{N}$ and $i \in \mathrm{Fin}\,N$ whenever $y_{k_0}(0) = 0$. -/
theorem trajInv_shiftedCarTraj_loc_eq_stepMap {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) (k₀ : ℤ) (hk₀ : y₀.pos k₀ = 0) (m : ℕ) (i : Fin N) :
    trajInv (shiftedCarTraj w hN y₀ (k₀ + (m + 1))) (w.loc i) =
      stepMap w hN (carStepGraph w hN y₀ k₀ hk₀ (m + 1))
        (fun j ↦ trajInv (shiftedCarTraj w hN y₀ (k₀ + m)) (w.loc j)) i :=
  (isRecurrenceR_shiftedCarTraj w hN y₀ hk₀).trajInv_loc_eq_stepMap
    (fun _ hx ↦ lowerSpeedAtPos_le_rightDeriv_trajInv_shiftedCarTraj w hN y₀
      (by simpa using hk₀) hx) m i

/-- Exponential convergence of passage times $\bar{t}_{k_0 + m}(x)$ to $\widetilde{t}_\infty(x)$
for $x \ge 0$ whenever $y_{k_0}(0) = 0$. -/
theorem trajInv_shiftedCarTraj_sub_stationaryInv_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) {k₀ : ℤ} (hk₀ : y₀.pos k₀ = 0) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |trajInv (shiftedCarTraj w hN y₀ (k₀ + m)) x - stationaryInv w hN x| ≤
      (contractionConst w hN / w.cum ⟨0, hN⟩) *
        (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) ^ m := by
  have hy := isRecurrenceR_shiftedCarTraj w hN y₀ hk₀
  let t_inf := stationaryInv w hN x; have ht_inf : 0 ≤ t_inf := stationaryInv_nonneg w hN x
  have hge := hy.abs_sub_ge m ht_inf (trajInv_nonneg (hy.isCarTrajectory m) x)
  rw [apply_trajInv (hy.isCarTrajectory m) hx] at hge
  have hle : |x - shiftedCarTraj w hN y₀ (k₀ + m) t_inf| ≤
      contractionConst w hN * (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) ^ m := by
    rw [← stationaryTraj_stationaryInv w hN hx, abs_sub_comm]
    exact abs_shiftedCarTraj_sub_stationaryTraj_le w hN y₀ hk₀ m ht_inf
  rw [div_mul_eq_mul_div, le_div_iff₀ (w.cum_pos ⟨0, hN⟩), mul_comm]
  exact hge.trans (by simpa [abs_sub_comm] using hle)

/-- Limit of passage times $\bar{t}_{k_0 + m}(x) \to \widetilde{t}_\infty(x)$ as $m \to \infty$
for $x \ge 0$ whenever $y_{k_0}(0) = 0$. -/
theorem tendsto_trajInv_shiftedCarTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) {k₀ : ℤ} (hk₀ : y₀.pos k₀ = 0) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun m : ℕ ↦ trajInv (shiftedCarTraj w hN y₀ (k₀ + m)) x) atTop
      (𝓝 (stationaryInv w hN x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun m : ℕ ↦ (contractionConst w hN / w.cum ⟨0, hN⟩) *
      (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) ^ m) (fun _ ↦ norm_nonneg _)
    (fun m ↦ by
      rw [Real.norm_eq_abs]; exact trajInv_shiftedCarTraj_sub_stationaryInv_le w hN y₀ hk₀ m hx)
    (by simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (w.contractionFactor_nonneg hN) (w.contractionFactor_lt_one hN)).const_mul _)

end CarExponentialConvergence

/-! ### 2. Canonical eternal stationary car and bin evolutions -/

section CanonicalStationaryEvolutions

/-- Stationary cycle period $T = \widetilde{t}_\infty(a_1)$, equal to the reciprocal of the front
speed and the time between consecutive departures in the stationary regime. -/
noncomputable def stationaryPeriod {N : ℕ} (w : ParamSpace N) (hN : 0 < N) : ℝ :=
  stationaryInv w hN (w.loc ⟨0, hN⟩)

/-- Definitional formula for `stationaryPeriod`. -/
theorem stationaryPeriod_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    stationaryPeriod w hN = stationaryInv w hN (w.loc ⟨0, hN⟩) := by unfold stationaryPeriod; rfl

/-- Strict positivity $0 < T$ of the stationary cycle period. -/
theorem stationaryPeriod_pos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    0 < stationaryPeriod w hN := stationaryInv_pos w hN (w.loc_pos ⟨0, hN⟩)

/-- Scaling homogeneity of `stationaryPeriod` under `ParamSpace.scaleLoc`. -/
theorem stationaryPeriod_scaleLoc {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (c : ℝ) (hc : 0 < c) :
    stationaryPeriod (w.scaleLoc c hc) hN = c * stationaryPeriod w hN := by
  rw [stationaryPeriod_def, stationaryPeriod_def, ParamSpace.scaleLoc_loc, Pi.smul_apply,
    smul_eq_mul, stationaryInv_scaleLoc]

/-- Clamping identity $\widetilde{y}_\infty(\max(u, 0)) = \widetilde{y}_\infty(u)$ for all
$u \in \mathbb{R}$. -/
theorem stationaryTraj_max_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (u : ℝ) :
    stationaryTraj w hN (max u 0) = stationaryTraj w hN u := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, stationaryTraj_zero, stationaryTraj_of_nonpos w hN hu]
  · rw [max_eq_left hu]

private lemma isCarConfig_canonicalStationaryCar {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (t : ℝ) :
    IsCarConfig (fun k : ℤ ↦
      ENNReal.ofReal (stationaryTraj w hN (max (t - k * stationaryPeriod w hN) 0))) := by
  let T := stationaryPeriod w hN; have hT := stationaryPeriod_pos w hN
  have hf_lt : ((Int.ceil (t / T) - 1 : ℤ) : ℝ) < t / T := by
    push_cast; linarith [Int.ceil_lt_add_one (t / T)]
  rw [isCarConfig_iff]
  refine ⟨Int.ceil (t / T) - 1, fun k hk ↦ ?_, ?_, fun k hk ↦ ?_, ?_⟩
  · have := (div_le_iff₀ hT).mp ((Int.le_ceil (t / T)).trans (Int.cast_le.mpr (by omega : _ ≤ k)))
    rw [stationaryTraj_max_zero, stationaryTraj_of_nonpos w hN (by linarith), ENNReal.ofReal_zero]
  · have := (lt_div_iff₀ hT).mp hf_lt; rw [stationaryTraj_max_zero]
    exact ENNReal.ofReal_pos.mpr (stationaryTraj_pos w hN (by linarith))
  · have hkf : (k : ℝ) ≤ ((Int.ceil (t / T) - 1 : ℤ) : ℝ) := Int.cast_le.mpr hk
    have harg_k : 0 < t - (k : ℝ) * T := by have := (lt_div_iff₀ hT).mp hf_lt; nlinarith
    have harg_lt : t - (k : ℝ) * T < t - ((k - 1 : ℤ) : ℝ) * T := by push_cast; linarith
    rw [stationaryTraj_max_zero, stationaryTraj_max_zero]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (stationaryTraj_nonneg w hN _)).mpr
      (strictMonoOn_stationaryTraj w hN harg_k.le (harg_k.le.trans harg_lt.le) harg_lt)
  · refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun r ↦ ?_
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (tendsto_atTop.mp (isCarTrajectory_stationaryTraj w hN).tendsto_atTop ((r : ℝ) + 1))
    refine eventually_atBot.mpr ⟨Int.floor ((t - max M 0) / T), fun k hk ↦ ?_⟩
    have hk_le := (le_div_iff₀ hT).mp ((Int.cast_le.mpr hk).trans (Int.floor_le _))
    have hlt : (r : ℝ) < stationaryTraj w hN (t - (k : ℝ) * T) := by
      linarith [hM (t - (k : ℝ) * T) (by linarith [le_max_left M 0])]
    rw [stationaryTraj_max_zero, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff ((NNReal.coe_nonneg r).trans_lt hlt)).mpr hlt

/-- Canonical eternal stationary car evolution $t \mapsto y_\infty^{\mathrm{can}}(t)$ defined for
all $t \in \mathbb{R}$, with car $k$ at position
$\widetilde{y}_\infty(\max(t - k T, 0))$. -/
noncomputable def canonicalStationaryCarEvol {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (t : ℝ) : CarConfig :=
  ⟨fun k : ℤ ↦ ENNReal.ofReal (stationaryTraj w hN (max (t - k * stationaryPeriod w hN) 0)),
    isCarConfig_canonicalStationaryCar w hN t⟩

/-- Real position of car $k$ in `canonicalStationaryCarEvol w hN t` in $\max$ form. -/
theorem canonicalStationaryCarEvol_pos_apply_max {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ)
    (k : ℤ) :
    (canonicalStationaryCarEvol w hN t).pos k =
      stationaryTraj w hN (max (t - k * stationaryPeriod w hN) 0) := by
  rw [CarConfig.pos_def]; exact ENNReal.toReal_ofReal (stationaryTraj_nonneg w hN _)

/-- Real position of car $k$ in `canonicalStationaryCarEvol w hN t`. -/
@[simp]
theorem canonicalStationaryCarEvol_pos_apply {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ)
    (k : ℤ) :
    (canonicalStationaryCarEvol w hN t).pos k =
      stationaryTraj w hN (t - k * stationaryPeriod w hN) := by
  rw [canonicalStationaryCarEvol_pos_apply_max, stationaryTraj_max_zero]

/-- Front car index of `canonicalStationaryCarEvol w hN t`. -/
@[simp]
theorem canonicalStationaryCarEvol_front {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) :
    (canonicalStationaryCarEvol w hN t).front = Int.ceil (t / stationaryPeriod w hN) - 1 := by
  let T := stationaryPeriod w hN; have hT := stationaryPeriod_pos w hN
  refine le_antisymm ?_ ?_
  · rw [← not_lt]; intro hgt
    change Int.ceil (t / T) - 1 < (canonicalStationaryCarEvol w hN t).front at hgt
    have hpos := ((canonicalStationaryCarEvol w hN t).pos_pos_iff_le_front _).mpr le_rfl
    have hceil : Int.ceil (t / T) ≤ (canonicalStationaryCarEvol w hN t).front := by omega
    have := (div_le_iff₀ hT).mp ((Int.le_ceil (t / T)).trans (Int.cast_le.mpr hceil))
    rw [canonicalStationaryCarEvol_pos_apply, stationaryTraj_of_nonpos w hN (by linarith)] at hpos
    linarith
  · rw [← (canonicalStationaryCarEvol w hN t).pos_pos_iff_le_front,
      canonicalStationaryCarEvol_pos_apply]
    have : ((Int.ceil (t / T) - 1 : ℤ) : ℝ) * T < t :=
      (lt_div_iff₀ hT).mp (by push_cast; linarith [Int.ceil_lt_add_one (t / T)])
    exact stationaryTraj_pos w hN (by linarith)

/-- At $t = 0$, every car $k \ge 0$ in `canonicalStationaryCarEvol w hN 0` sits at $0$. -/
theorem canonicalStationaryCarEvol_zero_pos_of_nonneg {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {k : ℤ} (hk : 0 ≤ k) : (canonicalStationaryCarEvol w hN 0).pos k = 0 := by
  rw [canonicalStationaryCarEvol_pos_apply, stationaryTraj_of_nonpos w hN]
  have : (0 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [(stationaryPeriod_pos w hN).le]

/-- At $t = 0$, car $-m$ ($m \in \mathbb{N}$) in `canonicalStationaryCarEvol w hN 0` sits at
$\widetilde{y}_\infty(m T)$. -/
theorem canonicalStationaryCarEvol_zero_pos_neg {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (m : ℕ) :
    (canonicalStationaryCarEvol w hN 0).pos (-(m : ℤ)) =
      stationaryTraj w hN (m * stationaryPeriod w hN) := by
  rw [canonicalStationaryCarEvol_pos_apply]; push_cast; ring_nf

private lemma max_sub_add_max_sub_eq {u₀ s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) :
    max (max u₀ 0 - c) 0 + max (s - max (c - u₀) 0) 0 = max (max (u₀ + s) 0 - c) 0 := by
  rcases le_total u₀ 0 with _ | _ <;> · simp only [max_def]; split_ifs <;> linarith

private lemma stationaryTraj_eq_sum_of_inv_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {u : ℝ}
    (hu : stationaryInv w hN (w.loc ⟨N - 1, by omega⟩) ≤ u) :
    stationaryTraj w hN u =
      ∑ j : Fin N, w.rate j * (u - stationaryInv w hN (w.loc j) + stationaryPeriod w hN) := by
  rw [stationaryTraj_eq_rampStep w hN ((stationaryInv_nonneg w hN _).trans hu), rampStep_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hτj : stationaryInv w hN (w.loc j) ≤ stationaryInv w hN (w.loc ⟨N - 1, by omega⟩) :=
    monotone_stationaryInv w hN
      (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt)))
  rw [← stationaryPeriod_def w hN, max_eq_left (by linarith [stationaryPeriod_pos w hN])]

private lemma carPassTime_eq_max_inv_sub {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {y₀ : CarConfig} {k : ℤ} {u : ℝ} (hpos : y₀.pos k = stationaryTraj w hN u)
    (htraj : ∀ s : ℝ, 0 ≤ s → carTraj w hN y₀ k s = stationaryTraj w hN (u + s)) (j : Fin N) :
    carPassTime w hN y₀ k (w.loc j) = max (stationaryInv w hN (w.loc j) - u) 0 := by
  let τj := stationaryInv w hN (w.loc j); have hτj := stationaryInv_pos w hN (w.loc_pos j)
  rcases le_total τj u with hτu | huτ
  · rw [max_eq_right (by linarith)]
    refine le_antisymm ?_ (carPassTime_nonneg w hN y₀ k _)
    rw [carPassTime_loc_le_iff w hN y₀ k j le_rfl, carTraj_zero, hpos,
      ← stationaryTraj_stationaryInv w hN (w.loc_pos j).le]
    exact (strictMonoOn_stationaryTraj w hN).monotoneOn hτj.le (hτj.le.trans hτu) hτu
  · rw [max_eq_left (sub_nonneg.mpr huτ), carPassTime_loc_eq_sInf]
    have hset : {s : ℝ | 0 ≤ s ∧ w.loc j ≤ carTraj w hN y₀ k s} = Ici (τj - u) := by
      ext s; simp only [mem_ofPred_eq, mem_Ici]
      refine ⟨fun ⟨hs, hloc⟩ ↦ ?_, fun hle ↦ ⟨(sub_nonneg.mpr huτ).trans hle, ?_⟩⟩
      · have hs' : stationaryTraj w hN τj ≤ stationaryTraj w hN (u + s) := by
          rw [stationaryTraj_stationaryInv w hN (w.loc_pos j).le, ← htraj s hs]; exact hloc
        have hus : 0 < u + s := by
          by_contra! hnp; rw [stationaryTraj_of_nonpos w hN hnp] at hs'
          linarith [stationaryTraj_pos w hN hτj]
        linarith [((strictMonoOn_stationaryTraj w hN).le_iff_le hτj.le hus.le).mp hs']
      · rw [htraj s ((sub_nonneg.mpr huτ).trans hle),
          ← stationaryTraj_stationaryInv w hN (w.loc_pos j).le]
        exact (strictMonoOn_stationaryTraj w hN).monotoneOn hτj.le
          (hτj.le.trans (by linarith)) (by linarith)
    rw [hset, csInf_Ici]

private lemma canonicalStationaryCarEvol_carTraj_and_passTime {N : ℕ} (w : ParamSpace N)
    (hN : 0 < N) (t : ℝ) (k : ℤ) :
    (∀ s : ℝ, 0 ≤ s →
      carTraj w hN (canonicalStationaryCarEvol w hN t) k s =
        stationaryTraj w hN (t + s - k * stationaryPeriod w hN)) ∧
    (∀ j : Fin N,
      carPassTime w hN (canonicalStationaryCarEvol w hN t) k (w.loc j) =
        max (stationaryInv w hN (w.loc j) - (t - k * stationaryPeriod w hN)) 0) := by
  let yₜ := canonicalStationaryCarEvol w hN t; let T := stationaryPeriod w hN
  let iN : Fin N := ⟨N - 1, by omega⟩; let A_N := stationaryInv w hN (w.loc iN)
  let K₀ : ℤ := Int.floor ((t - A_N) / T) - 1; have hT := stationaryPeriod_pos w hN
  have hτj_le : ∀ j : Fin N, stationaryInv w hN (w.loc j) ≤ A_N := fun j ↦
    monotone_stationaryInv w hN (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))
  have hK₀_base : ∀ m : ℤ, m ≤ K₀ → ∀ s : ℝ, 0 ≤ s →
      carTraj w hN yₜ m s = stationaryTraj w hN (t + s - m * T) := fun m hm s hs ↦ by
    have hm1 : (m : ℝ) + 1 ≤ (Int.floor ((t - A_N) / T) : ℝ) := by
      exact_mod_cast (by dsimp [K₀] at hm; omega : m + 1 ≤ Int.floor ((t - A_N) / T))
    have hAN_le_m : A_N ≤ t - m * T := by
      have := (le_div_iff₀ hT).mp (hm1.trans (Int.floor_le _)); linarith
    have hp_pred : ∀ j : Fin N, carPassTime w hN yₜ (m - 1) (w.loc j) = 0 := fun j ↦ by
      refine le_antisymm ?_ (carPassTime_nonneg w hN yₜ (m - 1) _)
      rw [carPassTime_loc_le_iff w hN yₜ (m - 1) j le_rfl, carTraj_zero]
      change w.loc j ≤ (canonicalStationaryCarEvol w hN t).pos (m - 1)
      rw [canonicalStationaryCarEvol_pos_apply,
        ← stationaryTraj_stationaryInv w hN (w.loc_pos j).le]
      have harg : A_N ≤ t - ((m - 1 : ℤ) : ℝ) * stationaryPeriod w hN := by
        push_cast; change A_N ≤ t - ((m : ℝ) - 1) * T; linarith
      exact (strictMonoOn_stationaryTraj w hN).monotoneOn (stationaryInv_nonneg w hN _)
        ((stationaryInv_nonneg w hN _).trans harg)
        (by push_cast; change _ ≤ t - ((m : ℝ) - 1) * T; linarith [hτj_le j])
    rw [carTraj_eq_pos_add_sum w hN yₜ m hs, canonicalStationaryCarEvol_pos_apply,
      stationaryTraj_eq_sum_of_inv_le w hN hAN_le_m,
      stationaryTraj_eq_sum_of_inv_le w hN (by linarith)]
    simp only [hp_pred, sub_zero, max_eq_left hs]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hind : ∀ (d : ℕ) (s : ℝ), 0 ≤ s →
      carTraj w hN yₜ (K₀ + (d : ℤ)) s =
        stationaryTraj w hN (t + s - ((K₀ + (d : ℤ) : ℤ) : ℝ) * T) := fun d ↦ by
    induction d with
    | zero => simpa using hK₀_base K₀ le_rfl
    | succ d ih =>
      intro s hs; let k' : ℤ := K₀ + (d : ℤ); let u₀ := t - ((k' + 1 : ℤ) : ℝ) * T
      have hp_k' : ∀ j : Fin N, carPassTime w hN yₜ k' (w.loc j) =
          max (stationaryInv w hN (w.loc j) - (t - (k' : ℝ) * T)) 0 := fun j ↦
        carPassTime_eq_max_inv_sub w hN (canonicalStationaryCarEvol_pos_apply w hN t k')
          (fun r hr ↦ by rw [ih r hr]; congr 1; dsimp [k', T]; push_cast; ring) j
      rw [show K₀ + ((d + 1 : ℕ) : ℤ) = k' + 1 by dsimp [k']; omega,
        carTraj_eq_pos_add_sum w hN yₜ (k' + 1) hs, canonicalStationaryCarEvol_pos_apply,
        show t - ((k' + 1 : ℤ) : ℝ) * T = u₀ from rfl,
        show t + s - ((k' + 1 : ℤ) : ℝ) * T = u₀ + s by dsimp [u₀]; ring,
        ← stationaryTraj_max_zero w hN u₀, ← stationaryTraj_max_zero w hN (u₀ + s),
        stationaryTraj_eq_rampStep w hN (le_max_right _ _),
        stationaryTraj_eq_rampStep w hN (le_max_right _ _),
        rampStep_def, rampStep_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_sub_cancel_right, hp_k' j, ← stationaryPeriod_def w hN, ← mul_add,
        show t - (k' : ℝ) * T = u₀ + T by dsimp [u₀]; push_cast; ring]
      congr 1; let c := stationaryInv w hN (w.loc j) - T
      have hc : 0 ≤ c := sub_nonneg.mpr
        (monotone_stationaryInv w hN (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))))
      rw [show max u₀ 0 - stationaryInv w hN (w.loc j) + T = max u₀ 0 - c by dsimp [c]; ring,
        show stationaryInv w hN (w.loc j) - (u₀ + T) = c - u₀ by dsimp [c]; ring,
        show max (u₀ + s) 0 - stationaryInv w hN (w.loc j) + T = max (u₀ + s) 0 - c by
          dsimp [c]; ring]
      exact max_sub_add_max_sub_eq hs hc
  have htraj : ∀ s : ℝ, 0 ≤ s → carTraj w hN yₜ k s = stationaryTraj w hN (t + s - k * T) := by
    rcases le_or_gt k K₀ with hk | hk
    · exact hK₀_base k hk
    · obtain ⟨d, _⟩ := Int.le.dest hk.le; simpa [show K₀ + (d : ℤ) = k by omega] using hind d
  refine ⟨htraj, carPassTime_eq_max_inv_sub w hN (canonicalStationaryCarEvol_pos_apply w hN t k)
    (fun s hs ↦ by rw [htraj s hs]; congr 1; dsimp [T]; ring)⟩

/-- Semigroup flow property of the canonical eternal stationary car evolution:
$\Psi(s, y_\infty^{\mathrm{can}}(t)) = y_\infty^{\mathrm{can}}(t + s)$ for all $t \in \mathbb{R}$
and $s \ge 0$. -/
theorem carDyn_canonicalStationaryCarEvol {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    carDyn w hN s hs (canonicalStationaryCarEvol w hN t) =
      canonicalStationaryCarEvol w hN (t + s) :=
  CarConfig.ext_pos fun k ↦ by
    rw [← carTraj_of_nonneg w hN _ k hs,
      (canonicalStationaryCarEvol_carTraj_and_passTime w hN t k).1 s hs,
      canonicalStationaryCarEvol_pos_apply]

/-- Departure time of car $k$ from `canonicalStationaryCarEvol w hN t`:
$T_k = \max(k T - t, 0)$. -/
theorem carDepartTime_canonicalStationaryCarEvol {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ)
    (k : ℤ) :
    carDepartTime w hN (canonicalStationaryCarEvol w hN t) k =
      max (k * stationaryPeriod w hN - t) 0 := by
  rw [carDepartTime_eq_carPassTime,
    (canonicalStationaryCarEvol_carTraj_and_passTime w hN t (k - 1)).2 ⟨0, hN⟩]
  change max (stationaryPeriod w hN - (t - ((k - 1 : ℤ) : ℝ) * stationaryPeriod w hN)) 0 = _
  congr 1; push_cast; ring

/-- Period shift identity
$y_\infty^{\mathrm{can}}(t + T) = \mathrm{shiftCarRight}(y_\infty^{\mathrm{can}}(t))$ for all
$t \in \mathbb{R}$. -/
theorem canonicalStationaryCarEvol_add_stationaryPeriod {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (t : ℝ) :
    canonicalStationaryCarEvol w hN (t + stationaryPeriod w hN) =
      shiftCarRight (canonicalStationaryCarEvol w hN t) :=
  CarConfig.ext_pos fun k ↦ by
    rw [shiftCarRight_pos_apply, canonicalStationaryCarEvol_pos_apply,
      canonicalStationaryCarEvol_pos_apply]; congr 1; push_cast; ring

/-- Every slice `canonicalStationaryCarEvol w hN t` ($t \in \mathbb{R}$) is a stationary car
configuration (`IsStationaryCarConfig w hN`). -/
theorem isStationaryCarConfig_canonicalStationaryCarEvol {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (t : ℝ) : IsStationaryCarConfig w hN (canonicalStationaryCarEvol w hN t) := by
  rw [isStationaryCarConfig_iff]
  refine ⟨stationaryTraj w hN, isStationaryTrajectory_stationaryTraj w hN, fun k s hs ↦ ?_⟩
  rw [shiftedCarTraj_of_nonneg w hN _ k hs,
    (canonicalStationaryCarEvol_carTraj_and_passTime w hN t k).1 _
      (add_nonneg hs (carDepartTime_nonneg w hN _ k)),
    carDepartTime_canonicalStationaryCarEvol, canonicalStationaryCarEvol_pos_apply]
  rcases le_or_gt (t - (k : ℝ) * stationaryPeriod w hN) 0 with hu | hu
  · rw [stationaryTraj_of_nonpos w hN hu, trajInv_zero, add_zero, max_eq_left (by linarith)]
    congr 1; ring
  · rw [trajInv_apply (isCarTrajectory_stationaryTraj w hN) hu.le, max_eq_right (by linarith),
      add_zero]; congr 1; ring

/-- Canonical eternal stationary bin evolution $t \mapsto \widetilde{x}_\infty^{\mathrm{can}}(t)$
defined for all $t \in \mathbb{R}$ as $\Sigma^{-1}(y_\infty^{\mathrm{can}}(t))$. -/
noncomputable def canonicalStationaryBinEvol {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (t : ℝ) : BinConfig :=
  binToCarEquiv.symm (canonicalStationaryCarEvol w hN t)

/-- Definitional formula for `canonicalStationaryBinEvol`. -/
theorem canonicalStationaryBinEvol_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) :
    canonicalStationaryBinEvol w hN t = binToCarEquiv.symm (canonicalStationaryCarEvol w hN t) := by
  unfold canonicalStationaryBinEvol; rfl

/-- Coupled car configuration of `canonicalStationaryBinEvol w hN t`. -/
@[simp]
theorem binToCarEquiv_canonicalStationaryBinEvol {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (t : ℝ) :
    binToCarEquiv (canonicalStationaryBinEvol w hN t) = canonicalStationaryCarEvol w hN t :=
  Equiv.apply_symm_apply binToCarEquiv _

/-- Tail liquid sum of `canonicalStationaryBinEvol w hN t` at bin $k$. -/
@[simp]
theorem tailSum_canonicalStationaryBinEvol {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ)
    (k : ℤ) :
    tailSum (canonicalStationaryBinEvol w hN t).val k =
      stationaryTraj w hN (t - k * stationaryPeriod w hN) := by
  rw [canonicalStationaryBinEvol_def, tailSum_binToCarEquiv_symm,
    canonicalStationaryCarEvol_pos_apply]

/-- Semigroup flow property of the canonical eternal stationary bin evolution:
$\Phi(s, \widetilde{x}_\infty^{\mathrm{can}}(t)) = \widetilde{x}_\infty^{\mathrm{can}}(t + s)$
for all $t \in \mathbb{R}$ and $s \ge 0$. -/
theorem binDyn_canonicalStationaryBinEvol {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    binDyn w hN s hs (canonicalStationaryBinEvol w hN t) =
      canonicalStationaryBinEvol w hN (t + s) := by
  apply binToCarEquiv.injective
  rw [← carDyn_binToCarEquiv, binToCarEquiv_canonicalStationaryBinEvol,
    binToCarEquiv_canonicalStationaryBinEvol, carDyn_canonicalStationaryCarEvol]

/-- Period shift identity
$\widetilde{x}_\infty^{\mathrm{can}}(t + T) =
\mathrm{shiftBinRight}(\widetilde{x}_\infty^{\mathrm{can}}(t))$ for all $t \in \mathbb{R}$. -/
theorem canonicalStationaryBinEvol_add_stationaryPeriod {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (t : ℝ) :
    canonicalStationaryBinEvol w hN (t + stationaryPeriod w hN) =
      shiftBinRight (canonicalStationaryBinEvol w hN t) := by
  rw [canonicalStationaryBinEvol_def, canonicalStationaryCarEvol_add_stationaryPeriod,
    binToCarEquiv_symm_shiftCarRight, ← canonicalStationaryBinEvol_def]

/-- Every slice `canonicalStationaryBinEvol w hN t` ($t \in \mathbb{R}$) is a stationary bin
configuration (`IsStationaryBinConfig w hN`). -/
theorem isStationaryBinConfig_canonicalStationaryBinEvol {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (t : ℝ) : IsStationaryBinConfig w hN (canonicalStationaryBinEvol w hN t) := by
  rw [isStationaryBinConfig_iff]
  exact ⟨stationaryPeriod w hN, stationaryPeriod_pos w hN, by
    rw [binDyn_canonicalStationaryBinEvol, canonicalStationaryBinEvol_add_stationaryPeriod]⟩

/-- The canonical eternal bin trajectory `canonicalStationaryBinEvol w hN` satisfies
`IsStationaryBinEvolution w hN`. -/
theorem isStationaryBinEvolution_canonicalStationaryBinEvol {N : ℕ} (w : ParamSpace N)
    (hN : 0 < N) : IsStationaryBinEvolution w hN (canonicalStationaryBinEvol w hN) := by
  rw [isStationaryBinEvolution_iff]
  exact ⟨fun t ht ↦ by rw [binDyn_canonicalStationaryBinEvol w hN 0 ht, zero_add],
    fun t _ ↦ isStationaryBinConfig_canonicalStationaryBinEvol w hN t⟩

end CanonicalStationaryEvolutions

section StationaryConfigurationsFor

/-- For any stationary trajectory `y_inf`, its inverse `trajInv y_inf` coincides with
`stationaryInv w hN`. -/
theorem trajInv_eq_stationaryInv_of_isStationaryTrajectory {N : ℕ} {w : ParamSpace N}
    {hN : 0 < N} {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) :
    trajInv y_inf = stationaryInv w hN := by
  rw [stationaryInv_def]
  exact trajInv_congr fun _ ht ↦ eq_stationaryTraj_of_isStationaryTrajectory hy ht

/-- For any stationary trajectory `y_inf`, its first road-sign passage time
$\widetilde{t}_\infty(a_1)$ equals `stationaryPeriod w hN`. -/
theorem trajInv_loc_zero_of_isStationaryTrajectory {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) :
    trajInv y_inf (w.loc ⟨0, hN⟩) = stationaryPeriod w hN := by
  rw [stationaryPeriod_def, trajInv_eq_stationaryInv_of_isStationaryTrajectory hy]

private lemma isCarConfig_canonicalStationaryCarConfigOf {N : ℕ} {w : ParamSpace N}
    {hN : 0 < N} {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) :
    IsCarConfig (fun k : ℤ ↦
      if k ≤ 0 then ENNReal.ofReal (y_inf (-(k : ℝ) * trajInv y_inf (w.loc ⟨0, hN⟩)))
      else 0) := by
  let T := trajInv y_inf (w.loc ⟨0, hN⟩)
  have hcar : IsCarTrajectory y_inf := hy.isCarTrajectory
  have hT : 0 < T := trajInv_pos hcar (w.loc_pos ⟨0, hN⟩)
  rw [isCarConfig_iff]
  refine ⟨-1, fun k hk ↦ ?_, ?_, fun k hk ↦ ?_, ?_⟩
  · by_cases hk0 : k ≤ 0
    · have hkeq : k = 0 := by omega
      subst hkeq
      simp [hcar.apply_zero]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hk0
  · rw [ite_eq_left_iff.mpr (fun h ↦ by omega)]
    have h1 : (-((-1 : ℤ) : ℝ)) * T = T := by push_cast; ring
    rw [h1]
    exact ENNReal.ofReal_pos.mpr (hcar.apply_pos hT)
  · rw [ite_eq_left_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega)]
    have hnn : 0 ≤ -(k : ℝ) * T :=
      mul_nonneg (neg_nonneg.mpr (Int.cast_nonpos.mpr (by omega))) hT.le
    have hlt : -(k : ℝ) * T < -((k - 1 : ℤ) : ℝ) * T := by push_cast; linarith
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hcar.apply_nonneg hnn)).mpr
      (hcar.strictMonoOn hnn (hnn.trans hlt.le) hlt)
  · refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun r ↦ ?_
    obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp hcar.tendsto_atTop ((r : ℝ) + 1))
    refine eventually_atBot.mpr ⟨min (-1) (-(Nat.ceil (max M 0 / T) : ℤ)), fun k hk ↦ ?_⟩
    have hk0 : k ≤ 0 := (hk.trans (min_le_left _ _)).trans (by omega)
    have hk_neg : (Nat.ceil (max M 0 / T) : ℝ) ≤ -(k : ℝ) := by
      have hk_le : k ≤ -(Nat.ceil (max M 0 / T) : ℤ) := hk.trans (min_le_right _ _)
      have : (k : ℝ) ≤ -(Nat.ceil (max M 0 / T) : ℕ) := by exact_mod_cast hk_le
      linarith
    have hM_le : M ≤ -(k : ℝ) * T := by
      have hdiv : max M 0 / T ≤ (Nat.ceil (max M 0 / T) : ℝ) := Nat.le_ceil _
      have hmul : max M 0 ≤ (Nat.ceil (max M 0 / T) : ℝ) * T := (div_le_iff₀ hT).mp hdiv
      exact (le_max_left M 0).trans (hmul.trans (mul_le_mul_of_nonneg_right hk_neg hT.le))
    have hlt : (r : ℝ) < y_inf (-(k : ℝ) * T) := by linarith [hM _ hM_le]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0 h, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff ((NNReal.coe_nonneg r).trans_lt hlt)).mpr hlt

/-- Canonical stationary car configuration $(y_k(0))_{k \in \mathbb{Z}} \in \mathcal{C}$
associated with a stationary trajectory $\widetilde{y}_\infty$:
$y_k(0) = \widetilde{y}_\infty(-k\,\widetilde{t}_\infty(a_1))$ for $k \le 0$ and
$y_k(0) = 0$ for $k > 0$. -/
noncomputable def canonicalStationaryCarConfigOf {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) : CarConfig :=
  ⟨fun k : ℤ ↦
    if k ≤ 0 then ENNReal.ofReal (y_inf (-(k : ℝ) * trajInv y_inf (w.loc ⟨0, hN⟩))) else 0,
    isCarConfig_canonicalStationaryCarConfigOf hy⟩

/-- Real position of car $k$ in `canonicalStationaryCarConfigOf hy`. -/
@[simp]
theorem canonicalStationaryCarConfigOf_pos_apply {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) (k : ℤ) :
    (canonicalStationaryCarConfigOf hy).pos k =
      if k ≤ 0 then y_inf (-(k : ℝ) * trajInv y_inf (w.loc ⟨0, hN⟩)) else 0 := by
  rw [CarConfig.pos_def]
  change (if k ≤ 0 then
    ENNReal.ofReal (y_inf (-(k : ℝ) * trajInv y_inf (w.loc ⟨0, hN⟩))) else 0).toReal = _
  split_ifs with hk
  · refine ENNReal.toReal_ofReal (hy.isCarTrajectory.apply_nonneg ?_)
    have hk0 : (0 : ℝ) ≤ -(k : ℝ) := by
      have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      linarith
    exact mul_nonneg hk0 (trajInv_nonneg hy.isCarTrajectory _)
  · exact ENNReal.toReal_zero

/-- For $k \le 0$, car $k$ of `canonicalStationaryCarConfigOf hy` sits at
$\widetilde{y}_\infty(-k\,\widetilde{t}_\infty(a_1))$. -/
theorem canonicalStationaryCarConfigOf_pos_of_nonpos {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) {k : ℤ} (hk : k ≤ 0) :
    (canonicalStationaryCarConfigOf hy).pos k =
      y_inf (-(k : ℝ) * trajInv y_inf (w.loc ⟨0, hN⟩)) := by
  rw [canonicalStationaryCarConfigOf_pos_apply, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- For $k \ge 0$, car $k$ of `canonicalStationaryCarConfigOf hy` sits at $0$. -/
theorem canonicalStationaryCarConfigOf_pos_of_nonneg {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) {k : ℤ} (hk : 0 ≤ k) :
    (canonicalStationaryCarConfigOf hy).pos k = 0 := by
  rw [canonicalStationaryCarConfigOf_pos_apply]
  split_ifs with hk0
  · have hkeq : k = 0 := le_antisymm hk0 hk
    subst hkeq
    simp [hy.isCarTrajectory.apply_zero]
  · rfl

/-- For $k > 0$, car $k$ of `canonicalStationaryCarConfigOf hy` sits at $0$. -/
theorem canonicalStationaryCarConfigOf_pos_of_pos {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) {k : ℤ} (hk : 0 < k) :
    (canonicalStationaryCarConfigOf hy).pos k = 0 :=
  canonicalStationaryCarConfigOf_pos_of_nonneg hy hk.le

/-- Front car index of `canonicalStationaryCarConfigOf hy` is `-1`. -/
@[simp]
theorem canonicalStationaryCarConfigOf_front {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) :
    (canonicalStationaryCarConfigOf hy).front = -1 := by
  refine le_antisymm ?_ ?_
  · rw [← not_lt]; intro hgt
    have hpos := ((canonicalStationaryCarConfigOf hy).pos_pos_iff_le_front _).mpr le_rfl
    rw [canonicalStationaryCarConfigOf_pos_of_nonneg hy (by omega)] at hpos
    linarith
  · rw [← (canonicalStationaryCarConfigOf hy).pos_pos_iff_le_front,
      canonicalStationaryCarConfigOf_pos_of_nonpos hy (by omega)]
    have h1 : (-((-1 : ℤ) : ℝ)) * trajInv y_inf (w.loc ⟨0, hN⟩) =
        trajInv y_inf (w.loc ⟨0, hN⟩) := by push_cast; ring
    rw [h1]
    exact hy.isCarTrajectory.apply_pos (trajInv_pos hy.isCarTrajectory (w.loc_pos ⟨0, hN⟩))

/-- For any stationary trajectory `y_inf`, `canonicalStationaryCarConfigOf hy` equals
`canonicalStationaryCarEvol w hN 0`. -/
theorem canonicalStationaryCarConfigOf_eq_canonicalStationaryCarEvol {N : ℕ} {w : ParamSpace N}
    {hN : 0 < N} {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) :
    canonicalStationaryCarConfigOf hy = canonicalStationaryCarEvol w hN 0 := by
  refine CarConfig.ext_pos fun k ↦ ?_
  rw [canonicalStationaryCarConfigOf_pos_apply, canonicalStationaryCarEvol_pos_apply, zero_sub,
    trajInv_loc_zero_of_isStationaryTrajectory hy]
  split_ifs with hk
  · have hnn : 0 ≤ -(k : ℝ) * stationaryPeriod w hN :=
      mul_nonneg (neg_nonneg.mpr (Int.cast_nonpos.mpr hk)) (stationaryPeriod_pos w hN).le
    rw [← neg_mul]
    exact eq_stationaryTraj_of_isStationaryTrajectory hy hnn
  · have hnp : -(k : ℝ) * stationaryPeriod w hN ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Int.cast_nonneg (not_le.mp hk).le))
        (stationaryPeriod_pos w hN).le
    rw [← neg_mul]
    exact (stationaryTraj_of_nonpos w hN hnp).symm

/-- Car evolution at time $t \ge 0$ starting from `canonicalStationaryCarConfigOf hy` equals
`canonicalStationaryCarEvol w hN t`. -/
theorem carDyn_canonicalStationaryCarConfigOf {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) {t : ℝ} (ht : 0 ≤ t) :
    carDyn w hN t ht (canonicalStationaryCarConfigOf hy) = canonicalStationaryCarEvol w hN t := by
  rw [canonicalStationaryCarConfigOf_eq_canonicalStationaryCarEvol hy,
    carDyn_canonicalStationaryCarEvol, zero_add]

/-- Trajectory of car $k \in \mathbb{Z}$ starting from `canonicalStationaryCarConfigOf hy`
at $t \ge 0$ in terms of `stationaryTraj w hN`. -/
theorem carTraj_canonicalStationaryCarConfigOf_eq_stationaryTraj {N : ℕ} {w : ParamSpace N}
    {hN : 0 < N} {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) (k : ℤ) {t : ℝ}
    (ht : 0 ≤ t) :
    carTraj w hN (canonicalStationaryCarConfigOf hy) k t =
      stationaryTraj w hN (t - (k : ℝ) * stationaryPeriod w hN) := by
  rw [carTraj_of_nonneg w hN _ k ht, carDyn_canonicalStationaryCarConfigOf hy ht,
    canonicalStationaryCarEvol_pos_apply]

/-- Trajectory of each car $k \in \mathbb{Z}$ starting from `canonicalStationaryCarConfigOf hy`
for $t \ge 0$: $y_k(t) = \widetilde{y}_\infty(t - k\,\widetilde{t}_\infty(a_1))$ if
$k\,\widetilde{t}_\infty(a_1) \le t$, and $0$ otherwise. -/
theorem carTraj_canonicalStationaryCarConfigOf {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) (k : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    carTraj w hN (canonicalStationaryCarConfigOf hy) k t =
      if (k : ℝ) * trajInv y_inf (w.loc ⟨0, hN⟩) ≤ t then
        y_inf (t - (k : ℝ) * trajInv y_inf (w.loc ⟨0, hN⟩))
      else 0 := by
  rw [carTraj_canonicalStationaryCarConfigOf_eq_stationaryTraj hy k ht,
    trajInv_loc_zero_of_isStationaryTrajectory hy]
  split_ifs with hkt
  · exact (eq_stationaryTraj_of_isStationaryTrajectory hy (sub_nonneg.mpr hkt)).symm
  · exact stationaryTraj_of_nonpos w hN (by linarith)

/-- After one period $T = \widetilde{t}_\infty(a_1)$, the car dynamics starting from
`canonicalStationaryCarConfigOf hy` shifts all car indices right by one. -/
theorem carDyn_canonicalStationaryCarConfigOf_period {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) :
    carDyn w hN (trajInv y_inf (w.loc ⟨0, hN⟩)) (trajInv_nonneg hy.isCarTrajectory _)
        (canonicalStationaryCarConfigOf hy) =
      shiftCarRight (canonicalStationaryCarConfigOf hy) := by
  rw [carDyn_canonicalStationaryCarConfigOf hy (trajInv_nonneg hy.isCarTrajectory _),
    trajInv_loc_zero_of_isStationaryTrajectory hy, ← zero_add (stationaryPeriod w hN),
    canonicalStationaryCarEvol_add_stationaryPeriod,
    ← canonicalStationaryCarConfigOf_eq_canonicalStationaryCarEvol hy]

/-- Floor-index decomposition at time $t \ge 0$ for the evolution starting from
`canonicalStationaryCarConfigOf hy`: setting $k_0 = \lfloor t / T \rfloor$ and
$\tau = t - k_0 T \in [0, T)$ (where $T = \widetilde{t}_\infty(a_1)$), every $k \in \mathbb{N}$
satisfies $y_{k_0 - k}(t) = \widetilde{y}_\infty(k T + \tau)$ and every $k > k_0$ satisfies
$y_k(t) = 0$. -/
theorem carTraj_canonicalStationaryCarConfigOf_floor {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) {t : ℝ} (ht : 0 ≤ t) :
    let T := trajInv y_inf (w.loc ⟨0, hN⟩)
    let k₀ := ⌊t / T⌋
    let τ := t - (k₀ : ℝ) * T
    τ ∈ Ico (0 : ℝ) T ∧
      (∀ k : ℕ,
        carTraj w hN (canonicalStationaryCarConfigOf hy) (k₀ - k) t =
          y_inf ((k : ℝ) * T + τ)) ∧
      ∀ k : ℤ, k₀ < k → carTraj w hN (canonicalStationaryCarConfigOf hy) k t = 0 := by
  intro T k₀ τ
  have hT : 0 < T := trajInv_pos hy.isCarTrajectory (w.loc_pos ⟨0, hN⟩)
  have hτ0 : 0 ≤ τ := sub_nonneg.mpr ((le_div_iff₀ hT).mp (Int.floor_le (t / T)))
  have hτT : τ < T :=
    sub_lt_iff_lt_add'.mpr (by
      have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
      linarith)
  refine ⟨⟨hτ0, hτT⟩, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · rw [carTraj_canonicalStationaryCarConfigOf hy (k₀ - k) ht]
    have hle : ((k₀ - (k : ℤ) : ℤ) : ℝ) * T ≤ t := by
      have hk_nn : 0 ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) hT.le
      have hfloor : (k₀ : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
      push_cast; linarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    congr 1; dsimp [τ]; push_cast; ring
  · rw [carTraj_canonicalStationaryCarConfigOf hy k ht]
    have hk1 : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have hlt : t < (k : ℝ) * T := by
      have := (div_lt_iff₀ hT).mp ((Int.lt_floor_add_one (t / T)).trans_le hk1)
      linarith
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)

/-- Stationary car configuration $y_0 \in \mathcal{C}$ for a stationary trajectory
$\widetilde{y}_\infty$: there exist $k_0 \in \mathbb{Z}$ and
$\tau \in [0, \widetilde{t}_\infty(a_1))$ such that
$y_{k_0 - k}(0) = \widetilde{y}_\infty(k\,\widetilde{t}_\infty(a_1) + \tau)$ for all
$k \in \mathbb{N}$ and $y_k(0) = 0$ for all $k > k_0$. -/
def IsStationaryCarConfigFor {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y_inf : ℝ → ℝ}
    (_hy : IsStationaryTrajectory w hN y_inf) (y₀ : CarConfig) : Prop :=
  ∃ (k₀ : ℤ) (τ : ℝ),
    τ ∈ Ico (0 : ℝ) (trajInv y_inf (w.loc ⟨0, hN⟩)) ∧
      (∀ k : ℕ, y₀.pos (k₀ - k) = y_inf ((k : ℝ) * trajInv y_inf (w.loc ⟨0, hN⟩) + τ)) ∧
      ∀ k : ℤ, k₀ < k → y₀.pos k = 0

/-- Definitional formula for `IsStationaryCarConfigFor`. -/
theorem isStationaryCarConfigFor_def {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y_inf : ℝ → ℝ}
    (hy : IsStationaryTrajectory w hN y_inf) (y₀ : CarConfig) :
    IsStationaryCarConfigFor hy y₀ =
      (∃ (k₀ : ℤ) (τ : ℝ),
        τ ∈ Ico (0 : ℝ) (trajInv y_inf (w.loc ⟨0, hN⟩)) ∧
          (∀ k : ℕ, y₀.pos (k₀ - k) = y_inf ((k : ℝ) * trajInv y_inf (w.loc ⟨0, hN⟩) + τ)) ∧
          ∀ k : ℤ, k₀ < k → y₀.pos k = 0) := by
  rfl

/-- Equivalence unfolding `IsStationaryCarConfigFor`. -/
@[grind =]
theorem isStationaryCarConfigFor_iff {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y_inf : ℝ → ℝ}
    (hy : IsStationaryTrajectory w hN y_inf) (y₀ : CarConfig) :
    IsStationaryCarConfigFor hy y₀ ↔
      ∃ (k₀ : ℤ) (τ : ℝ),
        τ ∈ Ico (0 : ℝ) (trajInv y_inf (w.loc ⟨0, hN⟩)) ∧
          (∀ k : ℕ, y₀.pos (k₀ - k) = y_inf ((k : ℝ) * trajInv y_inf (w.loc ⟨0, hN⟩) + τ)) ∧
          ∀ k : ℤ, k₀ < k → y₀.pos k = 0 :=
  Iff.rfl

/-- Every slice `canonicalStationaryCarEvol w hN t` ($t \in \mathbb{R}$) is a stationary car
configuration for any stationary trajectory `y_inf`. -/
theorem isStationaryCarConfigFor_canonicalStationaryCarEvol {N : ℕ} {w : ParamSpace N}
    {hN : 0 < N} {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) (t : ℝ) :
    IsStationaryCarConfigFor hy (canonicalStationaryCarEvol w hN t) := by
  let T := trajInv y_inf (w.loc ⟨0, hN⟩)
  have hT_eq : T = stationaryPeriod w hN := trajInv_loc_zero_of_isStationaryTrajectory hy
  have hT : 0 < T := hT_eq ▸ stationaryPeriod_pos w hN
  let k₀ : ℤ := ⌊t / T⌋
  let τ : ℝ := t - (k₀ : ℝ) * T
  refine ⟨k₀, τ, ⟨sub_nonneg.mpr ((le_div_iff₀ hT).mp (Int.floor_le _)),
    sub_lt_iff_lt_add'.mpr (by
      have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
      linarith)⟩, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · rw [canonicalStationaryCarEvol_pos_apply, ← hT_eq]
    have hnn : 0 ≤ (k : ℝ) * T + τ :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg k) hT.le)
        (sub_nonneg.mpr ((le_div_iff₀ hT).mp (Int.floor_le _)))
    rw [show t - ((k₀ - (k : ℤ) : ℤ) : ℝ) * T = (k : ℝ) * T + τ by
      dsimp [τ]; push_cast; ring]
    exact (eq_stationaryTraj_of_isStationaryTrajectory hy hnn).symm
  · rw [canonicalStationaryCarEvol_pos_apply, ← hT_eq]
    have hk1 : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have hlt : t / T < (k₀ : ℝ) + 1 := Int.lt_floor_add_one (t / T)
    have htm : t < (k : ℝ) * T := by
      have := (div_lt_iff₀ hT).mp (hlt.trans_le hk1)
      linarith
    exact stationaryTraj_of_nonpos w hN (by linarith)

/-- The canonical stationary car configuration `canonicalStationaryCarConfigOf hy` satisfies
`IsStationaryCarConfigFor hy`. -/
theorem isStationaryCarConfigFor_canonicalStationaryCarConfigOf {N : ℕ} {w : ParamSpace N}
    {hN : 0 < N} {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) :
    IsStationaryCarConfigFor hy (canonicalStationaryCarConfigOf hy) :=
  (canonicalStationaryCarConfigOf_eq_canonicalStationaryCarEvol hy) ▸
    isStationaryCarConfigFor_canonicalStationaryCarEvol hy 0

/-- A car configuration satisfies `IsStationaryCarConfigFor hy y₀` if and only if it equals
`canonicalStationaryCarEvol w hN t` for some $t \in \mathbb{R}$. -/
theorem isStationaryCarConfigFor_iff_exists_canonicalStationaryCarEvol {N : ℕ}
    {w : ParamSpace N} {hN : 0 < N} {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf)
    (y₀ : CarConfig) :
    IsStationaryCarConfigFor hy y₀ ↔ ∃ t : ℝ, y₀ = canonicalStationaryCarEvol w hN t := by
  refine ⟨?_, fun ⟨t, ht⟩ ↦ ht ▸ isStationaryCarConfigFor_canonicalStationaryCarEvol hy t⟩
  rintro ⟨k₀, τ, ⟨hτ0, hτT⟩, hle, hgt⟩
  let T := trajInv y_inf (w.loc ⟨0, hN⟩)
  have hT_eq : T = stationaryPeriod w hN := trajInv_loc_zero_of_isStationaryTrajectory hy
  refine ⟨(k₀ : ℝ) * T + τ, CarConfig.ext_pos fun m ↦ ?_⟩
  rw [canonicalStationaryCarEvol_pos_apply, ← hT_eq]
  rcases le_or_gt m k₀ with hm | hm
  · obtain ⟨k, hk⟩ := Int.le.dest hm
    have hmk : k₀ - (k : ℤ) = m := by omega
    have hnn : 0 ≤ (k : ℝ) * T + τ :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg k) (hT_eq ▸ (stationaryPeriod_pos w hN).le)) hτ0
    rw [← hmk, hle k, eq_stationaryTraj_of_isStationaryTrajectory hy hnn]
    congr 1; push_cast; ring
  · rw [hgt m hm]
    have hm1 : (k₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hT_nn : 0 ≤ T := hT_eq ▸ (stationaryPeriod_pos w hN).le
    have harg : (k₀ : ℝ) * T + τ - (m : ℝ) * T ≤ 0 := by nlinarith
    exact (stationaryTraj_of_nonpos w hN harg).symm

/-- The property `IsStationaryCarConfigFor hy y₀` is independent of the choice of stationary
trajectory `y_inf`. -/
theorem isStationaryCarConfigFor_iff_of_isStationaryTrajectory {N : ℕ} {w : ParamSpace N}
    {hN : 0 < N} {y₁ y₂ : ℝ → ℝ} (hy₁ : IsStationaryTrajectory w hN y₁)
    (hy₂ : IsStationaryTrajectory w hN y₂) (y₀ : CarConfig) :
    IsStationaryCarConfigFor hy₁ y₀ ↔ IsStationaryCarConfigFor hy₂ y₀ := by
  rw [isStationaryCarConfigFor_iff_exists_canonicalStationaryCarEvol hy₁ y₀,
    isStationaryCarConfigFor_iff_exists_canonicalStationaryCarEvol hy₂ y₀]

/-- Shifting time by an integer multiple $k_0 T$ of `stationaryPeriod w hN` along
`canonicalStationaryCarEvol` shifts car labels by $k_0$. -/
theorem canonicalStationaryCarEvol_add_int_mul_stationaryPeriod {N : ℕ} (w : ParamSpace N)
    (hN : 0 < N) (t : ℝ) (k₀ m : ℤ) :
    (canonicalStationaryCarEvol w hN (t + (k₀ : ℝ) * stationaryPeriod w hN)).pos m =
      (canonicalStationaryCarEvol w hN t).pos (m - k₀) := by
  rw [canonicalStationaryCarEvol_pos_apply, canonicalStationaryCarEvol_pos_apply]
  congr 1; push_cast; ring

/-- Every stationary car configuration for `y_inf` has shifted car trajectories given by `y_inf`
on $[0, \infty)$. -/
theorem IsStationaryCarConfigFor.shiftedCarTraj_eq {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} {hy : IsStationaryTrajectory w hN y_inf} {y₀ : CarConfig}
    (h : IsStationaryCarConfigFor hy y₀) (k : ℤ) {s : ℝ} (hs : 0 ≤ s) :
    shiftedCarTraj w hN y₀ k s = y_inf (s + trajInv y_inf (y₀.pos k)) := by
  obtain ⟨t, rfl⟩ := (isStationaryCarConfigFor_iff_exists_canonicalStationaryCarEvol hy y₀).mp h
  obtain ⟨y', hy', htraj⟩ :=
    isStationaryCarConfig_iff.mp (isStationaryCarConfig_canonicalStationaryCarEvol w hN t)
  have hst := htraj k s hs
  have hs0 : 0 ≤ s + trajInv y' ((canonicalStationaryCarEvol w hN t).pos k) :=
    add_nonneg hs (trajInv_nonneg hy'.isCarTrajectory _)
  have hs1 : 0 ≤ s + trajInv y_inf ((canonicalStationaryCarEvol w hN t).pos k) :=
    add_nonneg hs (trajInv_nonneg hy.isCarTrajectory _)
  rw [hst, eq_stationaryTraj_of_isStationaryTrajectory hy' hs0,
    eq_stationaryTraj_of_isStationaryTrajectory hy hs1,
    trajInv_eq_stationaryInv_of_isStationaryTrajectory hy',
    trajInv_eq_stationaryInv_of_isStationaryTrajectory hy]

/-- Every configuration satisfying `IsStationaryCarConfigFor hy y₀` satisfies
`IsStationaryCarConfig w hN y₀`. -/
theorem IsStationaryCarConfigFor.isStationaryCarConfig {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} {hy : IsStationaryTrajectory w hN y_inf} {y₀ : CarConfig}
    (h : IsStationaryCarConfigFor hy y₀) :
    IsStationaryCarConfig w hN y₀ :=
  isStationaryCarConfig_iff.mpr ⟨y_inf, hy, fun k _ hs ↦ h.shiftedCarTraj_eq k hs⟩

/-- Forward car dynamics preserves `IsStationaryCarConfigFor hy`. -/
theorem IsStationaryCarConfigFor.carDyn {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} {hy : IsStationaryTrajectory w hN y_inf} {y₀ : CarConfig}
    (h : IsStationaryCarConfigFor hy y₀) {s : ℝ} (hs : 0 ≤ s) :
    IsStationaryCarConfigFor hy (carDyn w hN s hs y₀) := by
  obtain ⟨t, rfl⟩ := (isStationaryCarConfigFor_iff_exists_canonicalStationaryCarEvol hy y₀).mp h
  rw [carDyn_canonicalStationaryCarEvol]
  exact isStationaryCarConfigFor_canonicalStationaryCarEvol hy (t + s)

/-- Shift invariance of `IsStationaryCarConfigFor hy` under `shiftCarRight`. -/
theorem isStationaryCarConfigFor_shiftCarRight_iff {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) (y₀ : CarConfig) :
    IsStationaryCarConfigFor hy (shiftCarRight y₀) ↔ IsStationaryCarConfigFor hy y₀ := by
  rw [isStationaryCarConfigFor_iff_exists_canonicalStationaryCarEvol hy,
    isStationaryCarConfigFor_iff_exists_canonicalStationaryCarEvol hy]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t - stationaryPeriod w hN, CarConfig.ext_pos fun k ↦ ?_⟩
    have hshift : shiftCarRight (canonicalStationaryCarEvol w hN (t - stationaryPeriod w hN)) =
        canonicalStationaryCarEvol w hN t := by
      rw [← canonicalStationaryCarEvol_add_stationaryPeriod, sub_add_cancel]
    have heq := congrArg (fun y : CarConfig ↦ y.pos (k + 1)) (ht.trans hshift.symm)
    simpa [shiftCarRight_pos_apply] using heq
  · rintro ⟨t, rfl⟩
    exact ⟨t + stationaryPeriod w hN, (canonicalStationaryCarEvol_add_stationaryPeriod w hN t).symm⟩

/-- Every configuration satisfying `IsStationaryCarConfigFor hy y₀` couples to a stationary
liquid bin configuration `IsStationaryBinConfig w hN (binToCarEquiv.symm y₀)`. -/
theorem IsStationaryCarConfigFor.isStationaryBinConfig {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} {hy : IsStationaryTrajectory w hN y_inf} {y₀ : CarConfig}
    (h : IsStationaryCarConfigFor hy y₀) :
    IsStationaryBinConfig w hN (binToCarEquiv.symm y₀) := by
  obtain ⟨t, rfl⟩ := (isStationaryCarConfigFor_iff_exists_canonicalStationaryCarEvol hy y₀).mp h
  exact isStationaryBinConfig_canonicalStationaryBinEvol w hN t

/-- The forward liquid bin evolution starting from `binToCarEquiv.symm y₀` satisfies
`IsStationaryBinEvolution w hN` whenever `IsStationaryCarConfigFor hy y₀`. -/
theorem IsStationaryCarConfigFor.isStationaryBinEvolution {N : ℕ} {w : ParamSpace N}
    {hN : 0 < N} {y_inf : ℝ → ℝ} {hy : IsStationaryTrajectory w hN y_inf} {y₀ : CarConfig}
    (h : IsStationaryCarConfigFor hy y₀) :
    IsStationaryBinEvolution w hN
      (fun s ↦ if hs : 0 ≤ s then binDyn w hN s hs (binToCarEquiv.symm y₀)
        else binToCarEquiv.symm y₀) := by
  have h0 :
      (if hs : (0 : ℝ) ≤ 0 then binDyn w hN 0 hs (binToCarEquiv.symm y₀)
        else binToCarEquiv.symm y₀) = binToCarEquiv.symm y₀ := by
    split_ifs
    · exact binDyn_zero w hN _
    · rfl
  rw [isStationaryBinEvolution_iff_zero, h0]
  refine ⟨fun s hs ↦ ?_, h.isStationaryBinConfig⟩
  split_ifs
  rfl

end StationaryConfigurationsFor

/-! ### 3. Finite-time stationarity and completeness conjecture -/

section FiniteTimeStationarity

private lemma stationaryInv_sub_stationaryPeriod_of_last_le {N : ℕ} (w : ParamSpace N)
    (hN : 0 < N)
    (hlast : stationaryInv w hN (w.loc ⟨N - 1, by omega⟩) ≤ 2 * stationaryPeriod w hN)
    (i : Fin N) :
    stationaryInv w hN (w.loc i) - stationaryPeriod w hN =
      (w.loc i - w.loc ⟨0, hN⟩) / w.cum ⟨N - 1, by omega⟩ := by
  let T := stationaryPeriod w hN; let iN : Fin N := ⟨N - 1, by omega⟩; let qN := w.cum iN
  have hτ_le : ∀ j : Fin N, stationaryInv w hN (w.loc j) ≤ stationaryInv w hN (w.loc iN) :=
    fun j ↦ monotone_stationaryInv w hN (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))
  have hτ_ge : T ≤ stationaryInv w hN (w.loc i) := by
    dsimp [T]; rw [stationaryPeriod_def]
    exact monotone_stationaryInv w hN (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hi := loc_eq_sum_stationaryInv w hN i; have h0 := loc_eq_sum_stationaryInv w hN ⟨0, hN⟩
  rw [← stationaryPeriod_def w hN] at hi h0
  have hdiff : w.loc i - w.loc ⟨0, hN⟩ = qN * (stationaryInv w hN (w.loc i) - T) := by
    conv_lhs => rw [hi, h0]
    rw [← Finset.sum_sub_distrib, show qN = ∑ j : Fin N, w.rate j from cum_last_eq_sum w hN,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show stationaryPeriod w hN = T from rfl,
      max_eq_left (by linarith [hτ_ge, hτ_le j, hlast]),
      max_eq_left (by linarith [hτ_le j, hlast]), ← mul_sub]
    congr 1; ring
  symm; rw [div_eq_iff (w.cum_pos iN).ne']; linarith

private lemma stationaryInv_sub_stationaryPeriod_of_gap_le {N : ℕ} (w : ParamSpace N)
    (hN : 0 < N)
    (hgap : (w.loc ⟨N - 1, by omega⟩ - w.loc ⟨0, hN⟩) / w.cum ⟨N - 1, by omega⟩ ≤
      stationaryPeriod w hN) (i : Fin N) :
    stationaryInv w hN (w.loc i) - stationaryPeriod w hN =
      (w.loc i - w.loc ⟨0, hN⟩) / w.cum ⟨N - 1, by omega⟩ := by
  let T := stationaryPeriod w hN; let iN : Fin N := ⟨N - 1, by omega⟩; let qN := w.cum iN
  have hT_pos := stationaryPeriod_pos w hN
  have hτ_le : ∀ j : Fin N, stationaryInv w hN (w.loc j) ≤ stationaryInv w hN (w.loc iN) :=
    fun j ↦ monotone_stationaryInv w hN (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))
  have h0 := loc_eq_sum_stationaryInv w hN ⟨0, hN⟩; rw [← stationaryPeriod_def w hN] at h0
  refine stationaryInv_sub_stationaryPeriod_of_last_le w hN ?_ i; by_contra! hgt
  have hiN := loc_eq_sum_stationaryInv w hN iN; rw [← stationaryPeriod_def w hN] at hiN
  have hdiff_eq : w.loc iN - w.loc ⟨0, hN⟩ =
      ∑ j : Fin N, w.rate j * (max (stationaryInv w hN (w.loc iN) -
        stationaryInv w hN (w.loc j) + T) 0 - max (2 * T - stationaryInv w hN (w.loc j)) 0) := by
    conv_lhs => rw [hiN, h0]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub]; congr 2; dsimp [T]; ring_nf
  have hlt_sum : ∑ j : Fin N, w.rate j * T <
      ∑ j : Fin N, w.rate j * (max (stationaryInv w hN (w.loc iN) -
        stationaryInv w hN (w.loc j) + T) 0 - max (2 * T - stationaryInv w hN (w.loc j)) 0) := by
    refine Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (w.rate_pos j).le)
      ⟨⟨0, hN⟩, Finset.mem_univ _, mul_lt_mul_of_pos_left ?_ (w.rate_pos ⟨0, hN⟩)⟩
    · rw [max_eq_left (by linarith [hτ_le j, hT_pos])]
      rcases le_total (stationaryInv w hN (w.loc j)) (2 * T) with hj | hj
      · rw [max_eq_left (sub_nonneg.mpr hj)]; linarith
      · rw [max_eq_right (sub_nonpos.mpr hj)]; linarith [hτ_le j]
    · rw [← stationaryPeriod_def w hN,
        max_eq_left (by linarith [hτ_le ⟨0, hN⟩, hT_pos]),
        max_eq_left (by linarith [hT_pos])]; linarith
  have hqNT : T * qN < w.loc iN - w.loc ⟨0, hN⟩ := by
    rw [mul_comm, show qN = ∑ j : Fin N, w.rate j from cum_last_eq_sum w hN, Finset.sum_mul]
    linarith
  linarith [(div_le_iff₀ (w.cum_pos iN)).mp hgap]

private lemma stationaryTraj_eq_sum_gap_of_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (hgap : (w.loc ⟨N - 1, by omega⟩ - w.loc ⟨0, hN⟩) / w.cum ⟨N - 1, by omega⟩ ≤
      stationaryPeriod w hN) {t : ℝ} (ht : 0 ≤ t) :
    stationaryTraj w hN t =
      ∑ j : Fin N,
        w.rate j * max (t - (w.loc j - w.loc ⟨0, hN⟩) / w.cum ⟨N - 1, by omega⟩) 0 := by
  rw [stationaryTraj_eq_rampStep w hN ht, rampStep_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub := stationaryInv_sub_stationaryPeriod_of_gap_le w hN hgap j
  rw [stationaryPeriod_def] at hsub; congr 2; linarith

/-- Finite-time exact stationarity in the complete-gap regime when car $k$ starts at or behind
road sign $a_1$: if $y_k(0) \le a_1$, $y_{k+1}(0) = 0$, car $k - 1$ has reached $a_N$ by the
departure time $T_{k+1}$ of car $k + 1$, and $(a_N - a_1)/q_N \le T$, then every car
$k + 1 + m$ ($m \in \mathbb{N}$) has shifted trajectory identical to $\widetilde{y}_\infty$ on
$[0, \infty)$. -/
theorem shiftedCarTraj_eq_stationaryTraj_of_carPassTime_le {N : ℕ} (w : ParamSpace N)
    (hN : 0 < N) (y₀ : CarConfig) {k : ℤ} (hk : y₀.pos k ≤ w.loc ⟨0, hN⟩)
    (hk1 : y₀.pos (k + 1) = 0)
    (hclear : w.loc ⟨N - 1, by omega⟩ ≤
      carTraj w hN y₀ (k - 1) (carDepartTime w hN y₀ (k + 1)))
    (hgap : (w.loc ⟨N - 1, by omega⟩ - w.loc ⟨0, hN⟩) / w.cum ⟨N - 1, by omega⟩ ≤
      stationaryPeriod w hN)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    shiftedCarTraj w hN y₀ (k + 1 + m) t = stationaryTraj w hN t := by
  let qN := w.cum ⟨N - 1, by omega⟩; have hqN_pos := w.cum_pos ⟨N - 1, by omega⟩
  let T₁ := carDepartTime w hN y₀ (k + 1)
  have hT₁_eq : T₁ = carPassTime w hN y₀ k (w.loc ⟨0, hN⟩) := by
    dsimp [T₁]; rw [carDepartTime_eq_carPassTime]; congr 1; omega
  have hpass_prev : ∀ j : Fin N, carPassTime w hN y₀ (k - 1) (w.loc j) ≤ T₁ := fun j ↦
    (monotone_carPassTime w hN y₀ (k - 1)
      (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))).trans
      ((carPassTime_loc_le_iff w hN y₀ (k - 1) ⟨N - 1, by omega⟩
        (carDepartTime_nonneg w hN y₀ (k + 1))).mpr hclear)
  have hlin_k : ∀ s : ℝ, T₁ ≤ s → carTraj w hN y₀ k s = w.loc ⟨0, hN⟩ + qN * (s - T₁) := by
    intro s hs; have hT₁_nn : 0 ≤ T₁ := carDepartTime_nonneg w hN y₀ (k + 1)
    have hval_T₁ : carTraj w hN y₀ k T₁ = w.loc ⟨0, hN⟩ := by
      rw [hT₁_eq, carTraj_carPassTime w hN y₀ k hk]
    rw [carTraj_eq_pos_add_sum w hN y₀ k (hT₁_nn.trans hs)]
    have h1 := carTraj_eq_pos_add_sum w hN y₀ k hT₁_nn; rw [hval_T₁] at h1
    have hdiff : (∑ j : Fin N, w.rate j * max (s - carPassTime w hN y₀ (k - 1) (w.loc j)) 0) -
        (∑ j : Fin N, w.rate j * max (T₁ - carPassTime w hN y₀ (k - 1) (w.loc j)) 0) =
        qN * (s - T₁) := by
      rw [← Finset.sum_sub_distrib, show qN = ∑ j : Fin N, w.rate j from cum_last_eq_sum w hN,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [max_eq_left (sub_nonneg.mpr ((hpass_prev j).trans hs)),
        max_eq_left (sub_nonneg.mpr (hpass_prev j))]; ring
    linarith
  have hbase : ∀ s : ℝ, 0 ≤ s → shiftedCarTraj w hN y₀ (k + 1) s = stationaryTraj w hN s := by
    intro s hs
    rw [shiftedCarTraj_eq_rampStep_shiftedCarPassTime w hN y₀ hk1 hs, rampStep_def,
      stationaryTraj_eq_sum_gap_of_le w hN hgap hs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hloc_ge : w.loc ⟨0, hN⟩ ≤ w.loc j :=
      w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hval_j := hlin_k (carPassTime w hN y₀ k (w.loc j))
      (by rw [hT₁_eq]; exact monotone_carPassTime w hN y₀ k hloc_ge)
    rw [carTraj_carPassTime w hN y₀ k (hk.trans hloc_ge)] at hval_j
    have hsub_gap : carPassTime w hN y₀ k (w.loc j) - T₁ = (w.loc j - w.loc ⟨0, hN⟩) / qN := by
      symm; rw [div_eq_iff hqN_pos.ne']; linarith
    have hloc_sub := shiftedCarPassTime_loc_sub w hN y₀ (k + 1) j
    have hloc_sub0 := shiftedCarPassTime_loc_sub w hN y₀ (k + 1) ⟨0, hN⟩
    simp only [add_sub_cancel_right] at hloc_sub hloc_sub0
    rw [show (k + 1 : ℤ) - 1 = k by ring]
    congr 2; dsimp [T₁] at hloc_sub hloc_sub0 hsub_gap; linarith
  have hind : ∀ (n : ℕ) (s : ℝ), 0 ≤ s →
      shiftedCarTraj w hN y₀ (k + 1 + n) s = stationaryTraj w hN s := fun n ↦ by
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
      intro s hs
      have hpos_n : y₀.pos (k + 1 + (n : ℤ)) = 0 :=
        le_antisymm ((y₀.pos_antitone (by omega : k + 1 ≤ k + 1 + n)).trans hk1.le)
          (y₀.pos_nonneg _)
      have hinv_eq : ∀ j : Fin N,
          trajInv (shiftedCarTraj w hN y₀ (k + 1 + (n : ℤ))) (w.loc j) =
            stationaryInv w hN (w.loc j) := fun j ↦ by
        rw [stationaryInv_def]; exact congrFun (trajInv_congr fun u hu ↦ ih u hu) (w.loc j)
      rw [show k + 1 + ((n + 1 : ℕ) : ℤ) = (k + 1 + (n : ℤ)) + 1 by push_cast; ring,
        shiftedCarTraj_eq_rampStep_trajInv w hN y₀ (by simpa using hpos_n) hs, rampStep_def,
        stationaryTraj_eq_rampStep w hN hs, rampStep_def]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [show (k + 1 + (n : ℤ)) + 1 - 1 = k + 1 + (n : ℤ) by ring, hinv_eq j,
          hinv_eq ⟨0, hN⟩]
  exact hind m t ht

/-- Unconditional two-step finite-time stationarity in the complete-gap regime: even without
$y_k(0) \le a_1$, if $y_{k+1}(0) = 0$, $a_N \le y_{k-1}(T_{k+1})$, and $(a_N - a_1)/q_N \le T$,
then every car $k + 2 + m$ ($m \in \mathbb{N}$) has shifted trajectory identical to
$\widetilde{y}_\infty$ on $[0, \infty)$. -/
theorem shiftedCarTraj_succ_succ_eq_stationaryTraj_of_clear {N : ℕ} (w : ParamSpace N)
    (hN : 0 < N) (y₀ : CarConfig) {k : ℤ} (hk1 : y₀.pos (k + 1) = 0)
    (hclear : w.loc ⟨N - 1, by omega⟩ ≤
      carTraj w hN y₀ (k - 1) (carDepartTime w hN y₀ (k + 1)))
    (hgap : (w.loc ⟨N - 1, by omega⟩ - w.loc ⟨0, hN⟩) / w.cum ⟨N - 1, by omega⟩ ≤
      stationaryPeriod w hN)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    shiftedCarTraj w hN y₀ (k + 2 + m) t = stationaryTraj w hN t := by
  have hk2 : y₀.pos (k + 1 + 1) = 0 :=
    le_antisymm ((y₀.pos_antitone (by omega : k + 1 ≤ k + 1 + 1)).trans hk1.le) (y₀.pos_nonneg _)
  rcases le_or_gt (y₀.pos k) (w.loc ⟨0, hN⟩) with hk | hk
  · rw [show k + 2 + (m : ℤ) = k + 1 + ((m + 1 : ℕ) : ℤ) by push_cast; ring]
    exact shiftedCarTraj_eq_stationaryTraj_of_carPassTime_le w hN y₀ hk hk1 hclear hgap (m + 1) ht
  · have hT₁ : carDepartTime w hN y₀ (k + 1) = 0 := by
      rw [carDepartTime_eq_carPassTime, show (k + 1 : ℤ) - 1 = k by ring]
      exact carPassTime_of_lt w hN y₀ k hk
    rw [hT₁, carTraj_zero] at hclear
    let qN := w.cum ⟨N - 1, by omega⟩; have hqN_pos := w.cum_pos ⟨N - 1, by omega⟩
    let iN : Fin N := ⟨N - 1, by omega⟩
    have hpass_prev : ∀ j : Fin N, carPassTime w hN y₀ (k - 1) (w.loc j) = 0 := fun j ↦
      le_antisymm ((carPassTime_loc_le_iff w hN y₀ (k - 1) j le_rfl).mpr (by
        rw [carTraj_zero]
        exact (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))).trans hclear))
        (carPassTime_nonneg w hN y₀ (k - 1) _)
    have hlin_k : ∀ s : ℝ, 0 ≤ s → carTraj w hN y₀ k s = y₀.pos k + qN * s := fun s hs ↦ by
      rw [carTraj_eq_pos_add_sum w hN y₀ k hs,
        show qN = ∑ j : Fin N, w.rate j from cum_last_eq_sum w hN, Finset.sum_mul]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hpass_prev j, sub_zero, max_eq_left hs]
    let t₀ := carPassTime w hN y₀ k (w.loc iN)
    have ht₀_nn : 0 ≤ t₀ := carPassTime_nonneg w hN y₀ k _
    have hpass_k : ∀ j : Fin N, carPassTime w hN y₀ k (w.loc j) =
        max ((w.loc j - y₀.pos k) / qN) 0 := fun j ↦ by
      rcases lt_or_ge (w.loc j) (y₀.pos k) with hj | hj
      · rw [carPassTime_of_lt w hN y₀ k hj,
          max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hqN_pos.le)]
      · have hval := hlin_k (carPassTime w hN y₀ k (w.loc j)) (carPassTime_nonneg w hN y₀ k _)
        rw [carTraj_carPassTime w hN y₀ k hj,
          max_eq_left (div_nonneg (sub_nonneg.mpr hj) hqN_pos.le)] at *
        symm; rw [div_eq_iff hqN_pos.ne']; linarith
    have htraj_k1_le : carTraj w hN y₀ (k + 1) t₀ ≤ w.loc ⟨0, hN⟩ := by
      rw [carTraj_eq_pos_add_sum w hN y₀ (k + 1) ht₀_nn, show (k + 1 : ℤ) - 1 = k by ring, hk1,
        zero_add]
      have hterm_le : ∀ j : Fin N, max (t₀ - carPassTime w hN y₀ k (w.loc j)) 0 ≤
          stationaryPeriod w hN - (w.loc j - w.loc ⟨0, hN⟩) / qN := fun j ↦ by
        have hloc_j : w.loc j ≤ w.loc iN :=
          w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt))
        rw [max_eq_left (sub_nonneg.mpr (monotone_carPassTime w hN y₀ k hloc_j))]
        change carPassTime w hN y₀ k (w.loc iN) - carPassTime w hN y₀ k (w.loc j) ≤ _
        rw [hpass_k iN, hpass_k j]
        have hdiff_le : max ((w.loc iN - y₀.pos k) / qN) 0 -
            max ((w.loc j - y₀.pos k) / qN) 0 ≤ (w.loc iN - w.loc j) / qN := by
          refine (le_abs_self _).trans ((abs_max_zero_sub_le _ _).trans_eq ?_)
          rw [show (w.loc iN - y₀.pos k) / qN - (w.loc j - y₀.pos k) / qN =
              (w.loc iN - w.loc j) / qN by ring,
            abs_of_nonneg (div_nonneg (sub_nonneg.mpr hloc_j) hqN_pos.le)]
        have hsub : (w.loc iN - w.loc ⟨0, hN⟩) / qN - (w.loc j - w.loc ⟨0, hN⟩) / qN =
            (w.loc iN - w.loc j) / qN := by rw [← sub_div]; ring_nf
        linarith [hgap]
      refine (Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hterm_le j) (w.rate_pos j).le).trans_eq ?_
      have hloc0 := loc_eq_sum_stationaryInv w hN ⟨0, hN⟩; rw [← stationaryPeriod_def w hN] at hloc0
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hloc0.symm
      have := stationaryInv_sub_stationaryPeriod_of_gap_le w hN hgap j
      have := stationaryInv_sub_stationaryPeriod_of_gap_le w hN hgap iN
      have := monotone_stationaryInv w hN
        (w.loc_strictMono.monotone (show j ≤ iN from Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt)))
      rw [max_eq_left (by linarith [hgap])]; congr 1; linarith
    have ht₀_le_T2 : t₀ ≤ carDepartTime w hN y₀ (k + 2) := by
      rw [carDepartTime_eq_carPassTime, show (k + 2 : ℤ) - 1 = k + 1 by ring]; by_contra! hgt
      have h1 : carDepartTime w hN y₀ (k + 1) ≤ carPassTime w hN y₀ (k + 1) (w.loc ⟨0, hN⟩) := by
        rw [hT₁]; exact carPassTime_nonneg w hN y₀ _ _
      have hstrict := strictMonoOn_carTraj_Ici w hN y₀ (k + 1) h1 (by rw [hT₁]; exact ht₀_nn) hgt
      rw [carTraj_carPassTime w hN y₀ (k + 1) (by rw [hk1]; exact (w.loc_pos _).le)] at hstrict
      linarith
    have hclear2 :
        w.loc iN ≤ carTraj w hN y₀ ((k + 1) - 1) (carDepartTime w hN y₀ ((k + 1) + 1)) := by
      rw [show (k + 1 : ℤ) - 1 = k by ring, show (k + 1 : ℤ) + 1 = k + 2 by ring]
      rcases le_or_gt (w.loc iN) (y₀.pos k) with hi | hi
      · exact hi.trans (carTraj_zero w hN y₀ k ▸
          monotone_carTraj w hN y₀ k (carDepartTime_nonneg w hN y₀ (k + 2)))
      · exact (carTraj_carPassTime w hN y₀ k hi.le).symm ▸ monotone_carTraj w hN y₀ k ht₀_le_T2
    rw [show k + 2 + (m : ℤ) = (k + 1) + 1 + (m : ℤ) by ring]
    exact shiftedCarTraj_eq_stationaryTraj_of_carPassTime_le w hN y₀
      (by rw [hk1]; exact (w.loc_pos _).le) hk2 hclear2 hgap m ht

private lemma shiftedCarPassTime_sub_depart_of_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) {k : ℤ} (hk : y₀.pos k = 0) (j : Fin N) :
    carPassTime w hN y₀ k (w.loc j) - carDepartTime w hN y₀ k =
      trajInv (shiftedCarTraj w hN y₀ k) (w.loc j) := by
  rw [← shiftedCarPassTime_of_le w hN y₀ k (by rw [hk]; exact (w.loc_pos j).le),
    shiftedCarPassTime_eq_trajInv w hN y₀ hk]

/-- Whenever the stationary downward closed graph of $w \in P^{2N}$ ($0 < N$) is the complete
graph $K_N$, every initial car configuration $y_0 \in \mathcal{C}$ reaches the exact stationary
trajectory $\widetilde{y}_\infty$ in finitely many cars. -/
theorem exists_forall_ge_shiftedCarTraj_eq_stationaryTraj_of_complete {N : ℕ}
    (w : ParamSpace N) (hN : 0 < N)
    (hcomp : rampStepGraph w hN (fun j ↦ stationaryInv w hN (w.loc j))
      ((monotone_stationaryInv w hN).comp w.loc_strictMono.monotone) = DCGraph.complete N)
    (y₀ : CarConfig) :
    ∃ K : ℤ, ∀ k : ℤ, K ≤ k → ∀ t : ℝ, 0 ≤ t →
      shiftedCarTraj w hN y₀ k t = stationaryTraj w hN t := by
  let T := stationaryPeriod w hN; let iN : Fin N := ⟨N - 1, by omega⟩; let qN := w.cum iN
  have hτ_last_lt : stationaryInv w hN (w.loc iN) ≤ 2 * T ∧
      (N = 1 ∨ stationaryInv w hN (w.loc iN) < 2 * T) := by
    by_cases hN1 : N = 1
    · have : iN = ⟨0, hN⟩ := Fin.ext (by dsimp [iN]; omega)
      have heq : stationaryInv w hN (w.loc iN) = T := by rw [this]; rfl
      exact ⟨by linarith [stationaryPeriod_pos w hN], Or.inl hN1⟩
    · have hadj : (DCGraph.complete N).adj ⟨0, hN⟩ iN :=
        (DCGraph.adj_complete _ _).mpr (Fin.lt_def.mpr (by dsimp [iN]; omega))
      rw [← hcomp, adj_rampStepGraph] at hadj
      have hcongr : trajInv (rampStep w hN (fun j ↦ stationaryInv w hN (w.loc j))) =
          stationaryInv w hN := by
        conv_rhs => rw [stationaryInv_def]
        exact trajInv_congr fun u hu ↦ (stationaryTraj_eq_rampStep w hN hu).symm
      rw [hcongr, ← stationaryPeriod_def w hN] at hadj; exact ⟨by linarith, Or.inr (by linarith)⟩
  have hgap : (w.loc iN - w.loc ⟨0, hN⟩) / qN ≤ T := by
    rw [← stationaryInv_sub_stationaryPeriod_of_last_le w hN hτ_last_lt.1 iN]
    linarith [hτ_last_lt.1]
  let k₀ : ℤ := y₀.front + 1
  have hk₀ : y₀.pos k₀ = 0 := y₀.pos_eq_zero_of_front_lt (lt_add_one _)
  have hk₀_le : ∀ m : ℕ, y₀.pos (k₀ + m) = 0 := fun m ↦
    le_antisymm ((y₀.pos_antitone (by omega : k₀ ≤ k₀ + m)).trans hk₀.le) (y₀.pos_nonneg _)
  by_cases hN1 : N = 1
  · have hi0 : iN = ⟨0, hN⟩ := Fin.ext (by dsimp [iN]; omega)
    have hclear : w.loc iN ≤ carTraj w hN y₀ (k₀ - 1) (carDepartTime w hN y₀ (k₀ + 1)) := by
      rw [hi0]
      have hT_le : carDepartTime w hN y₀ k₀ ≤ carDepartTime w hN y₀ (k₀ + 1) := by
        rw [carDepartTime_eq_carPassTime w hN y₀ (k₀ + 1), show (k₀ + 1 : ℤ) - 1 = k₀ by ring]
        exact carDepartTime_le_carPassTime w hN y₀ k₀ (by rw [hk₀]; exact (w.loc_pos _).le)
      exact (loc_zero_le_carTraj_carDepartTime w hN y₀ k₀).trans
        (monotone_carTraj w hN y₀ (k₀ - 1) hT_le)
    refine ⟨k₀ + 1, fun k hk t ht ↦ ?_⟩
    rw [show k = k₀ + 1 + ((k - (k₀ + 1)).toNat : ℤ) by omega]
    exact shiftedCarTraj_eq_stationaryTraj_of_carPassTime_le w hN y₀
      (by rw [hk₀]; exact (w.loc_pos _).le) (hk₀_le 1) hclear hgap (k - (k₀ + 1)).toNat ht
  · have hlt_2T : stationaryInv w hN (w.loc iN) < 2 * T := hτ_last_lt.2.resolve_left hN1
    let ε := (2 * T - stationaryInv w hN (w.loc iN)) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp
      (tendsto_trajInv_shiftedCarTraj w hN y₀ hk₀ (w.loc_pos ⟨0, hN⟩).le) ε hε
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp
      (tendsto_trajInv_shiftedCarTraj w hN y₀ hk₀ (w.loc_pos iN).le) ε hε
    let M := max M₁ M₂
    have hM_a1 : T - ε < trajInv (shiftedCarTraj w hN y₀ (k₀ + M)) (w.loc ⟨0, hN⟩) := by
      have := Real.dist_eq _ _ ▸ hM₁ M (le_max_left M₁ M₂)
      rw [← stationaryPeriod_def w hN] at this; linarith [(abs_lt.mp this).1]
    have hM1_a1 : T - ε < trajInv (shiftedCarTraj w hN y₀ (k₀ + (M + 1 : ℕ))) (w.loc ⟨0, hN⟩) := by
      have := Real.dist_eq _ _ ▸ hM₁ (M + 1) (Nat.le_succ_of_le (le_max_left M₁ M₂))
      rw [← stationaryPeriod_def w hN] at this; linarith [(abs_lt.mp this).1]
    have hM_aN : trajInv (shiftedCarTraj w hN y₀ (k₀ + M)) (w.loc iN) <
        stationaryInv w hN (w.loc iN) + ε := by
      have := Real.dist_eq _ _ ▸ hM₂ M (le_max_right M₁ M₂); linarith [(abs_lt.mp this).2]
    let k_c : ℤ := k₀ + (M + 1 : ℕ)
    have hclear_c : w.loc iN ≤ carTraj w hN y₀ (k_c - 1) (carDepartTime w hN y₀ (k_c + 1)) := by
      rw [← carPassTime_loc_le_iff w hN y₀ (k_c - 1) iN (carDepartTime_nonneg w hN y₀ (k_c + 1))]
      have hpred : k_c - 1 = k₀ + (M : ℤ) := by dsimp [k_c]; omega
      have hdiff_T := shiftedCarPassTime_sub_depart_of_zero w hN y₀ (hk₀_le M) ⟨0, hN⟩
      have hdiff_T1 := shiftedCarPassTime_sub_depart_of_zero w hN y₀ (hk₀_le (M + 1)) ⟨0, hN⟩
      have hpass_aN := shiftedCarPassTime_sub_depart_of_zero w hN y₀ (hk₀_le M) iN
      rw [← show carDepartTime w hN y₀ k_c = carPassTime w hN y₀ (k₀ + (M : ℤ)) (w.loc ⟨0, hN⟩) by
        rw [carDepartTime_eq_carPassTime, hpred], ← hpred] at hdiff_T
      rw [← show carDepartTime w hN y₀ (k_c + 1) =
          carPassTime w hN y₀ (k₀ + ((M + 1 : ℕ) : ℤ)) (w.loc ⟨0, hN⟩) by
        rw [carDepartTime_eq_carPassTime, add_sub_cancel_right],
        show k₀ + ((M + 1 : ℕ) : ℤ) = k_c from rfl] at hdiff_T1
      rw [← hpred] at hpass_aN hM_a1 hM_aN; dsimp only [ε] at hM_a1 hM1_a1 hM_aN; linarith
    refine ⟨k_c + 1, fun k hk t ht ↦ ?_⟩
    rw [show k = k_c + 1 + ((k - (k_c + 1)).toNat : ℤ) by omega]
    exact shiftedCarTraj_eq_stationaryTraj_of_carPassTime_le w hN y₀
      (by rw [hk₀_le (M + 1)]; exact (w.loc_pos _).le)
      (by rw [show k_c + 1 = k₀ + ((M + 2 : ℕ) : ℤ) by dsimp [k_c]; omega]; exact hk₀_le (M + 2))
      hclear_c hgap (k - (k_c + 1)).toNat ht

/-- Open completeness conjecture for finite-time stationarity: for a connected stationary
downward closed graph $G \in \mathrm{DC}_N$, if every initial car configuration reaches the exact
stationary trajectory $\widetilde{y}_\infty$ after finitely many cars, then $G$ is the complete
graph $K_N$. -/
def FiniteTimeStationaryOnlyCompleteConjecture (N : ℕ) : Prop :=
  ∀ (hN : 0 < N) (w : ParamSpace N),
    let G := rampStepGraph w hN (fun j ↦ stationaryInv w hN (w.loc j))
      ((monotone_stationaryInv w hN).comp w.loc_strictMono.monotone)
    G.IsConnected →
      (∀ y₀ : CarConfig, ∃ K : ℤ, ∀ k : ℤ, K ≤ k → ∀ t : ℝ, 0 ≤ t →
        shiftedCarTraj w hN y₀ k t = stationaryTraj w hN t) →
      G = DCGraph.complete N

/-- Definitional formula for `FiniteTimeStationaryOnlyCompleteConjecture`. -/
theorem finiteTimeStationaryOnlyCompleteConjecture_def (N : ℕ) :
    FiniteTimeStationaryOnlyCompleteConjecture N =
      (∀ (hN : 0 < N) (w : ParamSpace N),
        let G := rampStepGraph w hN (fun j ↦ stationaryInv w hN (w.loc j))
          ((monotone_stationaryInv w hN).comp w.loc_strictMono.monotone)
        G.IsConnected →
          (∀ y₀ : CarConfig, ∃ K : ℤ, ∀ k : ℤ, K ≤ k → ∀ t : ℝ, 0 ≤ t →
            shiftedCarTraj w hN y₀ k t = stationaryTraj w hN t) →
          G = DCGraph.complete N) := by
  unfold FiniteTimeStationaryOnlyCompleteConjecture; rfl

/-- Equivalence unfolding `FiniteTimeStationaryOnlyCompleteConjecture`. -/
theorem finiteTimeStationaryOnlyCompleteConjecture_iff (N : ℕ) :
    FiniteTimeStationaryOnlyCompleteConjecture N ↔
      ∀ (hN : 0 < N) (w : ParamSpace N),
        let G := rampStepGraph w hN (fun j ↦ stationaryInv w hN (w.loc j))
          ((monotone_stationaryInv w hN).comp w.loc_strictMono.monotone)
        G.IsConnected →
          (∀ y₀ : CarConfig, ∃ K : ℤ, ∀ k : ℤ, K ≤ k → ∀ t : ℝ, 0 ≤ t →
            shiftedCarTraj w hN y₀ k t = stationaryTraj w hN t) →
          G = DCGraph.complete N := Iff.rfl

end FiniteTimeStationarity

end Papers.arxiv_2504_00301

end
