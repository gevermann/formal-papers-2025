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

public import Papers.arxiv_2504_00301.BoundingTrajectories
public import Papers.arxiv_2504_00301.CarCoupling

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Individual Car Trajectories, Recursive Speed Formula, and Trajectory Bounds

This module formalizes individual car trajectories, departure and passage times, the recursive
trajectory formula, time-shifted car trajectories, stationary car configurations, and the uniform
sandwich bounds by minimal and maximal trajectories (`arXiv:2504.00301v2`), under standard Lean
axioms:

1. **Individual car trajectories, departure times, and passage-time inverses**: `carTraj`
   ($y_k(t)$), affine evolution on jump-free intervals, right-derivative formula
   `rightDeriv_carTraj` with road-sign speed $q_{\widehat{i}_k(y(t))}$, monotonicity,
   $q_N$-Lipschitz continuity, divergence `tendsto_carTraj_atTop` ($y_k(t) \to +\infty$), departure
   time `carDepartTime` ($T_k$) with stillness on $(-\infty, T_k]$ and bijection
   `bijOn_carTraj_Ici` from $[T_k, \infty)$ onto $[y_k(0), \infty)$, and passage-time inverse
   `carPassTime` ($t_k(x)$).
2. **Recursive trajectory formula**: `carTraj_eq_pos_add_sum`, expressing
   $y_k(t) = y_k(0) + \sum_{j=1}^N p_j (t - t_{k-1}(a_j))_+$ for all $t \ge 0$ and
   $k \in \mathbb{Z}$, together with `carDepartTime_eq_carPassTime` ($T_k = t_{k-1}(a_1)$).
3. **Time-shifted trajectories, Recurrence (R), and stationary car configurations**:
   `shiftedCarTraj` ($\bar{y}_k$), `shiftedCarPassTime` ($\bar{t}_k$), origin-car trajectory and
   inverse identifications `isCarTrajectory_shiftedCarTraj` and `shiftedCarPassTime_eq_trajInv`,
   recursive step formula `shiftedCarTraj_eq_rampStep_shiftedCarPassTime` and
   `shiftedCarTraj_eq_rampStep_trajInv`, Recurrence (R) satisfaction `isRecurrenceR_shiftedCarTraj`,
   minimal speed-at-position bound `lowerSpeedAtPos_le_rightDeriv_trajInv_shiftedCarTraj`, and
   `IsStationaryCarConfig`.
4. **Uniform bounding trajectories**: `lowerTrajSeq_le_and_shiftedCarTraj_le_upperTrajSeq` and
   `lowerTrajSeq_toNat_le_and_shiftedCarTraj_le_upperTrajSeq`, proving
   $y_{k - k_0}^- \le \bar{y}_k \le y_{k - k_0}^+$ for all $k \ge k_0$ whenever $y_{k_0}(0) = 0$.

## Main declarations

- `Papers.arxiv_2504_00301.carTraj`, `Papers.arxiv_2504_00301.rightDeriv_carTraj`,
  `Papers.arxiv_2504_00301.exists_le_carTraj`, `Papers.arxiv_2504_00301.tendsto_carTraj_atTop`
- `Papers.arxiv_2504_00301.carDepartTime`, `Papers.arxiv_2504_00301.bijOn_carTraj_Ici`,
  `Papers.arxiv_2504_00301.carPassTime`, `Papers.arxiv_2504_00301.carPassTime_loc_eq_sInf`,
  `Papers.arxiv_2504_00301.carDepartTime_eq_carPassTime`
- `Papers.arxiv_2504_00301.carTraj_eq_pos_add_sum`
- `Papers.arxiv_2504_00301.shiftedCarTraj`, `Papers.arxiv_2504_00301.shiftedCarPassTime`,
  `Papers.arxiv_2504_00301.isCarTrajectory_shiftedCarTraj`,
  `Papers.arxiv_2504_00301.shiftedCarPassTime_eq_trajInv`,
  `Papers.arxiv_2504_00301.shiftedCarTraj_eq_rampStep_shiftedCarPassTime`,
  `Papers.arxiv_2504_00301.isRecurrenceR_shiftedCarTraj`,
  `Papers.arxiv_2504_00301.lowerSpeedAtPos_le_rightDeriv_trajInv_shiftedCarTraj`,
  `Papers.arxiv_2504_00301.IsStationaryCarConfig`
- `Papers.arxiv_2504_00301.lowerTrajSeq_le_and_shiftedCarTraj_le_upperTrajSeq`,
  `Papers.arxiv_2504_00301.lowerTrajSeq_toNat_le_and_shiftedCarTraj_le_upperTrajSeq`

## Source correspondence

- `main.tex` (`arXiv:2504.00301v2`):
  - Lines 508–516: `carTraj`, `exists_le_carTraj`, `carDepartTime`, `bijOn_carTraj_Ici`,
    `carPassTime`.
  - `\label{proposition:recursiveFormulaSpeed}`, `\label{eq:recursiveFormulaSpeed}`
    (lines 519–539, statement 519–524): `carPassTime_loc_eq_sInf`, `carDepartTime_eq_carPassTime`,
    `carTraj_eq_pos_add_sum`.
  - `\label{eq:defTrajTimeRescaled}`, `\label{eq:recursiveFormulaSpeedTilde2}` (lines 541–550)
    and `\label{def:stationaryconfiguration}` (lines 683–686; `IsStationaryCarConfig` is the
    weaker shifted-trajectory predicate implied by `IsStationaryCarConfigFor` in
    `StationaryEvolution.lean`): `shiftedCarTraj`, `shiftedCarPassTime`,
    `shiftedCarTraj_eq_rampStep_shiftedCarPassTime`, `shiftedCarTraj_eq_rampStep_trajInv`,
    `isRecurrenceR_shiftedCarTraj`, `IsStationaryCarConfig`.
  - `\label{proposition:boundingTrajectories0}`, `\label{eq:encadrementBounds}` (lines 779–784):
    `lowerSpeedAtPos_le_rightDeriv_trajInv_shiftedCarTraj`,
    `lowerTrajSeq_le_and_shiftedCarTraj_le_upperTrajSeq`,
    `lowerTrajSeq_toNat_le_and_shiftedCarTraj_le_upperTrajSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function Set Topology

/-! ### 1. Individual car trajectories, departure times $T_k$, and passage times $t_k$ -/

/-- Trajectory $t \mapsto y_k(t)$ of car $k \in \mathbb{Z}$ starting from $y_0 \in \mathcal{C}$,
equal to $\Psi_k(t, y_0)$ for $t \ge 0$ and extended by $y_k(0)$ for $t < 0$. -/
noncomputable def carTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    (t : ℝ) : ℝ :=
  if ht : 0 ≤ t then (carDyn w hN t ht y₀).pos k else y₀.pos k

/-- Definitional formula for `carTraj`. -/
theorem carTraj_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ) (t : ℝ) :
    carTraj w hN y₀ k t = if ht : 0 ≤ t then (carDyn w hN t ht y₀).pos k else y₀.pos k := by rfl

/-- Evaluation of `carTraj` at nonnegative time $t \ge 0$. -/
theorem carTraj_of_nonneg {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    {t : ℝ} (ht : 0 ≤ t) :
    carTraj w hN y₀ k t = (carDyn w hN t ht y₀).pos k := by
  rw [carTraj_def]
  split_ifs
  rfl

/-- Evaluation of `carTraj` at negative time $t < 0$. -/
theorem carTraj_of_neg {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    {t : ℝ} (ht : t < 0) :
    carTraj w hN y₀ k t = y₀.pos k := by
  rw [carTraj_def]
  split_ifs with h
  · linarith
  · rfl

/-- Evaluation of `carTraj` at nonpositive time $t \le 0$. -/
theorem carTraj_of_nonpos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    {t : ℝ} (ht : t ≤ 0) :
    carTraj w hN y₀ k t = y₀.pos k := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact carTraj_of_neg w hN y₀ k hlt
  · rw [carTraj_of_nonneg w hN y₀ k le_rfl, carDyn_zero]

/-- Initial value $y_k(0) = y_0.\mathrm{pos}\,k$ of `carTraj`. -/
@[simp, grind =]
theorem carTraj_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ) :
    carTraj w hN y₀ k 0 = y₀.pos k :=
  carTraj_of_nonpos w hN y₀ k le_rfl

/-- Nonnegativity $0 \le y_k(t)$ of all car trajectories. -/
theorem carTraj_nonneg {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    (t : ℝ) :
    0 ≤ carTraj w hN y₀ k t := by
  rw [carTraj_def]
  split_ifs with ht
  · exact (carDyn w hN t ht y₀).pos_nonneg k
  · exact y₀.pos_nonneg k

/-- Semigroup flow identity $y_k(s + t) = \Psi_k(t, \Psi(s, y_0))$ for $s, t \ge 0$. -/
theorem carTraj_add {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    carTraj w hN y₀ k (s + t) = carTraj w hN (carDyn w hN s hs y₀) k t := by
  rw [carTraj_of_nonneg w hN y₀ k (add_nonneg hs ht), carTraj_of_nonneg w hN _ k ht,
    carDyn_carDyn w hN hs ht y₀]

/-- Antitonicity $y_{k_2}(t) \le y_{k_1}(t)$ in the car index $k_1 \le k_2$ at any time $t$. -/
theorem carTraj_antitone_car {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (t : ℝ) :
    Antitone (fun k : ℤ ↦ carTraj w hN y₀ k t) := by
  intro k₁ k₂ hk
  dsimp only
  rw [carTraj_def, carTraj_def]
  split_ifs with ht
  · exact (carDyn w hN t ht y₀).pos_antitone hk
  · exact y₀.pos_antitone hk

/-- Shift equivariance of `carTraj` under `shiftCarRight`. -/
@[simp, grind =]
theorem carTraj_shiftCarRight {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    (t : ℝ) :
    carTraj w hN (shiftCarRight y₀) k t = carTraj w hN y₀ (k - 1) t := by
  rw [carTraj_def, carTraj_def]
  split_ifs with ht
  · rw [carDyn_shiftCarRight, shiftCarRight_pos_apply]
  · exact shiftCarRight_pos_apply y₀ k

/-- On $[t, t + \widehat{\tau}_1(\Psi(t, y_0))]$, `carTraj` is affine with slope
$q_{\widehat{i}_k(\Psi(t, y_0))}$. -/
theorem carTraj_eq_add_pref_of_mem_Icc {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) {t s : ℝ} (ht : 0 ≤ t)
    (hs : s ∈ Icc t (t + nextJumpTimeCar1 w hN (carDyn w hN t ht y₀))) :
    carTraj w hN y₀ k s =
      carTraj w hN y₀ k t + (s - t) * w.pref (indexOfSpeedCar w (carDyn w hN t ht y₀) k) := by
  have hu : 0 ≤ s - t := sub_nonneg.mpr hs.1
  have hle : s - t ≤ nextJumpTimeCar1 w hN (carDyn w hN t ht y₀) := by linarith [hs.2]
  have hst : s = t + (s - t) := by ring
  conv_lhs => rw [hst]
  rw [carTraj_add w hN y₀ k ht hu, carTraj_of_nonneg w hN _ k hu,
    carDyn_eq_carDyn0_of_le w hN hu hle, carDyn0_pos_eq_pref, ← carTraj_of_nonneg w hN y₀ k ht]

/-- Right differentiability of `carTraj` at any $t \ge 0$ with derivative
$q_{\widehat{i}_k(\Psi(t, y_0))}$. -/
theorem hasDerivWithinAt_carTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (carTraj w hN y₀ k)
      (w.pref (indexOfSpeedCar w (carDyn w hN t ht y₀) k)) (Ioi t) t := by
  let yt := carDyn w hN t ht y₀
  let c := w.pref (indexOfSpeedCar w yt k)
  have htau : 0 < nextJumpTimeCar1 w hN yt := nextJumpTimeCar1_pos w hN yt
  have hlin : HasDerivWithinAt (fun s : ℝ ↦ carTraj w hN y₀ k t + (s - t) * c) c (Ioi t) t := by
    have hid := ((hasDerivWithinAt_id t (Ioi t)).sub_const t).mul_const c
    rw [one_mul] at hid
    simpa using hid.const_add (carTraj w hN y₀ k t)
  have hev : carTraj w hN y₀ k =ᶠ[𝓝[>] t] fun s : ℝ ↦ carTraj w hN y₀ k t + (s - t) * c := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_of_pos_right t htau))] with s hs1 hs2
    exact carTraj_eq_add_pref_of_mem_Icc w hN y₀ k ht ⟨(mem_Ioi.mp hs1).le, (mem_Iio.mp hs2).le⟩
  exact hlin.congr_of_eventuallyEq hev (by simp)

/-- Right-derivative formula $D^+ y_k(t) = q_{\widehat{i}_k(\Psi(t, y_0))}$ for $t \ge 0$. -/
theorem rightDeriv_carTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    {t : ℝ} (ht : 0 ≤ t) :
    rightDeriv (carTraj w hN y₀ k) t = w.pref (indexOfSpeedCar w (carDyn w hN t ht y₀) k) :=
  HasDerivWithinAt.rightDeriv_eq (hasDerivWithinAt_carTraj w hN y₀ k ht)

private lemma carTraj_eq_on_jump_Icc {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) (l : ℕ) {s : ℝ}
    (hs : s ∈ Icc (jumpTimeCar w hN l y₀) (jumpTimeCar w hN (l + 1) y₀)) :
    carTraj w hN y₀ k s =
      (carStateAtJump w hN l y₀).pos k +
        (s - jumpTimeCar w hN l y₀) * w.pref (indexOfSpeedCar w (carStateAtJump w hN l y₀) k) := by
  have hs0 : 0 ≤ s := (jumpTimeCar_nonneg w hN l y₀).trans hs.1
  rw [carTraj_of_nonneg w hN y₀ k hs0, carDyn_eq_carDyn0_of_mem_Icc w hN hs0 hs.1 hs.2,
    carDyn0_pos_eq_pref]

private lemma carTraj_sub_eq_rightDeriv_on_jump_Icc {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) (k : ℤ) (l : ℕ) {u v : ℝ} (hlo : jumpTimeCar w hN l y₀ ≤ u) (huv : u < v)
    (hhi : v ≤ jumpTimeCar w hN (l + 1) y₀) :
    carTraj w hN y₀ k v - carTraj w hN y₀ k u = rightDeriv (carTraj w hN y₀ k) u * (v - u) := by
  let c := w.pref (indexOfSpeedCar w (carStateAtJump w hN l y₀) k)
  have hu_mem : u ∈ Icc (jumpTimeCar w hN l y₀) (jumpTimeCar w hN (l + 1) y₀) :=
    ⟨hlo, huv.le.trans hhi⟩
  have hv_mem : v ∈ Icc (jumpTimeCar w hN l y₀) (jumpTimeCar w hN (l + 1) y₀) :=
    ⟨hlo.trans huv.le, hhi⟩
  have hdiff : carTraj w hN y₀ k v - carTraj w hN y₀ k u = c * (v - u) := by
    rw [carTraj_eq_on_jump_Icc w hN y₀ k l hv_mem, carTraj_eq_on_jump_Icc w hN y₀ k l hu_mem]
    ring
  have hlin : HasDerivWithinAt (fun s : ℝ ↦ carTraj w hN y₀ k u + c * (s - u)) c (Ioi u) u := by
    have hid := ((hasDerivWithinAt_id u (Ioi u)).sub_const u).const_mul c
    rw [mul_one] at hid
    simpa using hid.const_add (carTraj w hN y₀ k u)
  have hev : carTraj w hN y₀ k =ᶠ[𝓝[>] u] fun s : ℝ ↦ carTraj w hN y₀ k u + c * (s - u) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (huv.trans_le hhi))] with s hs1 hs2
    have hs_mem : s ∈ Icc (jumpTimeCar w hN l y₀) (jumpTimeCar w hN (l + 1) y₀) :=
      ⟨hlo.trans (mem_Ioi.mp hs1).le, (mem_Iio.mp hs2).le⟩
    rw [carTraj_eq_on_jump_Icc w hN y₀ k l hs_mem, carTraj_eq_on_jump_Icc w hN y₀ k l hu_mem]
    ring
  have hderiv : rightDeriv (carTraj w hN y₀ k) u = c :=
    HasDerivWithinAt.rightDeriv_eq (hlin.congr_of_eventuallyEq hev (by simp))
  rw [hderiv, hdiff]

private lemma carTraj_sub_bounds_of_le_jumpTimeCar {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) (k : ℤ) {m M : ℝ} :
    ∀ (L : ℕ) {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ jumpTimeCar w hN L y₀ →
      (∀ u ∈ Ico t₁ t₂,
        m ≤ rightDeriv (carTraj w hN y₀ k) u ∧ rightDeriv (carTraj w hN y₀ k) u ≤ M) →
      m * (t₂ - t₁) ≤ carTraj w hN y₀ k t₂ - carTraj w hN y₀ k t₁ ∧
        carTraj w hN y₀ k t₂ - carTraj w hN y₀ k t₁ ≤ M * (t₂ - t₁)
  | 0, t₁, t₂, ht₁, hle, hL, _ => by
    have ht₂0 : t₂ ≤ 0 := by simpa using hL
    have heq₁ : t₁ = 0 := le_antisymm (hle.trans ht₂0) ht₁
    have heq₂ : t₂ = 0 := le_antisymm ht₂0 (ht₁.trans hle)
    subst heq₁; subst heq₂; simp
  | L + 1, t₁, t₂, ht₁, hle, hL, hbnd => by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · let τ := jumpTimeCar w hN L y₀
      by_cases hτ : t₂ ≤ τ
      · exact carTraj_sub_bounds_of_le_jumpTimeCar w hN y₀ k L ht₁ hle hτ hbnd
      · push Not at hτ
        let u := max t₁ τ
        have ht₁u : t₁ ≤ u := le_max_left t₁ τ
        have hτu : τ ≤ u := le_max_right t₁ τ
        have hut₂ : u < t₂ := max_lt hlt hτ
        have hseg₁ : m * (u - t₁) ≤ carTraj w hN y₀ k u - carTraj w hN y₀ k t₁ ∧
            carTraj w hN y₀ k u - carTraj w hN y₀ k t₁ ≤ M * (u - t₁) := by
          by_cases ht₁τ : t₁ ≤ τ
          · have hu_eq : u = τ := max_eq_right ht₁τ
            rw [hu_eq]
            exact carTraj_sub_bounds_of_le_jumpTimeCar w hN y₀ k L ht₁ ht₁τ le_rfl
              fun s hs ↦ hbnd s ⟨hs.1, hs.2.trans hτ⟩
          · have hu_eq : u = t₁ := max_eq_left (not_le.mp ht₁τ).le
            simp [hu_eq]
        have hseg₂_eq := carTraj_sub_eq_rightDeriv_on_jump_Icc w hN y₀ k L hτu hut₂ hL
        obtain ⟨hm, hM⟩ := hbnd u ⟨ht₁u, hut₂⟩
        have hnn : 0 ≤ t₂ - u := sub_nonneg.mpr hut₂.le
        exact ⟨by nlinarith [hseg₁.1], by nlinarith [hseg₁.2]⟩

private lemma carTraj_sub_bounds_Ici {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) {m M t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂)
    (hbnd : ∀ u ∈ Ico t₁ t₂,
      m ≤ rightDeriv (carTraj w hN y₀ k) u ∧ rightDeriv (carTraj w hN y₀ k) u ≤ M) :
    m * (t₂ - t₁) ≤ carTraj w hN y₀ k t₂ - carTraj w hN y₀ k t₁ ∧
      carTraj w hN y₀ k t₂ - carTraj w hN y₀ k t₁ ≤ M * (t₂ - t₁) := by
  rcases eventually_atTop.mp ((tendsto_atTop.mp (tendsto_jumpTimeCar_atTop w hN y₀)) t₂) with
    ⟨L, hL⟩
  exact carTraj_sub_bounds_of_le_jumpTimeCar w hN y₀ k L ht₁ hle (hL L le_rfl) hbnd

private lemma pref_indexOfSpeedCar_le_cum_last {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y : CarConfig) (k : ℤ) :
    w.pref (indexOfSpeedCar w y k) ≤ w.cum ⟨N - 1, by omega⟩ := by
  have hqN : w.cum ⟨N - 1, by omega⟩ = w.pref N := by
    rw [← w.pref_succ_eq_cum ⟨N - 1, by omega⟩]
    congr 1; dsimp; omega
  rw [hqN]
  exact w.pref_mono (indexOfSpeedCar_le w y k)

private lemma indexOfSpeedCar_eq_zero_iff {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : CarConfig)
    (k : ℤ) :
    indexOfSpeedCar w y k = 0 ↔ y.pos (k - 1) < w.loc ⟨0, hN⟩ := by
  rw [← not_le, ← lt_indexOfSpeedCar_iff w y k ⟨0, hN⟩]
  dsimp
  omega

/-- Global monotonicity of `carTraj w hN y₀ k` on $\mathbb{R}$. -/
theorem monotone_carTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ) :
    Monotone (carTraj w hN y₀ k) := by
  intro t₁ t₂ hle
  by_cases ht₂ : t₂ ≤ 0
  · rw [carTraj_of_nonpos w hN y₀ k (hle.trans ht₂), carTraj_of_nonpos w hN y₀ k ht₂]
  · push Not at ht₂
    have h0₂ : 0 ≤ carTraj w hN y₀ k t₂ - carTraj w hN y₀ k (max t₁ 0) := by
      have hb := (carTraj_sub_bounds_Ici w hN y₀ k (m := 0) (M := w.cum ⟨N - 1, by omega⟩)
        (le_max_right t₁ 0) (max_le hle ht₂.le) fun u hu ↦ by
          have hu0 : 0 ≤ u := (le_max_right t₁ 0).trans hu.1
          rw [rightDeriv_carTraj w hN y₀ k hu0]
          exact ⟨w.pref_nonneg _, pref_indexOfSpeedCar_le_cum_last w hN _ k⟩).1
      linarith
    by_cases ht₁ : 0 ≤ t₁
    · rw [max_eq_left ht₁] at h0₂; linarith
    · push Not at ht₁
      rw [max_eq_right ht₁.le, carTraj_zero, ← carTraj_of_neg w hN y₀ k ht₁] at h0₂
      linarith

/-- Upper Lipschitz increment bound $y_k(t_2) - y_k(t_1) \le q_N (t_2 - t_1)$ for $t_1 \le t_2$. -/
theorem carTraj_sub_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    carTraj w hN y₀ k t₂ - carTraj w hN y₀ k t₁ ≤ w.cum ⟨N - 1, by omega⟩ * (t₂ - t₁) := by
  have hqN : 0 ≤ w.cum ⟨N - 1, by omega⟩ := (w.cum_pos _).le
  by_cases ht₂ : t₂ ≤ 0
  · rw [carTraj_of_nonpos w hN y₀ k ht₂, carTraj_of_nonpos w hN y₀ k (hle.trans ht₂), sub_self]
    exact mul_nonneg hqN (sub_nonneg.mpr hle)
  · push Not at ht₂
    have hmax := (carTraj_sub_bounds_Ici w hN y₀ k (m := 0) (M := w.cum ⟨N - 1, by omega⟩)
      (le_max_right t₁ 0) (max_le hle ht₂.le) fun u hu ↦ by
        have hu0 : 0 ≤ u := (le_max_right t₁ 0).trans hu.1
        rw [rightDeriv_carTraj w hN y₀ k hu0]
        exact ⟨w.pref_nonneg _, pref_indexOfSpeedCar_le_cum_last w hN _ k⟩).2
    by_cases ht₁ : 0 ≤ t₁
    · rwa [max_eq_left ht₁] at hmax
    · push Not at ht₁
      rw [max_eq_right ht₁.le, carTraj_zero, ← carTraj_of_neg w hN y₀ k ht₁] at hmax
      have hle_t : t₂ - 0 ≤ t₂ - t₁ := by linarith
      exact hmax.trans (mul_le_mul_of_nonneg_left hle_t hqN)

/-- Symmetric Lipschitz bound $|y_k(t_2) - y_k(t_1)| \le q_N |t_2 - t_1|$ on $\mathbb{R}$. -/
theorem abs_carTraj_sub_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    (t₁ t₂ : ℝ) :
    |carTraj w hN y₀ k t₂ - carTraj w hN y₀ k t₁| ≤ w.cum ⟨N - 1, by omega⟩ * |t₂ - t₁| := by
  rcases le_total t₁ t₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (monotone_carTraj w hN y₀ k hle)),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact carTraj_sub_le w hN y₀ k hle
  · rw [abs_sub_comm, abs_sub_comm t₂ t₁,
      abs_of_nonneg (sub_nonneg.mpr (monotone_carTraj w hN y₀ k hle)),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact carTraj_sub_le w hN y₀ k hle

/-- Global continuity of `carTraj w hN y₀ k` on $\mathbb{R}$. -/
theorem continuous_carTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ) :
    Continuous (carTraj w hN y₀ k) := by
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  let M := w.cum ⟨N - 1, by omega⟩
  have hM : 0 < M := w.cum_pos _
  refine ⟨ε / M, div_pos hε hM, fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  have hlt : M * |t - t₀| < ε := by rwa [lt_div_iff₀ hM, mul_comm] at ht
  exact (abs_carTraj_sub_le w hN y₀ k t₀ t).trans_lt hlt

/-- Once car $k - 1$ reaches road sign $a_1$ at time $t_1 \ge 0$, car $k$ moves with slope at least
$q_1$ on $[t_1, \infty)$. -/
theorem carTraj_sub_ge_of_loc_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂)
    (hloc : w.loc ⟨0, hN⟩ ≤ carTraj w hN y₀ (k - 1) t₁) :
    w.cum ⟨0, hN⟩ * (t₂ - t₁) ≤ carTraj w hN y₀ k t₂ - carTraj w hN y₀ k t₁ := by
  refine (carTraj_sub_bounds_Ici w hN y₀ k (M := w.cum ⟨N - 1, by omega⟩) ht₁ hle fun u hu ↦ ?_).1
  have hu0 : 0 ≤ u := ht₁.trans hu.1
  rw [rightDeriv_carTraj w hN y₀ k hu0]
  refine ⟨?_, pref_indexOfSpeedCar_le_cum_last w hN _ k⟩
  have hpos_ge : w.loc ⟨0, hN⟩ ≤ (carDyn w hN u hu0 y₀).pos (k - 1) := by
    rw [← carTraj_of_nonneg w hN y₀ (k - 1) hu0]
    exact hloc.trans (monotone_carTraj w hN y₀ (k - 1) hu.1)
  have hidx : 1 ≤ indexOfSpeedCar w (carDyn w hN u hu0 y₀) k := by
    have hlt := (lt_indexOfSpeedCar_iff w (carDyn w hN u hu0 y₀) k ⟨0, hN⟩).mpr hpos_ge
    dsimp at hlt; omega
  rw [← w.pref_succ_eq_cum ⟨0, hN⟩]
  exact w.pref_mono hidx

/-- Every car eventually reaches and passes every position $M \in \mathbb{R}$. -/
theorem exists_le_carTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    (M : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ M ≤ carTraj w hN y₀ k t := by
  let c₀ := carCursor w y₀ ⟨0, hN⟩
  have hq0 : 0 < w.cum ⟨0, hN⟩ := w.cum_pos _
  have hbase : ∀ m : ℤ, m ≤ c₀ + 1 → ∀ B : ℝ, ∃ t : ℝ, 0 ≤ t ∧ B ≤ carTraj w hN y₀ m t := by
    intro m hm B
    have hloc : w.loc ⟨0, hN⟩ ≤ carTraj w hN y₀ (m - 1) 0 := by
      rw [carTraj_zero]
      exact (le_carCursor_iff w y₀ ⟨0, hN⟩).mp (by omega)
    let t := max (B / w.cum ⟨0, hN⟩) 0
    have ht : 0 ≤ t := le_max_right _ _
    have hge := carTraj_sub_ge_of_loc_le w hN y₀ m le_rfl ht hloc
    rw [carTraj_zero, sub_zero] at hge
    have hBt : B ≤ w.cum ⟨0, hN⟩ * t := by
      have hdiv : B / w.cum ⟨0, hN⟩ ≤ t := le_max_left _ _
      rwa [div_le_iff₀ hq0, mul_comm] at hdiv
    exact ⟨t, ht, by linarith [y₀.pos_nonneg m]⟩
  have hind : ∀ d : ℕ, ∀ B : ℝ, ∃ t : ℝ, 0 ≤ t ∧ B ≤ carTraj w hN y₀ (c₀ + 1 + d) t := by
    intro d
    induction d with
    | zero => simpa using hbase (c₀ + 1) le_rfl
    | succ d ih =>
      intro B
      obtain ⟨t₁, ht₁, hloc₁⟩ := ih (w.loc ⟨0, hN⟩)
      have hpred : (c₀ + 1 + ↑(d + 1) : ℤ) - 1 = c₀ + 1 + ↑d := by omega
      let t := t₁ + max (B / w.cum ⟨0, hN⟩) 0
      have ht_ge : t₁ ≤ t := le_add_of_nonneg_right (le_max_right _ _)
      have hge := carTraj_sub_ge_of_loc_le w hN y₀ (c₀ + 1 + ↑(d + 1)) ht₁ ht_ge
        (by rwa [hpred])
      have hBt : B ≤ w.cum ⟨0, hN⟩ * (t - t₁) := by
        have hdiv : B / w.cum ⟨0, hN⟩ ≤ t - t₁ := by simp [t]
        rwa [div_le_iff₀ hq0, mul_comm] at hdiv
      exact ⟨t, ht₁.trans ht_ge, by linarith [carTraj_nonneg w hN y₀ (c₀ + 1 + ↑(d + 1)) t₁]⟩
  by_cases hk : k ≤ c₀ + 1
  · exact hbase k hk M
  · have hkeq : c₀ + 1 + ((k - (c₀ + 1)).toNat : ℤ) = k := by omega
    rw [← hkeq]
    exact hind (k - (c₀ + 1)).toNat M

/-- Every car trajectory diverges to $+\infty$ as $t \to +\infty$. -/
theorem tendsto_carTraj_atTop {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ) :
    Tendsto (carTraj w hN y₀ k) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  obtain ⟨t₀, _, ht₀⟩ := exists_le_carTraj w hN y₀ k B
  exact eventually_atTop.mpr ⟨t₀, fun t ht ↦ ht₀.trans (monotone_carTraj w hN y₀ k ht)⟩

/-- Departure time $T_k = \inf \{t \ge 0 \mid a_1 \le y_{k-1}(t)\}$ at which car $k$ starts
moving. -/
noncomputable def carDepartTime {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ w.loc ⟨0, hN⟩ ≤ carTraj w hN y₀ (k - 1) t}

/-- Definitional formula for `carDepartTime`. -/
theorem carDepartTime_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ) :
    carDepartTime w hN y₀ k =
      sInf {t : ℝ | 0 ≤ t ∧ w.loc ⟨0, hN⟩ ≤ carTraj w hN y₀ (k - 1) t} := by rfl

/-- Shift equivariance of `carDepartTime` under `shiftCarRight`. -/
@[simp, grind =]
theorem carDepartTime_shiftCarRight {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) :
    carDepartTime w hN (shiftCarRight y₀) k = carDepartTime w hN y₀ (k - 1) := by
  simp only [carDepartTime_def, carTraj_shiftCarRight]

private lemma hitSet_nonempty {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    (x : ℝ) :
    {t : ℝ | 0 ≤ t ∧ x ≤ carTraj w hN y₀ k t}.Nonempty :=
  let ⟨t, ht, hx⟩ := exists_le_carTraj w hN y₀ k x
  ⟨t, ht, hx⟩

private lemma hitSet_bddBelow {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    (x : ℝ) :
    BddBelow {t : ℝ | 0 ≤ t ∧ x ≤ carTraj w hN y₀ k t} :=
  ⟨0, fun _ h ↦ h.1⟩

private lemma hitSet_isClosed {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    (x : ℝ) :
    IsClosed {t : ℝ | 0 ≤ t ∧ x ≤ carTraj w hN y₀ k t} :=
  isClosed_Ici.inter (isClosed_Ici.preimage (continuous_carTraj w hN y₀ k))

private lemma sInf_hitSet_mem {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    (x : ℝ) :
    sInf {t : ℝ | 0 ≤ t ∧ x ≤ carTraj w hN y₀ k t} ∈
      {t : ℝ | 0 ≤ t ∧ x ≤ carTraj w hN y₀ k t} :=
  (hitSet_isClosed w hN y₀ k x).csInf_mem (hitSet_nonempty w hN y₀ k x)
    (hitSet_bddBelow w hN y₀ k x)

/-- Nonnegativity $0 \le T_k$ of the departure time. -/
theorem carDepartTime_nonneg {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ) :
    0 ≤ carDepartTime w hN y₀ k :=
  (sInf_hitSet_mem w hN y₀ (k - 1) (w.loc ⟨0, hN⟩)).1

/-- At time $T_k$, car $k - 1$ has position at least $a_1$. -/
theorem loc_zero_le_carTraj_carDepartTime {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) :
    w.loc ⟨0, hN⟩ ≤ carTraj w hN y₀ (k - 1) (carDepartTime w hN y₀ k) :=
  (sInf_hitSet_mem w hN y₀ (k - 1) (w.loc ⟨0, hN⟩)).2

/-- Characterization $T_k \le t \iff a_1 \le y_{k-1}(t)$ for $t \ge 0$. -/
theorem carDepartTime_le_iff {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    {t : ℝ} (ht : 0 ≤ t) :
    carDepartTime w hN y₀ k ≤ t ↔ w.loc ⟨0, hN⟩ ≤ carTraj w hN y₀ (k - 1) t :=
  ⟨fun hle ↦ (loc_zero_le_carTraj_carDepartTime w hN y₀ k).trans
    (monotone_carTraj w hN y₀ (k - 1) hle),
    fun hloc ↦ csInf_le (hitSet_bddBelow w hN y₀ (k - 1) (w.loc ⟨0, hN⟩)) ⟨ht, hloc⟩⟩

/-- Characterization $t < T_k \iff y_{k-1}(t) < a_1$ for $t \ge 0$. -/
theorem lt_carDepartTime_iff {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    {t : ℝ} (ht : 0 ≤ t) :
    t < carDepartTime w hN y₀ k ↔ carTraj w hN y₀ (k - 1) t < w.loc ⟨0, hN⟩ := by
  rw [← not_le, carDepartTime_le_iff w hN y₀ k ht, not_le]

/-- Characterization $T_k = 0 \iff a_1 \le y_{k-1}(0)$. -/
theorem carDepartTime_eq_zero_iff {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) :
    carDepartTime w hN y₀ k = 0 ↔ w.loc ⟨0, hN⟩ ≤ y₀.pos (k - 1) := by
  rw [le_antisymm_iff, and_iff_left (carDepartTime_nonneg w hN y₀ k),
    carDepartTime_le_iff w hN y₀ k le_rfl, carTraj_zero]

/-- Car $k$ remains at its initial position $y_k(0)$ for all $t \le T_k$. -/
theorem carTraj_eq_pos_of_le_carDepartTime {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) (k : ℤ) {t : ℝ} (ht : t ≤ carDepartTime w hN y₀ k) :
    carTraj w hN y₀ k t = y₀.pos k := by
  by_cases ht0 : t ≤ 0
  · exact carTraj_of_nonpos w hN y₀ k ht0
  · push Not at ht0
    have hb := carTraj_sub_bounds_Ici w hN y₀ k (m := 0) (M := 0) le_rfl ht0.le fun u hu ↦ by
      have hut : u < carDepartTime w hN y₀ k := hu.2.trans_le ht
      have hlt : (carDyn w hN u hu.1 y₀).pos (k - 1) < w.loc ⟨0, hN⟩ := by
        rw [← carTraj_of_nonneg w hN y₀ (k - 1) hu.1]
        exact (lt_carDepartTime_iff w hN y₀ k hu.1).mp hut
      rw [rightDeriv_carTraj w hN y₀ k hu.1,
        (indexOfSpeedCar_eq_zero_iff w hN (carDyn w hN u hu.1 y₀) k).mpr hlt, w.pref_zero]
      exact ⟨le_rfl, le_rfl⟩
    rw [carTraj_zero] at hb
    linarith [hb.1, hb.2]

/-- At departure time $T_k$, car $k$ is still at $y_k(0)$. -/
@[simp, grind =]
theorem carTraj_carDepartTime {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ) :
    carTraj w hN y₀ k (carDepartTime w hN y₀ k) = y₀.pos k :=
  carTraj_eq_pos_of_le_carDepartTime w hN y₀ k le_rfl

/-- Lower slope bound $q_1 (t_2 - t_1) \le y_k(t_2) - y_k(t_1)$ on $[T_k, \infty)$. -/
theorem carTraj_sub_ge_of_carDepartTime_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) (k : ℤ) {t₁ t₂ : ℝ} (ht₁ : carDepartTime w hN y₀ k ≤ t₁) (hle : t₁ ≤ t₂) :
    w.cum ⟨0, hN⟩ * (t₂ - t₁) ≤ carTraj w hN y₀ k t₂ - carTraj w hN y₀ k t₁ :=
  carTraj_sub_ge_of_loc_le w hN y₀ k ((carDepartTime_nonneg w hN y₀ k).trans ht₁) hle
    ((loc_zero_le_carTraj_carDepartTime w hN y₀ k).trans
      (monotone_carTraj w hN y₀ (k - 1) ht₁))

/-- Strict monotonicity of `carTraj w hN y₀ k` on $[T_k, \infty)$. -/
theorem strictMonoOn_carTraj_Ici {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) :
    StrictMonoOn (carTraj w hN y₀ k) (Ici (carDepartTime w hN y₀ k)) := by
  intro t₁ ht₁ t₂ _ hlt
  have hge := carTraj_sub_ge_of_carDepartTime_le w hN y₀ k ht₁ hlt.le
  have hpos : 0 < w.cum ⟨0, hN⟩ * (t₂ - t₁) := mul_pos (w.cum_pos _) (sub_pos.mpr hlt)
  linarith

/-- Surjectivity of `carTraj w hN y₀ k` from $[T_k, \infty)$ onto $[y_k(0), \infty)$. -/
theorem surjOn_carTraj_Ici {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ) :
    SurjOn (carTraj w hN y₀ k) (Ici (carDepartTime w hN y₀ k)) (Ici (y₀.pos k)) := by
  have hsub := intermediate_value_Ici (a := carDepartTime w hN y₀ k)
    (continuous_carTraj w hN y₀ k).continuousOn (tendsto_carTraj_atTop w hN y₀ k)
  rwa [carTraj_carDepartTime] at hsub

/-- `carTraj w hN y₀ k` restricts to a bijection from $[T_k, \infty)$ onto $[y_k(0), \infty)$. -/
theorem bijOn_carTraj_Ici {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ) :
    BijOn (carTraj w hN y₀ k) (Ici (carDepartTime w hN y₀ k)) (Ici (y₀.pos k)) := by
  refine ⟨fun t ht ↦ ?_, (strictMonoOn_carTraj_Ici w hN y₀ k).injOn,
    surjOn_carTraj_Ici w hN y₀ k⟩
  rw [mem_Ici, ← carTraj_carDepartTime w hN y₀ k]
  exact monotone_carTraj w hN y₀ k ht

/-- Passage time $t_k(x)$ of car $k$, equal to $0$ for $x < y_k(0)$ and to the inverse of
$y_k : [T_k, \infty) \to [y_k(0), \infty)$ for $x \ge y_k(0)$. -/
noncomputable def carPassTime {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    (x : ℝ) : ℝ :=
  if x < y₀.pos k then 0
  else sInf {t : ℝ | carDepartTime w hN y₀ k ≤ t ∧ x ≤ carTraj w hN y₀ k t}

/-- Definitional formula for `carPassTime`. -/
theorem carPassTime_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    (x : ℝ) :
    carPassTime w hN y₀ k x =
      if x < y₀.pos k then 0
      else sInf {t : ℝ | carDepartTime w hN y₀ k ≤ t ∧ x ≤ carTraj w hN y₀ k t} := by rfl

/-- Shift equivariance of `carPassTime` under `shiftCarRight`. -/
@[simp, grind =]
theorem carPassTime_shiftCarRight {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) (x : ℝ) :
    carPassTime w hN (shiftCarRight y₀) k x = carPassTime w hN y₀ (k - 1) x := by
  simp only [carPassTime_def, shiftCarRight_pos_apply, carDepartTime_shiftCarRight,
    carTraj_shiftCarRight]

/-- Convention $t_k(x) = 0$ for $x < y_k(0)$. -/
theorem carPassTime_of_lt {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    {x : ℝ} (hx : x < y₀.pos k) :
    carPassTime w hN y₀ k x = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma carPassTime_set_eq_Ici {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) {t₀ : ℝ} (ht₀ : carDepartTime w hN y₀ k ≤ t₀) :
    {t : ℝ | carDepartTime w hN y₀ k ≤ t ∧ carTraj w hN y₀ k t₀ ≤ carTraj w hN y₀ k t} =
      Ici t₀ := by
  ext t
  simp only [mem_ofPred_eq, mem_Ici]
  refine ⟨fun ⟨ht, hle⟩ ↦ ((strictMonoOn_carTraj_Ici w hN y₀ k).le_iff_le ht₀ ht).mp hle,
    fun hle ↦ ⟨ht₀.trans hle, monotone_carTraj w hN y₀ k hle⟩⟩

/-- Left inverse identity $t_k(y_k(t)) = t$ for all $t \ge T_k$. -/
theorem carPassTime_carTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    {t : ℝ} (ht : carDepartTime w hN y₀ k ≤ t) :
    carPassTime w hN y₀ k (carTraj w hN y₀ k t) = t := by
  have hge : y₀.pos k ≤ carTraj w hN y₀ k t := (bijOn_carTraj_Ici w hN y₀ k).mapsTo ht
  rw [carPassTime_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hge),
    carPassTime_set_eq_Ici w hN y₀ k ht, csInf_Ici]

/-- At $x = y_k(0)$, `carPassTime` equals the departure time $T_k$. -/
@[simp, grind =]
theorem carPassTime_pos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ) :
    carPassTime w hN y₀ k (y₀.pos k) = carDepartTime w hN y₀ k := by
  simpa using carPassTime_carTraj w hN y₀ k le_rfl

/-- Right inverse identity $y_k(t_k(x)) = x$ for all $x \ge y_k(0)$. -/
theorem carTraj_carPassTime {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    {x : ℝ} (hx : y₀.pos k ≤ x) :
    carTraj w hN y₀ k (carPassTime w hN y₀ k x) = x := by
  obtain ⟨t, ht, rfl⟩ := surjOn_carTraj_Ici w hN y₀ k hx
  rw [carPassTime_carTraj w hN y₀ k ht]

/-- Lower bound $T_k \le t_k(x)$ for all $x \ge y_k(0)$. -/
theorem carDepartTime_le_carPassTime {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) {x : ℝ} (hx : y₀.pos k ≤ x) :
    carDepartTime w hN y₀ k ≤ carPassTime w hN y₀ k x := by
  obtain ⟨t, ht, rfl⟩ := surjOn_carTraj_Ici w hN y₀ k hx
  rwa [carPassTime_carTraj w hN y₀ k ht]

/-- Nonnegativity $0 \le t_k(x)$ of `carPassTime` for all $x \in \mathbb{R}$. -/
theorem carPassTime_nonneg {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    (x : ℝ) :
    0 ≤ carPassTime w hN y₀ k x := by
  by_cases hx : x < y₀.pos k
  · rw [carPassTime_of_lt w hN y₀ k hx]
  · exact (carDepartTime_nonneg w hN y₀ k).trans
      (carDepartTime_le_carPassTime w hN y₀ k (not_lt.mp hx))

/-- `carPassTime` and `carTraj` are mutually inverse between $[T_k, \infty)$ and
$[y_k(0), \infty)$. -/
theorem invOn_carPassTime_carTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) :
    InvOn (carPassTime w hN y₀ k) (carTraj w hN y₀ k)
      (Ici (carDepartTime w hN y₀ k)) (Ici (y₀.pos k)) :=
  ⟨fun _ ht ↦ carPassTime_carTraj w hN y₀ k ht, fun _ hx ↦ carTraj_carPassTime w hN y₀ k hx⟩

/-- `carPassTime w hN y₀ k` restricts to a bijection from $[y_k(0), \infty)$ onto
$[T_k, \infty)$. -/
theorem bijOn_carPassTime_Ici {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ) :
    BijOn (carPassTime w hN y₀ k) (Ici (y₀.pos k)) (Ici (carDepartTime w hN y₀ k)) :=
  (invOn_carPassTime_carTraj w hN y₀ k).symm.bijOn
    (fun _ hx ↦ carDepartTime_le_carPassTime w hN y₀ k hx)
    (bijOn_carTraj_Ici w hN y₀ k).mapsTo

/-- For any position $x > y_k(0)$, $t_k(x)$ is the unique time $t \in \mathbb{R}$ at which
$y_k(t) = x$. -/
theorem carTraj_eq_iff_eq_carPassTime_of_lt {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) (k : ℤ) {x : ℝ} (hx : y₀.pos k < x) (t : ℝ) :
    carTraj w hN y₀ k t = x ↔ t = carPassTime w hN y₀ k x := by
  refine ⟨fun htx ↦ ?_, fun h ↦ h ▸ carTraj_carPassTime w hN y₀ k hx.le⟩
  have ht_gt : carDepartTime w hN y₀ k < t := by
    by_contra hle
    rw [carTraj_eq_pos_of_le_carDepartTime w hN y₀ k (not_lt.mp hle)] at htx
    linarith
  rw [← htx, carPassTime_carTraj w hN y₀ k ht_gt.le]

/-- Strict monotonicity of `carPassTime w hN y₀ k` on $[y_k(0), \infty)$. -/
theorem strictMonoOn_carPassTime_Ici {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) :
    StrictMonoOn (carPassTime w hN y₀ k) (Ici (y₀.pos k)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  by_contra! hge
  have hle := monotone_carTraj w hN y₀ k hge
  rw [carTraj_carPassTime w hN y₀ k hx₂, carTraj_carPassTime w hN y₀ k hx₁] at hle
  linarith

/-- Global monotonicity of `carPassTime w hN y₀ k` on $\mathbb{R}$. -/
theorem monotone_carPassTime {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ) :
    Monotone (carPassTime w hN y₀ k) := by
  intro x₁ x₂ hle
  by_cases hx₁ : x₁ < y₀.pos k
  · rw [carPassTime_of_lt w hN y₀ k hx₁]
    exact carPassTime_nonneg w hN y₀ k x₂
  · have hx₁' : y₀.pos k ≤ x₁ := not_lt.mp hx₁
    exact (strictMonoOn_carPassTime_Ici w hN y₀ k).monotoneOn hx₁' (hx₁'.trans hle) hle

private lemma carDepartTime_eq_zero_of_loc_zero_le_pos {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) {k : ℤ} (h : w.loc ⟨0, hN⟩ ≤ y₀.pos k) :
    carDepartTime w hN y₀ k = 0 := by
  have hk_pos : 0 < y₀.pos k := (w.loc_pos ⟨0, hN⟩).trans_le h
  have hk_front : k ≤ y₀.front := (y₀.pos_pos_iff_le_front k).mp hk_pos
  exact (carDepartTime_eq_zero_iff w hN y₀ k).mpr
    (h.trans (y₀.pos_lt_pos_pred_of_le_front hk_front).le)

/-- Uniform infimum characterization $t_k(x) = \inf \{t \ge 0 \mid x \le y_k(t)\}$ for every
position $x \ge a_1$. -/
theorem carPassTime_eq_sInf_of_loc_zero_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) (k : ℤ) {x : ℝ} (hx : w.loc ⟨0, hN⟩ ≤ x) :
    carPassTime w hN y₀ k x = sInf {t : ℝ | 0 ≤ t ∧ x ≤ carTraj w hN y₀ k t} := by
  rcases lt_trichotomy x (y₀.pos k) with hlt | heq | hgt
  · rw [carPassTime_of_lt w hN y₀ k hlt]
    exact (le_antisymm (csInf_le (hitSet_bddBelow w hN y₀ k x)
      ⟨le_rfl, by rw [carTraj_zero]; exact hlt.le⟩) (sInf_hitSet_mem w hN y₀ k x).1).symm
  · subst heq
    have hT0 : carDepartTime w hN y₀ k = 0 :=
      carDepartTime_eq_zero_of_loc_zero_le_pos w hN y₀ hx
    rw [carPassTime_pos, hT0]
    exact (le_antisymm (csInf_le (hitSet_bddBelow w hN y₀ k (y₀.pos k))
      ⟨le_rfl, by rw [carTraj_zero]⟩) (sInf_hitSet_mem w hN y₀ k (y₀.pos k)).1).symm
  · rw [carPassTime_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)]
    congr 1; ext t
    simp only [mem_ofPred_eq]
    refine ⟨fun ⟨hT, hxt⟩ ↦ ⟨(carDepartTime_nonneg w hN y₀ k).trans hT, hxt⟩,
      fun ⟨_, hxt⟩ ↦ ⟨?_, hxt⟩⟩
    by_contra hltT
    push Not at hltT
    rw [carTraj_eq_pos_of_le_carDepartTime w hN y₀ k hltT.le] at hxt
    linarith

/-- Infimum formula $t_k(a_j) = \inf \{t \ge 0 \mid a_j \le y_k(t)\}$ at every road sign $a_j$. -/
theorem carPassTime_loc_eq_sInf {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) (j : Fin N) :
    carPassTime w hN y₀ k (w.loc j) = sInf {t : ℝ | 0 ≤ t ∧ w.loc j ≤ carTraj w hN y₀ k t} :=
  carPassTime_eq_sInf_of_loc_zero_le w hN y₀ k
    (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))

/-- Identity $T_k = t_{k-1}(a_1)$ relating departure time and road-sign passage time. -/
theorem carDepartTime_eq_carPassTime {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) :
    carDepartTime w hN y₀ k = carPassTime w hN y₀ (k - 1) (w.loc ⟨0, hN⟩) :=
  (carPassTime_loc_eq_sInf w hN y₀ (k - 1) ⟨0, hN⟩).symm

/-- Order equivalence $t_k(a_j) \le t \iff a_j \le y_k(t)$ for $t \ge 0$ and
$j \in \mathrm{Fin}\,N$. -/
theorem carPassTime_loc_le_iff {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    (j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    carPassTime w hN y₀ k (w.loc j) ≤ t ↔ w.loc j ≤ carTraj w hN y₀ k t := by
  rw [carPassTime_loc_eq_sInf]
  exact ⟨fun hle ↦ (sInf_hitSet_mem w hN y₀ k (w.loc j)).2.trans
    (monotone_carTraj w hN y₀ k hle),
    fun hloc ↦ csInf_le (hitSet_bddBelow w hN y₀ k (w.loc j)) ⟨ht, hloc⟩⟩

/-! ### 2. Recursive formula for car trajectories -/

private lemma carTraj_eq_add_pref_of_stage {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) (k : ℤ) (i : ℕ) (hiN : i ≤ N) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂)
    (hlo : ∀ hi0 : 0 < i, carPassTime w hN y₀ (k - 1) (w.loc ⟨i - 1, by omega⟩) ≤ t₁)
    (hhi : ∀ hi : i < N, t₂ ≤ carPassTime w hN y₀ (k - 1) (w.loc ⟨i, hi⟩)) :
    carTraj w hN y₀ k t₂ = carTraj w hN y₀ k t₁ + (t₂ - t₁) * w.pref i := by
  have hb := carTraj_sub_bounds_Ici w hN y₀ k (m := w.pref i) (M := w.pref i) ht₁ hle fun u hu ↦ by
    have hu0 : 0 ≤ u := ht₁.trans hu.1
    rw [rightDeriv_carTraj w hN y₀ k hu0]
    suffices indexOfSpeedCar w (carDyn w hN u hu0 y₀) k = i by rw [this]; exact ⟨le_rfl, le_rfl⟩
    apply le_antisymm
    · by_cases hi : i < N
      · by_contra hgt
        have hlt_idx : i < indexOfSpeedCar w (carDyn w hN u hu0 y₀) k := by omega
        have hge_loc := (lt_indexOfSpeedCar_iff w (carDyn w hN u hu0 y₀) k ⟨i, hi⟩).mp hlt_idx
        rw [← carTraj_of_nonneg w hN y₀ (k - 1) hu0,
          ← carPassTime_loc_le_iff w hN y₀ (k - 1) ⟨i, hi⟩ hu0] at hge_loc
        linarith [hu.2, hhi hi]
      · have hi_eq : i = N := by omega
        rw [hi_eq]; exact indexOfSpeedCar_le w _ k
    · by_cases hi0 : 0 < i
      · have hle_loc : w.loc ⟨i - 1, by omega⟩ ≤ (carDyn w hN u hu0 y₀).pos (k - 1) := by
          rw [← carTraj_of_nonneg w hN y₀ (k - 1) hu0,
            ← carPassTime_loc_le_iff w hN y₀ (k - 1) ⟨i - 1, by omega⟩ hu0]
          exact (hlo hi0).trans hu.1
        have hlt_idx := (lt_indexOfSpeedCar_iff w (carDyn w hN u hu0 y₀) k ⟨i - 1, by omega⟩).mpr
          hle_loc
        dsimp at hlt_idx; omega
      · omega
  linarith [hb.1, hb.2]

private lemma carTraj_eq_pos_add_sum_stage {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) (k : ℤ) :
    ∀ (m : ℕ), m ≤ N → ∀ {t : ℝ}, 0 ≤ t →
      (∀ hm : m < N, t ≤ carPassTime w hN y₀ (k - 1) (w.loc ⟨m, hm⟩)) →
      carTraj w hN y₀ k t =
        y₀.pos k +
          ∑ j : Fin N with j.val < m,
            w.rate j * max (t - carPassTime w hN y₀ (k - 1) (w.loc j)) 0
  | 0, _, t, _, hhi => by
    have htT : t ≤ carDepartTime w hN y₀ k := by
      rw [carDepartTime_eq_carPassTime]; exact hhi hN
    rw [carTraj_eq_pos_of_le_carDepartTime w hN y₀ k htT]
    simp
  | m + 1, hm1, t, ht, hhi => by
    have hm : m < N := by omega
    let τ := carPassTime w hN y₀ (k - 1) (w.loc ⟨m, hm⟩)
    have hτ0 : 0 ≤ τ := carPassTime_nonneg w hN y₀ (k - 1) _
    have hsplit : ({j : Fin N | j.val < m + 1} : Finset (Fin N)) =
        insert ⟨m, hm⟩ ({j : Fin N | j.val < m} : Finset (Fin N)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨m, hm⟩ : Fin N) ∉ ({j : Fin N | j.val < m} : Finset (Fin N)) := by simp
    rcases le_total t τ with htτ | hτt
    · rw [carTraj_eq_pos_add_sum_stage w hN y₀ k m hm.le ht (fun _ ↦ htτ), hsplit,
        Finset.sum_insert hnot]
      have hzero_term : w.rate ⟨m, hm⟩ * max (t - τ) 0 = 0 := by
        rw [max_eq_right (by linarith), mul_zero]
      dsimp [τ] at hzero_term ⊢
      linarith
    · have hih_τ := carTraj_eq_pos_add_sum_stage w hN y₀ k m hm.le hτ0 (fun _ ↦ le_rfl)
      have hstage := carTraj_eq_add_pref_of_stage w hN y₀ k (m + 1) hm1 hτ0 hτt
        (fun _ ↦ le_rfl) hhi
      have hpref : w.pref (m + 1) =
          w.rate ⟨m, hm⟩ + ∑ j : Fin N with j.val < m, w.rate j := by
        rw [w.pref_succ hm, add_comm, w.pref_def, prefixRate_def]
      rw [hstage, hih_τ, hpref, hsplit, Finset.sum_insert hnot]
      have hm_term : (t - τ) * w.rate ⟨m, hm⟩ = w.rate ⟨m, hm⟩ * max (t - τ) 0 := by
        rw [max_eq_left (by linarith), mul_comm]
      have hsum_eq :
          (∑ j : Fin N with j.val < m,
              w.rate j * max (τ - carPassTime w hN y₀ (k - 1) (w.loc j)) 0) +
            (t - τ) * ∑ j : Fin N with j.val < m, w.rate j =
          ∑ j : Fin N with j.val < m,
            w.rate j * max (t - carPassTime w hN y₀ (k - 1) (w.loc j)) 0 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt : j < ⟨m, hm⟩ := Fin.mk_lt_mk.mpr (Finset.mem_filter.mp hj).2
        have hτj : carPassTime w hN y₀ (k - 1) (w.loc j) ≤ τ :=
          monotone_carPassTime w hN y₀ (k - 1) (w.loc_strictMono hjlt).le
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      dsimp [τ] at hm_term hsum_eq ⊢
      linarith

/-- Recursive trajectory formula
$y_k(t) = y_k(0) + \sum_{j=1}^N p_j \max(t - t_{k-1}(a_j), 0)$ for all $t \ge 0$ and
$k \in \mathbb{Z}$. -/
theorem carTraj_eq_pos_add_sum {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    {t : ℝ} (ht : 0 ≤ t) :
    carTraj w hN y₀ k t =
      y₀.pos k + ∑ j : Fin N, w.rate j * max (t - carPassTime w hN y₀ (k - 1) (w.loc j)) 0 := by
  have hN_stage :=
    carTraj_eq_pos_add_sum_stage w hN y₀ k N le_rfl ht fun hm ↦ absurd hm (lt_irrefl N)
  have huniv : ({j : Fin N | j.val < N} : Finset (Fin N)) = Finset.univ := by
    ext j; simp
  rwa [huniv] at hN_stage

/-! ### 3. Shifted car trajectories $\bar{y}_k$, $\bar{t}_k$, and stationary configurations -/

/-- Time-shifted trajectory $\bar{y}_k(t) = y_k(\max(t, 0) + T_k)$ of car $k \in \mathbb{Z}$,
starting motion at $t = 0$. -/
noncomputable def shiftedCarTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) (t : ℝ) : ℝ :=
  carTraj w hN y₀ k (max t 0 + carDepartTime w hN y₀ k)

/-- Definitional formula for `shiftedCarTraj`. -/
theorem shiftedCarTraj_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    (t : ℝ) :
    shiftedCarTraj w hN y₀ k t =
      carTraj w hN y₀ k (max t 0 + carDepartTime w hN y₀ k) := by rfl

/-- For $t \ge 0$, $\bar{y}_k(t) = y_k(t + T_k)$. -/
theorem shiftedCarTraj_of_nonneg {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    shiftedCarTraj w hN y₀ k t = carTraj w hN y₀ k (t + carDepartTime w hN y₀ k) := by
  rw [shiftedCarTraj_def, max_eq_left ht]

/-- For $t \le 0$, $\bar{y}_k(t) = y_k(0)$. -/
theorem shiftedCarTraj_of_nonpos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) {t : ℝ} (ht : t ≤ 0) :
    shiftedCarTraj w hN y₀ k t = y₀.pos k := by
  rw [shiftedCarTraj_def, max_eq_right ht, zero_add, carTraj_carDepartTime]

/-- Initial value $\bar{y}_k(0) = y_k(0)$ of `shiftedCarTraj`. -/
@[simp, grind =]
theorem shiftedCarTraj_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ) :
    shiftedCarTraj w hN y₀ k 0 = y₀.pos k :=
  shiftedCarTraj_of_nonpos w hN y₀ k le_rfl

/-- Shift equivariance of `shiftedCarTraj` under `shiftCarRight`. -/
@[simp, grind =]
theorem shiftedCarTraj_shiftCarRight {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) (t : ℝ) :
    shiftedCarTraj w hN (shiftCarRight y₀) k t = shiftedCarTraj w hN y₀ (k - 1) t := by
  simp only [shiftedCarTraj_def, carDepartTime_shiftCarRight, carTraj_shiftCarRight]

/-- Global continuity of `shiftedCarTraj w hN y₀ k` on $\mathbb{R}$. -/
theorem continuous_shiftedCarTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) :
    Continuous (shiftedCarTraj w hN y₀ k) :=
  (continuous_carTraj w hN y₀ k).comp ((continuous_id.max continuous_const).add continuous_const)

/-- Strict monotonicity of `shiftedCarTraj w hN y₀ k` on $[0, \infty)$. -/
theorem strictMonoOn_shiftedCarTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) :
    StrictMonoOn (shiftedCarTraj w hN y₀ k) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [shiftedCarTraj_of_nonneg w hN y₀ k ht₁, shiftedCarTraj_of_nonneg w hN y₀ k ht₂]
  exact strictMonoOn_carTraj_Ici w hN y₀ k
    (le_add_of_nonneg_left ht₁) (le_add_of_nonneg_left ht₂) (by linarith)

/-- Divergence $\bar{y}_k(t) \to +\infty$ as $t \to +\infty$. -/
theorem tendsto_shiftedCarTraj_atTop {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) :
    Tendsto (shiftedCarTraj w hN y₀ k) atTop atTop := by
  have hshift : Tendsto (fun t : ℝ ↦ t + carDepartTime w hN y₀ k) atTop atTop :=
    tendsto_atTop_add_const_right atTop (carDepartTime w hN y₀ k) tendsto_id
  refine ((tendsto_carTraj_atTop w hN y₀ k).comp hshift).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (shiftedCarTraj_of_nonneg w hN y₀ k ht).symm

/-- `shiftedCarTraj w hN y₀ k` restricts to a bijection from $[0, \infty)$ onto
$[y_k(0), \infty)$. -/
theorem bijOn_shiftedCarTraj_Ici {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) :
    BijOn (shiftedCarTraj w hN y₀ k) (Ici 0) (Ici (y₀.pos k)) := by
  refine ⟨fun t ht ↦ ?_, (strictMonoOn_shiftedCarTraj w hN y₀ k).injOn, ?_⟩
  · rw [mem_Ici, ← shiftedCarTraj_zero w hN y₀ k]
    exact (strictMonoOn_shiftedCarTraj w hN y₀ k).monotoneOn (mem_Ici.mpr le_rfl) ht ht
  · have hsub := intermediate_value_Ici (a := (0 : ℝ))
      (continuous_shiftedCarTraj w hN y₀ k).continuousOn (tendsto_shiftedCarTraj_atTop w hN y₀ k)
    rwa [shiftedCarTraj_zero] at hsub

/-- Right derivative $D^+ \bar{y}_k(t) = D^+ y_k(t + T_k)$ for $t \ge 0$. -/
theorem rightDeriv_shiftedCarTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    rightDeriv (shiftedCarTraj w hN y₀ k) t =
      rightDeriv (carTraj w hN y₀ k) (t + carDepartTime w hN y₀ k) := by
  let T := carDepartTime w hN y₀ k
  have htT : 0 ≤ t + T := add_nonneg ht (carDepartTime_nonneg w hN y₀ k)
  let yt := carDyn w hN (t + T) htT y₀
  let c := w.pref (indexOfSpeedCar w yt k)
  have htau : 0 < nextJumpTimeCar1 w hN yt := nextJumpTimeCar1_pos w hN yt
  have hlin :
      HasDerivWithinAt (fun s : ℝ ↦ shiftedCarTraj w hN y₀ k t + (s - t) * c) c (Ioi t) t := by
    have hid := ((hasDerivWithinAt_id t (Ioi t)).sub_const t).mul_const c
    rw [one_mul] at hid
    simpa using hid.const_add (shiftedCarTraj w hN y₀ k t)
  have hev : shiftedCarTraj w hN y₀ k =ᶠ[𝓝[>] t]
      fun s : ℝ ↦ shiftedCarTraj w hN y₀ k t + (s - t) * c := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_of_pos_right t htau))] with s hs1 hs2
    have hs0 : 0 ≤ s := ht.trans (mem_Ioi.mp hs1).le
    rw [shiftedCarTraj_of_nonneg w hN y₀ k hs0, shiftedCarTraj_of_nonneg w hN y₀ k ht]
    have hmem : s + T ∈ Icc (t + T) ((t + T) + nextJumpTimeCar1 w hN yt) :=
      ⟨by linarith [mem_Ioi.mp hs1], by linarith [mem_Iio.mp hs2]⟩
    have haff := carTraj_eq_add_pref_of_mem_Icc w hN y₀ k htT hmem
    have hsub : (s + T) - (t + T) = s - t := by ring
    rwa [hsub] at haff
  rw [HasDerivWithinAt.rightDeriv_eq (hlin.congr_of_eventuallyEq hev (by simp)),
    rightDeriv_carTraj w hN y₀ k htT]

/-- Shifted passage time $\bar{t}_k(x) = t_k(x) - T_k$ for $x \ge y_k(0)$, and $0$ for
$x < y_k(0)$. -/
noncomputable def shiftedCarPassTime {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) (x : ℝ) : ℝ :=
  if x < y₀.pos k then 0 else carPassTime w hN y₀ k x - carDepartTime w hN y₀ k

/-- Definitional formula for `shiftedCarPassTime`. -/
theorem shiftedCarPassTime_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ)
    (x : ℝ) :
    shiftedCarPassTime w hN y₀ k x =
      if x < y₀.pos k then 0 else carPassTime w hN y₀ k x - carDepartTime w hN y₀ k := by rfl

/-- Convention $\bar{t}_k(x) = 0$ for $x < y_k(0)$. -/
theorem shiftedCarPassTime_of_lt {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) {x : ℝ} (hx : x < y₀.pos k) :
    shiftedCarPassTime w hN y₀ k x = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Formula $\bar{t}_k(x) = t_k(x) - T_k$ for $x \ge y_k(0)$. -/
theorem shiftedCarPassTime_of_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) {x : ℝ} (hx : y₀.pos k ≤ x) :
    shiftedCarPassTime w hN y₀ k x = carPassTime w hN y₀ k x - carDepartTime w hN y₀ k :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

/-- At $x = y_k(0)$, $\bar{t}_k(y_k(0)) = 0$. -/
@[simp, grind =]
theorem shiftedCarPassTime_pos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) (k : ℤ) :
    shiftedCarPassTime w hN y₀ k (y₀.pos k) = 0 := by
  rw [shiftedCarPassTime_of_le w hN y₀ k le_rfl, carPassTime_pos, sub_self]

/-- Nonnegativity $0 \le \bar{t}_k(x)$ for all $x \in \mathbb{R}$. -/
theorem shiftedCarPassTime_nonneg {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) (x : ℝ) :
    0 ≤ shiftedCarPassTime w hN y₀ k x := by
  by_cases hx : x < y₀.pos k
  · rw [shiftedCarPassTime_of_lt w hN y₀ k hx]
  · rw [shiftedCarPassTime_of_le w hN y₀ k (not_lt.mp hx)]
    exact sub_nonneg.mpr (carDepartTime_le_carPassTime w hN y₀ k (not_lt.mp hx))

/-- Shift equivariance of `shiftedCarPassTime` under `shiftCarRight`. -/
@[simp, grind =]
theorem shiftedCarPassTime_shiftCarRight {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) (x : ℝ) :
    shiftedCarPassTime w hN (shiftCarRight y₀) k x = shiftedCarPassTime w hN y₀ (k - 1) x := by
  simp only [shiftedCarPassTime_def, shiftCarRight_pos_apply, carPassTime_shiftCarRight,
    carDepartTime_shiftCarRight]

/-- Left inverse identity $\bar{t}_k(\bar{y}_k(t)) = t$ for $t \ge 0$. -/
theorem shiftedCarPassTime_shiftedCarTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) (k : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    shiftedCarPassTime w hN y₀ k (shiftedCarTraj w hN y₀ k t) = t := by
  have hx : y₀.pos k ≤ shiftedCarTraj w hN y₀ k t :=
    (bijOn_shiftedCarTraj_Ici w hN y₀ k).mapsTo ht
  rw [shiftedCarPassTime_of_le w hN y₀ k hx, shiftedCarTraj_of_nonneg w hN y₀ k ht,
    carPassTime_carTraj w hN y₀ k (le_add_of_nonneg_left ht), add_sub_cancel_right]

/-- Right inverse identity $\bar{y}_k(\bar{t}_k(x)) = x$ for $x \ge y_k(0)$. -/
theorem shiftedCarTraj_shiftedCarPassTime {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) (k : ℤ) {x : ℝ} (hx : y₀.pos k ≤ x) :
    shiftedCarTraj w hN y₀ k (shiftedCarPassTime w hN y₀ k x) = x := by
  have hnn : 0 ≤ shiftedCarPassTime w hN y₀ k x := shiftedCarPassTime_nonneg w hN y₀ k x
  rw [shiftedCarTraj_of_nonneg w hN y₀ k hnn, shiftedCarPassTime_of_le w hN y₀ k hx,
    sub_add_cancel, carTraj_carPassTime w hN y₀ k hx]

/-- `shiftedCarPassTime` and `shiftedCarTraj` are mutually inverse between $[0, \infty)$ and
$[y_k(0), \infty)$. -/
theorem invOn_shiftedCarPassTime_shiftedCarTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) (k : ℤ) :
    InvOn (shiftedCarPassTime w hN y₀ k) (shiftedCarTraj w hN y₀ k)
      (Ici 0) (Ici (y₀.pos k)) :=
  ⟨fun _ ht ↦ shiftedCarPassTime_shiftedCarTraj w hN y₀ k ht,
    fun _ hx ↦ shiftedCarTraj_shiftedCarPassTime w hN y₀ k hx⟩

/-- Global monotonicity of `shiftedCarPassTime w hN y₀ k` on $\mathbb{R}$. -/
theorem monotone_shiftedCarPassTime {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) :
    Monotone (shiftedCarPassTime w hN y₀ k) := by
  intro x₁ x₂ hle
  by_cases hx₁ : x₁ < y₀.pos k
  · rw [shiftedCarPassTime_of_lt w hN y₀ k hx₁]
    exact shiftedCarPassTime_nonneg w hN y₀ k x₂
  · have hx₁' : y₀.pos k ≤ x₁ := not_lt.mp hx₁
    rw [shiftedCarPassTime_of_le w hN y₀ k hx₁',
      shiftedCarPassTime_of_le w hN y₀ k (hx₁'.trans hle)]
    exact sub_le_sub_right (monotone_carPassTime w hN y₀ k hle) _

/-- When $y_k(0) = 0$, the shifted trajectory $\bar{y}_k$ satisfies `IsCarTrajectory`. -/
theorem isCarTrajectory_shiftedCarTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    {k : ℤ} (hk : y₀.pos k = 0) :
    IsCarTrajectory (shiftedCarTraj w hN y₀ k) := by
  rw [isCarTrajectory_def]
  exact ⟨by rw [shiftedCarTraj_zero, hk], (continuous_shiftedCarTraj w hN y₀ k).continuousOn,
    strictMonoOn_shiftedCarTraj w hN y₀ k, tendsto_shiftedCarTraj_atTop w hN y₀ k⟩

/-- When $y_k(0) = 0$, `shiftedCarPassTime` coincides globally with `trajInv` of
`shiftedCarTraj`. -/
theorem shiftedCarPassTime_eq_trajInv {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    {k : ℤ} (hk : y₀.pos k = 0) :
    shiftedCarPassTime w hN y₀ k = trajInv (shiftedCarTraj w hN y₀ k) := by
  have hcar := isCarTrajectory_shiftedCarTraj w hN y₀ hk
  ext x
  by_cases hx : x < 0
  · rw [shiftedCarPassTime_of_lt w hN y₀ k (by rwa [hk]), trajInv_of_nonpos _ hx.le]
  · have hx0 : 0 ≤ x := not_lt.mp hx
    symm
    exact (trajInv_eq_iff hcar hx0 (shiftedCarPassTime_nonneg w hN y₀ k x)).mpr
      (shiftedCarTraj_shiftedCarPassTime w hN y₀ k (by rwa [hk]))

/-- Gap identity $\bar{t}_{k-1}(a_j) - \bar{t}_{k-1}(a_1) = t_{k-1}(a_j) - T_k$ for all
$k \in \mathbb{Z}$ and $j \in \mathrm{Fin}\,N$. -/
theorem shiftedCarPassTime_loc_sub {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    (k : ℤ) (j : Fin N) :
    shiftedCarPassTime w hN y₀ (k - 1) (w.loc j) -
        shiftedCarPassTime w hN y₀ (k - 1) (w.loc ⟨0, hN⟩) =
      carPassTime w hN y₀ (k - 1) (w.loc j) - carDepartTime w hN y₀ k := by
  rw [carDepartTime_eq_carPassTime w hN y₀ k]
  by_cases hpos : w.loc ⟨0, hN⟩ ≤ y₀.pos (k - 1)
  · have hT0 : carDepartTime w hN y₀ (k - 1) = 0 :=
      carDepartTime_eq_zero_of_loc_zero_le_pos w hN y₀ hpos
    have heq : ∀ x : ℝ, shiftedCarPassTime w hN y₀ (k - 1) x = carPassTime w hN y₀ (k - 1) x := by
      intro x
      by_cases hx : x < y₀.pos (k - 1)
      · rw [shiftedCarPassTime_of_lt w hN y₀ (k - 1) hx, carPassTime_of_lt w hN y₀ (k - 1) hx]
      · rw [shiftedCarPassTime_of_le w hN y₀ (k - 1) (not_lt.mp hx), hT0, sub_zero]
    rw [heq, heq]
  · push Not at hpos
    have hj : y₀.pos (k - 1) ≤ w.loc j :=
      hpos.le.trans (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    rw [shiftedCarPassTime_of_le w hN y₀ (k - 1) hj,
      shiftedCarPassTime_of_le w hN y₀ (k - 1) hpos.le]
    ring

/-- Shifted recursive formula $\bar{y}_k(t) = y_k(0) + \mathrm{rampStep}(\bar{t}_{k-1}(a_\cdot))(t)$
for all $k \in \mathbb{Z}$ and $t \ge 0$. -/
theorem shiftedCarTraj_eq_pos_add_rampStep {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) (k : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    shiftedCarTraj w hN y₀ k t =
      y₀.pos k + rampStep w hN (fun j ↦ shiftedCarPassTime w hN y₀ (k - 1) (w.loc j)) t := by
  rw [shiftedCarTraj_of_nonneg w hN y₀ k ht,
    carTraj_eq_pos_add_sum w hN y₀ k (add_nonneg ht (carDepartTime_nonneg w hN y₀ k)),
    rampStep_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hgap := shiftedCarPassTime_loc_sub w hN y₀ k j
  congr 2; linarith

/-- When $y_k(0) = 0$, $\bar{y}_k(t) = \mathrm{rampStep}(\bar{t}_{k-1}(a_\cdot))(t)$ for all
$t \ge 0$. -/
theorem shiftedCarTraj_eq_rampStep_shiftedCarPassTime {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) {k : ℤ} (hk : y₀.pos k = 0) {t : ℝ} (ht : 0 ≤ t) :
    shiftedCarTraj w hN y₀ k t =
      rampStep w hN (fun j ↦ shiftedCarPassTime w hN y₀ (k - 1) (w.loc j)) t := by
  rw [shiftedCarTraj_eq_pos_add_rampStep w hN y₀ k ht, hk, zero_add]

/-- Expanded recursive sum $\bar{y}_k(t) = \sum_{j=1}^N p_j (t - \bar{t}_{k-1}(a_j) +
\bar{t}_{k-1}(a_1))_+$ when $y_k(0) = 0$ and $t \ge 0$. -/
theorem shiftedCarTraj_eq_sum_shiftedCarPassTime {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) {k : ℤ} (hk : y₀.pos k = 0) {t : ℝ} (ht : 0 ≤ t) :
    shiftedCarTraj w hN y₀ k t =
      ∑ j : Fin N,
        w.rate j *
          max (t - shiftedCarPassTime w hN y₀ (k - 1) (w.loc j) +
            shiftedCarPassTime w hN y₀ (k - 1) (w.loc ⟨0, hN⟩)) 0 := by
  rw [shiftedCarTraj_eq_rampStep_shiftedCarPassTime w hN y₀ hk ht, rampStep_def]

/-- When $y_{k-1}(0) = 0$, $\bar{y}_k(t)$ is given by `rampStep` applied to
`trajInv (shiftedCarTraj w hN y₀ (k - 1))` for all $t \ge 0$. -/
theorem shiftedCarTraj_eq_rampStep_trajInv {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) {k : ℤ} (hk_pred : y₀.pos (k - 1) = 0) {t : ℝ} (ht : 0 ≤ t) :
    shiftedCarTraj w hN y₀ k t =
      rampStep w hN (fun j ↦ trajInv (shiftedCarTraj w hN y₀ (k - 1)) (w.loc j)) t := by
  have hk : y₀.pos k = 0 :=
    le_antisymm ((y₀.pos_antitone (by omega : k - 1 ≤ k)).trans hk_pred.le) (y₀.pos_nonneg k)
  rw [shiftedCarTraj_eq_rampStep_shiftedCarPassTime w hN y₀ hk ht,
    shiftedCarPassTime_eq_trajInv w hN y₀ hk_pred]

/-- When $y_{k_0}(0) = 0$, the shifted car trajectory sequence
$(\bar{y}_{k_0 + m})_{m \ge 0}$ satisfies `IsRecurrenceR w hN`. -/
theorem isRecurrenceR_shiftedCarTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    {k₀ : ℤ} (hk₀ : y₀.pos k₀ = 0) :
    IsRecurrenceR w hN (fun m : ℕ ↦ shiftedCarTraj w hN y₀ (k₀ + m)) := by
  have hpos_zero : ∀ m : ℕ, y₀.pos (k₀ + m) = 0 := fun m ↦
    le_antisymm ((y₀.pos_antitone (by omega : k₀ ≤ k₀ + m)).trans hk₀.le) (y₀.pos_nonneg _)
  let s₀ : Fin N → ℝ := fun j ↦ shiftedCarPassTime w hN y₀ (k₀ - 1) (w.loc j)
  have hs₀ : Monotone s₀ :=
    (monotone_shiftedCarPassTime w hN y₀ (k₀ - 1)).comp w.loc_strictMono.monotone
  have heq₀ : EqOn (rampStep w hN s₀) (shiftedCarTraj w hN y₀ (k₀ + (0 : ℕ))) (Ici 0) := by
    intro t ht
    simpa [s₀] using (shiftedCarTraj_eq_rampStep_shiftedCarPassTime w hN y₀ hk₀ ht).symm
  rw [isRecurrenceR_iff]
  refine ⟨by simp [hk₀], (isPiecewiseLinearOnIci_rampStep w hN s₀).congr heq₀, ⟨?_, ?_⟩,
    fun m hm t ht ↦ ?_⟩
  · intro t₁ ht₁ t₂ ht₂ hle
    rw [← rightDeriv_congr_Ici heq₀ ht₁, ← rightDeriv_congr_Ici heq₀ ht₂]
    exact monotone_rightDeriv_rampStep w hN s₀ hle
  · intro t ht
    rw [← rightDeriv_congr_Ici heq₀ ht]
    exact rightDeriv_rampStep_mem_range_cum w hN hs₀ ht
  · have hpred_eq : (k₀ + (m : ℤ)) - 1 = k₀ + ((m - 1 : ℕ) : ℤ) := by omega
    have hpred_zero : y₀.pos ((k₀ + (m : ℤ)) - 1) = 0 := by
      rw [hpred_eq]; exact hpos_zero (m - 1)
    have hstep := shiftedCarTraj_eq_rampStep_trajInv w hN y₀ hpred_zero ht
    rwa [hpred_eq, rampStep_def] at hstep

/-- Every car in motion at position $x \ge y_k(0)$ moves at speed at least
`lowerSpeedAtPos w hN x`. -/
theorem lowerSpeedAtPos_le_rightDeriv_shiftedCarPassTime {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) (k : ℤ) {x : ℝ} (hx : y₀.pos k ≤ x) :
    lowerSpeedAtPos w hN x ≤
      rightDeriv (shiftedCarTraj w hN y₀ k) (shiftedCarPassTime w hN y₀ k x) := by
  let t := shiftedCarPassTime w hN y₀ k x
  have ht : 0 ≤ t := shiftedCarPassTime_nonneg w hN y₀ k x
  let u := t + carDepartTime w hN y₀ k
  have hu_ge_T : carDepartTime w hN y₀ k ≤ u := le_add_of_nonneg_left ht
  have hu0 : 0 ≤ u := (carDepartTime_nonneg w hN y₀ k).trans hu_ge_T
  let yu := carDyn w hN u hu0 y₀
  have hyu_k : yu.pos k = x := by
    change (carDyn w hN u hu0 y₀).pos k = x
    rw [← carTraj_of_nonneg w hN y₀ k hu0, ← shiftedCarTraj_of_nonneg w hN y₀ k ht]
    exact shiftedCarTraj_shiftedCarPassTime w hN y₀ k hx
  have hyu_pred_ge_x : x ≤ yu.pos (k - 1) := by
    rw [← hyu_k]; exact yu.pos_antitone (by omega)
  have hyu_pred_ge_a1 : w.loc ⟨0, hN⟩ ≤ yu.pos (k - 1) := by
    change w.loc ⟨0, hN⟩ ≤ (carDyn w hN u hu0 y₀).pos (k - 1)
    rw [← carTraj_of_nonneg w hN y₀ (k - 1) hu0]
    exact (loc_zero_le_carTraj_carDepartTime w hN y₀ k).trans
      (monotone_carTraj w hN y₀ (k - 1) hu_ge_T)
  rw [rightDeriv_shiftedCarTraj w hN y₀ k ht, rightDeriv_carTraj w hN y₀ k hu0, w.pref_def,
    prefixRate_def, lowerSpeedAtPos_def]
  have hnot : (⟨0, hN⟩ : Fin N) ∉
      (Finset.univ.filter fun i : Fin N ↦ 0 < i.val ∧ w.loc i ≤ x) := by simp
  rw [← Finset.sum_insert hnot]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ (w.rate_pos j).le
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    lt_indexOfSpeedCar_iff] at hj ⊢
  rcases hj with rfl | ⟨_, hloc⟩
  · exact hyu_pred_ge_a1
  · exact hloc.trans hyu_pred_ge_x

/-- When $y_k(0) = 0$ and $x \ge 0$, the speed-at-position $D^+ \bar{y}_k(\bar{t}_k(x))$ is at
least `lowerSpeedAtPos w hN x`. -/
theorem lowerSpeedAtPos_le_rightDeriv_trajInv_shiftedCarTraj {N : ℕ} (w : ParamSpace N)
    (hN : 0 < N) (y₀ : CarConfig) {k : ℤ} (hk : y₀.pos k = 0) {x : ℝ} (hx : 0 ≤ x) :
    lowerSpeedAtPos w hN x ≤
      rightDeriv (shiftedCarTraj w hN y₀ k) (trajInv (shiftedCarTraj w hN y₀ k) x) := by
  rw [← shiftedCarPassTime_eq_trajInv w hN y₀ hk]
  exact lowerSpeedAtPos_le_rightDeriv_shiftedCarPassTime w hN y₀ k (by rwa [hk])

/-- Upper speed bound $D^+ \bar{y}_k(t) \le q_N$ for all $k \in \mathbb{Z}$ and $t \ge 0$. -/
theorem rightDeriv_shiftedCarTraj_le_cum_last {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) (k : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    rightDeriv (shiftedCarTraj w hN y₀ k) t ≤ w.cum ⟨N - 1, by omega⟩ := by
  have htT : 0 ≤ t + carDepartTime w hN y₀ k := add_nonneg ht (carDepartTime_nonneg w hN y₀ k)
  rw [rightDeriv_shiftedCarTraj w hN y₀ k ht, rightDeriv_carTraj w hN y₀ k htT]
  exact pref_indexOfSpeedCar_le_cum_last w hN _ k

/-- Stationary car configuration $y_0 \in \mathcal{C}$ for parameters $w \in P^{2N}$: there exists
a stationary trajectory $\widetilde{y}_\infty$ such that
$\bar{y}_k(t) = \widetilde{y}_\infty(t + \widetilde{t}_\infty(y_k(0)))$ for all $k \in \mathbb{Z}$
and $t \ge 0$. -/
def IsStationaryCarConfig {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) : Prop :=
  ∃ y_inf : ℝ → ℝ, IsStationaryTrajectory w hN y_inf ∧
    ∀ k : ℤ, ∀ t : ℝ, 0 ≤ t →
      shiftedCarTraj w hN y₀ k t = y_inf (t + trajInv y_inf (y₀.pos k))

/-- Definitional formula for `IsStationaryCarConfig`. -/
theorem isStationaryCarConfig_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) :
    IsStationaryCarConfig w hN y₀ =
      (∃ y_inf : ℝ → ℝ, IsStationaryTrajectory w hN y_inf ∧
        ∀ k : ℤ, ∀ t : ℝ, 0 ≤ t →
          shiftedCarTraj w hN y₀ k t = y_inf (t + trajInv y_inf (y₀.pos k))) := by rfl

/-- Equivalence unfolding `IsStationaryCarConfig`. -/
@[simp, grind =]
theorem isStationaryCarConfig_iff {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y₀ : CarConfig} :
    IsStationaryCarConfig w hN y₀ ↔
      ∃ y_inf : ℝ → ℝ, IsStationaryTrajectory w hN y_inf ∧
        ∀ k : ℤ, ∀ t : ℝ, 0 ≤ t →
          shiftedCarTraj w hN y₀ k t = y_inf (t + trajInv y_inf (y₀.pos k)) :=
  Iff.rfl

/-- `IsStationaryCarConfig` is preserved by `shiftCarRight`. -/
theorem IsStationaryCarConfig.shiftCarRight {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y₀ : CarConfig} (hy : IsStationaryCarConfig w hN y₀) :
    IsStationaryCarConfig w hN (shiftCarRight y₀) := by
  obtain ⟨y_inf, hstat, htraj⟩ := hy
  refine ⟨y_inf, hstat, fun k t ht ↦ ?_⟩
  rw [shiftedCarTraj_shiftCarRight, shiftCarRight_pos_apply]
  exact htraj (k - 1) t ht

/-! ### 4. Bounding shifted car trajectories by $y_m^-$ and $y_m^+$ -/

/-- Sandwich bounds $y_m^-(t) \le \bar{y}_{k_0 + m}(t) \le y_m^+(t)$ for all $m \in \mathbb{N}$
and $t \ge 0$ whenever $y_{k_0}(0) = 0$. -/
theorem lowerTrajSeq_le_and_shiftedCarTraj_le_upperTrajSeq {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) {k₀ : ℤ} (hk₀ : y₀.pos k₀ = 0) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    lowerTrajSeq w hN m t ≤ shiftedCarTraj w hN y₀ (k₀ + m) t ∧
      shiftedCarTraj w hN y₀ (k₀ + m) t ≤ upperTrajSeq w hN m t :=
  lowerTrajSeq_le_and_le_upperTrajSeq w hN (isRecurrenceR_shiftedCarTraj w hN y₀ hk₀)
    (fun _ hx ↦ lowerSpeedAtPos_le_rightDeriv_trajInv_shiftedCarTraj w hN y₀ (by simpa using hk₀)
      hx) m ht

/-- Lower bound $y_m^-(t) \le \bar{y}_{k_0 + m}(t)$ for $y_{k_0}(0) = 0$, $m \in \mathbb{N}$, and
$t \ge 0$. -/
theorem lowerTrajSeq_le_shiftedCarTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    {k₀ : ℤ} (hk₀ : y₀.pos k₀ = 0) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    lowerTrajSeq w hN m t ≤ shiftedCarTraj w hN y₀ (k₀ + m) t :=
  (lowerTrajSeq_le_and_shiftedCarTraj_le_upperTrajSeq w hN y₀ hk₀ m ht).1

/-- Upper bound $\bar{y}_{k_0 + m}(t) \le y_m^+(t)$ for $y_{k_0}(0) = 0$, $m \in \mathbb{N}$, and
$t \ge 0$. -/
theorem shiftedCarTraj_le_upperTrajSeq {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig)
    {k₀ : ℤ} (hk₀ : y₀.pos k₀ = 0) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    shiftedCarTraj w hN y₀ (k₀ + m) t ≤ upperTrajSeq w hN m t :=
  (lowerTrajSeq_le_and_shiftedCarTraj_le_upperTrajSeq w hN y₀ hk₀ m ht).2

/-- Integer-index sandwich bounds $y_{k - k_0}^-(t) \le \bar{y}_k(t) \le y_{k - k_0}^+(t)$ for all
$k \ge k_0$ and $t \ge 0$ whenever $y_{k_0}(0) = 0$. -/
theorem lowerTrajSeq_toNat_le_and_shiftedCarTraj_le_upperTrajSeq {N : ℕ} (w : ParamSpace N)
    (hN : 0 < N) (y₀ : CarConfig) {k₀ k : ℤ} (hk₀ : y₀.pos k₀ = 0) (hk : k₀ ≤ k) {t : ℝ}
    (ht : 0 ≤ t) :
    lowerTrajSeq w hN (k - k₀).toNat t ≤ shiftedCarTraj w hN y₀ k t ∧
      shiftedCarTraj w hN y₀ k t ≤ upperTrajSeq w hN (k - k₀).toNat t := by
  have hkeq : k₀ + ((k - k₀).toNat : ℤ) = k := by omega
  have h := lowerTrajSeq_le_and_shiftedCarTraj_le_upperTrajSeq w hN y₀ hk₀ (k - k₀).toNat ht
  rwa [hkeq] at h

/-- Integer-index lower bound $y_{k - k_0}^-(t) \le \bar{y}_k(t)$ for $k \ge k_0$ and $t \ge 0$
whenever $y_{k_0}(0) = 0$. -/
theorem lowerTrajSeq_toNat_le_shiftedCarTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) {k₀ k : ℤ} (hk₀ : y₀.pos k₀ = 0) (hk : k₀ ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    lowerTrajSeq w hN (k - k₀).toNat t ≤ shiftedCarTraj w hN y₀ k t :=
  (lowerTrajSeq_toNat_le_and_shiftedCarTraj_le_upperTrajSeq w hN y₀ hk₀ hk ht).1

/-- Integer-index upper bound $\bar{y}_k(t) \le y_{k - k_0}^+(t)$ for $k \ge k_0$ and $t \ge 0$
whenever $y_{k_0}(0) = 0$. -/
theorem shiftedCarTraj_le_upperTrajSeq_toNat {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y₀ : CarConfig) {k₀ k : ℤ} (hk₀ : y₀.pos k₀ = 0) (hk : k₀ ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    shiftedCarTraj w hN y₀ k t ≤ upperTrajSeq w hN (k - k₀).toNat t :=
  (lowerTrajSeq_toNat_le_and_shiftedCarTraj_le_upperTrajSeq w hN y₀ hk₀ hk ht).2

/-- Passage-time increment sandwich
$t_m^+(b) - t_m^+(a) \le \bar{t}_{k_0 + m}(b) - \bar{t}_{k_0 + m}(a) \le t_m^-(b) - t_m^-(a)$
for $0 \le a \le b$ and $m \in \mathbb{N}$ whenever $y_{k_0}(0) = 0$. -/
theorem trajInv_upperTrajSeq_sub_le_and_le_trajInv_lowerTrajSeq {N : ℕ} (w : ParamSpace N)
    (hN : 0 < N) (y₀ : CarConfig) {k₀ : ℤ} (hk₀ : y₀.pos k₀ = 0) (m : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    trajInv (upperTrajSeq w hN m) b - trajInv (upperTrajSeq w hN m) a ≤
        trajInv (shiftedCarTraj w hN y₀ (k₀ + m)) b -
          trajInv (shiftedCarTraj w hN y₀ (k₀ + m)) a ∧
      trajInv (shiftedCarTraj w hN y₀ (k₀ + m)) b -
          trajInv (shiftedCarTraj w hN y₀ (k₀ + m)) a ≤
        trajInv (lowerTrajSeq w hN m) b - trajInv (lowerTrajSeq w hN m) a := by
  have hy := isRecurrenceR_shiftedCarTraj w hN y₀ hk₀
  refine ⟨hy.trajInv_sub_le_of_rightDeriv_trajInv_le (isRecurrenceR_upperTrajSeq w hN)
      (fun x _ ↦ ?_) m ha hab,
    (isRecurrenceR_lowerTrajSeq w hN).trajInv_sub_le_of_rightDeriv_trajInv_le hy
      (fun x hx ↦ ?_) m ha hab⟩
  · rw [rightDeriv_upperTrajSeq_zero_trajInv w hN x]
    exact hy.rightDeriv_le_cum_last 0 (trajInv_nonneg (hy.isCarTrajectory 0) x)
  · rw [rightDeriv_lowerTrajSeq_zero_trajInv w hN hx, ← lowerSpeedAtPos_def]
    exact lowerSpeedAtPos_le_rightDeriv_trajInv_shiftedCarTraj w hN y₀ (by simpa using hk₀) hx

end Papers.arxiv_2504_00301

end
