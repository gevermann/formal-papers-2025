module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2504_00301.ParameterSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stationary Trajectories, Piecewise Linearity, and Well-Posedness of Recurrence (R)

This module formalizes the foundational trajectory and recurrence notions from Sections 3.1–3.2
(`main.tex` lines 523–553) of `arXiv:2504.00301` under standard Lean axioms:

1. **Car trajectories, inverses, right derivatives, and ramp-sum steps**: `IsCarTrajectory`,
   `trajInv`, `rightDeriv`, and `rampStep`, together with bijectivity on $[0, \infty)$, continuity
   and monotonicity of `trajInv`, bi-Lipschitz ramp bounds, and the right-derivative step formula.
2. **Stationary trajectories and piecewise linearity on $[0, \infty)$**: `IsStationaryTrajectory`
   and `IsPiecewiseLinearOnIci`, piecewise-affine local representation with slope `rightDeriv`,
   and finite-breakpoint bi-Lipschitz increment bounds.
3. **Recurrence (R) and inductive well-posedness**: `IsRecurrenceR`, inductive preservation of
   `IsCarTrajectory`, `IsPiecewiseLinearOnIci`, right-derivative monotonicity, cumulative-rate
   range bounds, bi-Lipschitz estimates with slopes $q_1$ and $q_N$, the right-derivative step
   formula, index shifting, and embeddability of stationary trajectories as constant solutions.

## Main declarations

- `Papers.arxiv_2504_00301.IsCarTrajectory`, `Papers.arxiv_2504_00301.trajInv`,
  `Papers.arxiv_2504_00301.rightDeriv`, `Papers.arxiv_2504_00301.rampStep`
- `Papers.arxiv_2504_00301.IsStationaryTrajectory`,
  `Papers.arxiv_2504_00301.IsPiecewiseLinearOnIci`,
  `Papers.arxiv_2504_00301.IsPiecewiseLinearOnIci.exists_finset_affine_rightDeriv`,
  `Papers.arxiv_2504_00301.IsPiecewiseLinearOnIci.sub_bounds`
- `Papers.arxiv_2504_00301.IsRecurrenceR`,
  `Papers.arxiv_2504_00301.IsRecurrenceR.isCarTrajectory`,
  `Papers.arxiv_2504_00301.IsRecurrenceR.isPiecewiseLinearOnIci`,
  `Papers.arxiv_2504_00301.IsRecurrenceR.monotoneOn_rightDeriv`,
  `Papers.arxiv_2504_00301.IsRecurrenceR.rightDeriv_mem_range_cum`,
  `Papers.arxiv_2504_00301.IsRecurrenceR.rightDeriv_eq`,
  `Papers.arxiv_2504_00301.IsStationaryTrajectory.isRecurrenceR_const`

## Source correspondence

- `main.tex`:
  - `\label{def:stationary}`, `\label{eq:recursiveFormulaSpeedTilde3}` (lines 523–530):
    `IsStationaryTrajectory`, `IsStationaryTrajectory.isRecurrenceR_const`.
  - `\label{subsec:monotonicityProp}`,
    `\label{eq:recursiveFormulaSpeedTilde1}` (lines 534–553):
    `IsPiecewiseLinearOnIci`, `IsRecurrenceR`, `rampStep`, `rightDeriv_rampStep`,
    `IsRecurrenceR.isCarTrajectory`, `IsRecurrenceR.rightDeriv_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function Set Topology

/-! ### 1. Car trajectories on $[0, \infty)$, inverses, right derivatives, and ramp steps -/

/-- A car trajectory starting at the origin on $[0, \infty)$: a map $y : \mathbb{R} \to \mathbb{R}$
with $y(0) = 0$ that is continuous and strictly increasing on $[0, \infty)$ and tends to $+\infty$
as $t \to +\infty$. -/
def IsCarTrajectory (y : ℝ → ℝ) : Prop :=
  y 0 = 0 ∧ ContinuousOn y (Ici 0) ∧ StrictMonoOn y (Ici 0) ∧ Tendsto y atTop atTop

/-- Definitional characterization of `IsCarTrajectory`. -/
theorem isCarTrajectory_def (y : ℝ → ℝ) :
    IsCarTrajectory y =
      (y 0 = 0 ∧ ContinuousOn y (Ici 0) ∧ StrictMonoOn y (Ici 0) ∧ Tendsto y atTop atTop) := by
  rfl

namespace IsCarTrajectory

/-- A car trajectory vanishes at time $0$. -/
theorem apply_zero {y : ℝ → ℝ} (hy : IsCarTrajectory y) : y 0 = 0 := hy.1

/-- A car trajectory is continuous on $[0, \infty)$. -/
theorem continuousOn {y : ℝ → ℝ} (hy : IsCarTrajectory y) : ContinuousOn y (Ici 0) := hy.2.1

/-- A car trajectory is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn {y : ℝ → ℝ} (hy : IsCarTrajectory y) : StrictMonoOn y (Ici 0) := hy.2.2.1

/-- A car trajectory is monotone nondecreasing on $[0, \infty)$. -/
theorem monotoneOn {y : ℝ → ℝ} (hy : IsCarTrajectory y) : MonotoneOn y (Ici 0) :=
  hy.strictMonoOn.monotoneOn

/-- A car trajectory tends to $+\infty$ as $t \to +\infty$. -/
theorem tendsto_atTop {y : ℝ → ℝ} (hy : IsCarTrajectory y) : Tendsto y atTop atTop := hy.2.2.2

/-- `IsCarTrajectory` depends only on the values of $y$ on $[0, \infty)$. -/
theorem congr {y y' : ℝ → ℝ} (hy : IsCarTrajectory y) (h : EqOn y y' (Ici 0)) :
    IsCarTrajectory y' := by
  refine ⟨by rw [← h (mem_Ici.mpr le_rfl), hy.apply_zero], hy.continuousOn.congr h.symm,
    fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_, ?_⟩
  · rw [← h ht₁, ← h ht₂]
    exact hy.strictMonoOn ht₁ ht₂ hlt
  · refine hy.tendsto_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact h ht

/-- A car trajectory maps $[0, \infty)$ into $[0, \infty)$. -/
theorem mapsTo_Ici {y : ℝ → ℝ} (hy : IsCarTrajectory y) : MapsTo y (Ici 0) (Ici 0) := by
  intro t ht
  rw [mem_Ici] at ht ⊢
  rw [← hy.apply_zero]
  exact hy.monotoneOn (mem_Ici.mpr le_rfl) ht ht

/-- Nonnegativity $0 \le y(t)$ for $t \ge 0$ when `IsCarTrajectory y`. -/
theorem apply_nonneg {y : ℝ → ℝ} (hy : IsCarTrajectory y) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ y t :=
  hy.mapsTo_Ici ht

/-- Strict positivity $0 < y(t)$ for $t > 0$ when `IsCarTrajectory y`. -/
theorem apply_pos {y : ℝ → ℝ} (hy : IsCarTrajectory y) {t : ℝ} (ht : 0 < t) : 0 < y t := by
  rw [← hy.apply_zero]
  exact hy.strictMonoOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht

/-- A car trajectory maps $[0, \infty)$ surjectively onto $[0, \infty)$. -/
theorem surjOn_Ici {y : ℝ → ℝ} (hy : IsCarTrajectory y) : SurjOn y (Ici 0) (Ici 0) := by
  have hsub := intermediate_value_Ici hy.continuousOn hy.tendsto_atTop
  rwa [hy.apply_zero] at hsub

/-- A car trajectory restricts to a bijection from $[0, \infty)$ onto $[0, \infty)$. -/
theorem bijOn_Ici {y : ℝ → ℝ} (hy : IsCarTrajectory y) : BijOn y (Ici 0) (Ici 0) :=
  ⟨hy.mapsTo_Ici, hy.strictMonoOn.injOn, hy.surjOn_Ici⟩

end IsCarTrajectory

/-- `IsCarTrajectory y` is equivalent to continuity, strict monotonicity, and bijectivity of $y$
from $[0, \infty)$ onto $[0, \infty)$. -/
theorem isCarTrajectory_iff_bijOn {y : ℝ → ℝ} :
    IsCarTrajectory y ↔
      ContinuousOn y (Ici 0) ∧ StrictMonoOn y (Ici 0) ∧ BijOn y (Ici 0) (Ici 0) := by
  refine ⟨fun hy ↦ ⟨hy.continuousOn, hy.strictMonoOn, hy.bijOn_Ici⟩, ?_⟩
  rintro ⟨hcont, hmono, hmaps, _, hsurj⟩
  have hy0 : y 0 = 0 := by
    obtain ⟨t₀, ht₀, hyt₀⟩ := hsurj (mem_Ici.mpr le_rfl)
    rcases eq_or_lt_of_le (mem_Ici.mp ht₀) with rfl | hpos
    · exact hyt₀
    · have h0 : 0 ≤ y 0 := hmaps (mem_Ici.mpr le_rfl)
      have hlt : y 0 < y t₀ := hmono (mem_Ici.mpr le_rfl) ht₀ hpos
      linarith
  refine ⟨hy0, hcont, hmono, Filter.tendsto_atTop.mpr fun B ↦ ?_⟩
  obtain ⟨tB, htB, hytB⟩ := hsurj (mem_Ici.mpr (le_max_right B 0))
  refine eventually_atTop.mpr ⟨tB, fun t ht ↦ ?_⟩
  have hge : y tB ≤ y t := hmono.monotoneOn htB (mem_Ici.mpr ((mem_Ici.mp htB).trans ht)) ht
  linarith [le_max_left B 0]

/-- Canonical nonnegative inverse $t(x)$ of a trajectory $y : \mathbb{R} \to \mathbb{R}$, equal to
$0$ for $x \le 0$ and $\inf \{t \ge 0 \mid x \le y(t)\}$ for $x > 0$. -/
noncomputable def trajInv (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else sInf {t : ℝ | 0 ≤ t ∧ x ≤ y t}

/-- Definitional formula for `trajInv`. -/
theorem trajInv_def (y : ℝ → ℝ) (x : ℝ) :
    trajInv y x = if x ≤ 0 then 0 else sInf {t : ℝ | 0 ≤ t ∧ x ≤ y t} := by rfl

/-- For $x \le 0$, `trajInv y x = 0`. -/
theorem trajInv_of_nonpos (y : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) : trajInv y x = 0 :=
  ite_eq_left hx

/-- At $x = 0$, `trajInv y 0 = 0`. -/
@[simp, grind =]
theorem trajInv_zero (y : ℝ → ℝ) : trajInv y 0 = 0 :=
  trajInv_of_nonpos y le_rfl

/-- If $y$ agrees with $y'$ on $[0, \infty)$, then `trajInv y = trajInv y'`. -/
theorem trajInv_congr {y y' : ℝ → ℝ} (h : EqOn y y' (Ici 0)) : trajInv y = trajInv y' := by
  ext x
  rw [trajInv_def, trajInv_def]
  split_ifs with hx
  · rfl
  · congr 1
    ext t
    exact and_congr_right fun ht ↦ by rw [h ht]

private lemma trajInv_set_eq_Ici {y : ℝ → ℝ} (hy : IsCarTrajectory y) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    {t : ℝ | 0 ≤ t ∧ y t₀ ≤ y t} = Ici t₀ := by
  ext t
  simp only [mem_ofPred_eq, mem_Ici]
  refine ⟨fun ⟨ht, hle⟩ ↦ (hy.strictMonoOn.le_iff_le ht₀ ht).mp hle, fun hle ↦ ?_⟩
  exact ⟨ht₀.trans hle, hy.monotoneOn ht₀ (ht₀.trans hle) hle⟩

/-- Left inverse identity `trajInv y (y t) = t` for $t \ge 0$ when `IsCarTrajectory y`. -/
@[simp]
theorem trajInv_apply {y : ℝ → ℝ} (hy : IsCarTrajectory y) {t : ℝ} (ht : 0 ≤ t) :
    trajInv y (y t) = t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [hy.apply_zero, trajInv_zero]
  · rw [trajInv_def, ite_eq_right (not_le.mpr (hy.apply_pos hpos)), trajInv_set_eq_Ici hy ht,
      csInf_Ici]

/-- Right inverse identity `y (trajInv y x) = x` for $x \ge 0$ when `IsCarTrajectory y`. -/
theorem apply_trajInv {y : ℝ → ℝ} (hy : IsCarTrajectory y) {x : ℝ} (hx : 0 ≤ x) :
    y (trajInv y x) = x := by
  obtain ⟨t, ht, rfl⟩ := hy.surjOn_Ici hx
  rw [trajInv_apply hy ht]

/-- Nonnegativity of `trajInv y x` when `IsCarTrajectory y`. -/
theorem trajInv_nonneg {y : ℝ → ℝ} (hy : IsCarTrajectory y) (x : ℝ) : 0 ≤ trajInv y x := by
  by_cases hx : x ≤ 0
  · rw [trajInv_of_nonpos y hx]
  · obtain ⟨t, ht, rfl⟩ := hy.surjOn_Ici (not_le.mp hx).le
    rwa [trajInv_apply hy ht]

/-- Characterization `trajInv y x = t ↔ y t = x` for $x \ge 0$ and $t \ge 0$. -/
theorem trajInv_eq_iff {y : ℝ → ℝ} (hy : IsCarTrajectory y) {x t : ℝ} (hx : 0 ≤ x)
    (ht : 0 ≤ t) : trajInv y x = t ↔ y t = x :=
  ⟨fun h ↦ h ▸ apply_trajInv hy hx, fun h ↦ h ▸ trajInv_apply hy ht⟩

/-- Strict positivity `0 < trajInv y x` for $x > 0$ when `IsCarTrajectory y`. -/
theorem trajInv_pos {y : ℝ → ℝ} (hy : IsCarTrajectory y) {x : ℝ} (hx : 0 < x) :
    0 < trajInv y x := by
  refine lt_of_le_of_ne (trajInv_nonneg hy x) fun h ↦ ?_
  have hyx := apply_trajInv hy hx.le
  rw [← h, hy.apply_zero] at hyx
  linarith

/-- Strict monotonicity of `trajInv y` on $[0, \infty)$ when `IsCarTrajectory y`. -/
theorem strictMonoOn_trajInv {y : ℝ → ℝ} (hy : IsCarTrajectory y) :
    StrictMonoOn (trajInv y) (Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  by_contra! hge
  have hle : y (trajInv y x₂) ≤ y (trajInv y x₁) :=
    hy.monotoneOn (trajInv_nonneg hy x₂) (trajInv_nonneg hy x₁) hge
  rw [apply_trajInv hy hx₂, apply_trajInv hy hx₁] at hle
  linarith

/-- Global monotonicity of `trajInv y` on $\mathbb{R}$ when `IsCarTrajectory y`. -/
theorem monotone_trajInv {y : ℝ → ℝ} (hy : IsCarTrajectory y) : Monotone (trajInv y) := by
  intro x₁ x₂ hle
  by_cases hx₁ : x₁ ≤ 0
  · rw [trajInv_of_nonpos y hx₁]
    exact trajInv_nonneg hy x₂
  · have hx₁' : 0 ≤ x₁ := (not_le.mp hx₁).le
    exact (strictMonoOn_trajInv hy).monotoneOn hx₁' (hx₁'.trans hle) hle

/-- Order inequality `t ≤ trajInv y x ↔ y t ≤ x` for $t \ge 0$ and $x \ge 0$. -/
theorem le_trajInv_iff {y : ℝ → ℝ} (hy : IsCarTrajectory y) {t x : ℝ} (ht : 0 ≤ t)
    (hx : 0 ≤ x) : t ≤ trajInv y x ↔ y t ≤ x := by
  rw [← (hy.strictMonoOn.le_iff_le ht (trajInv_nonneg hy x)), apply_trajInv hy hx]

/-- Order inequality `trajInv y x ≤ t ↔ x ≤ y t` for $x \ge 0$ and $t \ge 0$. -/
theorem trajInv_le_iff {y : ℝ → ℝ} (hy : IsCarTrajectory y) {x t : ℝ} (hx : 0 ≤ x)
    (ht : 0 ≤ t) : trajInv y x ≤ t ↔ x ≤ y t := by
  rw [← (hy.strictMonoOn.le_iff_le (trajInv_nonneg hy x) ht), apply_trajInv hy hx]

/-- Global continuity of `trajInv y` on $\mathbb{R}$ when `IsCarTrajectory y`. -/
theorem continuous_trajInv {y : ℝ → ℝ} (hy : IsCarTrajectory y) : Continuous (trajInv y) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  rcases lt_trichotomy x₀ 0 with hx₀ | rfl | hx₀
  · refine ⟨-x₀, neg_pos.mpr hx₀, fun x hx ↦ ?_⟩
    rw [Real.dist_eq] at hx ⊢
    have hx_neg : x ≤ 0 := by linarith [(abs_lt.mp hx).2]
    rw [trajInv_of_nonpos y hx_neg, trajInv_of_nonpos y hx₀.le, sub_self, abs_zero]
    exact hε
  · refine ⟨y (ε / 2), hy.apply_pos (half_pos hε), fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq, trajInv_zero, sub_zero, abs_of_nonneg (trajInv_nonneg hy x)]
    by_cases hx_le : x ≤ 0
    · rw [trajInv_of_nonpos y hx_le]
      exact hε
    · have hlt : x < y (ε / 2) := (abs_lt.mp hx).2
      have hinv : trajInv y x < ε / 2 := by
        simpa [trajInv_apply hy (half_pos hε).le] using
          strictMonoOn_trajInv hy (not_le.mp hx_le).le (hy.apply_nonneg (half_pos hε).le) hlt
      linarith
  · let t₀ := trajInv y x₀
    have ht₀_pos : 0 < t₀ := trajInv_pos hy hx₀
    let t₁ := max (t₀ - ε / 2) 0
    let t₂ := t₀ + ε / 2
    have ht₁_nn : 0 ≤ t₁ := le_max_right _ _
    have ht₁_lt : t₁ < t₀ := max_lt (by linarith) ht₀_pos
    have ht₂_gt : t₀ < t₂ := by dsimp [t₂]; linarith
    have ht₂_nn : 0 ≤ t₂ := ht₀_pos.le.trans ht₂_gt.le
    have hy₁ : y t₁ < x₀ := by
      have hlt := hy.strictMonoOn ht₁_nn ht₀_pos.le ht₁_lt
      rwa [apply_trajInv hy hx₀.le] at hlt
    have hy₂ : x₀ < y t₂ := by
      have hlt := hy.strictMonoOn ht₀_pos.le ht₂_nn ht₂_gt
      rwa [apply_trajInv hy hx₀.le] at hlt
    refine ⟨min (x₀ - y t₁) (y t₂ - x₀), lt_min (sub_pos.mpr hy₁) (sub_pos.mpr hy₂), fun x hx ↦ ?_⟩
    rw [Real.dist_eq] at hx ⊢
    have h_abs := abs_lt.mp hx
    have hx_gt : y t₁ < x := by linarith [min_le_left (x₀ - y t₁) (y t₂ - x₀)]
    have hx_lt : x < y t₂ := by linarith [min_le_right (x₀ - y t₁) (y t₂ - x₀)]
    have hx_nn : 0 ≤ x := (hy.apply_nonneg ht₁_nn).trans hx_gt.le
    have hlo : t₁ < trajInv y x := by
      simpa [trajInv_apply hy ht₁_nn] using
        strictMonoOn_trajInv hy (hy.apply_nonneg ht₁_nn) hx_nn hx_gt
    have hhi : trajInv y x < t₂ := by
      simpa [trajInv_apply hy ht₂_nn] using
        strictMonoOn_trajInv hy hx_nn (hy.apply_nonneg ht₂_nn) hx_lt
    have hlo' : t₀ - ε / 2 ≤ t₁ := le_max_left _ _
    dsimp [t₂] at hhi
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Continuity of `trajInv y` on $[0, \infty)$ when `IsCarTrajectory y`. -/
theorem continuousOn_trajInv {y : ℝ → ℝ} (hy : IsCarTrajectory y) :
    ContinuousOn (trajInv y) (Ici 0) :=
  (continuous_trajInv hy).continuousOn

/-- Right derivative $v(t) = D^+ y(t)$ of $y : \mathbb{R} \to \mathbb{R}$ at $t \in \mathbb{R}$. -/
noncomputable def rightDeriv (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin y (Ioi t) t

/-- Definitional formula for `rightDeriv`. -/
theorem rightDeriv_def (y : ℝ → ℝ) (t : ℝ) : rightDeriv y t = derivWithin y (Ioi t) t := by rfl

/-- Evaluation of `rightDeriv y t` from `HasDerivWithinAt y L (Ioi t) t`. -/
theorem HasDerivWithinAt.rightDeriv_eq {y : ℝ → ℝ} {L t : ℝ}
    (h : HasDerivWithinAt y L (Ioi t) t) : rightDeriv y t = L :=
  h.derivWithin (uniqueDiffWithinAt_Ioi t)

/-- If $y$ and $y'$ agree on $[0, \infty)$, their right derivatives agree on $[0, \infty)$. -/
theorem rightDeriv_congr_Ici {y y' : ℝ → ℝ} (h : EqOn y y' (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    rightDeriv y t = rightDeriv y' t :=
  derivWithin_congr (fun _ hu ↦ h (ht.trans (mem_Ioi.mp hu).le)) (h ht)

/-- One step of the car-trajectory ramp recurrence
$t \mapsto \sum_{j=1}^N p_j \max(t - s(j) + s(1), 0)$. -/
noncomputable def rampStep {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (s : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin N, w.rate j * max (t - s j + s ⟨0, hN⟩) 0

/-- Definitional formula for `rampStep`. -/
theorem rampStep_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (s : Fin N → ℝ) (t : ℝ) :
    rampStep w hN s t = ∑ j : Fin N, w.rate j * max (t - s j + s ⟨0, hN⟩) 0 := by rfl

/-- If $s(0) \le s(j)$ for all $j$, then `rampStep w hN s t = 0` for all $t \le 0$. -/
theorem rampStep_of_nonpos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {s : Fin N → ℝ}
    (hs : ∀ j : Fin N, s ⟨0, hN⟩ ≤ s j) {t : ℝ} (ht : t ≤ 0) :
    rampStep w hN s t = 0 := by
  rw [rampStep_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [max_eq_right (by linarith [hs j]), mul_zero]

/-- If $s(0) \le s(j)$ for all $j$, then `rampStep w hN s 0 = 0`. -/
@[simp]
theorem rampStep_zero_of_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {s : Fin N → ℝ}
    (hs : ∀ j : Fin N, s ⟨0, hN⟩ ≤ s j) : rampStep w hN s 0 = 0 :=
  rampStep_of_nonpos w hN hs le_rfl

/-- Continuity of `rampStep w hN s` on $\mathbb{R}$. -/
theorem continuous_rampStep {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (s : Fin N → ℝ) :
    Continuous (rampStep w hN s) := by
  rw [funext (rampStep_def w hN s)]
  refine continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_
  exact ((continuous_id.sub continuous_const).add continuous_const).max continuous_const

/-- Lower slope bound $q_1 (t_2 - t_1) \le \mathrm{rampStep}(t_2) - \mathrm{rampStep}(t_1)$ for
$0 \le t_1 \le t_2$. -/
theorem rampStep_sub_ge {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (s : Fin N → ℝ) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    w.cum ⟨0, hN⟩ * (t₂ - t₁) ≤ rampStep w hN s t₂ - rampStep w hN s t₁ := by
  rw [rampStep_def, rampStep_def, ← Finset.sum_sub_distrib, w.cum_mk_zero hN]
  have hterm0 :
      w.rate ⟨0, hN⟩ * (t₂ - t₁) =
        w.rate ⟨0, hN⟩ * max (t₂ - s ⟨0, hN⟩ + s ⟨0, hN⟩) 0 -
          w.rate ⟨0, hN⟩ * max (t₁ - s ⟨0, hN⟩ + s ⟨0, hN⟩) 0 := by
    rw [sub_add_cancel, sub_add_cancel, max_eq_left (ht₁.trans hle), max_eq_left ht₁]
    ring
  rw [hterm0]
  refine Finset.single_le_sum
    (f := fun j : Fin N ↦
      w.rate j * max (t₂ - s j + s ⟨0, hN⟩) 0 - w.rate j * max (t₁ - s j + s ⟨0, hN⟩) 0)
    (fun j _ ↦ ?_) (Finset.mem_univ (⟨0, hN⟩ : Fin N))
  rw [← mul_sub]
  refine mul_nonneg (w.rate_pos j).le (sub_nonneg.mpr ?_)
  exact max_le_max_right 0 (by linarith)

/-- Upper Lipschitz bound $\mathrm{rampStep}(t_2) - \mathrm{rampStep}(t_1) \le q_N (t_2 - t_1)$ for
$t_1 \le t_2$. -/
theorem rampStep_sub_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (s : Fin N → ℝ) {t₁ t₂ : ℝ}
    (hle : t₁ ≤ t₂) :
    rampStep w hN s t₂ - rampStep w hN s t₁ ≤ w.cum ⟨N - 1, by omega⟩ * (t₂ - t₁) := by
  have hqN : w.cum ⟨N - 1, by omega⟩ = ∑ j : Fin N, w.rate j := by
    rw [← w.pref_succ_eq_cum ⟨N - 1, by omega⟩]
    exact w.pref_of_le (by dsimp; omega)
  rw [rampStep_def, rampStep_def, ← Finset.sum_sub_distrib, hqN, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ?_) (w.rate_pos j).le
  exact max_le (by linarith [le_max_left (t₁ - s j + s ⟨0, hN⟩) 0])
    (by linarith [le_max_right (t₁ - s j + s ⟨0, hN⟩) 0])

/-- When $s(0) \le s(j)$ for all $j$, `rampStep w hN s` is a car trajectory on $[0, \infty)$. -/
theorem isCarTrajectory_rampStep {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {s : Fin N → ℝ}
    (hs : ∀ j : Fin N, s ⟨0, hN⟩ ≤ s j) : IsCarTrajectory (rampStep w hN s) := by
  refine ⟨rampStep_zero_of_le w hN hs, (continuous_rampStep w hN s).continuousOn, ?_, ?_⟩
  · intro t₁ ht₁ t₂ _ hlt
    have hge := rampStep_sub_ge w hN s ht₁ hlt.le
    have hpos : 0 < w.cum ⟨0, hN⟩ * (t₂ - t₁) := mul_pos (w.cum_pos _) (sub_pos.mpr hlt)
    linarith
  · refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    have hq0 : 0 < w.cum ⟨0, hN⟩ := w.cum_pos _
    refine eventually_atTop.mpr ⟨max (B / w.cum ⟨0, hN⟩) 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    have htB : B ≤ w.cum ⟨0, hN⟩ * t := by
      have hdiv : B / w.cum ⟨0, hN⟩ ≤ t := (le_max_left _ _).trans ht
      rwa [div_le_iff₀ hq0, mul_comm] at hdiv
    have hge := rampStep_sub_ge w hN s le_rfl ht0
    rw [rampStep_zero_of_le w hN hs, sub_zero, sub_zero] at hge
    linarith

private lemma hasDerivWithinAt_max_sub (c t : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ max (u - c) 0) (if c ≤ t then 1 else 0) (Ioi t) t := by
  split_ifs with hct
  · have hlin : HasDerivWithinAt (fun u : ℝ ↦ u - c) 1 (Ioi t) t := by
      simpa using (hasDerivWithinAt_id t (Ioi t)).sub_const c
    refine hlin.congr (fun u hu ↦ max_eq_left (by linarith [mem_Ioi.mp hu])) ?_
    exact max_eq_left (by linarith)
  · push Not at hct
    have hzero : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ioi t) t :=
      hasDerivWithinAt_const t (Ioi t) 0
    refine hzero.congr_of_eventuallyEq ?_ (max_eq_right (by linarith))
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hct)] with u hu
    exact max_eq_right (by linarith [mem_Iio.mp hu])

/-- Right derivative of `rampStep w hN s` at any $t \in \mathbb{R}$. -/
theorem hasDerivWithinAt_rampStep {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (s : Fin N → ℝ)
    (t : ℝ) :
    HasDerivWithinAt (rampStep w hN s)
      (∑ j : Fin N with s j - s ⟨0, hN⟩ ≤ t, w.rate j) (Ioi t) t := by
  have hsum :
      HasDerivWithinAt (fun u : ℝ ↦ ∑ j : Fin N, w.rate j * max (u - (s j - s ⟨0, hN⟩)) 0)
        (∑ j : Fin N, w.rate j * (if s j - s ⟨0, hN⟩ ≤ t then 1 else 0)) (Ioi t) t :=
    HasDerivWithinAt.fun_sum fun j _ ↦
      (hasDerivWithinAt_max_sub (s j - s ⟨0, hN⟩) t).const_mul (w.rate j)
  have hval :
      (∑ j : Fin N, w.rate j * (if s j - s ⟨0, hN⟩ ≤ t then (1 : ℝ) else 0)) =
        ∑ j : Fin N with s j - s ⟨0, hN⟩ ≤ t, w.rate j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hval] at hsum
  exact hsum.congr (fun u _ ↦ by simp [rampStep_def, sub_add])
    (by simp [rampStep_def, sub_add])

/-- Right-derivative step formula $\sum_{j : s(j) - s(1) \le t} p_j$ for `rampStep w hN s`. -/
theorem rightDeriv_rampStep {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (s : Fin N → ℝ) (t : ℝ) :
    rightDeriv (rampStep w hN s) t = ∑ j : Fin N with s j - s ⟨0, hN⟩ ≤ t, w.rate j :=
  HasDerivWithinAt.rightDeriv_eq (hasDerivWithinAt_rampStep w hN s t)

/-- Monotonicity of `rightDeriv (rampStep w hN s)` on $\mathbb{R}$. -/
theorem monotone_rightDeriv_rampStep {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (s : Fin N → ℝ) :
    Monotone (rightDeriv (rampStep w hN s)) := by
  intro t₁ t₂ hle
  rw [rightDeriv_rampStep, rightDeriv_rampStep]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ (w.rate_pos j).le
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.trans hle

/-- When `Monotone s` and $t \ge 0$, `rightDeriv (rampStep w hN s) t` belongs to
`Set.range w.cum`. -/
theorem rightDeriv_rampStep_mem_range_cum {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {s : Fin N → ℝ} (hs : Monotone s) {t : ℝ} (ht : 0 ≤ t) :
    rightDeriv (rampStep w hN s) t ∈ Set.range w.cum := by
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ s j - s ⟨0, hN⟩ ≤ t
  have hS : S.Nonempty := ⟨⟨0, hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
  let jmax : Fin N := S.max' hS
  refine ⟨jmax, ?_⟩
  rw [rightDeriv_rampStep, w.cum_def, cumRate_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hj ↦ ?_, fun hj ↦ S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
  have hmax : s jmax - s ⟨0, hN⟩ ≤ t := (Finset.mem_filter.mp (S.max'_mem hS)).2
  linarith [hs hj]

/-! ### 2. Piecewise linearity on $[0, \infty)$, stationary trajectories, and Recurrence (R) -/

/-- Continuous piecewise linearity of $f : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ with at most
$N$ points of non-differentiability in $(0, \infty)$: $f$ is continuous on $[0, \infty)$ and
locally affine at every $t > 0$ outside a finite set $B \subseteq (0, \infty)$ of size $\le N$. -/
def IsPiecewiseLinearOnIci (N : ℕ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧
    ∃ B : Finset ℝ, B.card ≤ N ∧ (∀ b ∈ B, 0 < b) ∧
      ∀ t : ℝ, 0 < t → t ∉ B → ∃ c d : ℝ, f =ᶠ[𝓝 t] fun u ↦ c * u + d

/-- Definitional formula for `IsPiecewiseLinearOnIci`. -/
theorem isPiecewiseLinearOnIci_def (N : ℕ) (f : ℝ → ℝ) :
    IsPiecewiseLinearOnIci N f =
      (ContinuousOn f (Ici 0) ∧
        ∃ B : Finset ℝ, B.card ≤ N ∧ (∀ b ∈ B, 0 < b) ∧
          ∀ t : ℝ, 0 < t → t ∉ B → ∃ c d : ℝ, f =ᶠ[𝓝 t] fun u ↦ c * u + d) := by rfl

/-- If $f$ satisfies `IsPiecewiseLinearOnIci N f`, then $f$ is differentiable outside a finite set
$B \subseteq (0, \infty)$ of cardinality at most $N$. -/
theorem IsPiecewiseLinearOnIci.exists_finset_differentiableAt {N : ℕ} {f : ℝ → ℝ}
    (hf : IsPiecewiseLinearOnIci N f) :
    ∃ B : Finset ℝ, B.card ≤ N ∧ (∀ b ∈ B, 0 < b) ∧
      ∀ t : ℝ, 0 < t → t ∉ B → DifferentiableAt ℝ f t := by
  obtain ⟨_, B, hcard, hpos, hloc⟩ := hf
  refine ⟨B, hcard, hpos, fun t ht hnot ↦ ?_⟩
  obtain ⟨c, d, heq⟩ := hloc t ht hnot
  exact (((hasDerivAt_id t).const_mul c |>.add_const d).congr_of_eventuallyEq heq).differentiableAt

/-- `IsPiecewiseLinearOnIci` depends only on the values of $f$ on $[0, \infty)$. -/
theorem IsPiecewiseLinearOnIci.congr {N : ℕ} {f g : ℝ → ℝ} (hf : IsPiecewiseLinearOnIci N f)
    (hfg : EqOn f g (Ici 0)) : IsPiecewiseLinearOnIci N g := by
  obtain ⟨hcont, B, hcard, hpos, hloc⟩ := hf
  refine ⟨hcont.congr hfg.symm, B, hcard, hpos, fun t ht hnot ↦ ?_⟩
  obtain ⟨c, d, heq⟩ := hloc t ht hnot
  refine ⟨c, d, ?_⟩
  filter_upwards [heq, Ioi_mem_nhds ht] with u hu hu0
  rw [← hfg (mem_Ici.mpr (mem_Ioi.mp hu0).le), hu]

/-- Every `rampStep w hN s` satisfies `IsPiecewiseLinearOnIci N`. -/
theorem isPiecewiseLinearOnIci_rampStep {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (s : Fin N → ℝ) :
    IsPiecewiseLinearOnIci N (rampStep w hN s) := by
  classical
  let B : Finset ℝ := (Finset.univ.image fun j : Fin N ↦ s j - s ⟨0, hN⟩).filter (0 < ·)
  have hcard : B.card ≤ N :=
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  refine ⟨(continuous_rampStep w hN s).continuousOn, B, hcard,
    fun b hb ↦ (Finset.mem_filter.mp hb).2, fun t ht hnot ↦ ?_⟩
  let c : ℝ := ∑ j : Fin N with s j - s ⟨0, hN⟩ < t, w.rate j
  let d : ℝ := -∑ j : Fin N with s j - s ⟨0, hN⟩ < t, w.rate j * (s j - s ⟨0, hN⟩)
  refine ⟨c, d, ?_⟩
  have hall : ∀ j : Fin N,
      (fun u : ℝ ↦ max (u - s j + s ⟨0, hN⟩) 0) =ᶠ[𝓝 t]
        fun u : ℝ ↦ if s j - s ⟨0, hN⟩ < t then u - (s j - s ⟨0, hN⟩) else 0 := by
    intro j
    have hne : s j - s ⟨0, hN⟩ ≠ t := by
      intro heq
      apply hnot
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩, ht⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [Ioi_mem_nhds hlt] with u hu
      rw [ite_eq_left hlt, max_eq_left (by linarith [mem_Ioi.mp hu])]
      ring
    · filter_upwards [Iio_mem_nhds hgt] with u hu
      rw [ite_eq_right (not_lt.mpr hgt.le), max_eq_right (by linarith [mem_Iio.mp hu])]
  have hsum :
      rampStep w hN s =ᶠ[𝓝 t]
        fun u ↦ ∑ j : Fin N,
          w.rate j * (if s j - s ⟨0, hN⟩ < t then u - (s j - s ⟨0, hN⟩) else 0) := by
    let E : Fin N → Set ℝ := fun j ↦
      {u : ℝ | max (u - s j + s ⟨0, hN⟩) 0 =
        if s j - s ⟨0, hN⟩ < t then u - (s j - s ⟨0, hN⟩) else 0}
    have hmem : ∀ j ∈ (Finset.univ : Finset (Fin N)), E j ∈ 𝓝 t := fun j _ ↦ hall j
    filter_upwards [(Filter.biInter_finset_mem Finset.univ).mpr hmem] with u hu
    rw [rampStep_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have huj : u ∈ E j := mem_iInter₂.mp hu j hj
    rw [mem_ofPred_eq] at huj
    rw [huj]
  filter_upwards [hsum] with u hu
  rw [hu]
  simp only [c, d, Finset.sum_filter, Finset.sum_mul]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

private lemma affine_on_Icc_of_disjoint_aux {f : ℝ → ℝ} (hcont : ContinuousOn f (Ici 0))
    {B : Finset ℝ}
    (hloc : ∀ t : ℝ, 0 < t → t ∉ B → ∃ c d : ℝ, f =ᶠ[𝓝 t] fun u ↦ c * u + d)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hdisj : ∀ t ∈ Ioo u v, t ∉ B) :
    ∃ c : ℝ, ∀ s ∈ Icc u v, f s = f u + c * (s - u) := by
  have hloc_deriv : ∀ t ∈ Ioo u v, ∃ c : ℝ, HasDerivAt f c t ∧ deriv f =ᶠ[𝓝 t] fun _ ↦ c := by
    intro t ht
    obtain ⟨c, d, heq⟩ := hloc t (hu.trans_lt ht.1) (hdisj t ht)
    obtain ⟨V, hV_sub, hV_open, htV⟩ := mem_nhds_iff.mp heq
    have hlin : ∀ y ∈ V, HasDerivAt f c y := fun y hy ↦ by
      have hy_eq : f =ᶠ[𝓝 y] fun x ↦ c * x + d :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hy, hV_sub⟩
      simpa using (((hasDerivAt_id y).const_mul c).add_const d).congr_of_eventuallyEq hy_eq
    exact ⟨c, hlin t htV,
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨V, hV_open.mem_nhds htV, fun y hy ↦ (hlin y hy).deriv⟩⟩
  have hderiv_zero : ∀ t ∈ Ioo u v, HasDerivAt (deriv f) 0 t := by
    intro t ht
    obtain ⟨c, _, hdf⟩ := hloc_deriv t ht
    exact (hasDerivAt_const t c).congr_of_eventuallyEq hdf
  let m := (u + v) / 2
  have hm : m ∈ Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  let c₀ := deriv f m
  have hc₀ : ∀ t ∈ Ioo u v, deriv f t = c₀ := by
    have hdiff : DifferentiableOn ℝ (deriv f) (interior (Ioo u v)) := by
      rw [interior_Ioo]
      exact fun t ht ↦ (hderiv_zero t ht).differentiableAt.differentiableWithinAt
    have hcont_d : ContinuousOn (deriv f) (Ioo u v) :=
      fun t ht ↦ (hderiv_zero t ht).continuousAt.continuousWithinAt
    have hmono : MonotoneOn (deriv f) (Ioo u v) :=
      monotoneOn_of_deriv_nonneg (convex_Ioo u v) hcont_d hdiff fun t ht ↦ by
        rw [interior_Ioo] at ht; rw [(hderiv_zero t ht).deriv]
    have hanti : AntitoneOn (deriv f) (Ioo u v) :=
      antitoneOn_of_deriv_nonpos (convex_Ioo u v) hcont_d hdiff fun t ht ↦ by
        rw [interior_Ioo] at ht; rw [(hderiv_zero t ht).deriv]
    intro t ht
    rcases le_total t m with htm | hmt
    · exact le_antisymm (hmono ht hm htm) (hanti ht hm htm)
    · exact le_antisymm (hanti hm ht hmt) (hmono hm ht hmt)
  refine ⟨c₀, fun s hs ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦ f x - c₀ * x
  have hg_cont : ContinuousOn g (Icc u v) :=
    (hcont.mono fun x (hx : x ∈ Icc u v) ↦ hu.trans hx.1).sub
      (continuous_const.mul continuous_id).continuousOn
  have hg_deriv : ∀ t ∈ Ioo u v, HasDerivAt g 0 t := by
    intro t ht
    obtain ⟨c, hfc, _⟩ := hloc_deriv t ht
    have hcc₀ : c = c₀ := hfc.deriv.symm.trans (hc₀ t ht)
    rw [hcc₀] at hfc
    have hsub := hfc.sub ((hasDerivAt_id t).const_mul c₀)
    rw [mul_one, sub_self] at hsub
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hg_diff : DifferentiableOn ℝ g (interior (Icc u v)) := by
    rw [interior_Icc]
    exact fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt
  have hg_mono : MonotoneOn g (Icc u v) :=
    monotoneOn_of_deriv_nonneg (convex_Icc u v) hg_cont hg_diff fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hg_deriv t ht).deriv]
  have hg_anti : AntitoneOn g (Icc u v) :=
    antitoneOn_of_deriv_nonpos (convex_Icc u v) hg_cont hg_diff fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hg_deriv t ht).deriv]
  have hgu : u ∈ Icc u v := ⟨le_rfl, huv.le⟩
  have hgs : g s = g u := le_antisymm (hg_anti hgu hs hs.1) (hg_mono hgu hs hs.1)
  dsimp [g] at hgs
  linarith

/-- On any interval $[u, v] \subseteq [0, \infty)$ whose interior $(u, v)$ avoids the finite
breakpoint set $B$ of `IsPiecewiseLinearOnIci N f`, $f$ is affine with slope `rightDeriv f u`,
and `rightDeriv f` is constant on $[u, v)$. -/
theorem IsPiecewiseLinearOnIci.exists_finset_affine_rightDeriv {N : ℕ} {f : ℝ → ℝ}
    (hf : IsPiecewiseLinearOnIci N f) :
    ∃ B : Finset ℝ, B.card ≤ N ∧ (∀ b ∈ B, 0 < b) ∧
      ∀ u v : ℝ, 0 ≤ u → u < v → (∀ t ∈ Ioo u v, t ∉ B) →
        (∀ s ∈ Icc u v, f s = f u + rightDeriv f u * (s - u)) ∧
          ∀ t ∈ Ico u v, rightDeriv f t = rightDeriv f u := by
  obtain ⟨hcont, B, hcard, hpos, hloc⟩ := hf
  refine ⟨B, hcard, hpos, fun u v hu huv hdisj ↦ ?_⟩
  obtain ⟨c, hc⟩ := affine_on_Icc_of_disjoint_aux hcont hloc hu huv hdisj
  have hderiv : ∀ t ∈ Ico u v, rightDeriv f t = c := by
    intro t ht
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ f u + c * (s - u)) c (Ioi t) t := by
      have hid := ((hasDerivWithinAt_id t (Ioi t)).sub_const u).const_mul c
      rw [mul_one] at hid
      simpa using hid.const_add (f u)
    have hev : f =ᶠ[𝓝[>] t] fun s : ℝ ↦ f u + c * (s - u) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht.2)] with s hs1 hs2
      exact hc s ⟨ht.1.trans (mem_Ioi.mp hs1).le, (mem_Iio.mp hs2).le⟩
    exact HasDerivWithinAt.rightDeriv_eq
      (hlin.congr_of_eventuallyEq hev (hc t ⟨ht.1, ht.2.le⟩))
  have hcu : rightDeriv f u = c := hderiv u ⟨le_rfl, huv⟩
  exact ⟨fun s hs ↦ by rw [hcu]; exact hc s hs, fun t ht ↦ (hderiv t ht).trans hcu.symm⟩

private lemma sub_bounds_of_card_le {f : ℝ → ℝ} {B : Finset ℝ} {m M : ℝ}
    (haff : ∀ u v : ℝ, 0 ≤ u → u < v → (∀ t ∈ Ioo u v, t ∉ B) →
      ∀ s ∈ Icc u v, f s = f u + rightDeriv f u * (s - u))
    (hbnd : ∀ t : ℝ, 0 ≤ t → m ≤ rightDeriv f t ∧ rightDeriv f t ≤ M) :
    ∀ (n : ℕ) {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      (B.filter fun b ↦ t₁ < b ∧ b < t₂).card ≤ n →
        m * (t₂ - t₁) ≤ f t₂ - f t₁ ∧ f t₂ - f t₁ ≤ M * (t₂ - t₁)
  | 0, t₁, t₂, ht₁, hle, hcard => by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hemp : (B.filter fun b ↦ t₁ < b ∧ b < t₂) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hdisj : ∀ t ∈ Ioo t₁ t₂, t ∉ B := fun t ht hb ↦ by
        have hmem : t ∈ B.filter fun b ↦ t₁ < b ∧ b < t₂ :=
          Finset.mem_filter.mpr ⟨hb, ht.1, ht.2⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty t hmem
      have heq := haff t₁ t₂ ht₁ hlt hdisj t₂ ⟨hle, le_rfl⟩
      obtain ⟨hlo, hhi⟩ := hbnd t₁ ht₁
      have hnn : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
      exact ⟨by nlinarith, by nlinarith⟩
  | n + 1, t₁, t₂, ht₁, hle, hcard => by
    by_cases hemp : (B.filter fun b ↦ t₁ < b ∧ b < t₂) = ∅
    · exact sub_bounds_of_card_le haff hbnd 0 ht₁ hle (by simp [hemp])
    · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨hbB, ht₁b, hbt₂⟩ := Finset.mem_filter.mp hb
      have hcard₁ : (B.filter fun x ↦ t₁ < x ∧ x < b).card ≤ n := by
        have hlt : (B.filter fun x ↦ t₁ < x ∧ x < b).card <
            (B.filter fun x ↦ t₁ < x ∧ x < t₂).card :=
          Finset.card_lt_card ⟨fun x hx ↦ by
            obtain ⟨hxB, h1, h2⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxB, h1, h2.trans hbt₂⟩,
            fun hsub ↦ (Finset.mem_filter.mp (hsub hb)).2.2.false⟩
        omega
      have hcard₂ : (B.filter fun x ↦ b < x ∧ x < t₂).card ≤ n := by
        have hlt : (B.filter fun x ↦ b < x ∧ x < t₂).card <
            (B.filter fun x ↦ t₁ < x ∧ x < t₂).card :=
          Finset.card_lt_card ⟨fun x hx ↦ by
            obtain ⟨hxB, h1, h2⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxB, ht₁b.trans h1, h2⟩,
            fun hsub ↦ (Finset.mem_filter.mp (hsub hb)).2.1.false⟩
        omega
      obtain ⟨hlo₁, hhi₁⟩ := sub_bounds_of_card_le haff hbnd n ht₁ ht₁b.le hcard₁
      obtain ⟨hlo₂, hhi₂⟩ :=
        sub_bounds_of_card_le haff hbnd n (ht₁.trans ht₁b.le) hbt₂.le hcard₂
      exact ⟨by linarith, by linarith⟩

/-- Bi-Lipschitz increment bounds on $[0, \infty)$ for any `IsPiecewiseLinearOnIci N f` whose
right derivative satisfies $m \le D^+ f(t) \le M$ for all $t \ge 0$. -/
theorem IsPiecewiseLinearOnIci.sub_bounds {N : ℕ} {f : ℝ → ℝ} (hf : IsPiecewiseLinearOnIci N f)
    {m M : ℝ} (hbnd : ∀ t : ℝ, 0 ≤ t → m ≤ rightDeriv f t ∧ rightDeriv f t ≤ M)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    m * (t₂ - t₁) ≤ f t₂ - f t₁ ∧ f t₂ - f t₁ ≤ M * (t₂ - t₁) := by
  classical
  obtain ⟨B, _, _, haff⟩ := hf.exists_finset_affine_rightDeriv
  exact sub_bounds_of_card_le (fun u v hu huv hd ↦ (haff u v hu huv hd).1) hbnd
    (B.filter fun b ↦ t₁ < b ∧ b < t₂).card ht₁ hle le_rfl

/-- Stationary trajectory for parameters $w \in P^{2N}$: a continuous strictly increasing
bijection $y : [0, \infty) \to [0, \infty)$ satisfying the fixed-point ramp equation
$y(t) = \sum_{j=1}^N p_j \max(t - t(a_j) + t(a_1), 0)$ for all $t \ge 0$, where $t$ is the inverse
`trajInv y`. -/
def IsStationaryTrajectory {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Ici 0) ∧ StrictMonoOn y (Ici 0) ∧ BijOn y (Ici 0) (Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      y t = ∑ j : Fin N, w.rate j * max (t - trajInv y (w.loc j) + trajInv y (w.loc ⟨0, hN⟩)) 0

/-- Definitional formula for `IsStationaryTrajectory`. -/
theorem isStationaryTrajectory_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : ℝ → ℝ) :
    IsStationaryTrajectory w hN y =
      (ContinuousOn y (Ici 0) ∧ StrictMonoOn y (Ici 0) ∧ BijOn y (Ici 0) (Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t →
          y t =
            ∑ j : Fin N,
              w.rate j * max (t - trajInv y (w.loc j) + trajInv y (w.loc ⟨0, hN⟩)) 0) := by
  rfl

/-- Every stationary trajectory satisfies `IsCarTrajectory`. -/
theorem IsStationaryTrajectory.isCarTrajectory {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y) : IsCarTrajectory y :=
  isCarTrajectory_iff_bijOn.mpr ⟨hy.1, hy.2.1, hy.2.2.1⟩

/-- Fixed-point `rampStep` equation for a stationary trajectory on $[0, \infty)$. -/
theorem IsStationaryTrajectory.eq_rampStep {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℝ → ℝ}
    (hy : IsStationaryTrajectory w hN y) {t : ℝ} (ht : 0 ≤ t) :
    y t = rampStep w hN (fun j ↦ trajInv y (w.loc j)) t := by
  rw [rampStep_def]
  exact hy.2.2.2 t ht

/-- Equivalence of `IsStationaryTrajectory` with `IsCarTrajectory` plus the `rampStep` fixed-point
equation on $[0, \infty)$. -/
theorem isStationaryTrajectory_iff_isCarTrajectory {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y : ℝ → ℝ) :
    IsStationaryTrajectory w hN y ↔
      IsCarTrajectory y ∧ ∀ t : ℝ, 0 ≤ t → y t = rampStep w hN (fun j ↦ trajInv y (w.loc j)) t := by
  rw [isStationaryTrajectory_def, isCarTrajectory_iff_bijOn]
  simp only [rampStep_def, and_assoc]

/-- Equivalence of `IsStationaryTrajectory` with `SurjOn y (Ici 0) (Ici 0)` (since `y 0 = 0` and
`MapsTo y (Ici 0) (Ici 0)` follow automatically from the fixed-point equation). -/
theorem isStationaryTrajectory_iff_surjOn {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : ℝ → ℝ) :
    IsStationaryTrajectory w hN y ↔
      ContinuousOn y (Ici 0) ∧ StrictMonoOn y (Ici 0) ∧ SurjOn y (Ici 0) (Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t →
          y t =
            ∑ j : Fin N,
              w.rate j * max (t - trajInv y (w.loc j) + trajInv y (w.loc ⟨0, hN⟩)) 0 := by
  refine ⟨fun ⟨hc, hm, hb, hfp⟩ ↦ ⟨hc, hm, hb.surjOn, hfp⟩, ?_⟩
  rintro ⟨hc, hm, hsurj, hfp⟩
  have hinv_le : ∀ j : Fin N, trajInv y (w.loc ⟨0, hN⟩) ≤ trajInv y (w.loc j) := by
    intro j
    have ha0 : 0 < w.loc ⟨0, hN⟩ := w.loc_pos _
    have haj : 0 < w.loc j := w.loc_pos j
    have hal : w.loc ⟨0, hN⟩ ≤ w.loc j :=
      w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    rw [trajInv_def, trajInv_def, ite_eq_right (not_le.mpr ha0), ite_eq_right (not_le.mpr haj)]
    obtain ⟨tj, htj, hytj⟩ := hsurj haj.le
    exact csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ ⟨tj, htj, hytj.symm.le⟩
      fun t ht ↦ ⟨ht.1, hal.trans ht.2⟩
  have hy0 : y 0 = 0 := by
    rw [hfp 0 le_rfl]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [max_eq_right (by linarith [hinv_le j]), mul_zero]
  have hmaps : MapsTo y (Ici 0) (Ici 0) := fun t ht ↦ by
    rw [mem_Ici, ← hy0]
    exact hm.monotoneOn (mem_Ici.mpr le_rfl) ht ht
  exact ⟨hc, hm, ⟨hmaps, hm.injOn, hsurj⟩, hfp⟩

/-- Every stationary trajectory satisfies `IsPiecewiseLinearOnIci N`. -/
theorem IsStationaryTrajectory.isPiecewiseLinearOnIci {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y) : IsPiecewiseLinearOnIci N y :=
  (isPiecewiseLinearOnIci_rampStep w hN (fun j ↦ trajInv y (w.loc j))).congr
    fun _ ht ↦ (hy.eq_rampStep ht).symm

/-- Right-derivative step formula for a stationary trajectory at $t \ge 0$. -/
theorem IsStationaryTrajectory.rightDeriv_eq {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℝ → ℝ}
    (hy : IsStationaryTrajectory w hN y) {t : ℝ} (ht : 0 ≤ t) :
    rightDeriv y t =
      ∑ j : Fin N with trajInv y (w.loc j) - trajInv y (w.loc ⟨0, hN⟩) ≤ t, w.rate j := by
  rw [rightDeriv_congr_Ici (fun _ hu ↦ hy.eq_rampStep hu) ht, rightDeriv_rampStep]

/-- Sequence of functions $y : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ satisfying Recurrence (R)
for parameters $w \in P^{2N}$. -/
def IsRecurrenceR {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : ℕ → ℝ → ℝ) : Prop :=
  y 0 0 = 0 ∧
    IsPiecewiseLinearOnIci N (y 0) ∧
    (MonotoneOn (rightDeriv (y 0)) (Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t → rightDeriv (y 0) t ∈ Set.range w.cum) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, 0 ≤ t →
      y k t =
        ∑ j : Fin N,
          w.rate j * max (t - trajInv (y (k - 1)) (w.loc j) + trajInv (y (k - 1)) (w.loc ⟨0, hN⟩)) 0

/-- Definitional formula for `IsRecurrenceR`. -/
theorem isRecurrenceR_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : ℕ → ℝ → ℝ) :
    IsRecurrenceR w hN y =
      (y 0 0 = 0 ∧
        IsPiecewiseLinearOnIci N (y 0) ∧
        (MonotoneOn (rightDeriv (y 0)) (Ici 0) ∧
          ∀ t : ℝ, 0 ≤ t → rightDeriv (y 0) t ∈ Set.range w.cum) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, 0 ≤ t →
          y k t =
            ∑ j : Fin N,
              w.rate j *
                max (t - trajInv (y (k - 1)) (w.loc j) +
                  trajInv (y (k - 1)) (w.loc ⟨0, hN⟩)) 0) := by
  rfl

/-- Equivalence unfolding `IsRecurrenceR`. -/
@[simp, grind =]
theorem isRecurrenceR_iff {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ} :
    IsRecurrenceR w hN y ↔
      y 0 0 = 0 ∧
        IsPiecewiseLinearOnIci N (y 0) ∧
        (MonotoneOn (rightDeriv (y 0)) (Ici 0) ∧
          ∀ t : ℝ, 0 ≤ t → rightDeriv (y 0) t ∈ Set.range w.cum) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, 0 ≤ t →
          y k t =
            ∑ j : Fin N,
              w.rate j *
                max (t - trajInv (y (k - 1)) (w.loc j) +
                  trajInv (y (k - 1)) (w.loc ⟨0, hN⟩)) 0 :=
  Iff.rfl

private lemma mem_range_cum_bounds {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {v : ℝ}
    (hv : v ∈ Set.range w.cum) :
    w.cum ⟨0, hN⟩ ≤ v ∧ v ≤ w.cum ⟨N - 1, by omega⟩ := by
  obtain ⟨i, rfl⟩ := hv
  exact ⟨w.cum_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)),
    w.cum_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))⟩

namespace IsRecurrenceR

/-- For $k \ge 1$ and $t \ge 0$, `y k t` agrees with `rampStep` applied to the arrival times of
`y (k - 1)` at `w.loc`. -/
theorem eq_rampStep {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ}
    (hy : IsRecurrenceR w hN y) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    y k t = rampStep w hN (fun j ↦ trajInv (y (k - 1)) (w.loc j)) t := by
  rw [rampStep_def]
  exact hy.2.2.2 k hk t ht

/-- Every term `y k` of a sequence satisfying `IsRecurrenceR w hN y` is a car trajectory on
$[0, \infty)$. -/
theorem isCarTrajectory {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ}
    (hy : IsRecurrenceR w hN y) : ∀ k : ℕ, IsCarTrajectory (y k)
  | 0 => by
    have hbnd : ∀ t : ℝ, 0 ≤ t →
        w.cum ⟨0, hN⟩ ≤ rightDeriv (y 0) t ∧ rightDeriv (y 0) t ≤ w.cum ⟨N - 1, by omega⟩ :=
      fun t ht ↦ mem_range_cum_bounds w hN (hy.2.2.1.2 t ht)
    refine ⟨hy.1, hy.2.1.1, fun t₁ ht₁ t₂ _ hlt ↦ ?_, Filter.tendsto_atTop.mpr fun B ↦ ?_⟩
    · have hge := (hy.2.1.sub_bounds hbnd ht₁ hlt.le).1
      have hpos : 0 < w.cum ⟨0, hN⟩ * (t₂ - t₁) := mul_pos (w.cum_pos _) (sub_pos.mpr hlt)
      linarith
    · have hq0 : 0 < w.cum ⟨0, hN⟩ := w.cum_pos _
      refine eventually_atTop.mpr ⟨max (B / w.cum ⟨0, hN⟩) 0, fun t ht ↦ ?_⟩
      have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
      have htB : B ≤ w.cum ⟨0, hN⟩ * t := by
        have hdiv : B / w.cum ⟨0, hN⟩ ≤ t := (le_max_left _ _).trans ht
        rwa [div_le_iff₀ hq0, mul_comm] at hdiv
      have hge := (hy.2.1.sub_bounds hbnd le_rfl ht0).1
      rw [hy.1, sub_zero, sub_zero] at hge
      linarith
  | k + 1 => by
    have hcar := hy.isCarTrajectory k
    have hs : ∀ j : Fin N, trajInv (y k) (w.loc ⟨0, hN⟩) ≤ trajInv (y k) (w.loc j) := fun j ↦
      monotone_trajInv hcar (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    exact (isCarTrajectory_rampStep w hN hs).congr
      fun t ht ↦ (hy.eq_rampStep (Nat.succ_pos k) ht).symm

/-- Every term `y k` of a sequence satisfying `IsRecurrenceR w hN y` satisfies
`IsPiecewiseLinearOnIci N`. -/
theorem isPiecewiseLinearOnIci {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ}
    (hy : IsRecurrenceR w hN y) (k : ℕ) : IsPiecewiseLinearOnIci N (y k) := by
  rcases k with _ | k
  · exact hy.2.1
  · exact (isPiecewiseLinearOnIci_rampStep w hN (fun j ↦ trajInv (y k) (w.loc j))).congr
      fun t ht ↦ (hy.eq_rampStep (Nat.succ_pos k) ht).symm

/-- Right-derivative step formula for `y k` ($k \ge 1$, $t \ge 0$) under `IsRecurrenceR w hN y`. -/
theorem rightDeriv_eq {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ}
    (hy : IsRecurrenceR w hN y) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    rightDeriv (y k) t =
      ∑ j : Fin N with trajInv (y (k - 1)) (w.loc j) - trajInv (y (k - 1)) (w.loc ⟨0, hN⟩) ≤ t,
        w.rate j := by
  rw [rightDeriv_congr_Ici (fun _ hu ↦ hy.eq_rampStep hk hu) ht, rightDeriv_rampStep]

/-- For every $k \in \mathbb{N}$, `rightDeriv (y k)` is monotone nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_rightDeriv {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ}
    (hy : IsRecurrenceR w hN y) (k : ℕ) : MonotoneOn (rightDeriv (y k)) (Ici 0) := by
  rcases k with _ | k
  · exact hy.2.2.1.1
  · intro t₁ ht₁ t₂ ht₂ hle
    rw [rightDeriv_congr_Ici (fun _ hu ↦ hy.eq_rampStep (Nat.succ_pos k) hu) ht₁,
      rightDeriv_congr_Ici (fun _ hu ↦ hy.eq_rampStep (Nat.succ_pos k) hu) ht₂]
    exact monotone_rightDeriv_rampStep w hN _ hle

/-- For every $k \in \mathbb{N}$ and $t \ge 0$, `rightDeriv (y k) t` takes values in
`Set.range w.cum`. -/
theorem rightDeriv_mem_range_cum {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ}
    (hy : IsRecurrenceR w hN y) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    rightDeriv (y k) t ∈ Set.range w.cum := by
  rcases k with _ | k
  · exact hy.2.2.1.2 t ht
  · rw [rightDeriv_congr_Ici (fun _ hu ↦ hy.eq_rampStep (Nat.succ_pos k) hu) ht]
    have hs : Monotone fun j : Fin N ↦ trajInv (y k) (w.loc j) :=
      (monotone_trajInv (hy.isCarTrajectory k)).comp w.loc_strictMono.monotone
    exact rightDeriv_rampStep_mem_range_cum w hN hs ht

/-- Lower bound $q_1 \le D^+ y_k(t)$ for $t \ge 0$. -/
theorem cum_zero_le_rightDeriv {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ}
    (hy : IsRecurrenceR w hN y) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    w.cum ⟨0, hN⟩ ≤ rightDeriv (y k) t :=
  (mem_range_cum_bounds w hN (hy.rightDeriv_mem_range_cum k ht)).1

/-- Upper bound $D^+ y_k(t) \le q_N$ for $t \ge 0$. -/
theorem rightDeriv_le_cum_last {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ}
    (hy : IsRecurrenceR w hN y) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    rightDeriv (y k) t ≤ w.cum ⟨N - 1, by omega⟩ :=
  (mem_range_cum_bounds w hN (hy.rightDeriv_mem_range_cum k ht)).2

/-- Strict positivity $0 < D^+ y_k(t)$ for $t \ge 0$. -/
theorem rightDeriv_pos {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ}
    (hy : IsRecurrenceR w hN y) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 < rightDeriv (y k) t :=
  (w.cum_pos ⟨0, hN⟩).trans_le (hy.cum_zero_le_rightDeriv k ht)

/-- Lower slope bound $q_1 (t_2 - t_1) \le y_k(t_2) - y_k(t_1)$ for $0 \le t_1 \le t_2$. -/
theorem sub_ge {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ}
    (hy : IsRecurrenceR w hN y) (k : ℕ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    w.cum ⟨0, hN⟩ * (t₂ - t₁) ≤ y k t₂ - y k t₁ :=
  ((hy.isPiecewiseLinearOnIci k).sub_bounds
    (fun _ ht ↦ ⟨hy.cum_zero_le_rightDeriv k ht, hy.rightDeriv_le_cum_last k ht⟩) ht₁ hle).1

/-- Upper Lipschitz bound $y_k(t_2) - y_k(t_1) \le q_N (t_2 - t_1)$ for $0 \le t_1 \le t_2$. -/
theorem sub_le {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ}
    (hy : IsRecurrenceR w hN y) (k : ℕ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    y k t₂ - y k t₁ ≤ w.cum ⟨N - 1, by omega⟩ * (t₂ - t₁) :=
  ((hy.isPiecewiseLinearOnIci k).sub_bounds
    (fun _ ht ↦ ⟨hy.cum_zero_le_rightDeriv k ht, hy.rightDeriv_le_cum_last k ht⟩) ht₁ hle).2

/-- Symmetric lower bi-Lipschitz bound $q_1 |t_2 - t_1| \le |y_k(t_2) - y_k(t_1)|$ on
$[0, \infty)$. -/
theorem abs_sub_ge {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ}
    (hy : IsRecurrenceR w hN y) (k : ℕ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    w.cum ⟨0, hN⟩ * |t₂ - t₁| ≤ |y k t₂ - y k t₁| := by
  rcases le_total t₁ t₂ with hle | hle
  · have h := hy.sub_ge k ht₁ hle
    have hnn : 0 ≤ y k t₂ - y k t₁ :=
      (mul_nonneg (w.cum_pos _).le (sub_nonneg.mpr hle)).trans h
    rwa [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hnn]
  · have h := hy.sub_ge k ht₂ hle
    have hnn : 0 ≤ y k t₁ - y k t₂ :=
      (mul_nonneg (w.cum_pos _).le (sub_nonneg.mpr hle)).trans h
    rw [abs_sub_comm t₂ t₁, abs_sub_comm (y k t₂) (y k t₁),
      abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hnn]
    exact h

/-- Symmetric upper Lipschitz bound $|y_k(t_2) - y_k(t_1)| \le q_N |t_2 - t_1|$ on $[0, \infty)$. -/
theorem abs_sub_le {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ}
    (hy : IsRecurrenceR w hN y) (k : ℕ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |y k t₂ - y k t₁| ≤ w.cum ⟨N - 1, by omega⟩ * |t₂ - t₁| := by
  rcases le_total t₁ t₂ with hle | hle
  · have h := hy.sub_le k ht₁ hle
    have hnn : 0 ≤ y k t₂ - y k t₁ :=
      (mul_nonneg (w.cum_pos _).le (sub_nonneg.mpr hle)).trans (hy.sub_ge k ht₁ hle)
    rwa [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hnn]
  · have h := hy.sub_le k ht₂ hle
    have hnn : 0 ≤ y k t₁ - y k t₂ :=
      (mul_nonneg (w.cum_pos _).le (sub_nonneg.mpr hle)).trans (hy.sub_ge k ht₂ hle)
    rw [abs_sub_comm t₂ t₁, abs_sub_comm (y k t₂) (y k t₁),
      abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hnn]
    exact h

/-- Shifting a sequence satisfying `IsRecurrenceR` by one index preserves `IsRecurrenceR`. -/
theorem shift_one {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ}
    (hy : IsRecurrenceR w hN y) : IsRecurrenceR w hN (fun k ↦ y (k + 1)) := by
  refine ⟨(hy.isCarTrajectory 1).apply_zero, hy.isPiecewiseLinearOnIci 1,
    ⟨hy.monotoneOn_rightDeriv 1, fun _ ht ↦ hy.rightDeriv_mem_range_cum 1 ht⟩,
    fun k hk t ht ↦ ?_⟩
  dsimp only
  rw [Nat.sub_add_cancel hk]
  exact hy.2.2.2 (k + 1) (by omega) t ht

end IsRecurrenceR

/-- Every stationary trajectory `y_inf` defines a constant sequence `fun _ ↦ y_inf` satisfying
`IsRecurrenceR w hN`. -/
theorem IsStationaryTrajectory.isRecurrenceR_const {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) :
    IsRecurrenceR w hN (fun _ ↦ y_inf) := by
  have hs : Monotone fun j : Fin N ↦ trajInv y_inf (w.loc j) :=
    (monotone_trajInv hy.isCarTrajectory).comp w.loc_strictMono.monotone
  refine ⟨hy.isCarTrajectory.apply_zero, hy.isPiecewiseLinearOnIci, ⟨?_, ?_⟩,
    fun _ _ t ht ↦ hy.2.2.2 t ht⟩
  · intro t₁ ht₁ t₂ ht₂ hle
    rw [rightDeriv_congr_Ici (fun _ hu ↦ hy.eq_rampStep hu) ht₁,
      rightDeriv_congr_Ici (fun _ hu ↦ hy.eq_rampStep hu) ht₂]
    exact monotone_rightDeriv_rampStep w hN _ hle
  · intro t ht
    rw [rightDeriv_congr_Ici (fun _ hu ↦ hy.eq_rampStep hu) ht]
    exact rightDeriv_rampStep_mem_range_cum w hN hs ht

end Papers.arxiv_2504_00301

end
