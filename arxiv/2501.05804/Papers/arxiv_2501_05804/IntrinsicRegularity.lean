module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato,
"Hamilton-Jacobi equations involving a Caputo time-fractional derivative",
arXiv:2501.05804 (v1), https://arxiv.org/abs/2501.05804.
Original paper copyright (c) 2025 Daniela Di Donato, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2501.05804/README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2501_05804.IntrinsicHopfLax

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Subquadratic Huber Lagrangian and Time Regularity (`Proposition 2.6(3)` & Remark)

This module completes the `Prop 2.6(1)` subquadratic instantiation and `Proposition 2.6(3)` /
Regularity Remark (`main.tex` lines 311, 316–319) for `intrinsicHopfLax`:

1. **Subquadratic Huber Lagrangian (`huberLag`)**: proves hypotheses `(9)` and `(10)`, global
   action Lipschitzness `huberLag_action_lipschitz`, and `abs_intrinsicHopfLax_huberLag_sub_le`.
2. **Unconditional time regularity for `quadraticLag`**: proves the deterministic fiber and
   value-function increment bounds `0 ≤ u_β(x, s) - u_β(x, t) ≤ sectionOsc f * ((t^β - s^β)/s^β)`,
   giving local `β`-Hölder (`HolderOnWith`), local Lipschitz (`LipschitzOnWith`),
   `AbsolutelyContinuousOnInterval`, `BoundedVariationOn`, and a.e. `DifferentiableAt` on every
   `[a, b] ⊂ (0, ∞)`.
3. **Intrinsically Lipschitz sections**: under `IsIntrinsicallyLipschitzSection π ℓ f`, proves the
   sharp increment bound `(2 * ℓ ^ 2 / (β * Γ β)) * (t / s) ^ β * (t ^ β - s ^ β)`, global
   `β`-Hölder continuity on `(0, ∞)`, `|deriv (u_β x) τ| ≤ (2 * ℓ ^ 2 / Γ β) * τ ^ (β - 1)`,
   and unconditional `RiemannLiouvilleIntegrable (1 - β) 0 (deriv (u_β x)) t`.
4. **Action-Lipschitz Lagrangians**: proves `intrinsicHopfLax_holderOnWith_of_action_lipschitz`
   and instantiates it non-vacuously on `huberLag`.

(Shifted-time `shiftedIntrinsicHopfLax` and its global `β`-Hölder and `RiemannLiouvilleIntegrable`
results are formalized in `ShiftedHopfLax.lean`.)

## Formalization notes

* The global `r`-uniform lower slope bound claimed in `main.tex` lines 389–390 fails on
  `quadraticLag` as `r₁ → 0⁺`, and `β`-Hölder continuity alone does not imply absolute continuity
  nor does `C^∞` smoothness of `f` imply everywhere spatial differentiability of `u_β(·, t)`. See
  `ErrataRegularity.lean` and `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_05804

/-! ### Part 1: Huber subquadratic Lagrangian (`(9)`, `(10)`, and action Lipschitzness) -/

section HuberLagrangian

/-- Huber subquadratic Lagrangian `L(v) = (1 / 2) * ‖v‖ ^ 2` for `‖v‖ ≤ 1` and `‖v‖ - 1 / 2` for
`1 < ‖v‖`, providing a genuine nontrivial Lagrangian satisfying `(9)`, `(10)`, action
Lipschitzness, and subquadratic expectation integrability for `Proposition 2.6(1)` and `(3)`. -/
noncomputable def huberLag {κ : ℕ} (v : EuclideanSpace ℝ (Fin κ)) : ℝ :=
  if ‖v‖ ≤ 1 then (1 / 2 : ℝ) * ‖v‖ ^ 2 else ‖v‖ - 1 / 2

/-- Unfolding identity for `huberLag`. -/
theorem huberLag_def {κ : ℕ} (v : EuclideanSpace ℝ (Fin κ)) :
    huberLag v = if ‖v‖ ≤ 1 then (1 / 2 : ℝ) * ‖v‖ ^ 2 else ‖v‖ - 1 / 2 := by
  rw [huberLag]

/-- Zero evaluation of `huberLag`. -/
@[simp]
theorem huberLag_zero {κ : ℕ} : huberLag (0 : EuclideanSpace ℝ (Fin κ)) = 0 := by
  simp [huberLag]

/-- Nonnegativity of `huberLag`. -/
theorem huberLag_nonneg {κ : ℕ} (v : EuclideanSpace ℝ (Fin κ)) : 0 ≤ huberLag v := by
  rw [huberLag_def]
  split_ifs with h
  · positivity
  · linarith

/-- Continuity of `huberLag`. -/
@[continuity, fun_prop]
theorem continuous_huberLag {κ : ℕ} : Continuous (huberLag (κ := κ)) := by
  unfold huberLag
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_norm continuous_const ?_
  intro v hv
  rw [hv]
  norm_num

/-- Lower bound for `huberLag`. -/
theorem bddBelow_range_huberLag {κ : ℕ} : BddBelow (range (huberLag (κ := κ))) :=
  ⟨0, forall_mem_range.2 huberLag_nonneg⟩

/-- Subquadratic square-root growth bound `√(huberLag v) ≤ √‖v‖`. -/
theorem sqrt_huberLag_le_sqrt_norm {κ : ℕ} (v : EuclideanSpace ℝ (Fin κ)) :
    Real.sqrt (huberLag v) ≤ Real.sqrt ‖v‖ := by
  refine Real.sqrt_le_sqrt ?_
  rw [huberLag_def]
  split_ifs with h
  · nlinarith [norm_nonneg v]
  · linarith

private noncomputable def huberScalar (s : ℝ) : ℝ :=
  if s ≤ 1 then (1 / 2 : ℝ) * s ^ 2 else s - 1 / 2

private theorem huberScalar_mono {a b : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) :
    huberScalar a ≤ huberScalar b := by
  dsimp only [huberScalar]
  split_ifs <;> nlinarith

private theorem huberScalar_sub_le {a b : ℝ} (hab : a ≤ b) :
    huberScalar b - huberScalar a ≤ b - a := by
  dsimp only [huberScalar]
  split_ifs <;> nlinarith [sq_nonneg (1 - a), sq_nonneg (1 - b)]

/-- Verification of hypothesis `(9)` (`\label{equationPorpL}`) for `huberLag` with the same
constant `√2 * intrinsicSectionBound π f`. -/
theorem huberLag_fiber_sub_le {κ : ℕ} {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    {r : ℝ} (hr : 0 < r) (x y z : Y) :
    r * huberLag (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) -
        r * huberLag (r⁻¹ • (f y - closestFiberPoint hsec hπ (f y) z)) ≤
      (Real.sqrt 2 * intrinsicSectionBound π f) *
        Real.sqrt (huberLag (r⁻¹ • (f x - f y))) := by
  let dx := Metric.infDist (f x) (π ⁻¹' {z})
  let dy := Metric.infDist (f y) (π ⁻¹' {z})
  let d0 := ‖f x - f y‖
  let K := intrinsicSectionBound π f
  have hdx_nn : 0 ≤ dx := Metric.infDist_nonneg
  have hdy_nn : 0 ≤ dy := Metric.infDist_nonneg
  have hd0_nn : 0 ≤ d0 := norm_nonneg _
  have hK_nn : 0 ≤ K := intrinsicSectionBound_nonneg
  have hdx_le_K : dx ≤ K := infDist_le_intrinsicSectionBound hsec hf x z
  have htri : dx - dy ≤ d0 := by
    have h := infDist_preimage_le_dist_add_infDist π f x y z
    rw [dist_eq_norm] at h
    dsimp [dx, dy, d0]; linarith
  have hrew : ∀ w : EuclideanSpace ℝ (Fin κ), huberLag (r⁻¹ • w) = huberScalar (‖w‖ / r) := by
    intro w
    rw [huberLag_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div]
    rfl
  rw [hrew, hrew, hrew, norm_sub_closestFiberPoint, norm_sub_closestFiberPoint]
  change r * huberScalar (dx / r) - r * huberScalar (dy / r) ≤
    (Real.sqrt 2 * K) * Real.sqrt (huberScalar (d0 / r))
  rcases le_or_gt dx dy with hxy | hyx
  · have hmono : huberScalar (dx / r) ≤ huberScalar (dy / r) :=
      huberScalar_mono (div_nonneg hdx_nn hr.le) (div_le_div_of_nonneg_right hxy hr.le)
    have hle0 : r * huberScalar (dx / r) - r * huberScalar (dy / r) ≤ 0 := by
      rw [← mul_sub]; exact mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr hmono)
    exact hle0.trans (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK_nn) (Real.sqrt_nonneg _))
  · have hba_lt : dy / r < dx / r := div_lt_div_of_pos_right hyx hr
    have hba_diff : dx / r - dy / r ≤ d0 / r := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right htri hr.le
    by_cases hd01 : d0 / r ≤ 1
    · have hsq_eq : Real.sqrt (huberScalar (d0 / r)) = (1 / Real.sqrt 2) * (d0 / r) := by
        dsimp only [huberScalar]
        simp only [hd01, ↓reduceIte, one_div]
        rw [Real.sqrt_mul (inv_nonneg.mpr zero_le_two), Real.sqrt_inv,
          Real.sqrt_sq (div_nonneg hd0_nn hr.le)]
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      rw [hsq_eq, show (Real.sqrt 2 * K) * ((1 / Real.sqrt 2) * (d0 / r)) = K * (d0 / r) by
        field_simp [hsq2]]
      by_cases ha1 : dx / r ≤ 1
      · have hb1 : dy / r ≤ 1 := hba_lt.le.trans ha1
        have hdiff_s : huberScalar (dx / r) - huberScalar (dy / r) ≤ (dx / r) * (d0 / r) := by
          dsimp only [huberScalar]
          simp only [ha1, hb1, ↓reduceIte]
          have h1 : (1 / 2 : ℝ) * (dx / r) ^ 2 - (1 / 2 : ℝ) * (dy / r) ^ 2 =
              ((dx / r + dy / r) / 2) * (dx / r - dy / r) := by ring
          rw [h1]
          refine mul_le_mul ?_ hba_diff (sub_nonneg.mpr hba_lt.le) (div_nonneg hdx_nn hr.le)
          linarith
        calc
          r * huberScalar (dx / r) - r * huberScalar (dy / r) =
              r * (huberScalar (dx / r) - huberScalar (dy / r)) := by ring
          _ ≤ r * ((dx / r) * (d0 / r)) := mul_le_mul_of_nonneg_left hdiff_s hr.le
          _ = dx * (d0 / r) := by field_simp [hr.ne']
          _ ≤ K * (d0 / r) := mul_le_mul_of_nonneg_right hdx_le_K (div_nonneg hd0_nn hr.le)
      · have hr_lt_K : r ≤ K := by
          have h1 : 1 < dx / r := lt_of_not_ge ha1
          rw [one_lt_div hr] at h1
          exact h1.le.trans hdx_le_K
        have hdiff_s : huberScalar (dx / r) - huberScalar (dy / r) ≤ d0 / r :=
          (huberScalar_sub_le hba_lt.le).trans hba_diff
        calc
          r * huberScalar (dx / r) - r * huberScalar (dy / r) =
              r * (huberScalar (dx / r) - huberScalar (dy / r)) := by ring
          _ ≤ r * (d0 / r) := mul_le_mul_of_nonneg_left hdiff_s hr.le
          _ ≤ K * (d0 / r) := mul_le_mul_of_nonneg_right hr_lt_K (div_nonneg hd0_nn hr.le)
    · have hphi_ge : 1 / 2 ≤ huberScalar (d0 / r) := by
        dsimp only [huberScalar]
        simp only [hd01, ↓reduceIte]
        linarith [lt_of_not_ge hd01]
      have hsqrt_ge : 1 ≤ Real.sqrt 2 * Real.sqrt (huberScalar (d0 / r)) := by
        have hsq := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hphi_ge) (Real.sqrt_nonneg 2)
        rw [← Real.sqrt_mul zero_le_two, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
          Real.sqrt_one] at hsq
        exact hsq
      have hphi_b_nn : 0 ≤ huberScalar (dy / r) := by
        dsimp only [huberScalar]; split_ifs with hb
        · positivity
        · linarith
      have hphi_a_le : huberScalar (dx / r) ≤ dx / r := by
        dsimp only [huberScalar]; split_ifs with ha
        · nlinarith [div_nonneg hdx_nn hr.le]
        · linarith
      calc
        r * huberScalar (dx / r) - r * huberScalar (dy / r) ≤ r * huberScalar (dx / r) := by
          linarith [mul_nonneg hr.le hphi_b_nn]
        _ ≤ r * (dx / r) := mul_le_mul_of_nonneg_left hphi_a_le hr.le
        _ = dx := by field_simp [hr.ne']
        _ ≤ K := hdx_le_K
        _ ≤ K * (Real.sqrt 2 * Real.sqrt (huberScalar (d0 / r))) :=
          le_mul_of_one_le_right hK_nn hsqrt_ge
        _ = (Real.sqrt 2 * K) * Real.sqrt (huberScalar (d0 / r)) := by ring

/-- Verification of hypothesis `(10)` (`\label{equationPorpL.6giugno}`) for `huberLag`. -/
theorem huberLag_antitone_time {κ : ℕ} {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (x z : Y)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    r₂ * huberLag (r₂⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) ≤
      r₁ * huberLag (r₁⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  let d := ‖f x - closestFiberPoint hsec hπ (f x) z‖
  have hrew : ∀ {r : ℝ}, 0 < r →
      r * huberLag (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) =
        if d ≤ r then (1 / 2 : ℝ) * d ^ 2 / r else d - (1 / 2 : ℝ) * r := by
    intro r hr
    rw [huberLag_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div]
    simp only [div_le_one hr]
    split_ifs
    · field_simp [hr.ne']; ring
    · field_simp [hr.ne']; ring
  rw [hrew hr₂, hrew hr₁]
  split_ifs with h2 h1 h1
  · exact div_le_div_of_nonneg_left (by positivity) hr₁ hr₁₂
  · have hlin : (1 / 2 : ℝ) * d ^ 2 / r₂ ≤ (1 / 2 : ℝ) * d := by
      rw [div_le_iff₀ hr₂]; nlinarith
    linarith [not_le.mp h1]
  · linarith
  · linarith

/-- Global `(1 / 2)`-Lipschitz lower bound on the perspective action `r ↦ r * huberLag (r⁻¹ • v)`
for all `v : EuclideanSpace ℝ (Fin κ)` and `0 < r₁ ≤ r₂`:
`-(1 / 2) * (r₂ - r₁) ≤ r₂ * huberLag (r₂⁻¹ • v) - r₁ * huberLag (r₁⁻¹ • v)`. -/
theorem huberLag_action_lipschitz {κ : ℕ} (v : EuclideanSpace ℝ (Fin κ))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    -(1 / 2 : ℝ) * (r₂ - r₁) ≤ r₂ * huberLag (r₂⁻¹ • v) - r₁ * huberLag (r₁⁻¹ • v) := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  let d : ℝ := ‖v‖
  have hrew : ∀ {r : ℝ}, 0 < r →
      r * huberLag (r⁻¹ • v) = if d ≤ r then d ^ 2 / (2 * r) else d - (1 / 2 : ℝ) * r := by
    intro r hr
    rw [huberLag_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div]
    simp only [div_le_one hr]
    split_ifs
    · dsimp only [d]; field_simp [hr.ne']
    · dsimp only [d]; field_simp [hr.ne']
  rw [hrew hr₂, hrew hr₁]
  split_ifs with h2 h1 h1
  · have hsub : d ^ 2 / (2 * r₂) - d ^ 2 / (2 * r₁) =
        -(d ^ 2 / (2 * r₁ * r₂)) * (r₂ - r₁) := by
      field_simp [hr₁.ne', hr₂.ne']; ring
    have hcoeff : d ^ 2 / (2 * r₁ * r₂) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      have hd2 : d ^ 2 ≤ r₁ * r₂ := by nlinarith [norm_nonneg v]
      linarith
    rw [hsub]
    have hmul := mul_le_mul_of_nonneg_right (neg_le_neg hcoeff) (sub_nonneg.mpr hr₁₂)
    linarith
  · have hd2 : 0 ≤ (d - r₂) ^ 2 / (2 * r₂) := div_nonneg (sq_nonneg _) (by positivity)
    have heq : d ^ 2 / (2 * r₂) - (d - (1 / 2 : ℝ) * r₁) =
        (d - r₂) ^ 2 / (2 * r₂) - (1 / 2 : ℝ) * (r₂ - r₁) := by
      field_simp [hr₂.ne']; ring
    linarith
  · exact absurd (h1.trans hr₁₂) h2
  · linarith

/-- Non-vacuous instantiation of `abs_intrinsicHopfLax_sub_le_of_subquadratic` on `huberLag`. -/
theorem abs_intrinsicHopfLax_huberLag_sub_le {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x y : Y) :
    |intrinsicHopfLax hsec hπ huberLag β t x - intrinsicHopfLax hsec hπ huberLag β t y| ≤
      ∫ ω, (Real.sqrt 2 * intrinsicSectionBound π f) *
        max (Real.sqrt (huberLag ((inverseStableSubordinator t ω)⁻¹ • (f x - f y))))
          (Real.sqrt (huberLag ((inverseStableSubordinator t ω)⁻¹ • (f y - f x))))
        ∂(stableSubPathLaw (2 * β)) :=
  abs_intrinsicHopfLax_sub_le_of_subquadratic (A := 1) (B := 0) hsec hπ hf continuous_huberLag
    huberLag_nonneg (mul_nonneg (Real.sqrt_nonneg _) intrinsicSectionBound_nonneg)
    (fun v ↦ by simpa using sqrt_huberLag_le_sqrt_norm v)
    (fun {r} hr ↦ huberLag_fiber_sub_le hsec hπ hf hr) hβ0 hβ1 ht x y

end HuberLagrangian

/-! ### Part 2: Unconditional time regularity (`Proposition 2.6(3)` and Regularity Remark) -/

section TimeRegularity

/-- Difference of sub-unit real powers: for `0 ≤ β ≤ 1` and `0 ≤ s ≤ t`,
`t ^ β - s ^ β ≤ (t - s) ^ β`. -/
theorem rpow_sub_rpow_le {β s t : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hs : 0 ≤ s) (hst : s ≤ t) :
    t ^ β - s ^ β ≤ (t - s) ^ β := by
  have h1 : ((t - s) + s) ^ β ≤ (t - s) ^ β + s ^ β :=
    Real.rpow_add_le_add_rpow (sub_nonneg.mpr hst) hs hβ0 hβ1
  simpa [sub_add_cancel] using sub_le_iff_le_add.mpr h1

/-- Concave slope bound for sub-unit real powers: for `0 < β ≤ 1` and `0 < s ≤ t`,
`t ^ β - s ^ β ≤ β * s ^ (β - 1) * (t - s)`. -/
theorem rpow_sub_rpow_le_mul_sub {β s t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hs : 0 < s)
    (hst : s ≤ t) :
    t ^ β - s ^ β ≤ β * s ^ (β - 1) * (t - s) := by
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simp
  · have hcont : ContinuousOn (fun τ : ℝ ↦ τ ^ β) (Icc s t) :=
      continuousOn_id.rpow_const fun τ hτ ↦ Or.inl (lt_of_lt_of_le hs hτ.1).ne'
    have hderiv : ∀ τ ∈ Ioo s t, HasDerivAt (fun x : ℝ ↦ x ^ β) (β * τ ^ (β - 1)) τ :=
      fun τ hτ ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans hs hτ.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ β)
      (fun τ : ℝ ↦ β * τ ^ (β - 1)) hst_lt hcont hderiv
    have hcs : c ^ (β - 1) ≤ s ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos hs hc.1.le (sub_nonpos.mpr hβ1)
    have hdiff_pos : 0 < t - s := sub_pos.mpr hst_lt
    have hslope_le : (t ^ β - s ^ β) / (t - s) ≤ β * s ^ (β - 1) := by
      rw [← hslope]
      exact mul_le_mul_of_nonneg_left hcs hβ0.le
    exact (div_le_iff₀ hdiff_pos).mp hslope_le

/-- Helper converting one-sided power-increment bounds into `HolderOnWith`. -/
theorem holderOnWith_of_abs_sub_le {S : Set ℝ} {F : ℝ → ℝ} {C β : ℝ}
    (hC : 0 ≤ C) (hβ0 : 0 ≤ β)
    (hle : ∀ {s t : ℝ}, s ∈ S → t ∈ S → s ≤ t → |F t - F s| ≤ C * (t - s) ^ β) :
    HolderOnWith (Real.toNNReal C) (Real.toNNReal β) F S := by
  intro s hs t ht
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  have hbound : |F s - F t| ≤ C * |s - t| ^ β := by
    rcases le_total s t with hst | hts
    · have h := hle hs ht hst
      rwa [abs_sub_comm (F s) (F t), abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]
    · have h := hle ht hs hts
      rwa [abs_of_nonneg (sub_nonneg.mpr hts)]
  have hcoeC : ((Real.toNNReal C : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hC]
  rw [hcoeC, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (NNReal.coe_nonneg _),
    Real.coe_toNNReal _ hβ0, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal hbound

private theorem lipschitzOnWith_of_abs_sub_le {S : Set ℝ} {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hle : ∀ {s t : ℝ}, s ∈ S → t ∈ S → s ≤ t → |F t - F s| ≤ K * (t - s)) :
    LipschitzOnWith (Real.toNNReal K) F S := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
  rcases le_total s t with hst | hts
  · have h := hle hs ht hst
    rwa [abs_sub_comm (F s) (F t), abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]
  · have h := hle ht hs hts
    rwa [abs_of_nonneg (sub_nonneg.mpr hts)]

/-- Integrability of `u ↦ fiberHopfLax ... quadraticLag (r₀ + r₁ * u ^ (-β)) x * 𝒟_β(u)`
on `Ioi 0` whenever `0 ≤ r₀`, `0 ≤ r₁`, and `0 < r₀ + r₁`. -/
theorem integrableOn_fiberHopfLax_quadraticLag_rpow_add {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) (β : ℝ) {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (hpos : 0 < r₀ + r₁) (x : Y) :
    IntegrableOn (fun u : ℝ ↦
      fiberHopfLax hsec hπ quadraticLag (r₀ + r₁ * u ^ (-β)) x * stableSubDensity (2 * β) 1 u)
      (Ioi 0) volume := by
  have : Nonempty Y := ⟨x⟩
  obtain ⟨mg, hmg⟩ := (isCompact_range (Continuous.sectionMaxCoord hf)).bddBelow
  have hmeas_sd := measurable_stableSubDensity (2 * β) 1
  have hm1 : Measurable (fun u : ℝ ↦ r₀ + r₁ * u ^ (-β)) :=
    measurable_const.add (measurable_const.mul (measurable_id.pow_const (-β)))
  have hmeas_ind : AEStronglyMeasurable (fun u : ℝ ↦
      fiberHopfLax hsec hπ quadraticLag (r₀ + r₁ * u ^ (-β)) x *
        stableSubDensity (2 * β) 1 u) (volume.restrict (Ioi 0)) := by
    have hm_phi := (measurable_indicator_Ioi_fiberHopfLax hsec hπ hf continuous_quadraticLag
      bddBelow_range_quadraticLag x).comp hm1
    refine (hm_phi.mul hmeas_sd).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u ^ (-β) := Real.rpow_pos_of_pos (mem_Ioi.mp hu) _
    have hr0 : 0 < r₀ + r₁ * u ^ (-β) := by
      rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
      · have hr₁_pos : 0 < r₁ := by linarith
        simpa using mul_pos hr₁_pos hu_pos
      · exact add_pos_of_pos_of_nonneg hr₀_pos (mul_nonneg hr₁ hu_pos.le)
    dsimp only [Function.comp_apply, Pi.mul_apply]
    rw [Set.indicator_of_mem hr0]
  let M : ℝ := |sectionMaxCoord f x| + |mg|
  refine ((integrableOn_stableSubDensity (2 * β) 1).const_mul M).mono' hmeas_ind ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hr0 : 0 ≤ r₀ + r₁ * u ^ (-β) :=
    add_nonneg hr₀ (mul_nonneg hr₁ (Real.rpow_nonneg (mem_Ioi.mp hu).le _))
  have hup := fiberHopfLax_le_self hsec hπ hf bddBelow_range_quadraticLag hr0 x
  simp only [quadraticLag_def, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add] at hup
  have hlo := le_fiberHopfLax_of_lowerBound hsec hπ (mL := 0) (mg := mg)
    quadraticLag_nonneg (fun z ↦ hmg (mem_range_self z)) hr0 x
  rw [mul_zero, zero_add] at hlo
  have hsd : 0 ≤ stableSubDensity (2 * β) 1 u := stableSubDensity_nonneg (2 * β) 1 u
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsd]
  have habs : |fiberHopfLax hsec hπ quadraticLag (r₀ + r₁ * u ^ (-β)) x| ≤ M := by
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le mg, abs_nonneg (sectionMaxCoord f x)],
      by linarith [le_abs_self (sectionMaxCoord f x), abs_nonneg mg]⟩
  exact mul_le_mul_of_nonneg_right habs hsd

/-- Sharp fiber-level time increment bound for `fiberHopfLax` with `quadraticLag`:
for compact `Y`, continuous `π, f`, and `0 < r₁ ≤ r₂`,
`0 ≤ Φ(r₁, x) - Φ(r₂, x) ≤ sectionOsc f * ((r₂ - r₁) / r₁)`. -/
theorem fiberHopfLax_quadraticLag_time_sub_le {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (x : Y) :
    0 ≤ fiberHopfLax hsec hπ quadraticLag r₁ x -
        fiberHopfLax hsec hπ quadraticLag r₂ x ∧
      fiberHopfLax hsec hπ quadraticLag r₁ x -
          fiberHopfLax hsec hπ quadraticLag r₂ x ≤
        sectionOsc f * ((r₂ - r₁) / r₁) := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  have : Nonempty Y := ⟨x⟩
  have hanti : fiberHopfLax hsec hπ quadraticLag r₂ x ≤
      fiberHopfLax hsec hπ quadraticLag r₁ x :=
    le_fiberHopfLax hsec hπ fun z ↦ by
      have hle := fiberHopfLax_le hsec hπ hf bddBelow_range_quadraticLag hr₂.le x z
      have hq := quadraticLag_antitone_time hsec hπ x z hr₁ hr₁₂
      linarith
  refine ⟨sub_nonneg.mpr hanti, ?_⟩
  refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
  let q : ℝ := (r₂ - r₁) / r₁
  have hq_nn : 0 ≤ q := div_nonneg (sub_nonneg.mpr hr₁₂) hr₁.le
  let ε : ℝ := ε' / (1 + q)
  have hε : 0 < ε := div_pos hε' (by linarith)
  have hlt : (⨅ z : Y, r₂ * quadraticLag (r₂⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) +
      sectionMaxCoord f z) < fiberHopfLax hsec hπ quadraticLag r₂ x + ε := by
    rw [← fiberHopfLax_def]; exact lt_add_of_pos_right _ hε
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt (range_nonempty _) hlt
  let d : ℝ := ‖f x - closestFiberPoint hsec hπ (f x) z‖
  have hz_rew : d ^ 2 / (2 * r₂) + sectionMaxCoord f z <
      fiberHopfLax hsec hπ quadraticLag r₂ x + ε := by
    have hterm : r₂ * quadraticLag (r₂⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) +
        sectionMaxCoord f z = d ^ 2 / (2 * r₂) + sectionMaxCoord f z := by
      rw [quadraticLag_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₂)]
      dsimp only [d]; field_simp [hr₂.ne']
    rwa [← hterm]
  have hself : fiberHopfLax hsec hπ quadraticLag r₂ x ≤ sectionMaxCoord f x := by
    simpa [quadraticLag_def] using
      fiberHopfLax_le_self hsec hπ hf bddBelow_range_quadraticLag hr₂.le x
  have hd_bnd : d ^ 2 / (2 * r₂) < sectionOsc f + ε := by
    have hosc := sectionMaxCoord_sub_le_sectionOsc hf x z
    linarith
  have hle_r1 : fiberHopfLax hsec hπ quadraticLag r₁ x ≤
      d ^ 2 / (2 * r₁) + sectionMaxCoord f z := by
    have hterm : r₁ * quadraticLag (r₁⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) +
        sectionMaxCoord f z = d ^ 2 / (2 * r₁) + sectionMaxCoord f z := by
      rw [quadraticLag_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₁)]
      dsimp only [d]; field_simp [hr₁.ne']
    rw [← hterm]
    exact fiberHopfLax_le hsec hπ hf bddBelow_range_quadraticLag hr₁.le x z
  have hdiff_id : d ^ 2 / (2 * r₁) - d ^ 2 / (2 * r₂) = (d ^ 2 / (2 * r₂)) * q := by
    dsimp only [q]; field_simp [hr₁.ne', hr₂.ne']
  have hprod : (d ^ 2 / (2 * r₂)) * q ≤ (sectionOsc f + ε) * q :=
    mul_le_mul_of_nonneg_right hd_bnd.le hq_nn
  have heps : (sectionOsc f + ε) * q + ε = sectionOsc f * q + ε' := by
    dsimp only [ε]; field_simp [(by linarith : 1 + q ≠ 0)]; ring
  linarith

/-- Sharp fiber-level time increment bound for `fiberHopfLax` with `quadraticLag` when `f` is
intrinsically `ℓ`-Lipschitz:
`Φ(r₁, x) - Φ(r₂, x) ≤ 2 * ℓ ^ 2 * (r₂ / r₁) * (r₂ - r₁)`. -/
theorem fiberHopfLax_quadraticLag_time_sub_le_of_lipschitz {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} {ℓ : ℝ}
    (hf_lip : IsIntrinsicallyLipschitzSection π ℓ f) (hπ : Continuous π) (hf : Continuous f)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (x : Y) :
    fiberHopfLax hf_lip.isSectionOf hπ quadraticLag r₁ x -
        fiberHopfLax hf_lip.isSectionOf hπ quadraticLag r₂ x ≤
      2 * ℓ ^ 2 * (r₂ / r₁) * (r₂ - r₁) := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  have hsec := hf_lip.isSectionOf
  have : Nonempty Y := ⟨x⟩
  refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
  let q : ℝ := (r₂ - r₁) / r₁
  have hq_nn : 0 ≤ q := div_nonneg (sub_nonneg.mpr hr₁₂) hr₁.le
  let ε : ℝ := ε' / (1 + 2 * q)
  have hε : 0 < ε := div_pos hε' (by linarith)
  have hlt : (⨅ z : Y, r₂ * quadraticLag (r₂⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) +
      sectionMaxCoord f z) < fiberHopfLax hsec hπ quadraticLag r₂ x + ε := by
    rw [← fiberHopfLax_def]; exact lt_add_of_pos_right _ hε
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt (range_nonempty _) hlt
  let d : ℝ := ‖f x - closestFiberPoint hsec hπ (f x) z‖
  have hterm2 : r₂ * quadraticLag (r₂⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) +
      sectionMaxCoord f z = d ^ 2 / (2 * r₂) + sectionMaxCoord f z := by
    rw [quadraticLag_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₂)]
    dsimp only [d]; field_simp [hr₂.ne']
  have hz_rew : d ^ 2 / (2 * r₂) + sectionMaxCoord f z <
      fiberHopfLax hsec hπ quadraticLag r₂ x + ε := by
    rwa [← hterm2]
  have hself : fiberHopfLax hsec hπ quadraticLag r₂ x ≤ sectionMaxCoord f x := by
    simpa [quadraticLag_def] using
      fiberHopfLax_le_self hsec hπ hf bddBelow_range_quadraticLag hr₂.le x
  have hgz : sectionMaxCoord f x - sectionMaxCoord f z ≤ ℓ * d := by
    have h1 := hf_lip.neg_mul_infDist_le_sectionMaxCoord_sub x z
    rw [← norm_sub_closestFiberPoint hsec hπ (f x) z] at h1
    dsimp only [d]
    linarith
  have hsq_young : ℓ * d ≤ d ^ 2 / (4 * r₂) + ℓ ^ 2 * r₂ := by
    have h4r : 0 < 4 * r₂ := by positivity
    rw [← sub_nonneg]
    have heq : d ^ 2 / (4 * r₂) + ℓ ^ 2 * r₂ - ℓ * d =
        (d - 2 * ℓ * r₂) ^ 2 / (4 * r₂) := by
      field_simp [hr₂.ne']; ring
    rw [heq]
    exact div_nonneg (sq_nonneg _) h4r.le
  have hd_bnd : d ^ 2 / (2 * r₂) ≤ 2 * ℓ ^ 2 * r₂ + 2 * ε := by
    have h4 : d ^ 2 / (4 * r₂) < ℓ ^ 2 * r₂ + ε := by
      have h24 : d ^ 2 / (2 * r₂) = 2 * (d ^ 2 / (4 * r₂)) := by
        field_simp [hr₂.ne']; ring
      linarith
    have h24 : d ^ 2 / (2 * r₂) = 2 * (d ^ 2 / (4 * r₂)) := by
      field_simp [hr₂.ne']; ring
    linarith
  have hle_r1 : fiberHopfLax hsec hπ quadraticLag r₁ x ≤
      d ^ 2 / (2 * r₁) + sectionMaxCoord f z := by
    have hterm : r₁ * quadraticLag (r₁⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) +
        sectionMaxCoord f z = d ^ 2 / (2 * r₁) + sectionMaxCoord f z := by
      rw [quadraticLag_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₁)]
      dsimp only [d]; field_simp [hr₁.ne']
    rw [← hterm]
    exact fiberHopfLax_le hsec hπ hf bddBelow_range_quadraticLag hr₁.le x z
  have hdiff_id : d ^ 2 / (2 * r₁) - d ^ 2 / (2 * r₂) = (d ^ 2 / (2 * r₂)) * q := by
    dsimp only [q]; field_simp [hr₁.ne', hr₂.ne']
  have hprod : (d ^ 2 / (2 * r₂)) * q ≤ (2 * ℓ ^ 2 * r₂ + 2 * ε) * q :=
    mul_le_mul_of_nonneg_right hd_bnd hq_nn
  have hcoef : (2 * ℓ ^ 2 * r₂) * q = 2 * ℓ ^ 2 * (r₂ / r₁) * (r₂ - r₁) := by
    dsimp only [q]; ring
  have heps : (2 * ℓ ^ 2 * r₂ + 2 * ε) * q + ε =
      2 * ℓ ^ 2 * (r₂ / r₁) * (r₂ - r₁) + ε' := by
    rw [add_mul, hcoef]
    dsimp only [ε]
    field_simp [(by linarith : 1 + 2 * q ≠ 0)]
    ring
  linarith

/-- Unconditional time increment bound for `intrinsicHopfLax` with `quadraticLag`:
for compact `Y`, continuous `π, f`, `0 < β < 1`, and `0 < s ≤ t`,
`0 ≤ u_β(x, s) - u_β(x, t) ≤ sectionOsc f * ((t ^ β - s ^ β) / s ^ β)`. -/
theorem intrinsicHopfLax_quadraticLag_time_sub_le {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β s t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 0 < s) (hst : s ≤ t)
    (x : Y) :
    0 ≤ intrinsicHopfLax hsec hπ quadraticLag β s x -
        intrinsicHopfLax hsec hπ quadraticLag β t x ∧
      intrinsicHopfLax hsec hπ quadraticLag β s x -
          intrinsicHopfLax hsec hπ quadraticLag β t x ≤
        sectionOsc f * ((t ^ β - s ^ β) / s ^ β) := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hα0 : 0 < 2 * β := by linarith
  have hα2 : 2 * β < 2 := by linarith
  have hanti : intrinsicHopfLax hsec hπ quadraticLag β t x ≤
      intrinsicHopfLax hsec hπ quadraticLag β s x :=
    intrinsicHopfLax_antitoneOn hsec hπ hf continuous_quadraticLag bddBelow_range_quadraticLag
      (quadraticLag_antitone_time hsec hπ) hβ0 hβ1 x hs ht hst
  refine ⟨sub_nonneg.mpr hanti, ?_⟩
  have hint_su := (integrableOn_fiberHopfLax_quadraticLag_rpow_add hsec hπ hf β le_rfl
    (Real.rpow_pos_of_pos hs β).le (by simp [Real.rpow_pos_of_pos hs β]) x)
  have hint_tu := (integrableOn_fiberHopfLax_quadraticLag_rpow_add hsec hπ hf β le_rfl
    (Real.rpow_pos_of_pos ht β).le (by simp [Real.rpow_pos_of_pos ht β]) x)
  simp only [zero_add] at hint_su hint_tu
  rw [intrinsicHopfLax_eq_integral_stableSubDensity hsec hπ hf continuous_quadraticLag
      bddBelow_range_quadraticLag hβ0 hβ1 hs x,
    intrinsicHopfLax_eq_integral_stableSubDensity hsec hπ hf continuous_quadraticLag
      bddBelow_range_quadraticLag hβ0 hβ1 ht x,
    ← integral_sub hint_su hint_tu]
  let c : ℝ := sectionOsc f * ((t ^ β - s ^ β) / s ^ β)
  calc
    ∫ u in Ioi (0 : ℝ),
        (fiberHopfLax hsec hπ quadraticLag (s ^ β * u ^ (-β)) x * stableSubDensity (2 * β) 1 u -
          fiberHopfLax hsec hπ quadraticLag (t ^ β * u ^ (-β)) x *
            stableSubDensity (2 * β) 1 u) ≤
        ∫ u in Ioi (0 : ℝ), c * stableSubDensity (2 * β) 1 u := by
      refine setIntegral_mono_on (hint_su.sub hint_tu)
        ((integrableOn_stableSubDensity (2 * β) 1).const_mul c) measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := mem_Ioi.mp hu
      have huβ : 0 < u ^ (-β) := Real.rpow_pos_of_pos hu_pos _
      have hr₁ : 0 < s ^ β * u ^ (-β) := mul_pos (Real.rpow_pos_of_pos hs _) huβ
      have hr₁₂ : s ^ β * u ^ (-β) ≤ t ^ β * u ^ (-β) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.le hst hβ0.le) huβ.le
      have hfib := (fiberHopfLax_quadraticLag_time_sub_le hsec hπ hf hr₁ hr₁₂ x).2
      have hrat : (t ^ β * u ^ (-β) - s ^ β * u ^ (-β)) / (s ^ β * u ^ (-β)) =
          (t ^ β - s ^ β) / s ^ β := by
        field_simp [huβ.ne', (Real.rpow_pos_of_pos hs β).ne']
      rw [hrat] at hfib
      have hsd : 0 ≤ stableSubDensity (2 * β) 1 u := stableSubDensity_nonneg (2 * β) 1 u
      calc
        fiberHopfLax hsec hπ quadraticLag (s ^ β * u ^ (-β)) x * stableSubDensity (2 * β) 1 u -
            fiberHopfLax hsec hπ quadraticLag (t ^ β * u ^ (-β)) x *
              stableSubDensity (2 * β) 1 u =
            (fiberHopfLax hsec hπ quadraticLag (s ^ β * u ^ (-β)) x -
              fiberHopfLax hsec hπ quadraticLag (t ^ β * u ^ (-β)) x) *
              stableSubDensity (2 * β) 1 u := by ring
        _ ≤ c * stableSubDensity (2 * β) 1 u := mul_le_mul_of_nonneg_right hfib hsd
    _ = c * ∫ u in Ioi (0 : ℝ), stableSubDensity (2 * β) 1 u := integral_const_mul _ _
    _ = c := by rw [setIntegral_stableSubDensity_Ioi hα0 hα2 one_pos, mul_one]

/-- **Proposition 2.6(3)** (unconditional local `β`-Hölder continuity for `quadraticLag`):
on `[h', ∞)` for every `h' > 0`, `t ↦ u_β(x, t)` is `β`-Hölder continuous with constant
`sectionOsc f / h' ^ β`. -/
theorem intrinsicHopfLax_quadraticLag_holderOnWith_Ici {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β h' : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hh' : 0 < h') (x : Y) :
    HolderOnWith (Real.toNNReal (sectionOsc f / h' ^ β)) (Real.toNNReal β)
      (fun t : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β t x) (Ici h') := by
  have hC : 0 ≤ sectionOsc f / h' ^ β :=
    div_nonneg (sectionOsc_nonneg hf) (Real.rpow_nonneg hh'.le _)
  refine holderOnWith_of_abs_sub_le hC hβ0.le fun {s t} hs ht hst ↦ ?_
  have hs_pos : 0 < s := lt_of_lt_of_le hh' hs
  obtain ⟨hnn, hle⟩ := intrinsicHopfLax_quadraticLag_time_sub_le hsec hπ hf hβ0 hβ1 hs_pos hst x
  rw [abs_sub_comm, abs_of_nonneg hnn]
  have hdiff : t ^ β - s ^ β ≤ (t - s) ^ β := rpow_sub_rpow_le hβ0.le hβ1.le hs_pos.le hst
  have hs_inv : (s ^ β)⁻¹ ≤ (h' ^ β)⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos hh' _) (Real.rpow_le_rpow hh'.le hs hβ0.le)
  calc
    intrinsicHopfLax hsec hπ quadraticLag β s x -
        intrinsicHopfLax hsec hπ quadraticLag β t x ≤
        sectionOsc f * ((t ^ β - s ^ β) / s ^ β) := hle
    _ = sectionOsc f * (t ^ β - s ^ β) * (s ^ β)⁻¹ := by ring
    _ ≤ sectionOsc f * (t - s) ^ β * (h' ^ β)⁻¹ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hdiff (sectionOsc_nonneg hf)) hs_inv
          (inv_nonneg.mpr (Real.rpow_nonneg hs_pos.le _))
          (mul_nonneg (sectionOsc_nonneg hf) (Real.rpow_nonneg (sub_nonneg.mpr hst) _))
    _ = (sectionOsc f / h' ^ β) * (t - s) ^ β := by ring

/-- **Regularity Remark** (local Lipschitz continuity on `[h', ∞)` for `quadraticLag` and any
continuous section `f`): for every `h' > 0`, `t ↦ u_β(x, t)` is Lipschitz on `Ici h'` with
constant `sectionOsc f * β / h'`. -/
theorem intrinsicHopfLax_quadraticLag_lipschitzOnWith_Ici {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β h' : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hh' : 0 < h') (x : Y) :
    LipschitzOnWith (Real.toNNReal (sectionOsc f * β / h'))
      (fun t : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β t x) (Ici h') := by
  have hK : 0 ≤ sectionOsc f * β / h' :=
    div_nonneg (mul_nonneg (sectionOsc_nonneg hf) hβ0.le) hh'.le
  refine lipschitzOnWith_of_abs_sub_le hK fun {s t} hs ht hst ↦ ?_
  have hs_pos : 0 < s := lt_of_lt_of_le hh' hs
  obtain ⟨hnn, hle⟩ := intrinsicHopfLax_quadraticLag_time_sub_le hsec hπ hf hβ0 hβ1 hs_pos hst x
  rw [abs_sub_comm, abs_of_nonneg hnn]
  have hmvt := rpow_sub_rpow_le_mul_sub hβ0 hβ1.le hs_pos hst
  have hrat : (t ^ β - s ^ β) / s ^ β ≤ (β / h') * (t - s) := by
    have h1 : (t ^ β - s ^ β) / s ^ β ≤ (β * s ^ (β - 1) * (t - s)) / s ^ β :=
      div_le_div_of_nonneg_right hmvt (Real.rpow_nonneg hs_pos.le _)
    have heq : (β * s ^ (β - 1) * (t - s)) / s ^ β = (β / s) * (t - s) := by
      rw [Real.rpow_sub hs_pos, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hs_pos β).ne', hs_pos.ne']
    have hdiv : β / s ≤ β / h' := div_le_div_of_nonneg_left hβ0.le hh' hs
    exact h1.trans (heq ▸ mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hst))
  calc
    intrinsicHopfLax hsec hπ quadraticLag β s x -
        intrinsicHopfLax hsec hπ quadraticLag β t x ≤
        sectionOsc f * ((t ^ β - s ^ β) / s ^ β) := hle
    _ ≤ sectionOsc f * ((β / h') * (t - s)) :=
        mul_le_mul_of_nonneg_left hrat (sectionOsc_nonneg hf)
    _ = (sectionOsc f * β / h') * (t - s) := by ring

/-- **Regularity Remark** (`AC_loc(0, ∞)`): for `0 < a ≤ b`, `t ↦ u_β(x, t)` is absolutely
continuous on `[a, b]` (`AbsolutelyContinuousOnInterval`), of bounded variation on `[a, b]`,
and differentiable almost everywhere on `[a, b]`. -/
theorem intrinsicHopfLax_quadraticLag_absolutelyContinuousOnInterval {κ : ℕ} [NeZero κ]
    {Y : Type*} [TopologicalSpace Y] [T1Space Y] [CompactSpace Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f) {β a b : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (hab : a ≤ b) (x : Y) :
    AbsolutelyContinuousOnInterval (fun t : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β t x) a b ∧
      BoundedVariationOn (fun t : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β t x) (Icc a b) := by
  have hlip := intrinsicHopfLax_quadraticLag_lipschitzOnWith_Ici hsec hπ hf hβ0 hβ1 ha x
  have hsub : uIcc a b ⊆ Ici a := by
    rw [uIcc_of_le hab]
    exact Icc_subset_Ici_self
  have hac : AbsolutelyContinuousOnInterval
      (fun t : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β t x) a b :=
    (hlip.mono hsub).absolutelyContinuousOnInterval
  refine ⟨hac, ?_⟩
  simpa [uIcc_of_le hab] using hac.boundedVariationOn

/-- **Regularity Remark** (`a.e.` time differentiability on `(0, ∞)`): for `0 < β < 1` and
`0 < a ≤ b`, `t ↦ u_β(x, t)` is differentiable almost everywhere on `[a, b]`. -/
theorem intrinsicHopfLax_quadraticLag_ae_differentiableAt {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β a b : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (hab : a ≤ b)
    (x : Y) :
    ∀ᵐ t : ℝ, t ∈ Icc a b →
      DifferentiableAt ℝ (fun τ : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β τ x) t := by
  have hac := (intrinsicHopfLax_quadraticLag_absolutelyContinuousOnInterval
    hsec hπ hf hβ0 hβ1 ha hab x).1
  simpa [uIcc_of_le hab] using hac.ae_differentiableAt

/-- Sharp time increment bound for `intrinsicHopfLax` with `quadraticLag` when `f` is intrinsically
`ℓ`-Lipschitz:
`u_β(x, s) - u_β(x, t) ≤ (2 * ℓ ^ 2 / (β * Γ β)) * (t / s) ^ β * (t ^ β - s ^ β)`. -/
theorem intrinsicHopfLax_quadraticLag_time_sub_le_of_lipschitz {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} {ℓ : ℝ}
    (hf_lip : IsIntrinsicallyLipschitzSection π ℓ f) (hπ : Continuous π) (hf : Continuous f)
    {β s t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 0 < s) (hst : s ≤ t) (x : Y) :
    intrinsicHopfLax hf_lip.isSectionOf hπ quadraticLag β s x -
        intrinsicHopfLax hf_lip.isSectionOf hπ quadraticLag β t x ≤
      (2 * ℓ ^ 2 / (β * Real.Gamma β)) * (t / s) ^ β * (t ^ β - s ^ β) := by
  have hsec := hf_lip.isSectionOf
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hα0 : 0 < 2 * β := by linarith
  have hα2 : 2 * β < 2 := by linarith
  have hint_su := integrableOn_fiberHopfLax_quadraticLag_rpow_add hsec hπ hf β le_rfl
    (Real.rpow_pos_of_pos hs β).le (by simp [Real.rpow_pos_of_pos hs β]) x
  have hint_tu := integrableOn_fiberHopfLax_quadraticLag_rpow_add hsec hπ hf β le_rfl
    (Real.rpow_pos_of_pos ht β).le (by simp [Real.rpow_pos_of_pos ht β]) x
  simp only [zero_add] at hint_su hint_tu
  rw [intrinsicHopfLax_eq_integral_stableSubDensity hsec hπ hf continuous_quadraticLag
      bddBelow_range_quadraticLag hβ0 hβ1 hs x,
    intrinsicHopfLax_eq_integral_stableSubDensity hsec hπ hf continuous_quadraticLag
      bddBelow_range_quadraticLag hβ0 hβ1 ht x,
    ← integral_sub hint_su hint_tu]
  let A : ℝ := 2 * ℓ ^ 2 * (t / s) ^ β * (t ^ β - s ^ β)
  have hint_neg : IntegrableOn (fun u : ℝ ↦ u ^ (-β) * stableSubDensity (2 * β) 1 u)
      (Ioi 0) volume :=
    integrableOn_rpow_neg_mul_stableSubDensity hα0 hα2 one_pos hβ0
  have hneg_val : (∫ u in Ioi (0 : ℝ), u ^ (-β) * stableSubDensity (2 * β) 1 u) =
      1 / (β * Real.Gamma β) := by
    rw [integral_rpow_neg_mul_stableSubDensity_one hβ0 hβ1 hβ0, div_self hβ0.ne', Real.Gamma_one]
  calc
    ∫ u in Ioi (0 : ℝ),
        (fiberHopfLax hsec hπ quadraticLag (s ^ β * u ^ (-β)) x * stableSubDensity (2 * β) 1 u -
          fiberHopfLax hsec hπ quadraticLag (t ^ β * u ^ (-β)) x *
            stableSubDensity (2 * β) 1 u) ≤
        ∫ u in Ioi (0 : ℝ), A * (u ^ (-β) * stableSubDensity (2 * β) 1 u) := by
      refine setIntegral_mono_on (hint_su.sub hint_tu) (hint_neg.const_mul A) measurableSet_Ioi
        fun u hu ↦ ?_
      have hu_pos : 0 < u := mem_Ioi.mp hu
      have huβ : 0 < u ^ (-β) := Real.rpow_pos_of_pos hu_pos _
      have hr₁ : 0 < s ^ β * u ^ (-β) := mul_pos (Real.rpow_pos_of_pos hs _) huβ
      have hr₁₂ : s ^ β * u ^ (-β) ≤ t ^ β * u ^ (-β) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.le hst hβ0.le) huβ.le
      have hfib := fiberHopfLax_quadraticLag_time_sub_le_of_lipschitz hf_lip hπ hf hr₁ hr₁₂ x
      have hrat : (t ^ β * u ^ (-β)) / (s ^ β * u ^ (-β)) = (t / s) ^ β := by
        rw [Real.div_rpow ht.le hs.le]
        field_simp [huβ.ne', (Real.rpow_pos_of_pos hs β).ne']
      have hsub : t ^ β * u ^ (-β) - s ^ β * u ^ (-β) = (t ^ β - s ^ β) * u ^ (-β) := by ring
      rw [hrat, hsub] at hfib
      have hsd : 0 ≤ stableSubDensity (2 * β) 1 u := stableSubDensity_nonneg (2 * β) 1 u
      calc
        fiberHopfLax hsec hπ quadraticLag (s ^ β * u ^ (-β)) x * stableSubDensity (2 * β) 1 u -
            fiberHopfLax hsec hπ quadraticLag (t ^ β * u ^ (-β)) x *
              stableSubDensity (2 * β) 1 u =
            (fiberHopfLax hsec hπ quadraticLag (s ^ β * u ^ (-β)) x -
              fiberHopfLax hsec hπ quadraticLag (t ^ β * u ^ (-β)) x) *
              stableSubDensity (2 * β) 1 u := by ring
        _ ≤ (A * u ^ (-β)) * stableSubDensity (2 * β) 1 u := by
            refine mul_le_mul_of_nonneg_right ?_ hsd
            linarith [show 2 * ℓ ^ 2 * (t / s) ^ β * ((t ^ β - s ^ β) * u ^ (-β)) =
              A * u ^ (-β) by dsimp [A]; ring]
        _ = A * (u ^ (-β) * stableSubDensity (2 * β) 1 u) := by ring
    _ = A * ∫ u in Ioi (0 : ℝ), u ^ (-β) * stableSubDensity (2 * β) 1 u := integral_const_mul _ _
    _ = (2 * ℓ ^ 2 / (β * Real.Gamma β)) * (t / s) ^ β * (t ^ β - s ^ β) := by
        rw [hneg_val]; dsimp only [A]; ring

/-- **Proposition 2.6(3)** (global `β`-Hölder continuity on `(0, ∞)` under
`IsIntrinsicallyLipschitzSection`): combining the small-step Lipschitz bound on `s ≤ t ≤ 2 * s`
with `Proposition 2.6(2)` on `2 * s < t`, `u_β(x, ·)` is globally `β`-Hölder on `Ioi 0`. -/
theorem intrinsicHopfLax_quadraticLag_holderOnWith_Ioi {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} {ℓ : ℝ}
    (hf_lip : IsIntrinsicallyLipschitzSection π ℓ f) (hπ : Continuous π) (hf : Continuous f)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : Y) :
    HolderOnWith (Real.toNNReal (max (2 * ℓ ^ 2 * 2 ^ β / (β * Real.Gamma β))
      ((ℓ ^ 2 / 2) * inverseStableMomentConst 1 β * (1 + 2 ^ β)))) (Real.toNNReal β)
      (fun t : ℝ ↦ intrinsicHopfLax hf_lip.isSectionOf hπ quadraticLag β t x) (Ioi 0) := by
  let C₁ : ℝ := 2 * ℓ ^ 2 * 2 ^ β / (β * Real.Gamma β)
  let C₂ : ℝ := (ℓ ^ 2 / 2) * inverseStableMomentConst 1 β * (1 + 2 ^ β)
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := mul_nonneg (mul_nonneg (by positivity)
    (inverseStableMomentConst_nonneg zero_le_one hβ0.le)) (by positivity)
  refine holderOnWith_of_abs_sub_le (le_max_of_le_left hC₁) hβ0.le fun {s t} hs ht hst ↦ ?_
  have hs_pos : 0 < s := mem_Ioi.mp hs
  have ht_pos : 0 < t := mem_Ioi.mp ht
  have hnn := (intrinsicHopfLax_quadraticLag_time_sub_le hf_lip.isSectionOf hπ hf
    hβ0 hβ1 hs_pos hst x).1
  rw [abs_sub_comm, abs_of_nonneg hnn]
  rcases le_or_gt t (2 * s) with ht2s | ht2s
  · have hstep := intrinsicHopfLax_quadraticLag_time_sub_le_of_lipschitz hf_lip hπ hf
      hβ0 hβ1 hs_pos hst x
    have hts2 : (t / s) ^ β ≤ 2 ^ β :=
      Real.rpow_le_rpow (div_nonneg ht_pos.le hs_pos.le) ((div_le_iff₀ hs_pos).mpr ht2s) hβ0.le
    have hdiff : t ^ β - s ^ β ≤ (t - s) ^ β := rpow_sub_rpow_le hβ0.le hβ1.le hs_pos.le hst
    have hbd : (2 * ℓ ^ 2 / (β * Real.Gamma β)) * (t / s) ^ β * (t ^ β - s ^ β) ≤
        C₁ * (t - s) ^ β := by
      calc
        (2 * ℓ ^ 2 / (β * Real.Gamma β)) * (t / s) ^ β * (t ^ β - s ^ β) ≤
            (2 * ℓ ^ 2 / (β * Real.Gamma β)) * 2 ^ β * (t - s) ^ β := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hts2 (by positivity)) hdiff
            (sub_nonneg.mpr (Real.rpow_le_rpow hs_pos.le hst hβ0.le)) (by positivity)
        _ = C₁ * (t - s) ^ β := by dsimp [C₁]; ring
    exact (hstep.trans hbd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (sub_nonneg.mpr hst) _))
  · have hH : ∀ v : EuclideanSpace ℝ (Fin κ), ℓ * ‖v‖ - quadraticLag v ≤ ℓ ^ 2 / 2 := by
      intro v
      rw [quadraticLag_def]
      nlinarith [sq_nonneg (‖v‖ - ℓ)]
    have hq0 : |quadraticLag (0 : EuclideanSpace ℝ (Fin κ))| = 0 := by
      simp [quadraticLag_def]
    have hmax : max |quadraticLag (0 : EuclideanSpace ℝ (Fin κ))| (ℓ ^ 2 / 2) = ℓ ^ 2 / 2 := by
      rw [hq0]; exact max_eq_right (by positivity)
    have hs_bd := abs_intrinsicHopfLax_sub_sectionMaxCoord_le hf_lip hπ hf continuous_quadraticLag
      bddBelow_range_quadraticLag hH hβ0 hβ1 hs_pos x
    have ht_bd := abs_intrinsicHopfLax_sub_sectionMaxCoord_le hf_lip hπ hf continuous_quadraticLag
      bddBelow_range_quadraticLag hH hβ0 hβ1 ht_pos x
    rw [hmax] at hs_bd ht_bd
    have htri : intrinsicHopfLax hf_lip.isSectionOf hπ quadraticLag β s x -
        intrinsicHopfLax hf_lip.isSectionOf hπ quadraticLag β t x ≤
        (ℓ ^ 2 / 2) * inverseStableMomentConst 1 β * (s ^ β + t ^ β) := by
      have h1 := (abs_le.mp hs_bd).2
      have h2 := (abs_le.mp ht_bd).1
      linarith
    have hs_le : s ^ β ≤ (t - s) ^ β :=
      Real.rpow_le_rpow hs_pos.le (by linarith) hβ0.le
    have ht_le : t ^ β ≤ (2 * (t - s)) ^ β :=
      Real.rpow_le_rpow ht_pos.le (by linarith) hβ0.le
    have h2ts : (2 * (t - s)) ^ β = 2 ^ β * (t - s) ^ β :=
      Real.mul_rpow zero_le_two (sub_nonneg.mpr hst)
    have hpow_sum : s ^ β + t ^ β ≤ (1 + 2 ^ β) * (t - s) ^ β := by
      linarith
    have hC_nn : 0 ≤ (ℓ ^ 2 / 2) * inverseStableMomentConst 1 β :=
      mul_nonneg (by positivity) (inverseStableMomentConst_nonneg zero_le_one hβ0.le)
    have hbd : (ℓ ^ 2 / 2) * inverseStableMomentConst 1 β * (s ^ β + t ^ β) ≤
        C₂ * (t - s) ^ β := by
      calc
        (ℓ ^ 2 / 2) * inverseStableMomentConst 1 β * (s ^ β + t ^ β) ≤
            (ℓ ^ 2 / 2) * inverseStableMomentConst 1 β * ((1 + 2 ^ β) * (t - s) ^ β) :=
          mul_le_mul_of_nonneg_left hpow_sum hC_nn
        _ = C₂ * (t - s) ^ β := by dsimp [C₂]; ring
    exact (htri.trans hbd).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (sub_nonneg.mpr hst) _))

/-- Pointwise time-derivative bound (`O(τ ^ (β - 1))`) for `intrinsicHopfLax` with `quadraticLag`
under `IsIntrinsicallyLipschitzSection`: for **every** `τ > 0` (at differentiability points via the
right slope limit, and by `deriv = 0` elsewhere),
`|deriv (u_β x) τ| ≤ (2 * ℓ ^ 2 / Real.Gamma β) * τ ^ (β - 1)`. -/
theorem abs_deriv_intrinsicHopfLax_quadraticLag_le {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} {ℓ : ℝ}
    (hf_lip : IsIntrinsicallyLipschitzSection π ℓ f) (hπ : Continuous π) (hf : Continuous f)
    {β τ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ) (x : Y) :
    |deriv (fun s : ℝ ↦ intrinsicHopfLax hf_lip.isSectionOf hπ quadraticLag β s x) τ| ≤
      (2 * ℓ ^ 2 / Real.Gamma β) * τ ^ (β - 1) := by
  let F : ℝ → ℝ := fun s ↦ intrinsicHopfLax hf_lip.isSectionOf hπ quadraticLag β s x
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hrhs_nn : 0 ≤ (2 * ℓ ^ 2 / Real.Gamma β) * τ ^ (β - 1) := by positivity
  by_cases hd : DifferentiableAt ℝ F τ
  · have htend_slope : Tendsto (fun h : ℝ ↦ h⁻¹ * (F (τ + h) - F τ)) (𝓝[>] (0 : ℝ))
        (𝓝 (deriv F τ)) := by
      simpa [smul_eq_mul] using hd.hasDerivAt.tendsto_slope_zero_right
    have hnonpos : ∀ h ∈ Ioi (0 : ℝ), h⁻¹ * (F (τ + h) - F τ) ≤ 0 := by
      intro h hh
      have hh_pos : 0 < h := mem_Ioi.mp hh
      have hnn := (intrinsicHopfLax_quadraticLag_time_sub_le hf_lip.isSectionOf hπ hf hβ0 hβ1
        hτ (by linarith : τ ≤ τ + h) x).1
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh_pos.le) (by linarith)
    have hderiv_nonpos : deriv F τ ≤ 0 :=
      le_of_tendsto htend_slope (eventually_nhdsWithin_of_forall hnonpos)
    have hlo_slope : ∀ h ∈ Ioi (0 : ℝ),
        -((2 * ℓ ^ 2 / Real.Gamma β) * ((τ + h) / τ) ^ β * τ ^ (β - 1)) ≤
          h⁻¹ * (F (τ + h) - F τ) := by
      intro h hh
      have hh_pos : 0 < h := mem_Ioi.mp hh
      have hstep := intrinsicHopfLax_quadraticLag_time_sub_le_of_lipschitz hf_lip hπ hf
        hβ0 hβ1 hτ (by linarith : τ ≤ τ + h) x
      have hmvt := rpow_sub_rpow_le_mul_sub hβ0 hβ1.le hτ (by linarith : τ ≤ τ + h)
      have hsub : (τ + h) ^ β - τ ^ β ≤ β * τ ^ (β - 1) * h := by
        simpa [add_sub_cancel_left] using hmvt
      have hdiff : F τ - F (τ + h) ≤
          ((2 * ℓ ^ 2 / Real.Gamma β) * ((τ + h) / τ) ^ β * τ ^ (β - 1)) * h := by
        calc
          F τ - F (τ + h) ≤
              (2 * ℓ ^ 2 / (β * Real.Gamma β)) * ((τ + h) / τ) ^ β * ((τ + h) ^ β - τ ^ β) :=
            hstep
          _ ≤ (2 * ℓ ^ 2 / (β * Real.Gamma β)) * ((τ + h) / τ) ^ β * (β * τ ^ (β - 1) * h) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
          _ = ((2 * ℓ ^ 2 / Real.Gamma β) * ((τ + h) / τ) ^ β * τ ^ (β - 1)) * h := by
            field_simp [hβ0.ne', hGβ.ne']
      have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hdiff) (inv_nonneg.mpr hh_pos.le)
      rw [← div_eq_inv_mul, neg_div, mul_div_cancel_right₀ _ hh_pos.ne'] at hmul
      linarith
    have htend_lo : Tendsto (fun h : ℝ ↦
        -((2 * ℓ ^ 2 / Real.Gamma β) * ((τ + h) / τ) ^ β * τ ^ (β - 1))) (𝓝[>] (0 : ℝ))
        (𝓝 (-((2 * ℓ ^ 2 / Real.Gamma β) * τ ^ (β - 1)))) := by
      have h0 : Tendsto (fun h : ℝ ↦ ((τ + h) / τ) ^ β) (𝓝 (0 : ℝ)) (𝓝 (((τ + 0) / τ) ^ β)) :=
        ((continuous_const.add continuous_id).div_const τ).continuousAt.tendsto.rpow_const
          (Or.inl (by simp [hτ.ne']))
      simp only [add_zero, div_self hτ.ne', Real.one_rpow] at h0
      have hmul_lim : Tendsto
          (fun h : ℝ ↦ (2 * ℓ ^ 2 / Real.Gamma β) * ((τ + h) / τ) ^ β * τ ^ (β - 1))
          (𝓝[>] (0 : ℝ)) (𝓝 ((2 * ℓ ^ 2 / Real.Gamma β) * 1 * τ ^ (β - 1))) :=
        (tendsto_const_nhds.mul (h0.mono_left nhdsWithin_le_nhds)).mul_const _
      simpa only [mul_one] using hmul_lim.neg
    have hderiv_lo : -((2 * ℓ ^ 2 / Real.Gamma β) * τ ^ (β - 1)) ≤ deriv F τ :=
      le_of_tendsto_of_tendsto htend_lo htend_slope (eventually_nhdsWithin_of_forall hlo_slope)
    exact abs_le.mpr ⟨hderiv_lo, hderiv_nonpos.trans hrhs_nn⟩
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]
    exact hrhs_nn

/-- **Regularity Remark** (unconditional `RiemannLiouvilleIntegrable` for `Caputo` derivative):
whenever `f` is a continuous intrinsically `ℓ`-Lipschitz section of `π` on compact `Y`,
`deriv (u_β x)` is unconditionally `RiemannLiouvilleIntegrable (1 - β) 0` at every `t > 0`. -/
theorem riemannLiouvilleIntegrable_deriv_intrinsicHopfLax_quadraticLag {κ : ℕ} [NeZero κ]
    {Y : Type*} [TopologicalSpace Y] [T1Space Y] [CompactSpace Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)} {ℓ : ℝ}
    (hf_lip : IsIntrinsicallyLipschitzSection π ℓ f) (hπ : Continuous π) (hf : Continuous f)
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x : Y) :
    RiemannLiouvilleIntegrable (1 - β) 0
      (deriv fun τ : ℝ ↦ intrinsicHopfLax hf_lip.isSectionOf hπ quadraticLag β τ x) t := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hG1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1β
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  let F : ℝ → ℝ := fun τ ↦ intrinsicHopfLax hf_lip.isSectionOf hπ quadraticLag β τ x
  have hm_deriv : AEStronglyMeasurable
      (fun τ : ℝ ↦ ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • deriv F τ)
      (volume.restrict (Ioo 0 t)) := by
    have hm1 : Measurable (fun τ : ℝ ↦ (t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) :=
      ((measurable_const.sub measurable_id).pow_const _).div_const _
    exact (hm1.mul (measurable_deriv F)).aestronglyMeasurable
  have hint_rpow : RiemannLiouvilleIntegrable (1 - β) 0 (fun τ : ℝ ↦ τ ^ (β - 1)) t := by
    rw [riemannLiouvilleIntegrable_iff]
    have hval :
        (∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • τ ^ (β - 1)) =
          Real.Gamma β := by
      have hrl := riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) h1β (by linarith : -1 < β - 1) ht
      rw [riemannLiouvilleIntegral_def] at hrl
      simpa [show 1 - β + (β - 1) + 1 = 1 by ring, show 1 - β + (β - 1) = 0 by ring] using hrl
    have hne : (∫ τ in Ioo (0 : ℝ) t,
        ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • τ ^ (β - 1)) ≠ 0 := by
      rw [hval]; exact hGβ.ne'
    by_contra hnot
    exact hne (integral_undef hnot)
  have hint_dom := hint_rpow.smul (2 * ℓ ^ 2 / Real.Gamma β)
  rw [riemannLiouvilleIntegrable_iff] at hint_dom ⊢
  refine hint_dom.mono' hm_deriv ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hle := abs_deriv_intrinsicHopfLax_quadraticLag_le hf_lip hπ hf hβ0 hβ1 hτ.1 x
  have hker_nn : 0 ≤ (t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β) :=
    div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _) hG1β.le
  rw [smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hker_nn]
  calc
    ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * |deriv F τ| ≤
        ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) *
          ((2 * ℓ ^ 2 / Real.Gamma β) * τ ^ (β - 1)) := mul_le_mul_of_nonneg_left hle hker_nn
    _ = ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) *
          ((2 * ℓ ^ 2 / Real.Gamma β) • τ ^ (β - 1)) := by rw [smul_eq_mul]

/-- General `HolderOnWith` time regularity (**Proposition 2.6(3)**) on `(0, ∞)` when
`r ↦ r L(r⁻¹ v)` is both antitone and globally `c`-Lipschitz from below (`huberLag` satisfies this
with `c = 1 / 2`, whereas `quadraticLag` does not and uses the local/Lipschitz estimates above). -/
theorem intrinsicHopfLax_holderOnWith_of_action_lipschitz {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L))
    (hL_anti : ∀ x z : Y, ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
      r₂ * L (r₂⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) ≤
        r₁ * L (r₁⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)))
    {c : ℝ} (hc_nn : 0 ≤ c)
    (hc_bound : ∀ v : EuclideanSpace ℝ (Fin κ), ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
      -c * (r₂ - r₁) ≤ r₂ * L (r₂⁻¹ • v) - r₁ * L (r₁⁻¹ • v))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : Y) :
    HolderOnWith (Real.toNNReal (c * inverseStableMomentConst 1 β)) (Real.toNNReal β)
      (fun t : ℝ ↦ intrinsicHopfLax hsec hπ L β t x) (Ioi 0) := by
  have : Nonempty Y := ⟨x⟩
  have hconst_nn : 0 ≤ c * inverseStableMomentConst 1 β :=
    mul_nonneg hc_nn (inverseStableMomentConst_nonneg zero_le_one hβ0.le)
  refine holderOnWith_of_abs_sub_le hconst_nn hβ0.le fun {s t} hs ht hst ↦ ?_
  have hs_pos : 0 < s := mem_Ioi.mp hs
  have ht_pos : 0 < t := mem_Ioi.mp ht
  have hanti : intrinsicHopfLax hsec hπ L β t x ≤ intrinsicHopfLax hsec hπ L β s x :=
    intrinsicHopfLax_antitoneOn hsec hπ hf hL_cont hL_bdd hL_anti hβ0 hβ1 x hs ht hst
  have hint_t := integrable_fiberHopfLax_comp_inverseStableSubordinator
    hsec hπ hf hL_cont hL_bdd hβ0 hβ1 ht_pos x
  have hint_s := integrable_fiberHopfLax_comp_inverseStableSubordinator
    hsec hπ hf hL_cont hL_bdd hβ0 hβ1 hs_pos x
  have hlo : -c * (inverseStableMomentConst 1 β * (t - s) ^ β) ≤
      intrinsicHopfLax hsec hπ L β t x - intrinsicHopfLax hsec hπ L β s x := by
    have ht_exp : ∫ ω, inverseStableSubordinator t ω ∂(stableSubPathLaw (2 * β)) =
        inverseStableMomentConst 1 β * t ^ β := by
      simpa using expectation_rpow_inverseStableSubordinator hβ0 hβ1 ht_pos one_pos
    have hs_exp : ∫ ω, inverseStableSubordinator s ω ∂(stableSubPathLaw (2 * β)) =
        inverseStableMomentConst 1 β * s ^ β := by
      simpa using expectation_rpow_inverseStableSubordinator hβ0 hβ1 hs_pos one_pos
    have hE_diff_exp :
        (∫ ω, (inverseStableSubordinator t ω - inverseStableSubordinator s ω)
          ∂(stableSubPathLaw (2 * β))) ≤ inverseStableMomentConst 1 β * (t - s) ^ β := by
      rw [integral_sub (integrable_inverseStableSubordinator hβ0 hβ1 ht_pos)
        (integrable_inverseStableSubordinator hβ0 hβ1 hs_pos), ht_exp, hs_exp, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (rpow_sub_rpow_le hβ0.le hβ1.le hs_pos.le hst)
        (inverseStableMomentConst_nonneg zero_le_one hβ0.le)
    have hpt_diff : ∀ᵐ ω ∂(stableSubPathLaw (2 * β)),
        -c * (inverseStableSubordinator t ω - inverseStableSubordinator s ω) ≤
          fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) x -
            fiberHopfLax hsec hπ L (inverseStableSubordinator s ω) x := by
      filter_upwards [tendsto_subordinatorEval_nat_atTop_ae hβ0 hβ1,
        ae_pos_inverseStableSubordinator hβ0 hβ1 hs_pos] with ω hω_top hωs
      have hne : {τ : ℝ | 0 < τ ∧ t < (subordinatorEval (Real.toNNReal τ) ω : ℝ)}.Nonempty := by
        obtain ⟨M, hM⟩ := eventually_atTop.mp (hω_top.eventually_gt_atTop t)
        refine ⟨max M 1, by positivity, ?_⟩
        have hmono : (subordinatorEval (M : ℝ≥0) ω : ℝ) ≤
            (subordinatorEval (Real.toNNReal (max (M : ℝ) 1)) ω : ℝ) := by
          refine NNReal.coe_le_coe.mpr (subordinatorEval_monotone ω ?_)
          rw [Real.le_toNNReal_iff_coe_le (by positivity)]
          exact le_max_left _ _
        exact lt_of_lt_of_le (hM M le_rfl) hmono
      have hE_le : inverseStableSubordinator s ω ≤ inverseStableSubordinator t ω :=
        inverseStableSubordinator_mono_of_nonempty hst hne
      rw [le_sub_iff_add_le']
      refine le_fiberHopfLax hsec hπ fun z ↦ ?_
      have h1 := fiberHopfLax_le hsec hπ hf hL_bdd hωs.le x z
      have h2 := hc_bound (f x - closestFiberPoint hsec hπ (f x) z) hωs hE_le
      linarith
    have hint_ts := (integrable_inverseStableSubordinator hβ0 hβ1 ht_pos).sub
      (integrable_inverseStableSubordinator hβ0 hβ1 hs_pos)
    have hmono_int := integral_mono_ae (hint_ts.const_mul (-c)) (hint_t.sub hint_s) hpt_diff
    simp only [Pi.sub_apply] at hmono_int
    rw [integral_const_mul, integral_sub hint_t hint_s, ← intrinsicHopfLax_def,
      ← intrinsicHopfLax_def] at hmono_int
    have h_c_mul : -c * (inverseStableMomentConst 1 β * (t - s) ^ β) ≤
        -c * ∫ ω, (inverseStableSubordinator t ω - inverseStableSubordinator s ω)
          ∂(stableSubPathLaw (2 * β)) :=
      mul_le_mul_of_nonpos_left hE_diff_exp (neg_nonpos.mpr hc_nn)
    exact h_c_mul.trans hmono_int
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  have hrhs_nn : 0 ≤ c * inverseStableMomentConst 1 β * (t - s) ^ β :=
    mul_nonneg hconst_nn (Real.rpow_nonneg (sub_nonneg.mpr hst) _)
  linarith

/-- Non-vacuous instantiation of `intrinsicHopfLax_holderOnWith_of_action_lipschitz` on
`huberLag` (`c = 1 / 2`). -/
theorem intrinsicHopfLax_huberLag_holderOnWith {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : Y) :
    HolderOnWith (Real.toNNReal ((1 / 2 : ℝ) * inverseStableMomentConst 1 β)) (Real.toNNReal β)
      (fun t : ℝ ↦ intrinsicHopfLax hsec hπ huberLag β t x) (Ioi 0) :=
  intrinsicHopfLax_holderOnWith_of_action_lipschitz hsec hπ hf continuous_huberLag
    bddBelow_range_huberLag (huberLag_antitone_time hsec hπ) (by norm_num)
    (fun v {r₁ r₂} hr₁ hr₁₂ ↦ huberLag_action_lipschitz v hr₁ hr₁₂) hβ0 hβ1 x

end TimeRegularity

end Papers.arxiv_2501_05804
