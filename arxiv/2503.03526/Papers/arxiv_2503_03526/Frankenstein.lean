module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Varner, Vivak Patel, "A Novel
   First-order Method with Event-driven Objective Evaluations", arXiv:2503.03526 (v1),
   https://arxiv.org/abs/2503.03526v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2503_03526.Formulation

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-!
# Frankenstein Building-Block Functions and Concatenated Objective

Construction and analytic verification of Frankenstein's building-block function
`frankenstein m d δ` and the concatenated smooth objective `concatObjective φ d` matching
prescribed derivative values `-d j` along a strictly increasing unbounded sequence `φ : ℕ → ℝ`.

## Main declarations

- **Building-block definition**: `frankenstein`, `frankenstein_def`, `frankenstein_apply`,
  `frankensteinPiecewise`, `frankensteinPiecewise_def`, `frankensteinPiecewise_apply`,
  `frankenstein_eq_frankensteinPiecewise`.
- **Building-block properties**:
  `continuous_frankenstein`, `differentiable_frankenstein`, `continuous_deriv_frankenstein`,
  `locallyLipschitz_deriv_frankenstein`, `hasDerivAt_frankenstein_zero`,
  `hasDerivWithinAt_frankenstein_zero`, `hasDerivAt_frankenstein_end`,
  `hasDerivWithinAt_frankenstein_end`, `iteratedDeriv_frankenstein_zero`,
  `iteratedDerivWithin_frankenstein_zero`, `iteratedDeriv_frankenstein_end`,
  `iteratedDerivWithin_frankenstein_end`, `frankenstein_zero`, `frankenstein_end_ge`,
  `frankenstein_ge_neg_div_eight`, `lemma_component_function_properties`.
- **Concatenated objective**:
  `subdivCount`, `subdivCount_def`, `subdivCount_pos`, `subdivStep`, `subdivStep_def`,
  `subLeftSlope`, `subRightSlope`, `subOffset`, `nodeVal`, `subNode`, `leftCapOffset`,
  `intervalIndex`, `subintervalIndex`, `concatObjective`, `concatObjective_def`,
  `concatObjective_apply`, `differentiable_concatObjective`,
  `locallyLipschitz_deriv_concatObjective`, `isLocallyLipSmooth_concatObjective`,
  `deriv_concatObjective_at_node`, `gradient_concatObjective_at_node`,
  `hasGradientAt_concatObjective_at_node`, `concatObjective_ge_neg_div_eight`,
  `concatObjective_at_node_ge`, `lemma_existence_of_objective`.

## Source correspondence

Read against `sections/counter.tex` (`arXiv:2503.03526v1`):
`\label{eq:component-functions}`, and
`\label{lemma-existence-of-objective}`.

## Formalization Notes

None.
-/

public section

open Filter Set Metric
open scoped ContDiff Gradient Topology

namespace Papers.arxiv_2503_03526

/-! ### 1. Frankenstein building-block function -/

section FrankensteinDef

private noncomputable def scaleA (d : ℝ) : ℝ := max |d| 1
private noncomputable def scaleB (δ : ℝ) : ℝ := max |δ| 1
private lemma scaleA_pos (d : ℝ) : 0 < scaleA d := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
private lemma scaleB_pos (δ : ℝ) : 0 < scaleB δ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)

private noncomputable def frankMid (m d θ : ℝ) : ℝ :=
  11 * m / 32 - 3 * m * d / (32 * scaleA d) + (5 * m / 16) * Real.exp 1 *
    (expNegInvGlue (16 / 5 * (θ / m - 1 / 2)) - expNegInvGlue (16 / 5 * (1 / 2 - θ / m)))

/-- Smooth component transition function on `ℝ`, extended linearly on `(-∞, m / (16 * a))` and
`[(16 * b - 1) * m / (16 * b), ∞)` with `a = max |d| 1` and `b = max |δ| 1`, and defined via
`expNegInvGlue` on `[3 * m / 16, 13 * m / 16)`. -/
noncomputable def frankenstein (m d δ : ℝ) (θ : ℝ) : ℝ :=
  if θ < m / (16 * max |d| 1) then -d * θ
  else if θ < m / (8 * max |d| 1) then
    (8 * d * max |d| 1 / m) * (θ - m / (8 * max |d| 1)) ^ 2 - 3 * m * d / (32 * max |d| 1)
  else if θ ≤ m / 8 then -3 * m * d / (32 * max |d| 1)
  else if θ < 3 * m / 16 then (8 / m) * (θ - m / 8) ^ 2 - 3 * m * d / (32 * max |d| 1)
  else if θ < 13 * m / 16 then
    11 * m / 32 - 3 * m * d / (32 * max |d| 1) + (5 * m / 16) * Real.exp 1 *
      (expNegInvGlue (16 / 5 * (θ / m - 1 / 2)) - expNegInvGlue (16 / 5 * (1 / 2 - θ / m)))
  else if θ < 14 * m / 16 then
    -(8 / m) * (θ - 7 * m / 8) ^ 2 + 22 * m / 32 - 3 * m * d / (32 * max |d| 1)
  else if θ ≤ (16 * max |δ| 1 - 2) * m / (16 * max |δ| 1) then
    22 * m / 32 - 3 * m * d / (32 * max |d| 1)
  else if θ < (16 * max |δ| 1 - 1) * m / (16 * max |δ| 1) then
    -(8 * δ * max |δ| 1 / m) * (θ - (16 * max |δ| 1 - 2) * m / (16 * max |δ| 1)) ^ 2 +
      22 * m / 32 - 3 * m * d / (32 * max |d| 1)
  else
    -δ * θ + (32 * max |δ| 1 - 3) * δ * m / (32 * max |δ| 1) +
      22 * m / 32 - 3 * m * d / (32 * max |d| 1)

theorem frankenstein_def (m d δ : ℝ) :
    frankenstein m d δ = fun θ ↦
      if θ < m / (16 * max |d| 1) then -d * θ
      else if θ < m / (8 * max |d| 1) then
        (8 * d * max |d| 1 / m) * (θ - m / (8 * max |d| 1)) ^ 2 - 3 * m * d / (32 * max |d| 1)
      else if θ ≤ m / 8 then -3 * m * d / (32 * max |d| 1)
      else if θ < 3 * m / 16 then (8 / m) * (θ - m / 8) ^ 2 - 3 * m * d / (32 * max |d| 1)
      else if θ < 13 * m / 16 then
        11 * m / 32 - 3 * m * d / (32 * max |d| 1) + (5 * m / 16) * Real.exp 1 *
          (expNegInvGlue (16 / 5 * (θ / m - 1 / 2)) - expNegInvGlue (16 / 5 * (1 / 2 - θ / m)))
      else if θ < 14 * m / 16 then
        -(8 / m) * (θ - 7 * m / 8) ^ 2 + 22 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else if θ ≤ (16 * max |δ| 1 - 2) * m / (16 * max |δ| 1) then
        22 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else if θ < (16 * max |δ| 1 - 1) * m / (16 * max |δ| 1) then
        -(8 * δ * max |δ| 1 / m) * (θ - (16 * max |δ| 1 - 2) * m / (16 * max |δ| 1)) ^ 2 +
          22 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else
        -δ * θ + (32 * max |δ| 1 - 3) * δ * m / (32 * max |δ| 1) +
          22 * m / 32 - 3 * m * d / (32 * max |d| 1) := by
  delta frankenstein; rfl

@[simp, grind =]
theorem frankenstein_apply (m d δ θ : ℝ) :
    frankenstein m d δ θ =
      if θ < m / (16 * max |d| 1) then -d * θ
      else if θ < m / (8 * max |d| 1) then
        (8 * d * max |d| 1 / m) * (θ - m / (8 * max |d| 1)) ^ 2 - 3 * m * d / (32 * max |d| 1)
      else if θ ≤ m / 8 then -3 * m * d / (32 * max |d| 1)
      else if θ < 3 * m / 16 then (8 / m) * (θ - m / 8) ^ 2 - 3 * m * d / (32 * max |d| 1)
      else if θ < 13 * m / 16 then
        11 * m / 32 - 3 * m * d / (32 * max |d| 1) + (5 * m / 16) * Real.exp 1 *
          (expNegInvGlue (16 / 5 * (θ / m - 1 / 2)) - expNegInvGlue (16 / 5 * (1 / 2 - θ / m)))
      else if θ < 14 * m / 16 then
        -(8 / m) * (θ - 7 * m / 8) ^ 2 + 22 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else if θ ≤ (16 * max |δ| 1 - 2) * m / (16 * max |δ| 1) then
        22 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else if θ < (16 * max |δ| 1 - 1) * m / (16 * max |δ| 1) then
        -(8 * δ * max |δ| 1 / m) * (θ - (16 * max |δ| 1 - 2) * m / (16 * max |δ| 1)) ^ 2 +
          22 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else
        -δ * θ + (32 * max |δ| 1 - 3) * δ * m / (32 * max |δ| 1) +
          22 * m / 32 - 3 * m * d / (32 * max |d| 1) := by
  rw [frankenstein_def]

/-- Eleven-branch piecewise presentation of the component transition function with explicit
exponentials on `[3 * m / 16, m / 2)` and `(m / 2, 13 * m / 16)`. -/
noncomputable def frankensteinPiecewise (m d δ : ℝ) (θ : ℝ) : ℝ :=
  if θ < m / (16 * max |d| 1) then -d * θ
  else if θ < m / (8 * max |d| 1) then
    (8 * d * max |d| 1 / m) * (θ - m / (8 * max |d| 1)) ^ 2 - 3 * m * d / (32 * max |d| 1)
  else if θ ≤ m / 8 then -3 * m * d / (32 * max |d| 1)
  else if θ < 3 * m / 16 then (8 / m) * (θ - m / 8) ^ 2 - 3 * m * d / (32 * max |d| 1)
  else if θ < m / 2 then
    (-5 * m / 16) * Real.exp ((5 / 16) / (θ / m - 1 / 2) + 1) +
      11 * m / 32 - 3 * m * d / (32 * max |d| 1)
  else if θ = m / 2 then 11 * m / 32 - 3 * m * d / (32 * max |d| 1)
  else if θ < 13 * m / 16 then
    (5 * m / 16) * Real.exp ((-5 / 16) / (θ / m - 1 / 2) + 1) +
      11 * m / 32 - 3 * m * d / (32 * max |d| 1)
  else if θ < 14 * m / 16 then
    -(8 / m) * (θ - 7 * m / 8) ^ 2 + 22 * m / 32 - 3 * m * d / (32 * max |d| 1)
  else if θ ≤ (16 * max |δ| 1 - 2) * m / (16 * max |δ| 1) then
    22 * m / 32 - 3 * m * d / (32 * max |d| 1)
  else if θ < (16 * max |δ| 1 - 1) * m / (16 * max |δ| 1) then
    -(8 * δ * max |δ| 1 / m) * (θ - (16 * max |δ| 1 - 2) * m / (16 * max |δ| 1)) ^ 2 +
      22 * m / 32 - 3 * m * d / (32 * max |d| 1)
  else
    -δ * θ + (32 * max |δ| 1 - 3) * δ * m / (32 * max |δ| 1) +
      22 * m / 32 - 3 * m * d / (32 * max |d| 1)

theorem frankensteinPiecewise_def (m d δ : ℝ) :
    frankensteinPiecewise m d δ = fun θ ↦
      if θ < m / (16 * max |d| 1) then -d * θ
      else if θ < m / (8 * max |d| 1) then
        (8 * d * max |d| 1 / m) * (θ - m / (8 * max |d| 1)) ^ 2 - 3 * m * d / (32 * max |d| 1)
      else if θ ≤ m / 8 then -3 * m * d / (32 * max |d| 1)
      else if θ < 3 * m / 16 then (8 / m) * (θ - m / 8) ^ 2 - 3 * m * d / (32 * max |d| 1)
      else if θ < m / 2 then
        (-5 * m / 16) * Real.exp ((5 / 16) / (θ / m - 1 / 2) + 1) +
          11 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else if θ = m / 2 then 11 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else if θ < 13 * m / 16 then
        (5 * m / 16) * Real.exp ((-5 / 16) / (θ / m - 1 / 2) + 1) +
          11 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else if θ < 14 * m / 16 then
        -(8 / m) * (θ - 7 * m / 8) ^ 2 + 22 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else if θ ≤ (16 * max |δ| 1 - 2) * m / (16 * max |δ| 1) then
        22 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else if θ < (16 * max |δ| 1 - 1) * m / (16 * max |δ| 1) then
        -(8 * δ * max |δ| 1 / m) * (θ - (16 * max |δ| 1 - 2) * m / (16 * max |δ| 1)) ^ 2 +
          22 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else
        -δ * θ + (32 * max |δ| 1 - 3) * δ * m / (32 * max |δ| 1) +
          22 * m / 32 - 3 * m * d / (32 * max |d| 1) := by
  delta frankensteinPiecewise; rfl

@[simp, grind =]
theorem frankensteinPiecewise_apply (m d δ θ : ℝ) :
    frankensteinPiecewise m d δ θ =
      if θ < m / (16 * max |d| 1) then -d * θ
      else if θ < m / (8 * max |d| 1) then
        (8 * d * max |d| 1 / m) * (θ - m / (8 * max |d| 1)) ^ 2 - 3 * m * d / (32 * max |d| 1)
      else if θ ≤ m / 8 then -3 * m * d / (32 * max |d| 1)
      else if θ < 3 * m / 16 then (8 / m) * (θ - m / 8) ^ 2 - 3 * m * d / (32 * max |d| 1)
      else if θ < m / 2 then
        (-5 * m / 16) * Real.exp ((5 / 16) / (θ / m - 1 / 2) + 1) +
          11 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else if θ = m / 2 then 11 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else if θ < 13 * m / 16 then
        (5 * m / 16) * Real.exp ((-5 / 16) / (θ / m - 1 / 2) + 1) +
          11 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else if θ < 14 * m / 16 then
        -(8 / m) * (θ - 7 * m / 8) ^ 2 + 22 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else if θ ≤ (16 * max |δ| 1 - 2) * m / (16 * max |δ| 1) then
        22 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else if θ < (16 * max |δ| 1 - 1) * m / (16 * max |δ| 1) then
        -(8 * δ * max |δ| 1 / m) * (θ - (16 * max |δ| 1 - 2) * m / (16 * max |δ| 1)) ^ 2 +
          22 * m / 32 - 3 * m * d / (32 * max |d| 1)
      else
        -δ * θ + (32 * max |δ| 1 - 3) * δ * m / (32 * max |δ| 1) +
          22 * m / 32 - 3 * m * d / (32 * max |d| 1) := by
  rw [frankensteinPiecewise_def]

private lemma frankMid_eq_left {m d θ : ℝ} (hm : 0 < m) (hθ : θ < m / 2) :
    frankMid m d θ = (-5 * m / 16) * Real.exp ((5 / 16) / (θ / m - 1 / 2) + 1) +
      11 * m / 32 - 3 * m * d / (32 * scaleA d) := by
  have hlt : θ / m < 1 / 2 := (div_lt_iff₀ hm).2 (by linarith)
  rw [frankMid, expNegInvGlue.zero_of_nonpos (by linarith), expNegInvGlue,
    ite_eq_right (by linarith)]
  have hexp := Real.exp_add (-(16 / 5 * (1 / 2 - θ / m))⁻¹) 1
  have harg : -(16 / 5 * (1 / 2 - θ / m))⁻¹ + 1 = (5 / 16) / (θ / m - 1 / 2) + 1 := by
    have hne : θ / m - 1 / 2 ≠ 0 := (sub_neg.2 hlt).ne
    rw [show (1 / 2 - θ / m : ℝ) = -(θ / m - 1 / 2) by ring]; field_simp [hne]
  rw [zero_sub, mul_neg, mul_assoc (5 * m / 16), mul_comm (Real.exp 1), ← hexp, harg]; ring

private lemma frankMid_eq_mid {m d : ℝ} (hm : 0 < m) :
    frankMid m d (m / 2) = 11 * m / 32 - 3 * m * d / (32 * scaleA d) := by
  have hdiv : (m / 2) / m = 1 / 2 := by field_simp [hm.ne']
  simp [frankMid, hdiv]

private lemma frankMid_eq_right {m d θ : ℝ} (hm : 0 < m) (hθ : m / 2 < θ) :
    frankMid m d θ = (5 * m / 16) * Real.exp ((-5 / 16) / (θ / m - 1 / 2) + 1) +
      11 * m / 32 - 3 * m * d / (32 * scaleA d) := by
  have hgt : 1 / 2 < θ / m := (lt_div_iff₀ hm).2 (by linarith)
  have hneg : 16 / 5 * (1 / 2 - θ / m) ≤ 0 := by linarith
  have hpos : ¬ (16 / 5 * (θ / m - 1 / 2) ≤ 0) := by linarith
  rw [frankMid, expNegInvGlue.zero_of_nonpos hneg, sub_zero, expNegInvGlue, ite_eq_right hpos]
  have hexp := Real.exp_add (-(16 / 5 * (θ / m - 1 / 2))⁻¹) 1
  have harg : -(16 / 5 * (θ / m - 1 / 2))⁻¹ + 1 = (-5 / 16) / (θ / m - 1 / 2) + 1 := by
    field_simp [(sub_pos.2 hgt).ne']
  rw [mul_assoc (5 * m / 16), mul_comm (Real.exp 1), ← hexp, harg]; ring

/-- For `m > 0`, `frankenstein m d δ` coincides on all of `ℝ` (and in particular on `(0, m]`) with
the eleven-branch piecewise formula `frankensteinPiecewise`. -/
theorem frankenstein_eq_frankensteinPiecewise {m : ℝ} (hm : 0 < m) (d δ θ : ℝ) :
    frankenstein m d δ θ = frankensteinPiecewise m d δ θ := by
  rw [frankenstein_apply, frankensteinPiecewise_apply]
  refine ite_congr rfl (fun _ ↦ rfl) fun _ ↦ ite_congr rfl (fun _ ↦ rfl) fun _ ↦
    ite_congr rfl (fun _ ↦ rfl) fun _ ↦ ite_congr rfl (fun _ ↦ rfl) fun _ ↦ ?_
  by_cases h5 : θ < 13 * m / 16
  · rw [ite_eq_left h5]
    rcases lt_trichotomy θ (m / 2) with hlt | rfl | hgt
    · rw [ite_eq_left hlt]; simpa only [frankMid, scaleA] using frankMid_eq_left hm hlt
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      simpa only [frankMid, scaleA] using frankMid_eq_mid hm (d := d)
    · rw [ite_eq_right hgt.not_gt, ite_eq_right hgt.ne', ite_eq_left h5]
      simpa only [frankMid, scaleA] using frankMid_eq_right hm hgt
  · have hm2 : m / 2 < 13 * m / 16 := by linarith
    have hge : 13 * m / 16 ≤ θ := not_lt.mp h5
    rw [ite_eq_right h5, ite_eq_right (hm2.trans_le hge).not_gt,
      ite_eq_right (hm2.trans_le hge).ne', ite_eq_right h5]

end FrankensteinDef

/-! ### 2. Smoothness, derivatives, and bounds of `frankenstein` -/

section FrankensteinProperties

private noncomputable def p1 (d θ : ℝ) : ℝ := -d * θ
private noncomputable def p2 (m d θ : ℝ) : ℝ :=
  (8 * d * scaleA d / m) * (θ - m / (8 * scaleA d)) ^ 2 - 3 * m * d / (32 * scaleA d)
private noncomputable def p3 (m d : ℝ) (_ : ℝ) : ℝ := -3 * m * d / (32 * scaleA d)
private noncomputable def p4 (m d θ : ℝ) : ℝ :=
  (8 / m) * (θ - m / 8) ^ 2 - 3 * m * d / (32 * scaleA d)
private noncomputable def p6 (m d θ : ℝ) : ℝ :=
  -(8 / m) * (θ - 7 * m / 8) ^ 2 + 22 * m / 32 - 3 * m * d / (32 * scaleA d)
private noncomputable def p7 (m d : ℝ) (_ : ℝ) : ℝ := 22 * m / 32 - 3 * m * d / (32 * scaleA d)
private noncomputable def p8 (m d δ θ : ℝ) : ℝ :=
  -(8 * δ * scaleB δ / m) * (θ - (16 * scaleB δ - 2) * m / (16 * scaleB δ)) ^ 2 +
    22 * m / 32 - 3 * m * d / (32 * scaleA d)
private noncomputable def p9 (m d δ θ : ℝ) : ℝ :=
  -δ * θ + (32 * scaleB δ - 3) * δ * m / (32 * scaleB δ) +
    22 * m / 32 - 3 * m * d / (32 * scaleA d)

private noncomputable def dp1 (d : ℝ) (_ : ℝ) : ℝ := -d
private noncomputable def dp2 (m d θ : ℝ) : ℝ :=
  (16 * d * scaleA d / m) * (θ - m / (8 * scaleA d))
private noncomputable def dp3 (_ : ℝ) : ℝ := 0
private noncomputable def dp4 (m θ : ℝ) : ℝ := (16 / m) * (θ - m / 8)
private noncomputable def dpMid (m θ : ℝ) : ℝ :=
  Real.exp 1 *
    ((16 / 5 * (θ / m - 1 / 2))⁻¹ ^ 2 * expNegInvGlue (16 / 5 * (θ / m - 1 / 2)) +
     (16 / 5 * (1 / 2 - θ / m))⁻¹ ^ 2 * expNegInvGlue (16 / 5 * (1 / 2 - θ / m)))
private noncomputable def dp6 (m θ : ℝ) : ℝ := -(16 / m) * (θ - 7 * m / 8)
private noncomputable def dp7 (_ : ℝ) : ℝ := 0
private noncomputable def dp8 (m δ θ : ℝ) : ℝ :=
  -(16 * δ * scaleB δ / m) * (θ - (16 * scaleB δ - 2) * m / (16 * scaleB δ))
private noncomputable def dp9 (δ : ℝ) (_ : ℝ) : ℝ := -δ

private lemma knot_k1_lt_k2 {m : ℝ} (hm : 0 < m) (d : ℝ) :
    m / (16 * scaleA d) < m / (8 * scaleA d) :=
  div_lt_div_of_pos_left hm (mul_pos (by norm_num) (scaleA_pos d)) (by linarith [scaleA_pos d])
private lemma knot_k2_le_k3 {m : ℝ} (hm : 0 < m) (d : ℝ) : m / (8 * scaleA d) ≤ m / 8 :=
  div_le_div_of_nonneg_left hm.le (by norm_num)
    (by linarith [show (1 : ℝ) ≤ scaleA d from le_max_right _ _])
private lemma knot_k6_le_k7 {m : ℝ} (hm : 0 < m) (δ : ℝ) :
    14 * m / 16 ≤ (16 * scaleB δ - 2) * m / (16 * scaleB δ) := by
  have hb : 1 ≤ scaleB δ := le_max_right _ _
  rw [div_le_div_iff₀ (by norm_num) (mul_pos (by norm_num) (scaleB_pos δ))]; nlinarith
private lemma knot_k7_lt_k8 {m : ℝ} (hm : 0 < m) (δ : ℝ) :
    (16 * scaleB δ - 2) * m / (16 * scaleB δ) < (16 * scaleB δ - 1) * m / (16 * scaleB δ) :=
  div_lt_div_of_pos_right (by nlinarith [scaleB_pos δ]) (mul_pos (by norm_num) (scaleB_pos δ))
private lemma knot_k8_lt_m {m : ℝ} (hm : 0 < m) (δ : ℝ) :
    (16 * scaleB δ - 1) * m / (16 * scaleB δ) < m := by
  rw [div_lt_iff₀ (mul_pos (by norm_num) (scaleB_pos δ))]; nlinarith [scaleB_pos δ]

private lemma p1_eq_p2_at_k1 {m : ℝ} (hm : 0 < m) (d : ℝ) :
    p1 d (m / (16 * scaleA d)) = p2 m d (m / (16 * scaleA d)) := by
  simp only [p1, p2]; field_simp [hm.ne', (scaleA_pos d).ne']; ring
private lemma p3_eq_p4_at_k3 (m d : ℝ) : p3 m d (m / 8) = p4 m d (m / 8) := by
  simp only [p3, p4]; ring
private lemma p4_eq_frankMid_at_k4 {m : ℝ} (hm : 0 < m) (d : ℝ) :
    p4 m d (3 * m / 16) = frankMid m d (3 * m / 16) := by
  rw [frankMid_eq_left hm (by linarith)]
  have h1 : (3 * m / 16) / m - 1 / 2 = -5 / 16 := by field_simp [hm.ne']; ring
  have h2 : (5 / 16 : ℝ) / (-5 / 16) + 1 = 0 := by norm_num
  rw [p4, h1, h2, Real.exp_zero]; field_simp [hm.ne']; ring
private lemma frankMid_eq_p6_at_k5 {m : ℝ} (hm : 0 < m) (d : ℝ) :
    frankMid m d (13 * m / 16) = p6 m d (13 * m / 16) := by
  rw [frankMid_eq_right hm (by linarith)]
  have h1 : (13 * m / 16) / m - 1 / 2 = 5 / 16 := by field_simp [hm.ne']; ring
  have h2 : (-5 / 16 : ℝ) / (5 / 16) + 1 = 0 := by norm_num
  rw [p6, h1, h2, Real.exp_zero]; field_simp [hm.ne']; ring
private lemma p7_eq_p8_at_k7 (m d δ : ℝ) :
    p7 m d ((16 * scaleB δ - 2) * m / (16 * scaleB δ)) =
      p8 m d δ ((16 * scaleB δ - 2) * m / (16 * scaleB δ)) := by
  simp only [p7, p8, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add]
private lemma p8_eq_p9_at_k8 {m : ℝ} (hm : 0 < m) (d δ : ℝ) :
    p8 m d δ ((16 * scaleB δ - 1) * m / (16 * scaleB δ)) =
      p9 m d δ ((16 * scaleB δ - 1) * m / (16 * scaleB δ)) := by
  simp only [p8, p9]; field_simp [hm.ne', (scaleB_pos δ).ne']; ring

private lemma dp1_eq_dp2_at_k1 {m : ℝ} (hm : 0 < m) (d : ℝ) :
    dp1 d (m / (16 * scaleA d)) = dp2 m d (m / (16 * scaleA d)) := by
  simp only [dp1, dp2]; field_simp [hm.ne', (scaleA_pos d).ne']; ring
private lemma dp4_eq_dpMid_at_k4 {m : ℝ} (hm : 0 < m) :
    dp4 m (3 * m / 16) = dpMid m (3 * m / 16) := by
  have h1 : 16 / 5 * ((3 * m / 16) / m - 1 / 2) = -1 := by field_simp [hm.ne']; ring
  have h2 : 16 / 5 * (1 / 2 - (3 * m / 16) / m) = 1 := by field_simp [hm.ne']; ring
  rw [dp4, dpMid, h1, h2, expNegInvGlue.zero_of_nonpos (by norm_num), expNegInvGlue,
    ite_eq_right (by norm_num)]
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  rw [mul_zero, zero_add, inv_one, one_pow, one_mul, hexp]; field_simp [hm.ne']; ring
private lemma dpMid_eq_dp6_at_k5 {m : ℝ} (hm : 0 < m) :
    dpMid m (13 * m / 16) = dp6 m (13 * m / 16) := by
  have h1 : 16 / 5 * ((13 * m / 16) / m - 1 / 2) = 1 := by field_simp [hm.ne']; ring
  have h2 : 16 / 5 * (1 / 2 - (13 * m / 16) / m) = -1 := by field_simp [hm.ne']; ring
  rw [dpMid, dp6, h1, h2, expNegInvGlue.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0),
    expNegInvGlue, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)]
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  rw [mul_zero, add_zero, inv_one, one_pow, one_mul, hexp]; field_simp [hm.ne']; ring
private lemma dp8_eq_dp9_at_k8 {m : ℝ} (hm : 0 < m) (δ : ℝ) :
    dp8 m δ ((16 * scaleB δ - 1) * m / (16 * scaleB δ)) =
      dp9 δ ((16 * scaleB δ - 1) * m / (16 * scaleB δ)) := by
  simp only [dp8, dp9]; field_simp [hm.ne', (scaleB_pos δ).ne']; ring

private lemma hasDerivAt_quad (a b c θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * (t - b) ^ 2 + c) (2 * a * (θ - b)) θ := by
  have h := ((((hasDerivAt_id θ).sub_const b).fun_pow 2).const_mul a).add_const c
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [Nat.cast_ofNat, id_eq]; ring

private lemma hasDerivAt_p1 (d θ : ℝ) : HasDerivAt (p1 d) (dp1 d θ) θ :=
  (((hasDerivAt_id θ).const_mul (-d)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [dp1])
private lemma hasDerivAt_p2 (m d θ : ℝ) : HasDerivAt (p2 m d) (dp2 m d θ) θ := by
  have h := hasDerivAt_quad (8 * d * scaleA d / m) (m / (8 * scaleA d))
    (-3 * m * d / (32 * scaleA d)) θ
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp only [p2]; ring)).congr_deriv (by simp only [dp2]; ring)
private lemma hasDerivAt_p3 (m d θ : ℝ) : HasDerivAt (p3 m d) (dp3 θ) θ :=
  hasDerivAt_const θ (-3 * m * d / (32 * scaleA d))
private lemma hasDerivAt_p4 (m d θ : ℝ) : HasDerivAt (p4 m d) (dp4 m θ) θ := by
  have h := hasDerivAt_quad (8 / m) (m / 8) (-3 * m * d / (32 * scaleA d)) θ
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp only [p4]; ring)).congr_deriv (by simp only [dp4]; ring)
private lemma hasDerivAt_frankMid {m : ℝ} (hm : 0 < m) (d θ : ℝ) :
    HasDerivAt (frankMid m d) (dpMid m θ) θ := by
  have hlin1 : HasDerivAt (fun t ↦ 16 / 5 * (t / m - 1 / 2)) (16 / (5 * m)) θ :=
    ((((hasDerivAt_id θ).div_const m).sub_const (1 / 2 : ℝ)).const_mul (16 / 5 : ℝ)).congr_deriv
      (by ring)
  have hlin2 : HasDerivAt (fun t ↦ 16 / 5 * (1 / 2 - t / m)) (-(16 / (5 * m))) θ :=
    (((hasDerivAt_const θ (1 / 2 : ℝ)).sub ((hasDerivAt_id θ).div_const m)).const_mul
      (16 / 5 : ℝ)).congr_deriv (by ring)
  have hg : ∀ x : ℝ, HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := fun x ↦ by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  have hfull := (((hg _).comp θ hlin1).sub ((hg _).comp θ hlin2)).const_mul
    ((5 * m / 16) * Real.exp 1) |>.const_add (11 * m / 32 - 3 * m * d / (32 * scaleA d))
  refine (hfull.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [frankMid])).congr_deriv ?_
  simp only [dpMid]; field_simp [hm.ne']; ring
private lemma hasDerivAt_p6 (m d θ : ℝ) : HasDerivAt (p6 m d) (dp6 m θ) θ := by
  have h := hasDerivAt_quad (-(8 / m)) (7 * m / 8) (22 * m / 32 - 3 * m * d / (32 * scaleA d)) θ
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp only [p6]; ring)).congr_deriv (by simp only [dp6]; ring)
private lemma hasDerivAt_p7 (m d θ : ℝ) : HasDerivAt (p7 m d) (dp7 θ) θ :=
  hasDerivAt_const θ (22 * m / 32 - 3 * m * d / (32 * scaleA d))
private lemma hasDerivAt_p8 (m d δ θ : ℝ) : HasDerivAt (p8 m d δ) (dp8 m δ θ) θ := by
  have h := hasDerivAt_quad (-(8 * δ * scaleB δ / m)) ((16 * scaleB δ - 2) * m / (16 * scaleB δ))
    (22 * m / 32 - 3 * m * d / (32 * scaleA d)) θ
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp only [p8]; ring)).congr_deriv (by simp only [dp8]; ring)
private lemma hasDerivAt_p9 (m d δ θ : ℝ) : HasDerivAt (p9 m d δ) (dp9 δ θ) θ := by
  have h1 := ((hasDerivAt_id θ).const_mul (-δ)).add_const
    ((32 * scaleB δ - 3) * δ * m / (32 * scaleB δ) +
      22 * m / 32 - 3 * m * d / (32 * scaleA d))
  exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp only [p9, id_eq]; ring)).congr_deriv (by simp [dp9])

private lemma contDiff_dpMid {m : ℝ} (hm : 0 < m) : ContDiff ℝ 1 (dpMid m) := by
  have h1 : ContDiff ℝ ∞ (fun t ↦ 16 / 5 * (t / m - 1 / 2)) :=
    contDiff_const.mul ((contDiff_id.div_const m).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun t ↦ 16 / 5 * (1 / 2 - t / m)) :=
    contDiff_const.mul (contDiff_const.sub (contDiff_id.div_const m))
  have hm_cd : ContDiff ℝ ∞ (frankMid m 0) :=
    contDiff_const.add (contDiff_const.mul
      ((expNegInvGlue.contDiff.comp h1).sub (expNegInvGlue.contDiff.comp h2)))
  rw [show dpMid m = deriv (frankMid m 0) from
    funext fun t ↦ (hasDerivAt_frankMid hm 0 t).deriv.symm]
  exact (hm_cd.of_le (by simp)).deriv' (n := 1)

private noncomputable def glueLt (k : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ := if x < k then f x else g x

private lemma glueLt_of_lt {k x : ℝ} (f g : ℝ → ℝ) (hx : x < k) : glueLt k f g x = f x :=
  ite_eq_left hx
private lemma glueLt_of_le {k x : ℝ} (f g : ℝ → ℝ) (hx : x ≤ k) (hm : f k = g k) :
    glueLt k f g x = f x := by
  rcases lt_or_eq_of_le hx with h | rfl
  · exact ite_eq_left h
  · rw [glueLt, ite_eq_right (lt_irrefl _), hm]
private lemma glueLt_of_ge {k x : ℝ} (f g : ℝ → ℝ) (hx : k ≤ x) : glueLt k f g x = g x :=
  ite_eq_right (not_lt.mpr hx)

private lemma ite_le_eq_glueLt {k : ℝ} {f g : ℝ → ℝ} (hm : f k = g k) (x : ℝ) :
    (if x ≤ k then f x else g x) = glueLt k f g x := by
  rcases lt_trichotomy x k with h | rfl | h
  · simp [glueLt, h, h.le]
  · simp [glueLt, hm]
  · simp [glueLt, not_lt.2 h.le, not_le.2 h]

private lemma hasDerivAt_glueLt (k : ℝ) {f f' g g' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hm0 : f k = g k) (hm1 : f' k = g' k) (x : ℝ) :
    HasDerivAt (glueLt k f g) (glueLt k f' g' x) x := by
  rcases lt_trichotomy x k with h | rfl | h
  · rw [glueLt_of_lt f' g' h]
    exact (hf x).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds h) fun _ hy ↦ glueLt_of_lt f g hy)
  · rw [glueLt_of_ge f' g' le_rfl]
    have h1 := ((hf x).hasDerivWithinAt (s := Set.Iic x)).congr_deriv hm1
    have h2 := (hg x).hasDerivWithinAt (s := Set.Ici x)
    have hU := (h1.congr (fun _ hy ↦ glueLt_of_le f g hy hm0) (glueLt_of_le f g le_rfl hm0)).union
      (h2.congr (fun _ hy ↦ glueLt_of_ge f g hy) (glueLt_of_ge f g le_rfl))
    rw [Set.Iic_union_Ici] at hU; exact hU.hasDerivAt Filter.univ_mem
  · rw [glueLt_of_ge f' g' h.le]
    exact (hg x).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds h) fun _ hy ↦ glueLt_of_ge f g hy.le)

private lemma locallyLipschitz_glueLt (k : ℝ) {f' g' : ℝ → ℝ}
    (hf' : LocallyLipschitz f') (hg' : LocallyLipschitz g') (hm1 : f' k = g' k) :
    LocallyLipschitz (glueLt k f' g') := fun x ↦ by
  rcases lt_trichotomy x k with h | rfl | h
  · obtain ⟨K, t, ht, hKt⟩ := hf' x
    exact ⟨K, t ∩ Set.Iio k, Filter.inter_mem ht (Iio_mem_nhds h), fun _ hu _ hv ↦ by
      rw [glueLt_of_lt f' g' hu.2, glueLt_of_lt f' g' hv.2]; exact hKt hu.1 hv.1⟩
  · exact locallyLipschitz_at_glue_point zero_lt_one
      (fun _ hy ↦ glueLt_of_le f' g' hy.2 hm1)
      (fun _ hy ↦ glueLt_of_ge f' g' hy.1) (hf' x) (hg' x)
  · obtain ⟨K, t, ht, hKt⟩ := hg' x
    exact ⟨K, t ∩ Set.Ioi k, Filter.inter_mem ht (Ioi_mem_nhds h), fun _ hu _ hv ↦ by
      rw [glueLt_of_ge f' g' hu.2.le, glueLt_of_ge f' g' hv.2.le]; exact hKt hu.1 hv.1⟩

private noncomputable def frankGlue (m d δ : ℝ) : ℝ → ℝ :=
  glueLt (m / (16 * scaleA d)) (p1 d) (glueLt (m / (8 * scaleA d)) (p2 m d) (glueLt (m / 8)
    (p3 m d) (glueLt (3 * m / 16) (p4 m d) (glueLt (13 * m / 16) (frankMid m d)
      (glueLt (14 * m / 16) (p6 m d) (glueLt ((16 * scaleB δ - 2) * m / (16 * scaleB δ))
        (p7 m d) (glueLt ((16 * scaleB δ - 1) * m / (16 * scaleB δ)) (p8 m d δ)
          (p9 m d δ))))))))

private noncomputable def frankDerivGlue (m d δ : ℝ) : ℝ → ℝ :=
  glueLt (m / (16 * scaleA d)) (dp1 d) (glueLt (m / (8 * scaleA d)) (dp2 m d) (glueLt (m / 8)
    dp3 (glueLt (3 * m / 16) (dp4 m) (glueLt (13 * m / 16) (dpMid m)
      (glueLt (14 * m / 16) (dp6 m) (glueLt ((16 * scaleB δ - 2) * m / (16 * scaleB δ)) dp7
        (glueLt ((16 * scaleB δ - 1) * m / (16 * scaleB δ)) (dp8 m δ) (dp9 δ))))))))

private lemma frankenstein_eq_frankGlue {m : ℝ} (hm : 0 < m) (d δ : ℝ) :
    frankenstein m d δ = frankGlue m d δ := by
  have hm7 : (fun u ↦ if u ≤ (16 * scaleB δ - 2) * m / (16 * scaleB δ) then p7 m d u else
      glueLt ((16 * scaleB δ - 1) * m / (16 * scaleB δ)) (p8 m d δ) (p9 m d δ) u) =
      glueLt ((16 * scaleB δ - 2) * m / (16 * scaleB δ)) (p7 m d)
        (glueLt ((16 * scaleB δ - 1) * m / (16 * scaleB δ)) (p8 m d δ) (p9 m d δ)) :=
    funext fun u ↦ ite_le_eq_glueLt
      (by rw [glueLt_of_lt _ _ (knot_k7_lt_k8 hm δ), p7_eq_p8_at_k7]) u
  have hm3 : (fun t ↦ if t ≤ m / 8 then p3 m d t else
      glueLt (3 * m / 16) (p4 m d) (glueLt (13 * m / 16) (frankMid m d)
        (glueLt (14 * m / 16) (p6 m d)
          (glueLt ((16 * scaleB δ - 2) * m / (16 * scaleB δ)) (p7 m d)
            (glueLt ((16 * scaleB δ - 1) * m / (16 * scaleB δ))
              (p8 m d δ) (p9 m d δ))))) t) =
      glueLt (m / 8) (p3 m d) (glueLt (3 * m / 16) (p4 m d) (glueLt (13 * m / 16) (frankMid m d)
        (glueLt (14 * m / 16) (p6 m d)
          (glueLt ((16 * scaleB δ - 2) * m / (16 * scaleB δ)) (p7 m d)
            (glueLt ((16 * scaleB δ - 1) * m / (16 * scaleB δ))
              (p8 m d δ) (p9 m d δ)))))) :=
    funext fun t ↦ ite_le_eq_glueLt
      (by rw [glueLt_of_lt _ _ (by linarith : m / 8 < 3 * m / 16), p3_eq_p4_at_k3]) t
  ext θ; rw [frankenstein_apply]
  change glueLt (m / (16 * scaleA d)) (p1 d) (glueLt (m / (8 * scaleA d)) (p2 m d)
    (fun t ↦ if t ≤ m / 8 then p3 m d t else
      glueLt (3 * m / 16) (p4 m d) (glueLt (13 * m / 16) (frankMid m d)
        (glueLt (14 * m / 16) (p6 m d) (fun u ↦
          if u ≤ (16 * scaleB δ - 2) * m / (16 * scaleB δ) then p7 m d u else
            glueLt ((16 * scaleB δ - 1) * m / (16 * scaleB δ)) (p8 m d δ) (p9 m d δ) u)))
        t)) θ = frankGlue m d δ θ
  rw [hm7, hm3]; rfl

private lemma hasDerivAt_frankGlue {m : ℝ} (hm : 0 < m) (d δ θ : ℝ) :
    HasDerivAt (frankGlue m d δ) (frankDerivGlue m d δ θ) θ := by
  have hk₁₂ := knot_k1_lt_k2 hm d; have hk₂₃ := knot_k2_le_k3 hm d
  have hk₃₄ : m / 8 < 3 * m / 16 := by linarith
  have hk₄₅ : 3 * m / 16 < 13 * m / 16 := by linarith
  have hk₅₆ : 13 * m / 16 < 14 * m / 16 := by linarith
  have hk₆₇ := knot_k6_le_k7 hm δ; have hk₇₈ := knot_k7_lt_k8 hm δ
  have h8 := hasDerivAt_glueLt _ (hasDerivAt_p8 m d δ) (hasDerivAt_p9 m d δ)
    (p8_eq_p9_at_k8 hm d δ) (dp8_eq_dp9_at_k8 hm δ)
  have h7 := hasDerivAt_glueLt _ (hasDerivAt_p7 m d) h8
    (by rw [glueLt_of_lt _ _ hk₇₈, p7_eq_p8_at_k7])
    (by rw [glueLt_of_lt _ _ hk₇₈]; simp [dp7, dp8])
  have h6 := hasDerivAt_glueLt _ (hasDerivAt_p6 m d) h7
    (by rw [glueLt_of_le _ _ hk₆₇ (by rw [glueLt_of_lt _ _ hk₇₈, p7_eq_p8_at_k7])];
        have : 14 * m / 16 - 7 * m / 8 = 0 := by ring
        simp [p6, p7, this])
    (by rw [glueLt_of_le _ _ hk₆₇ (by rw [glueLt_of_lt _ _ hk₇₈]; simp [dp7, dp8])]
        have : 14 * m / 16 - 7 * m / 8 = 0 := by ring
        simp [dp6, dp7, this])
  have h5 := hasDerivAt_glueLt _ (hasDerivAt_frankMid hm d) h6
    (by rw [glueLt_of_lt _ _ hk₅₆, frankMid_eq_p6_at_k5 hm])
    (by rw [glueLt_of_lt _ _ hk₅₆, dpMid_eq_dp6_at_k5 hm])
  have h4 := hasDerivAt_glueLt _ (hasDerivAt_p4 m d) h5
    (by rw [glueLt_of_lt _ _ hk₄₅, p4_eq_frankMid_at_k4 hm])
    (by rw [glueLt_of_lt _ _ hk₄₅, dp4_eq_dpMid_at_k4 hm])
  have h3 := hasDerivAt_glueLt _ (hasDerivAt_p3 m d) h4
    (by rw [glueLt_of_lt _ _ hk₃₄, p3_eq_p4_at_k3])
    (by rw [glueLt_of_lt _ _ hk₃₄]; simp [dp3, dp4])
  have h2 := hasDerivAt_glueLt _ (hasDerivAt_p2 m d) h3
    (by rw [glueLt_of_le _ _ hk₂₃ (by rw [glueLt_of_lt _ _ hk₃₄, p3_eq_p4_at_k3])];
        simp only [p2, p3]; ring)
    (by rw [glueLt_of_le _ _ hk₂₃ (by rw [glueLt_of_lt _ _ hk₃₄]; simp [dp3, dp4])]
        simp [dp2, dp3])
  exact hasDerivAt_glueLt _ (hasDerivAt_p1 d) h2
    (by rw [glueLt_of_lt _ _ hk₁₂, p1_eq_p2_at_k1 hm])
    (by rw [glueLt_of_lt _ _ hk₁₂, dp1_eq_dp2_at_k1 hm]) θ

/-- `frankenstein m d δ` is differentiable everywhere on `ℝ` for `0 < m`. -/
theorem differentiable_frankenstein {m : ℝ} (hm : 0 < m) (d δ : ℝ) :
    Differentiable ℝ (frankenstein m d δ) := by
  rw [frankenstein_eq_frankGlue hm]
  exact fun θ ↦ (hasDerivAt_frankGlue hm d δ θ).differentiableAt

/-- `frankenstein m d δ` is continuous on `ℝ` for `0 < m`. -/
theorem continuous_frankenstein {m : ℝ} (hm : 0 < m) (d δ : ℝ) :
    Continuous (frankenstein m d δ) :=
  (differentiable_frankenstein hm d δ).continuous

private lemma locallyLipschitz_const_real (c : ℝ) : LocallyLipschitz (fun _ : ℝ ↦ c) :=
  (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ ↦ c)).locallyLipschitz

private lemma locallyLipschitz_affine_shift (a b : ℝ) :
    LocallyLipschitz (fun t : ℝ ↦ a * (t - b)) :=
  ((contDiff_const.mul (contDiff_id.sub contDiff_const)) :
    ContDiff ℝ 1 (fun t : ℝ ↦ a * (t - b))).locallyLipschitz

/-- For `0 < m`, `deriv (frankenstein m d δ)` is locally Lipschitz continuous on `ℝ`. -/
theorem locallyLipschitz_deriv_frankenstein {m : ℝ} (hm : 0 < m) (d δ : ℝ) :
    LocallyLipschitz (deriv (frankenstein m d δ)) := by
  have hderiv : deriv (frankenstein m d δ) = frankDerivGlue m d δ := by
    ext θ; rw [frankenstein_eq_frankGlue hm]; exact (hasDerivAt_frankGlue hm d δ θ).deriv
  rw [hderiv]
  have hk₁₂ := knot_k1_lt_k2 hm d; have hk₂₃ := knot_k2_le_k3 hm d
  have hk₃₄ : m / 8 < 3 * m / 16 := by linarith
  have hk₄₅ : 3 * m / 16 < 13 * m / 16 := by linarith
  have hk₅₆ : 13 * m / 16 < 14 * m / 16 := by linarith
  have hk₆₇ := knot_k6_le_k7 hm δ; have hk₇₈ := knot_k7_lt_k8 hm δ
  have hdp9 : LocallyLipschitz (dp9 δ) := locallyLipschitz_const_real (-δ)
  have hdp8 : LocallyLipschitz (dp8 m δ) :=
    locallyLipschitz_affine_shift (-(16 * δ * scaleB δ / m))
      ((16 * scaleB δ - 2) * m / (16 * scaleB δ))
  have hdp7 : LocallyLipschitz dp7 := locallyLipschitz_const_real 0
  have hdp6 : LocallyLipschitz (dp6 m) := locallyLipschitz_affine_shift (-(16 / m)) (7 * m / 8)
  have hdp4 : LocallyLipschitz (dp4 m) := locallyLipschitz_affine_shift (16 / m) (m / 8)
  have hdp3 : LocallyLipschitz dp3 := locallyLipschitz_const_real 0
  have hdp2 : LocallyLipschitz (dp2 m d) :=
    locallyLipschitz_affine_shift (16 * d * scaleA d / m) (m / (8 * scaleA d))
  have hdp1 : LocallyLipschitz (dp1 d) := locallyLipschitz_const_real (-d)
  have l8 := locallyLipschitz_glueLt _ hdp8 hdp9 (dp8_eq_dp9_at_k8 hm δ)
  have l7 := locallyLipschitz_glueLt _ hdp7 l8
    (by rw [glueLt_of_lt _ _ hk₇₈]; simp [dp7, dp8])
  have l6 := locallyLipschitz_glueLt _ hdp6 l7
    (by rw [glueLt_of_le _ _ hk₆₇ (by rw [glueLt_of_lt _ _ hk₇₈]; simp [dp7, dp8])]
        have : 14 * m / 16 - 7 * m / 8 = 0 := by ring
        simp [dp6, dp7, this])
  have l5 := locallyLipschitz_glueLt _ (contDiff_dpMid hm).locallyLipschitz l6
    (by rw [glueLt_of_lt _ _ hk₅₆, dpMid_eq_dp6_at_k5 hm])
  have l4 := locallyLipschitz_glueLt _ hdp4 l5
    (by rw [glueLt_of_lt _ _ hk₄₅, dp4_eq_dpMid_at_k4 hm])
  have l3 := locallyLipschitz_glueLt _ hdp3 l4
    (by rw [glueLt_of_lt _ _ hk₃₄]; simp [dp3, dp4])
  have l2 := locallyLipschitz_glueLt _ hdp2 l3
    (by rw [glueLt_of_le _ _ hk₂₃ (by rw [glueLt_of_lt _ _ hk₃₄]; simp [dp3, dp4])]
        simp [dp2, dp3])
  exact locallyLipschitz_glueLt _ hdp1 l2
    (by rw [glueLt_of_lt _ _ hk₁₂]; exact dp1_eq_dp2_at_k1 hm d)

/-- For `0 < m`, `deriv (frankenstein m d δ)` is continuous on `ℝ`. -/
theorem continuous_deriv_frankenstein {m : ℝ} (hm : 0 < m) (d δ : ℝ) :
    Continuous (deriv (frankenstein m d δ)) :=
  (locallyLipschitz_deriv_frankenstein hm d δ).continuous

private lemma frankenstein_eq_p1_of_lt {m d δ θ : ℝ} (hθ : θ < m / (16 * scaleA d)) :
    frankenstein m d δ θ = p1 d θ := by
  rw [frankenstein_apply]; exact ite_eq_left hθ

private lemma frankenstein_eq_p9_of_ge {m : ℝ} (hm : 0 < m) {d δ θ : ℝ}
    (hθ : (16 * scaleB δ - 1) * m / (16 * scaleB δ) ≤ θ) :
    frankenstein m d δ θ = p9 m d δ θ := by
  have h12 := knot_k1_lt_k2 hm d; have h23 := knot_k2_le_k3 hm d
  have h67 := knot_k6_le_k7 hm δ; have h78 := knot_k7_lt_k8 hm δ
  rw [frankenstein_eq_frankGlue hm, frankGlue, glueLt_of_ge _ _ (by linarith),
    glueLt_of_ge _ _ (by linarith), glueLt_of_ge _ _ (by linarith),
    glueLt_of_ge _ _ (by linarith), glueLt_of_ge _ _ (by linarith),
    glueLt_of_ge _ _ (by linarith), glueLt_of_ge _ _ (by linarith), glueLt_of_ge _ _ hθ]

/-- `frankenstein m d δ` has derivative `-d` at `0` when `0 < m`. -/
theorem hasDerivAt_frankenstein_zero {m : ℝ} (hm : 0 < m) (d δ : ℝ) :
    HasDerivAt (frankenstein m d δ) (-d) 0 :=
  (hasDerivAt_p1 d 0).congr_of_eventuallyEq (eventually_of_mem
    (Iio_mem_nhds (div_pos hm (mul_pos (by norm_num) (scaleA_pos d)))) fun _ hy ↦
    frankenstein_eq_p1_of_lt hy)

/-- `frankenstein m d δ` has right-hand derivative `-d` at `0` within `[0, ∞)` when `0 < m`. -/
theorem hasDerivWithinAt_frankenstein_zero {m : ℝ} (hm : 0 < m) (d δ : ℝ) :
    HasDerivWithinAt (frankenstein m d δ) (-d) (Set.Ici 0) 0 :=
  (hasDerivAt_frankenstein_zero hm d δ).hasDerivWithinAt

/-- `frankenstein m d δ` has derivative `-δ` at `m` when `0 < m`. -/
theorem hasDerivAt_frankenstein_end {m : ℝ} (hm : 0 < m) (d δ : ℝ) :
    HasDerivAt (frankenstein m d δ) (-δ) m :=
  (hasDerivAt_p9 m d δ m).congr_of_eventuallyEq (eventually_of_mem
    (Ioi_mem_nhds (knot_k8_lt_m hm δ)) fun _ hy ↦ frankenstein_eq_p9_of_ge hm hy.le)

/-- `frankenstein m d δ` has left-hand derivative `-δ` at `m` within `(-∞, m]` when `0 < m`. -/
theorem hasDerivWithinAt_frankenstein_end {m : ℝ} (hm : 0 < m) (d δ : ℝ) :
    HasDerivWithinAt (frankenstein m d δ) (-δ) (Set.Iic m) m :=
  (hasDerivAt_frankenstein_end hm d δ).hasDerivWithinAt

private lemma iteratedDeriv_affine_ge_two {a b x : ℝ} {k : ℕ} (hk : 2 ≤ k) :
    iteratedDeriv k (fun t ↦ a * t + b) x = 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iteratedDeriv_succ']
  have hd : deriv (fun t ↦ a * t + b) = fun _ ↦ a := funext fun t ↦
    ((((hasDerivAt_id t).const_mul a).add_const b).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)).deriv
  rw [hd, iteratedDeriv_const, ite_eq_right (by omega)]

/-- All derivatives of order `k ≥ 2` of `frankenstein m d δ` vanish at `0` when `0 < m`. -/
theorem iteratedDeriv_frankenstein_zero {m : ℝ} (hm : 0 < m) (d δ : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    iteratedDeriv k (frankenstein m d δ) 0 = 0 := by
  have hk₁ : 0 < m / (16 * scaleA d) := div_pos hm (mul_pos (by norm_num) (scaleA_pos d))
  have heq : frankenstein m d δ =ᶠ[𝓝 0] fun t ↦ -d * t + 0 :=
    eventually_of_mem (Iio_mem_nhds hk₁) fun _ hy ↦ by
      dsimp only; rw [frankenstein_eq_p1_of_lt hy, p1, add_zero]
  rw [heq.iteratedDeriv_eq k]; exact iteratedDeriv_affine_ge_two hk

/-- All one-sided derivatives of order `k ≥ 2` of `frankenstein m d δ` within `[0, ∞)` vanish
at `0` when `0 < m`. -/
theorem iteratedDerivWithin_frankenstein_zero {m : ℝ} (hm : 0 < m) (d δ : ℝ) {k : ℕ}
    (hk : 2 ≤ k) : iteratedDerivWithin k (frankenstein m d δ) (Set.Ici 0) 0 = 0 := by
  have hk₁ : 0 < m / (16 * scaleA d) := div_pos hm (mul_pos (by norm_num) (scaleA_pos d))
  have heq : frankenstein m d δ =ᶠ[𝓝 0] p1 d :=
    eventually_of_mem (Iio_mem_nhds hk₁) fun _ hy ↦ frankenstein_eq_p1_of_lt hy
  have hcont : ContDiffAt ℝ k (frankenstein m d δ) 0 :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ k (p1 d)).contDiffAt.congr_of_eventuallyEq heq
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcont (Set.mem_Ici.2 le_rfl)]
  exact iteratedDeriv_frankenstein_zero hm d δ hk

/-- All derivatives of order `k ≥ 2` of `frankenstein m d δ` vanish at `m` when `0 < m`. -/
theorem iteratedDeriv_frankenstein_end {m : ℝ} (hm : 0 < m) (d δ : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    iteratedDeriv k (frankenstein m d δ) m = 0 := by
  have heq : frankenstein m d δ =ᶠ[𝓝 m] p9 m d δ :=
    eventually_of_mem (Ioi_mem_nhds (knot_k8_lt_m hm δ)) fun _ hy ↦
      frankenstein_eq_p9_of_ge hm hy.le
  rw [heq.iteratedDeriv_eq k, show p9 m d δ = fun t ↦ (-δ) * t + ((32 * scaleB δ - 3) * δ * m /
    (32 * scaleB δ) + 22 * m / 32 - 3 * m * d / (32 * scaleA d)) from
    funext fun _ ↦ by simp only [p9]; ring]
  exact iteratedDeriv_affine_ge_two hk

/-- All one-sided derivatives of order `k ≥ 2` of `frankenstein m d δ` within `(-∞, m]` vanish
at `m` when `0 < m`. -/
theorem iteratedDerivWithin_frankenstein_end {m : ℝ} (hm : 0 < m) (d δ : ℝ) {k : ℕ}
    (hk : 2 ≤ k) : iteratedDerivWithin k (frankenstein m d δ) (Set.Iic m) m = 0 := by
  have heq : frankenstein m d δ =ᶠ[𝓝 m] p9 m d δ :=
    eventually_of_mem (Ioi_mem_nhds (knot_k8_lt_m hm δ)) fun _ hy ↦
      frankenstein_eq_p9_of_ge hm hy.le
  have hp9c : ContDiff ℝ k (p9 m d δ) :=
    (((contDiff_const.mul contDiff_id).add contDiff_const).add contDiff_const).sub contDiff_const
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic m)
    (hp9c.contDiffAt.congr_of_eventuallyEq heq) (Set.mem_Iic.2 le_rfl)]
  exact iteratedDeriv_frankenstein_end hm d δ hk

private lemma abs_div_scaleA_le_one (d : ℝ) : |d / scaleA d| ≤ 1 := by
  rw [abs_div, abs_of_pos (scaleA_pos d), div_le_one (scaleA_pos d)]; exact le_max_left _ _
private lemma abs_div_scaleB_le_one (δ : ℝ) : |δ / scaleB δ| ≤ 1 := by
  rw [abs_div, abs_of_pos (scaleB_pos δ), div_le_one (scaleB_pos δ)]; exact le_max_left _ _

/-- At `θ = 0`, `frankenstein m d δ 0 = 0` when `0 < m`. -/
theorem frankenstein_zero {m : ℝ} (hm : 0 < m) (d δ : ℝ) : frankenstein m d δ 0 = 0 := by
  have hk₁ : 0 < m / (16 * scaleA d) := div_pos hm (mul_pos (by norm_num) (scaleA_pos d))
  rw [frankenstein_eq_p1_of_lt hk₁, p1, mul_zero]

/-- At the right endpoint `m`, `frankenstein m d δ m ≥ m / 2` when `0 < m`. -/
theorem frankenstein_end_ge {m : ℝ} (hm : 0 < m) (d δ : ℝ) : m / 2 ≤ frankenstein m d δ m := by
  rw [frankenstein_eq_p9_of_ge hm (knot_k8_lt_m hm δ).le, p9]
  have hda : d / scaleA d ≤ 1 := (le_abs_self _).trans (abs_div_scaleA_le_one d)
  have hδb : δ / scaleB δ ≤ 1 := (le_abs_self _).trans (abs_div_scaleB_le_one δ)
  have heq : -δ * m + (32 * scaleB δ - 3) * δ * m / (32 * scaleB δ) +
      22 * m / 32 - 3 * m * d / (32 * scaleA d) =
      22 * m / 32 - (3 * m / 32) * (δ / scaleB δ) - (3 * m / 32) * (d / scaleA d) := by
    field_simp [(scaleA_pos d).ne', (scaleB_pos δ).ne']; ring
  rw [heq]; nlinarith

/-- For all `x ∈ [0, m]`, `frankenstein m d δ x ≥ -m / 8` when `0 < m`. -/
theorem frankenstein_ge_neg_div_eight {m : ℝ} (hm : 0 < m) (d δ : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc 0 m) : -m / 8 ≤ frankenstein m d δ x := by
  have ha := scaleA_pos d; have hb := scaleB_pos δ
  have hconst : -3 * m * d / (32 * scaleA d) = -(3 * m / 32) * (d / scaleA d) := by
    field_simp [ha.ne']
  have hbase : -m / 8 ≤ -3 * m * d / (32 * scaleA d) := by
    have h1 : d / scaleA d ≤ 1 := (le_abs_self _).trans (abs_div_scaleA_le_one d)
    rw [hconst]; nlinarith
  have hsub_add (t : ℝ) :
      t - 3 * m * d / (32 * scaleA d) = t + (-3 * m * d / (32 * scaleA d)) := by ring
  rw [frankenstein_apply]
  change -m / 8 ≤
    if x < m / (16 * scaleA d) then -d * x
    else if x < m / (8 * scaleA d) then p2 m d x
    else if x ≤ m / 8 then p3 m d x
    else if x < 3 * m / 16 then p4 m d x
    else if x < 13 * m / 16 then frankMid m d x
    else if x < 14 * m / 16 then p6 m d x
    else if x ≤ (16 * scaleB δ - 2) * m / (16 * scaleB δ) then p7 m d x
    else if x < (16 * scaleB δ - 1) * m / (16 * scaleB δ) then p8 m d δ x
    else p9 m d δ x
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · have hmul : -|d| * x ≤ -d * x := by nlinarith [le_abs_self d, hx.1]
    have hbd : -|d| * (m / (16 * scaleA d)) ≤ -|d| * x := by nlinarith [abs_nonneg d]
    have hle1 : |d| / scaleA d ≤ 1 := (div_le_one ha).2 (le_max_left _ _)
    rw [show -|d| * (m / (16 * scaleA d)) = -(m / 16) * (|d| / scaleA d) by field_simp [ha.ne']]
      at hbd
    nlinarith
  · rw [p2, hsub_add]
    rcases le_or_gt 0 d with hd | hd
    · have hpos : 0 ≤ 8 * d * scaleA d / m * (x - m / (8 * scaleA d)) ^ 2 := by positivity
      linarith
    · have hsq : (x - m / (8 * scaleA d)) ^ 2 ≤ (m / (16 * scaleA d)) ^ 2 := by
        have hk_sub : m / (8 * scaleA d) - m / (16 * scaleA d) = m / (16 * scaleA d) := by
          field_simp [ha.ne']; ring
        rw [sq_le_sq, abs_of_nonpos (sub_nonpos.mpr h2.le),
          abs_of_pos (div_pos hm (mul_pos (by norm_num) ha))]
        linarith
      have hcoef : 8 * d * scaleA d / m ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) ha.le) hm.le
      have hterm := mul_le_mul_of_nonpos_left hsq hcoef
      have hval : (8 * d * scaleA d / m) * (m / (16 * scaleA d)) ^ 2 =
          (m / 32) * (d / scaleA d) := by field_simp [hm.ne', ha.ne']; ring
      have hrem : 0 ≤ -(m / 16) * (d / scaleA d) := by
        have : d / scaleA d ≤ 0 := div_nonpos_of_nonpos_of_nonneg hd.le ha.le; nlinarith
      rw [hconst]; linarith
  · exact hbase
  · rw [p4, hsub_add]
    have hpos : 0 ≤ 8 / m * (x - m / 8) ^ 2 := by positivity
    linarith
  · rcases lt_trichotomy x (m / 2) with hx_half | rfl | hx_half
    · rw [frankMid_eq_left hm hx_half, hsub_add]
      have hexp : Real.exp ((5 / 16) / (x / m - 1 / 2) + 1) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hlt : x / m - 1 / 2 < 0 := sub_neg.2 ((div_lt_iff₀ hm).2 (by linarith))
        have hge : -5 / 16 ≤ x / m - 1 / 2 := by rw [le_sub_iff_add_le, le_div_iff₀ hm]; linarith
        have : (5 / 16) / (x / m - 1 / 2) ≤ -1 := (div_le_iff_of_neg hlt).2 (by linarith)
        linarith
      have hmul : -5 * m / 16 ≤ (-5 * m / 16) * Real.exp ((5 / 16) / (x / m - 1 / 2) + 1) := by
        nlinarith
      linarith
    · rw [frankMid_eq_mid hm, hsub_add]; linarith
    · rw [frankMid_eq_right hm hx_half, hsub_add]
      have hpos : 0 ≤ (5 * m / 16) * Real.exp ((-5 / 16) / (x / m - 1 / 2) + 1) := by positivity
      linarith
  · rw [p6, hsub_add]
    have hsq : (x - 7 * m / 8) ^ 2 ≤ (m / 16) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (div_nonneg hm.le (by norm_num)), abs_le]
      constructor <;> linarith
    have hcoef : -(8 / m) ≤ 0 := neg_nonpos.mpr (by positivity)
    have hterm := mul_le_mul_of_nonpos_left hsq hcoef
    have hval : -(8 / m) * (m / 16) ^ 2 = -m / 32 := by field_simp [hm.ne']; ring
    linarith
  · rw [p7, hsub_add]; linarith
  · rw [p8, hsub_add]
    set k₇ := (16 * scaleB δ - 2) * m / (16 * scaleB δ)
    have hsq : (x - k₇) ^ 2 ≤ (m / (16 * scaleB δ)) ^ 2 := by
      have hk87 : (16 * scaleB δ - 1) * m / (16 * scaleB δ) - k₇ = m / (16 * scaleB δ) := by
        simp only [k₇]; field_simp [hb.ne']; ring
      rw [sq_le_sq, abs_of_nonneg (div_nonneg hm.le (by positivity)), abs_le]
      constructor <;> linarith
    have h1' :
        -(8 * |δ| * scaleB δ / m) * (x - k₇) ^ 2 ≤ -(8 * δ * scaleB δ / m) * (x - k₇) ^ 2 := by
      have : 8 * δ * scaleB δ / m ≤ 8 * |δ| * scaleB δ / m :=
        div_le_div_of_nonneg_right (by nlinarith [le_abs_self δ, hb]) hm.le
      nlinarith [sq_nonneg (x - k₇)]
    have h2' := mul_le_mul_of_nonpos_left hsq
      (neg_nonpos.mpr (by positivity : 0 ≤ 8 * |δ| * scaleB δ / m))
    have hval : -(8 * |δ| * scaleB δ / m) * (m / (16 * scaleB δ)) ^ 2 =
        -(m / 32) * (|δ| / scaleB δ) := by field_simp [hm.ne', hb.ne']; ring
    have hbd : -(m / 32) ≤ -(m / 32) * (|δ| / scaleB δ) := by
      have : |δ| / scaleB δ ≤ 1 := (div_le_one hb).2 (le_max_left _ _); nlinarith
    linarith
  · rw [p9]
    have heq : -δ * x + (32 * scaleB δ - 3) * δ * m / (32 * scaleB δ) +
        22 * m / 32 - 3 * m * d / (32 * scaleA d) =
        -δ * (x - m) - (3 * m / 32) * (δ / scaleB δ) +
          22 * m / 32 - 3 * m * d / (32 * scaleA d) := by field_simp [hb.ne']; ring
    have hxm : |x - m| ≤ m / (16 * scaleB δ) := by
      have hk8m : m - (16 * scaleB δ - 1) * m / (16 * scaleB δ) = m / (16 * scaleB δ) := by
        field_simp [hb.ne']; ring
      rw [abs_le]; constructor <;> linarith [hx.2]
    have h1' : -(m / 16) ≤ -δ * (x - m) := by
      have hmul : |-δ * (x - m)| ≤ |δ| * (m / (16 * scaleB δ)) := by
        rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hxm (abs_nonneg _)
      have hmul2 : |δ| * (m / (16 * scaleB δ)) = (m / 16) * (|δ| / scaleB δ) := by
        field_simp [hb.ne']
      have hbd : (m / 16) * (|δ| / scaleB δ) ≤ m / 16 := by
        have : |δ| / scaleB δ ≤ 1 := (div_le_one hb).2 (le_max_left _ _); nlinarith
      linarith [neg_abs_le (-δ * (x - m))]
    have h2' : -(3 * m / 32) ≤ -(3 * m / 32) * (δ / scaleB δ) := by
      have : δ / scaleB δ ≤ 1 := (le_abs_self _).trans (abs_div_scaleB_le_one δ); nlinarith
    rw [heq, hsub_add]; linarith

/-- Smoothness, one-sided endpoint derivatives, higher-order flatness, growth, and lower-bound
properties of `frankenstein m d δ` for `0 < m`. -/
theorem lemma_component_function_properties {m : ℝ} (hm : 0 < m) (d δ : ℝ) :
    Continuous (frankenstein m d δ) ∧ Differentiable ℝ (frankenstein m d δ) ∧
      Continuous (deriv (frankenstein m d δ)) ∧ LocallyLipschitz (deriv (frankenstein m d δ)) ∧
      HasDerivWithinAt (frankenstein m d δ) (-d) (Set.Ici 0) 0 ∧
      HasDerivWithinAt (frankenstein m d δ) (-δ) (Set.Iic m) m ∧
      (∀ k : ℕ, 2 ≤ k → iteratedDerivWithin k (frankenstein m d δ) (Set.Ici 0) 0 = 0) ∧
      (∀ k : ℕ, 2 ≤ k → iteratedDerivWithin k (frankenstein m d δ) (Set.Iic m) m = 0) ∧
      m / 2 ≤ frankenstein m d δ m ∧ ∀ x ∈ Set.Icc 0 m, -m / 8 ≤ frankenstein m d δ x :=
  ⟨continuous_frankenstein hm d δ, differentiable_frankenstein hm d δ,
   continuous_deriv_frankenstein hm d δ, locallyLipschitz_deriv_frankenstein hm d δ,
   hasDerivWithinAt_frankenstein_zero hm d δ, hasDerivWithinAt_frankenstein_end hm d δ,
   fun _ hk ↦ iteratedDerivWithin_frankenstein_zero hm d δ hk,
   fun _ hk ↦ iteratedDerivWithin_frankenstein_end hm d δ hk,
   frankenstein_end_ge hm d δ, fun _ hx ↦ frankenstein_ge_neg_div_eight hm d δ hx⟩

end FrankensteinProperties

/-! ### 3. Concatenated objective function (`lemma-existence-of-objective`) -/

section ConcatenatedObjective

/-- Number of equal subintervals subdividing `[φ j, φ (j + 1)]` so each step length is ≤ `1`. -/
noncomputable def subdivCount (φ : ℕ → ℝ) (j : ℕ) : ℕ := max 1 ⌈φ (j + 1) - φ j⌉₊
theorem subdivCount_def (φ : ℕ → ℝ) (j : ℕ) :
    subdivCount φ j = max 1 ⌈φ (j + 1) - φ j⌉₊ := by delta subdivCount; rfl
theorem subdivCount_pos (φ : ℕ → ℝ) (j : ℕ) : 0 < subdivCount φ j :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Equal step length `(φ (j + 1) - φ j) / subdivCount φ j` on interval `j`. -/
noncomputable def subdivStep (φ : ℕ → ℝ) (j : ℕ) : ℝ :=
  (φ (j + 1) - φ j) / (subdivCount φ j : ℝ)
theorem subdivStep_def (φ : ℕ → ℝ) (j : ℕ) :
    subdivStep φ j = (φ (j + 1) - φ j) / (subdivCount φ j : ℝ) := by delta subdivStep; rfl
private lemma subdivStep_pos {φ : ℕ → ℝ} (hφ : StrictMono φ) (j : ℕ) : 0 < subdivStep φ j := by
  rw [subdivStep_def]
  exact div_pos (sub_pos.2 (hφ (Nat.lt_succ_self j))) (Nat.cast_pos.2 (subdivCount_pos φ j))

/-- Left slope parameter on subinterval `r` of `[φ j, φ (j + 1)]`. -/
noncomputable def subLeftSlope (d : ℕ → ℝ) (j r : ℕ) : ℝ := if r = 0 then d j else 0
/-- Right slope parameter on subinterval `r` of `[φ j, φ (j + 1)]`. -/
noncomputable def subRightSlope (φ d : ℕ → ℝ) (j r : ℕ) : ℝ :=
  if r + 1 = subdivCount φ j then d (j + 1) else 0
/-- Accumulated vertical offset inside interval `j` after `r` substeps. -/
noncomputable def subOffset (φ d : ℕ → ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => subOffset φ d j r +
      frankenstein (subdivStep φ j) (subLeftSlope d j r) (subRightSlope φ d j r) (subdivStep φ j)
/-- Cumulative objective value at node `φ j` (`0` at `j = 0`). -/
noncomputable def nodeVal (φ d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => nodeVal φ d j + subOffset φ d j (subdivCount φ j)
/-- Subinterval grid point `φ j + r * subdivStep φ j`. -/
noncomputable def subNode (φ : ℕ → ℝ) (j r : ℕ) : ℝ := φ j + (r : ℝ) * subdivStep φ j
/-- Vertical shift subtracted on the left cap so the cap meets `nodeVal φ d 0 = 0` at `φ 0`. -/
noncomputable def leftCapOffset (d : ℕ → ℝ) : ℝ := frankenstein (1 / 8) 0 (d 0) (1 / 8)
/-- Index of `[φ j, φ (j + 1))` containing `θ ≥ φ 0`. -/
noncomputable def intervalIndex (φ : ℕ → ℝ) (θ : ℝ) : ℕ := sInf {j : ℕ | θ < φ (j + 1)}
/-- Subinterval index `r < subdivCount φ j` inside `[φ j, φ (j + 1))`. -/
noncomputable def subintervalIndex (φ : ℕ → ℝ) (j : ℕ) (θ : ℝ) : ℕ :=
  min (subdivCount φ j - 1) ⌊(θ - φ j) / subdivStep φ j⌋₊

private lemma subNode_zero (φ : ℕ → ℝ) (j : ℕ) : subNode φ j 0 = φ j := by simp [subNode]
private lemma subNode_end (φ : ℕ → ℝ) (j : ℕ) :
    subNode φ j (subdivCount φ j) = φ (j + 1) := by
  have hne : (subdivCount φ j : ℝ) ≠ 0 := (Nat.cast_pos.2 (subdivCount_pos φ j)).ne'
  simp only [subNode, subdivStep_def]; field_simp [hne]; ring

private lemma subOffset_ge_half {φ : ℕ → ℝ} (hφ : StrictMono φ) (d : ℕ → ℝ) (j r : ℕ) :
    (r : ℝ) * subdivStep φ j / 2 ≤ subOffset φ d j r := by
  induction r with
  | zero => simp [subOffset]
  | succ r ih =>
    have hstep := frankenstein_end_ge (subdivStep_pos hφ j)
      (subLeftSlope d j r) (subRightSlope φ d j r)
    simp only [subOffset, Nat.cast_add, Nat.cast_one]; linarith
private lemma subOffset_nonneg {φ : ℕ → ℝ} (hφ : StrictMono φ) (d : ℕ → ℝ) (j r : ℕ) :
    0 ≤ subOffset φ d j r :=
  (div_nonneg (mul_nonneg (Nat.cast_nonneg r) (subdivStep_pos hφ j).le) (by norm_num)).trans
    (subOffset_ge_half hφ d j r)
private lemma nodeVal_ge {φ : ℕ → ℝ} (hφ : StrictMono φ) (d : ℕ → ℝ) (j : ℕ) :
    (φ j - φ 0) / 2 ≤ nodeVal φ d j := by
  induction j with
  | zero => simp [nodeVal]
  | succ j ih =>
    have hstep := subOffset_ge_half hφ d j (subdivCount φ j)
    have hprod : (subdivCount φ j : ℝ) * subdivStep φ j = φ (j + 1) - φ j := by
      have hne : (subdivCount φ j : ℝ) ≠ 0 := (Nat.cast_pos.2 (subdivCount_pos φ j)).ne'
      simp only [subdivStep_def]; field_simp [hne]
    rw [hprod] at hstep; simp only [nodeVal]; linarith
private lemma nodeVal_nonneg {φ : ℕ → ℝ} (hφ : StrictMono φ) (d : ℕ → ℝ) (j : ℕ) :
    0 ≤ nodeVal φ d j := by linarith [nodeVal_ge hφ d j, hφ.monotone (Nat.zero_le j)]

private lemma leftCapOffset_le (d : ℕ → ℝ) : leftCapOffset d ≤ 25 / 256 := by
  have hm : (0 : ℝ) < 1 / 8 := by norm_num
  rw [leftCapOffset, frankenstein_eq_p9_of_ge hm (knot_k8_lt_m hm (d 0)).le, p9]
  have hb := scaleB_pos (d 0)
  have hδb : -(1 : ℝ) ≤ d 0 / scaleB (d 0) :=
    neg_le.mp ((neg_le_abs _).trans (abs_div_scaleB_le_one (d 0)))
  have heq : -d 0 * (1 / 8) + (32 * scaleB (d 0) - 3) * d 0 * (1 / 8) / (32 * scaleB (d 0)) +
      22 * (1 / 8) / 32 - 3 * (1 / 8) * 0 / (32 * scaleA 0) =
      22 / 256 - (3 / 256) * (d 0 / scaleB (d 0)) := by field_simp [hb.ne']; ring
  rw [heq]; nlinarith

private lemma intervalIndex_spec {φ : ℕ → ℝ} (hφ : StrictMono φ) (hφ_top : Tendsto φ atTop atTop)
    {θ : ℝ} (hθ : φ 0 ≤ θ) : φ (intervalIndex φ θ) ≤ θ ∧ θ < φ (intervalIndex φ θ + 1) := by
  classical
  have hne : {j : ℕ | θ < φ (j + 1)}.Nonempty := by
    obtain ⟨n, hn⟩ := (hφ_top.eventually_gt_atTop θ).exists
    exact ⟨n, lt_of_lt_of_le hn (hφ.monotone (Nat.le_succ n))⟩
  refine ⟨?_, Nat.sInf_mem hne⟩
  cases hj : intervalIndex φ θ with
  | zero => exact hθ
  | succ k =>
    have hlt : k < sInf {j : ℕ | θ < φ (j + 1)} := by
      change k < intervalIndex φ θ; rw [hj]; exact Nat.lt_succ_self k
    simpa [Set.mem_ofPred_eq] using Nat.notMem_of_lt_sInf hlt

private lemma subintervalIndex_spec {φ : ℕ → ℝ} (hφ : StrictMono φ) {j : ℕ} {θ : ℝ}
    (hlo : φ j ≤ θ) (hhi : θ < φ (j + 1)) :
    subintervalIndex φ j θ < subdivCount φ j ∧
      subNode φ j (subintervalIndex φ j θ) ≤ θ ∧
      θ < subNode φ j (subintervalIndex φ j θ + 1) := by
  set N := subdivCount φ j; set h := subdivStep φ j
  have hh := subdivStep_pos hφ j
  have hnonneg : 0 ≤ (θ - φ j) / h := div_nonneg (sub_nonneg.2 hlo) hh.le
  set q := ⌊(θ - φ j) / h⌋₊
  have hlt_N : (θ - φ j) / h < (N : ℝ) := by
    rw [div_lt_iff₀ hh]
    have hne : (subdivCount φ j : ℝ) ≠ 0 := (Nat.cast_pos.2 (subdivCount_pos φ j)).ne'
    have hprod : (N : ℝ) * h = φ (j + 1) - φ j := by
      dsimp only [N, h]; rw [subdivStep_def]; field_simp [hne]
    linarith
  have hq_lt_N : q < N := Nat.cast_lt.1 ((Nat.floor_le hnonneg).trans_lt hlt_N)
  have hidx_eq : subintervalIndex φ j θ = q := by
    simp only [subintervalIndex]; exact min_eq_right (Nat.le_sub_one_of_lt hq_lt_N)
  rw [hidx_eq]
  refine ⟨hq_lt_N, ?_, ?_⟩
  · have h2 : (q : ℝ) * h ≤ θ - φ j := (le_div_iff₀ hh).1 (Nat.floor_le hnonneg)
    simp only [subNode]; linarith
  · have h2 : θ - φ j < ((q : ℝ) + 1) * h := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one _)
    simp only [subNode, Nat.cast_add, Nat.cast_one]; linarith

/-- Concatenated smooth objective `F : ℝ → ℝ` matching `deriv F (φ j) = -d j` at every `φ j`. -/
noncomputable def concatObjective (φ d : ℕ → ℝ) (θ : ℝ) : ℝ :=
  if θ ≤ φ 0 - 1 / 8 then -leftCapOffset d
  else if θ < φ 0 then frankenstein (1 / 8) 0 (d 0) (θ - (φ 0 - 1 / 8)) - leftCapOffset d
  else
    let j := intervalIndex φ θ
    let r := subintervalIndex φ j θ
    nodeVal φ d j + subOffset φ d j r +
      frankenstein (subdivStep φ j) (subLeftSlope d j r) (subRightSlope φ d j r)
        (θ - subNode φ j r)

theorem concatObjective_def (φ d : ℕ → ℝ) :
    concatObjective φ d = fun θ ↦
      if θ ≤ φ 0 - 1 / 8 then -leftCapOffset d
      else if θ < φ 0 then frankenstein (1 / 8) 0 (d 0) (θ - (φ 0 - 1 / 8)) - leftCapOffset d
      else
        let j := intervalIndex φ θ
        let r := subintervalIndex φ j θ
        nodeVal φ d j + subOffset φ d j r +
          frankenstein (subdivStep φ j) (subLeftSlope d j r) (subRightSlope φ d j r)
            (θ - subNode φ j r) := by
  delta concatObjective; rfl

@[simp, grind =]
theorem concatObjective_apply (φ d : ℕ → ℝ) (θ : ℝ) :
    concatObjective φ d θ =
      if θ ≤ φ 0 - 1 / 8 then -leftCapOffset d
      else if θ < φ 0 then frankenstein (1 / 8) 0 (d 0) (θ - (φ 0 - 1 / 8)) - leftCapOffset d
      else
        let j := intervalIndex φ θ
        let r := subintervalIndex φ j θ
        nodeVal φ d j + subOffset φ d j r +
          frankenstein (subdivStep φ j) (subLeftSlope d j r) (subRightSlope φ d j r)
            (θ - subNode φ j r) := by
  rw [concatObjective_def]

private lemma concatObjective_eqOn_leftCap (φ d : ℕ → ℝ) {θ : ℝ} (hθ : θ ≤ φ 0 - 1 / 8) :
    concatObjective φ d θ = -leftCapOffset d := by rw [concatObjective_apply, ite_eq_left hθ]

private lemma concatObjective_eqOn_leftBlock (φ d : ℕ → ℝ) {θ : ℝ}
    (h1 : φ 0 - 1 / 8 ≤ θ) (h2 : θ < φ 0) :
    concatObjective φ d θ =
      frankenstein (1 / 8) 0 (d 0) (θ - (φ 0 - 1 / 8)) - leftCapOffset d := by
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · rw [concatObjective_eqOn_leftCap φ d le_rfl, sub_self, frankenstein_zero (by norm_num),
      zero_sub]
  · rw [concatObjective_apply, ite_eq_right (not_le.mpr h1'), ite_eq_left h2]

private lemma concatObjective_eq_nodeVal {φ : ℕ → ℝ} (hφ : StrictMono φ)
    (hφ_top : Tendsto φ atTop atTop) (d : ℕ → ℝ) (j : ℕ) :
    concatObjective φ d (φ j) = nodeVal φ d j := by
  have hge : φ 0 ≤ φ j := hφ.monotone (Nat.zero_le j)
  rw [concatObjective_apply, ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hge)]
  have hspec := intervalIndex_spec hφ hφ_top hge
  have hj_eq : intervalIndex φ (φ j) = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : φ (intervalIndex φ (φ j) + 1) ≤ φ j := hφ.monotone hlt; linarith [hspec.2]
    · have := hφ.monotone hgt; have := hφ (Nat.lt_succ_self j); linarith [hspec.1]
  have hr : subintervalIndex φ j (φ j) = 0 := by simp [subintervalIndex, Nat.floor_zero]
  dsimp only
  rw [hj_eq, hr, subOffset, subNode_zero, sub_self, frankenstein_zero (subdivStep_pos hφ j),
    add_zero, add_zero]

private lemma concatObjective_eqOn_subblock {φ : ℕ → ℝ} (hφ : StrictMono φ)
    (hφ_top : Tendsto φ atTop atTop) (d : ℕ → ℝ) {j r : ℕ} (hr : r < subdivCount φ j)
    {θ : ℝ} (hlo : subNode φ j r ≤ θ) (hhi : θ < subNode φ j (r + 1)) :
    concatObjective φ d θ =
      nodeVal φ d j + subOffset φ d j r +
        frankenstein (subdivStep φ j) (subLeftSlope d j r) (subRightSlope φ d j r)
          (θ - subNode φ j r) := by
  have hh := subdivStep_pos hφ j
  have hj_lo : φ j ≤ θ :=
    (by simp only [subNode]; nlinarith [hh.le] : φ j ≤ subNode φ j r).trans hlo
  have hj_hi : θ < φ (j + 1) := by
    have hle : subNode φ j (r + 1) ≤ subNode φ j (subdivCount φ j) := by
      simp only [subNode, Nat.cast_add, Nat.cast_one]
      have hcast : (r : ℝ) + 1 ≤ subdivCount φ j := by exact_mod_cast hr
      nlinarith [hh.le]
    rw [subNode_end] at hle; exact hhi.trans_le hle
  have hge0 : φ 0 ≤ θ := (hφ.monotone (Nat.zero_le j)).trans hj_lo
  rw [concatObjective_apply, ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hge0)]
  have hspec := intervalIndex_spec hφ hφ_top hge0
  have hj_eq : intervalIndex φ θ = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : φ (intervalIndex φ θ + 1) ≤ φ j := hφ.monotone hlt; linarith [hspec.2]
    · have := hφ.monotone hgt; linarith [hspec.1]
  have hq : ⌊(θ - φ j) / subdivStep φ j⌋₊ = r := by
    have h1 : (r : ℝ) ≤ (θ - φ j) / subdivStep φ j := by
      rw [le_div_iff₀ hh]; simp only [subNode] at hlo; linarith
    have h2 : (θ - φ j) / subdivStep φ j < (r : ℝ) + 1 := by
      rw [div_lt_iff₀ hh]; simp only [subNode, Nat.cast_add, Nat.cast_one] at hhi; linarith
    exact (Nat.floor_eq_iff (by positivity)).mpr ⟨h1, h2⟩
  have hr_eq : subintervalIndex φ j θ = r := by
    simp only [subintervalIndex, hq]; exact min_eq_right (Nat.le_sub_one_of_lt hr)
  dsimp only; rw [hj_eq, hr_eq]

private lemma concatObjective_affine_leftCap (φ d : ℕ → ℝ) :
    ∃ ρL > 0, ∀ θ ∈ Set.Ioo (φ 0 - ρL) (φ 0),
      concatObjective φ d θ = nodeVal φ d 0 - d 0 * (θ - φ 0) := by
  set ρL := (1 / 8 : ℝ) / (16 * scaleB (d 0))
  refine ⟨ρL, div_pos (by norm_num) (mul_pos (by norm_num) (scaleB_pos (d 0))), fun θ hθ ↦ ?_⟩
  have hge_cap : φ 0 - 1 / 8 ≤ θ := by
    have h16 : (1 : ℝ) ≤ 16 * scaleB (d 0) := by
      nlinarith [show (1 : ℝ) ≤ scaleB (d 0) from le_max_right _ _]
    have hle : ρL ≤ 1 / 8 := div_le_self (by norm_num) h16
    linarith [hθ.1]
  rw [concatObjective_eqOn_leftBlock φ d hge_cap hθ.2]
  have harg_ge : (16 * scaleB (d 0) - 1) * (1 / 8) / (16 * scaleB (d 0)) ≤ θ - (φ 0 - 1 / 8) := by
    rw [show (16 * scaleB (d 0) - 1) * (1 / 8) / (16 * scaleB (d 0)) = (1 / 8 : ℝ) - ρL by
      simp only [ρL]; field_simp [(scaleB_pos (d 0)).ne']]; linarith [hθ.1]
  rw [frankenstein_eq_p9_of_ge (by norm_num) harg_ge, p9,
    show leftCapOffset d = p9 (1 / 8) 0 (d 0) (1 / 8) from by
      rw [leftCapOffset, frankenstein_eq_p9_of_ge (by norm_num)
        (knot_k8_lt_m (by norm_num) (d 0)).le], p9, nodeVal]
  ring

private lemma concatObjective_affine_right {φ : ℕ → ℝ} (hφ : StrictMono φ)
    (hφ_top : Tendsto φ atTop atTop) (d : ℕ → ℝ) {j r : ℕ} (hr : r < subdivCount φ j) :
    ∃ ρR > 0, ∀ θ ∈ Set.Ico (subNode φ j r) (subNode φ j r + ρR),
      concatObjective φ d θ =
        nodeVal φ d j + subOffset φ d j r - subLeftSlope d j r * (θ - subNode φ j r) := by
  have hh := subdivStep_pos hφ j
  set ρR := subdivStep φ j / (16 * scaleA (subLeftSlope d j r))
  refine ⟨ρR, div_pos hh (mul_pos (by norm_num) (scaleA_pos _)), fun θ hθ ↦ ?_⟩
  have hlt1 : θ < subNode φ j (r + 1) := by
    have h1 : subNode φ j (r + 1) - subNode φ j r = subdivStep φ j := by
      simp only [subNode, Nat.cast_add, Nat.cast_one]; ring
    have h16 : (1 : ℝ) ≤ 16 * scaleA (subLeftSlope d j r) := by
      nlinarith [show (1 : ℝ) ≤ scaleA (subLeftSlope d j r) from le_max_right _ _]
    have h2 : ρR ≤ subdivStep φ j := div_le_self hh.le h16
    linarith [hθ.2]
  rw [concatObjective_eqOn_subblock hφ hφ_top d hr hθ.1 hlt1,
    frankenstein_eq_p1_of_lt (by linarith [hθ.2] : θ - subNode φ j r < ρR), p1]
  ring

private lemma concatObjective_affine_left {φ : ℕ → ℝ} (hφ : StrictMono φ)
    (hφ_top : Tendsto φ atTop atTop) (d : ℕ → ℝ) {j r : ℕ} (hr_pos : 0 < r)
    (hr : r ≤ subdivCount φ j) :
    ∃ ρL > 0, ∀ θ ∈ Set.Ioo (subNode φ j r - ρL) (subNode φ j r),
      concatObjective φ d θ =
        (if r = subdivCount φ j then nodeVal φ d (j + 1) else nodeVal φ d j + subOffset φ d j r) -
          (if r = subdivCount φ j then d (j + 1) else 0) * (θ - subNode φ j r) := by
  have hh := subdivStep_pos hφ j
  set r' := r - 1; have hr'_succ : r' + 1 = r := Nat.sub_add_cancel hr_pos
  have hr'_lt : r' < subdivCount φ j := by omega
  set ρL := subdivStep φ j / (16 * scaleB (subRightSlope φ d j r'))
  refine ⟨ρL, div_pos hh (mul_pos (by norm_num) (scaleB_pos _)), fun θ hθ ↦ ?_⟩
  have hdiff : subNode φ j r - subNode φ j r' = subdivStep φ j := by
    simp only [subNode, ← hr'_succ, Nat.cast_add, Nat.cast_one]; ring
  have hge_r' : subNode φ j r' ≤ θ := by
    have h16 : (1 : ℝ) ≤ 16 * scaleB (subRightSlope φ d j r') := by
      nlinarith [show (1 : ℝ) ≤ scaleB (subRightSlope φ d j r') from le_max_right _ _]
    have hle : ρL ≤ subdivStep φ j := div_le_self hh.le h16
    linarith [hθ.1]
  rw [concatObjective_eqOn_subblock hφ hφ_top d hr'_lt hge_r' (hr'_succ ▸ hθ.2)]
  have harg_ge : (16 * scaleB (subRightSlope φ d j r') - 1) * subdivStep φ j /
      (16 * scaleB (subRightSlope φ d j r')) ≤ θ - subNode φ j r' := by
    rw [show (16 * scaleB (subRightSlope φ d j r') - 1) * subdivStep φ j /
        (16 * scaleB (subRightSlope φ d j r')) = subdivStep φ j - ρL by
      simp only [ρL]; field_simp [(scaleB_pos _).ne']]
    linarith [hθ.1]
  rw [frankenstein_eq_p9_of_ge hh harg_ge, p9]
  have hp9_end : frankenstein (subdivStep φ j) (subLeftSlope d j r') (subRightSlope φ d j r')
      (subdivStep φ j) = p9 (subdivStep φ j) (subLeftSlope d j r') (subRightSlope φ d j r')
      (subdivStep φ j) := frankenstein_eq_p9_of_ge hh (knot_k8_lt_m hh _).le
  have harg_diff : θ - subNode φ j r' = (θ - subNode φ j r) + subdivStep φ j := by linarith
  by_cases hlast : r = subdivCount φ j
  · rw [ite_eq_left hlast, ite_eq_left hlast]
    have hslope : subRightSlope φ d j r' = d (j + 1) := by simp [subRightSlope, hr'_succ, hlast]
    have hnode : nodeVal φ d (j + 1) = nodeVal φ d j + subOffset φ d j r' +
        p9 (subdivStep φ j) (subLeftSlope d j r') (subRightSlope φ d j r') (subdivStep φ j) := by
      conv_lhs => rw [nodeVal, ← hlast, ← hr'_succ, subOffset]
      rw [hp9_end, add_assoc]
    rw [hnode, p9, harg_diff, hslope]; ring
  · rw [ite_eq_right hlast, ite_eq_right hlast]
    have hslope : subRightSlope φ d j r' = 0 := by simp [subRightSlope, hr'_succ, hlast]
    have hsub : subOffset φ d j r = subOffset φ d j r' +
        p9 (subdivStep φ j) (subLeftSlope d j r') (subRightSlope φ d j r') (subdivStep φ j) := by
      conv_lhs => rw [← hr'_succ, subOffset]
      rw [hp9_end]
    rw [hsub, p9, harg_diff, hslope]; ring

private lemma concatObjective_affine_at_subNode {φ : ℕ → ℝ} (hφ : StrictMono φ)
    (hφ_top : Tendsto φ atTop atTop) (d : ℕ → ℝ) {j r : ℕ} (hr : r < subdivCount φ j) :
    ∃ ρ > 0, ∀ θ ∈ Metric.ball (subNode φ j r) ρ,
      concatObjective φ d θ =
        nodeVal φ d j + subOffset φ d j r - subLeftSlope d j r * (θ - subNode φ j r) := by
  obtain ⟨ρR, hρR, haffR⟩ := concatObjective_affine_right hφ hφ_top d hr
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hleft : ∃ ρL > 0, ∀ θ ∈ Set.Ioo (φ j - ρL) (φ j),
        concatObjective φ d θ = nodeVal φ d j - d j * (θ - φ j) := by
      cases j with
      | zero => exact concatObjective_affine_leftCap φ d
      | succ j' =>
        obtain ⟨ρL, hρL, haffL⟩ :=
          concatObjective_affine_left hφ hφ_top d (subdivCount_pos φ j') le_rfl
        refine ⟨ρL, hρL, fun θ hθ ↦ ?_⟩
        have hval := haffL θ (by rw [subNode_end]; exact hθ)
        rwa [ite_eq_left rfl, ite_eq_left rfl, subNode_end] at hval
    obtain ⟨ρL, hρL, haffL⟩ := hleft
    refine ⟨min ρL ρR, lt_min hρL hρR, fun θ hθ ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hθ
    rw [subNode_zero, subOffset, add_zero, subLeftSlope, ite_eq_left (rfl : (0 : ℕ) = 0)]
    rcases lt_or_ge θ (φ j) with hL | hR
    · exact haffL θ ⟨by linarith [min_le_left ρL ρR, subNode_zero φ j], hL⟩
    · have hval := haffR θ (by rw [subNode_zero]; exact
        ⟨hR, by linarith [min_le_right ρL ρR, subNode_zero φ j]⟩)
      rwa [subNode_zero, subOffset, add_zero, subLeftSlope,
        ite_eq_left (rfl : (0 : ℕ) = 0)] at hval
  · obtain ⟨ρL, hρL, haffL⟩ := concatObjective_affine_left hφ hφ_top d hr_pos hr.le
    refine ⟨min ρL ρR, lt_min hρL hρR, fun θ hθ ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hθ
    rcases lt_or_ge θ (subNode φ j r) with hL | hR
    · have hval := haffL θ ⟨by linarith [min_le_left ρL ρR], hL⟩
      rw [ite_eq_right hr.ne, ite_eq_right hr.ne] at hval
      rwa [subLeftSlope, ite_eq_right hr_pos.ne']
    · exact haffR θ ⟨hR, by linarith [min_le_right ρL ρR]⟩

private lemma local_model_of_affine {f : ℝ → ℝ} {x ρ C S : ℝ} (hρ : 0 < ρ)
    (haff : ∀ y ∈ Metric.ball x ρ, f y = C - S * (y - x)) :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ LocallyLipschitz (deriv g) ∧ f =ᶠ[𝓝 x] g := by
  refine ⟨fun y ↦ C - S * (y - x),
    (differentiable_const _).sub ((differentiable_const _).mul (differentiable_id.sub_const _)),
    ?_, eventually_of_mem (Metric.ball_mem_nhds x hρ) haff⟩
  have hd : deriv (fun y ↦ C - S * (y - x)) = fun _ ↦ -S := funext fun y ↦ by
    have h1 := (hasDerivAt_const y C).sub (((hasDerivAt_id y).sub_const x).const_mul S)
    exact ((h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring)).deriv
  rw [hd]; exact locallyLipschitz_const_real (-S)

private lemma locallyLipschitz_shift_sub {g : ℝ → ℝ} (hg : LocallyLipschitz g) (c : ℝ) :
    LocallyLipschitz (fun y : ℝ ↦ g (y - c)) :=
  hg.comp ((contDiff_id.sub contDiff_const : ContDiff ℝ 1 (fun y : ℝ ↦ y - c)).locallyLipschitz)

private lemma concatObjective_local_model {φ : ℕ → ℝ} (hφ : StrictMono φ)
    (hφ_top : Tendsto φ atTop atTop) (d : ℕ → ℝ) (θ : ℝ) :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ LocallyLipschitz (deriv g) ∧
      concatObjective φ d =ᶠ[𝓝 θ] g := by
  by_cases hcap : θ < φ 0 - 1 / 8
  · refine ⟨fun _ ↦ -leftCapOffset d, differentiable_const _, ?_,
      eventually_of_mem (Iio_mem_nhds hcap) fun _ hy ↦ concatObjective_eqOn_leftCap φ d hy.le⟩
    simpa only [deriv_const'] using locallyLipschitz_const_real 0
  · push Not at hcap
    rcases eq_or_lt_of_le hcap with rfl | hgt_cap
    · set ρ := (1 / 8 : ℝ) / (16 * scaleA 0)
      have hρ : 0 < ρ := div_pos (by norm_num) (mul_pos (by norm_num) (scaleA_pos 0))
      have hρ_le : ρ ≤ 1 / 8 := by
        have h16 : (1 : ℝ) ≤ 16 * scaleA 0 := by
          nlinarith [show (1 : ℝ) ≤ scaleA 0 from le_max_right _ _]
        exact div_le_self (by norm_num) h16
      refine ⟨fun _ ↦ -leftCapOffset d, differentiable_const _,
        by simpa only [deriv_const'] using locallyLipschitz_const_real 0,
        eventually_of_mem (Iio_mem_nhds (lt_add_of_pos_right (φ 0 - 1 / 8) hρ)) fun y hy ↦ ?_⟩
      rcases le_or_gt y (φ 0 - 1 / 8) with hy_le | hy_gt
      · exact concatObjective_eqOn_leftCap φ d hy_le
      · rw [concatObjective_eqOn_leftBlock φ d hy_gt.le (by linarith [hy.out]),
          frankenstein_eq_p1_of_lt (by linarith [hy.out] : y - (φ 0 - 1 / 8) < ρ), p1, neg_zero,
          zero_mul, zero_sub]
    · by_cases hlt0 : θ < φ 0
      · set g : ℝ → ℝ := fun y ↦
          frankenstein (1 / 8) 0 (d 0) (y - (φ 0 - 1 / 8)) - leftCapOffset d
        have hm8 : (0 : ℝ) < 1 / 8 := by norm_num
        have hg_deriv : deriv g = fun y ↦
            deriv (frankenstein (1 / 8) 0 (d 0)) (y - (φ 0 - 1 / 8)) := funext fun y ↦ by
          have h1 : HasDerivAt (fun t ↦ t - (φ 0 - 1 / 8)) 1 y := by
            simpa using (hasDerivAt_id y).sub_const (φ 0 - 1 / 8)
          have h2 := ((differentiable_frankenstein hm8 0 (d 0) _).hasDerivAt).comp y h1
          exact (by simpa [g] using h2.sub_const (leftCapOffset d) :
            HasDerivAt g (deriv (frankenstein (1 / 8) 0 (d 0)) (y - (φ 0 - 1 / 8))) y).deriv
        refine ⟨g, ((differentiable_frankenstein hm8 0 (d 0)).comp
            (differentiable_id.sub_const _)).sub_const _, ?_,
          eventually_of_mem (Ioo_mem_nhds hgt_cap hlt0) fun _ hy ↦
            concatObjective_eqOn_leftBlock φ d hy.1.le hy.2⟩
        rw [hg_deriv]
        exact locallyLipschitz_shift_sub (locallyLipschitz_deriv_frankenstein hm8 0 (d 0)) _
      · push Not at hlt0
        obtain ⟨hj_lo, hj_hi⟩ := intervalIndex_spec hφ hφ_top hlt0
        set j := intervalIndex φ θ
        obtain ⟨hr_lt, hr_lo, hr_hi⟩ := subintervalIndex_spec hφ hj_lo hj_hi
        set r := subintervalIndex φ j θ
        rcases eq_or_lt_of_le hr_lo with heq_lo | hgt_lo
        · obtain ⟨ρ, hρ, haff⟩ := concatObjective_affine_at_subNode hφ hφ_top d hr_lt
          rw [← heq_lo]; exact local_model_of_affine hρ haff
        · set c := nodeVal φ d j + subOffset φ d j r; set h := subdivStep φ j
          set sl := subLeftSlope d j r; set sr := subRightSlope φ d j r
          set g : ℝ → ℝ := fun y ↦ c + frankenstein h sl sr (y - subNode φ j r)
          have hh := subdivStep_pos hφ j
          have hg_deriv : deriv g = fun y ↦ deriv (frankenstein h sl sr) (y - subNode φ j r) :=
            funext fun y ↦ by
              have h1 : HasDerivAt (fun t ↦ t - subNode φ j r) 1 y := by
                simpa using (hasDerivAt_id y).sub_const (subNode φ j r)
              have h2 := ((differentiable_frankenstein hh sl sr _).hasDerivAt).comp y h1
              exact (by simpa [g] using h2.const_add c :
                HasDerivAt g (deriv (frankenstein h sl sr) (y - subNode φ j r)) y).deriv
          refine ⟨g, (differentiable_const _).add
              ((differentiable_frankenstein hh sl sr).comp (differentiable_id.sub_const _)), ?_,
            eventually_of_mem (Ioo_mem_nhds hgt_lo hr_hi) fun _ hy ↦
              concatObjective_eqOn_subblock hφ hφ_top d hr_lt hy.1.le hy.2⟩
          rw [hg_deriv]
          exact locallyLipschitz_shift_sub (locallyLipschitz_deriv_frankenstein hh sl sr) _

/-- `concatObjective φ d` is differentiable everywhere on `ℝ` for strictly increasing unbounded
`φ`. -/
theorem differentiable_concatObjective {φ : ℕ → ℝ} (hφ : StrictMono φ)
    (hφ_top : Tendsto φ atTop atTop) (d : ℕ → ℝ) :
    Differentiable ℝ (concatObjective φ d) := fun θ ↦ by
  obtain ⟨g, hg_diff, _, heq⟩ := concatObjective_local_model hφ hφ_top d θ
  exact (hg_diff θ).congr_of_eventuallyEq heq

/-- The derivative of `concatObjective φ d` is locally Lipschitz on `ℝ`. -/
theorem locallyLipschitz_deriv_concatObjective {φ : ℕ → ℝ} (hφ : StrictMono φ)
    (hφ_top : Tendsto φ atTop atTop) (d : ℕ → ℝ) :
    LocallyLipschitz (deriv (concatObjective φ d)) := by
  refine locallyLipschitz_of_local_agree fun θ ↦ ?_
  obtain ⟨g, _, hg_lip, heq⟩ := concatObjective_local_model hφ hφ_top d θ
  exact ⟨deriv g, hg_lip, heq.deriv⟩

/-- `concatObjective φ d` is locally Lipschitz smooth on `ℝ` (`IsLocallyLipSmooth`). -/
theorem isLocallyLipSmooth_concatObjective {φ : ℕ → ℝ} (hφ : StrictMono φ)
    (hφ_top : Tendsto φ atTop atTop) (d : ℕ → ℝ) :
    IsLocallyLipSmooth (concatObjective φ d) := by
  rw [isLocallyLipSmooth_iff]
  refine ⟨differentiable_concatObjective hφ hφ_top d, ?_⟩
  rw [show ∇ (concatObjective φ d) = deriv (concatObjective φ d) from
    funext fun _ ↦ gradient_eq_deriv']
  exact locallyLipschitz_deriv_concatObjective hφ hφ_top d

/-- At each node `φ j`, `deriv (concatObjective φ d) (φ j) = -d j`. -/
theorem deriv_concatObjective_at_node {φ : ℕ → ℝ} (hφ : StrictMono φ)
    (hφ_top : Tendsto φ atTop atTop) (d : ℕ → ℝ) (j : ℕ) :
    deriv (concatObjective φ d) (φ j) = -d j := by
  obtain ⟨ρ, hρ, haff⟩ := concatObjective_affine_at_subNode hφ hφ_top d (subdivCount_pos φ j)
  rw [subNode_zero, subOffset, add_zero, subLeftSlope, ite_eq_left (rfl : (0 : ℕ) = 0)] at haff
  have heq : concatObjective φ d =ᶠ[𝓝 (φ j)] fun θ ↦ nodeVal φ d j - d j * (θ - φ j) :=
    eventually_of_mem (Metric.ball_mem_nhds (φ j) hρ) haff
  rw [heq.deriv_eq]
  have h1 := (hasDerivAt_const (φ j) (nodeVal φ d j)).sub
    (((hasDerivAt_id (φ j)).sub_const (φ j)).const_mul (d j))
  exact ((h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by ring)).deriv

/-- At each node `φ j`, `∇ (concatObjective φ d) (φ j) = -d j`. -/
theorem gradient_concatObjective_at_node {φ : ℕ → ℝ} (hφ : StrictMono φ)
    (hφ_top : Tendsto φ atTop atTop) (d : ℕ → ℝ) (j : ℕ) :
    ∇ (concatObjective φ d) (φ j) = -d j := by
  rw [gradient_eq_deriv']; exact deriv_concatObjective_at_node hφ hφ_top d j

/-- At each node `φ j`, `concatObjective φ d` has gradient `-d j`. -/
theorem hasGradientAt_concatObjective_at_node {φ : ℕ → ℝ} (hφ : StrictMono φ)
    (hφ_top : Tendsto φ atTop atTop) (d : ℕ → ℝ) (j : ℕ) :
    HasGradientAt (concatObjective φ d) (-d j) (φ j) := by
  rw [← gradient_concatObjective_at_node hφ hφ_top d j]
  exact (differentiable_concatObjective hφ hφ_top d (φ j)).hasGradientAt

/-- `concatObjective φ d θ ≥ -1 / 8` everywhere on `ℝ`. -/
theorem concatObjective_ge_neg_div_eight {φ : ℕ → ℝ} (hφ : StrictMono φ)
    (hφ_top : Tendsto φ atTop atTop) (d : ℕ → ℝ) (θ : ℝ) :
    -(1 / 8 : ℝ) ≤ concatObjective φ d θ := by
  by_cases hcap : θ ≤ φ 0 - 1 / 8
  · rw [concatObjective_eqOn_leftCap φ d hcap]; linarith [leftCapOffset_le d]
  · push Not at hcap
    by_cases hlt0 : θ < φ 0
    · rw [concatObjective_eqOn_leftBlock φ d hcap.le hlt0]
      have harg : θ - (φ 0 - 1 / 8) ∈ Set.Icc 0 (1 / 8 : ℝ) := ⟨by linarith, by linarith⟩
      have hnn := frankenstein_ge_neg_div_eight (by norm_num : (0 : ℝ) < 1 / 8) 0 (d 0) harg
      linarith [leftCapOffset_le d]
    · push Not at hlt0
      obtain ⟨hj_lo, hj_hi⟩ := intervalIndex_spec hφ hφ_top hlt0
      set j := intervalIndex φ θ
      obtain ⟨hr_lt, hr_lo, hr_hi⟩ := subintervalIndex_spec hφ hj_lo hj_hi
      set r := subintervalIndex φ j θ
      have hh := subdivStep_pos hφ j
      have hh1 : subdivStep φ j ≤ 1 := by
        rw [subdivStep_def, div_le_one (Nat.cast_pos.2 (subdivCount_pos φ j))]
        exact (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
      have hsub_step : subNode φ j (r + 1) - subNode φ j r = subdivStep φ j := by
        simp only [subNode, Nat.cast_add, Nat.cast_one]; ring
      have harg : θ - subNode φ j r ∈ Set.Icc 0 (subdivStep φ j) :=
        ⟨sub_nonneg.2 hr_lo, by linarith⟩
      have hf_ge :=
        frankenstein_ge_neg_div_eight hh (subLeftSlope d j r) (subRightSlope φ d j r) harg
      have hnv := nodeVal_nonneg hφ d j
      have hso := subOffset_nonneg hφ d j r
      rw [concatObjective_eqOn_subblock hφ hφ_top d hr_lt hr_lo hr_hi]; linarith

/-- At each node `φ j`, `concatObjective φ d (φ j) ≥ (φ j - φ 0) / 2`. -/
theorem concatObjective_at_node_ge {φ : ℕ → ℝ} (hφ : StrictMono φ)
    (hφ_top : Tendsto φ atTop atTop) (d : ℕ → ℝ) (j : ℕ) :
    (φ j - φ 0) / 2 ≤ concatObjective φ d (φ j) := by
  rw [concatObjective_eq_nodeVal hφ hφ_top d j]; exact nodeVal_ge hφ d j

/-- Existence of a locally Lipschitz smooth, lower-bounded objective `F : ℝ → ℝ` with prescribed
derivatives `-d j` and linear growth `(φ j - φ 0) / 2 ≤ F (φ j)` along any strictly increasing
unbounded node sequence `φ : ℕ → ℝ`. -/
theorem lemma_existence_of_objective {φ : ℕ → ℝ} (hφ : StrictMono φ)
    (hφ_top : Tendsto φ atTop atTop) (d : ℕ → ℝ) :
    ∃ F : ℝ → ℝ, IsLocallyLipSmooth F ∧ IsLowerBounded F (-(1 / 8 : ℝ)) ∧
      (∀ j : ℕ, deriv F (φ j) = -d j) ∧ (∀ j : ℕ, ∇ F (φ j) = -d j) ∧
      (∀ θ : ℝ, -(1 / 8 : ℝ) ≤ F θ) ∧ (∀ j : ℕ, (φ j - φ 0) / 2 ≤ F (φ j)) := by
  refine ⟨concatObjective φ d, isLocallyLipSmooth_concatObjective hφ hφ_top d, ?_,
    fun j ↦ deriv_concatObjective_at_node hφ hφ_top d j,
    fun j ↦ gradient_concatObjective_at_node hφ hφ_top d j,
    concatObjective_ge_neg_div_eight hφ hφ_top d, concatObjective_at_node_ge hφ hφ_top d⟩
  rw [isLowerBounded_iff]
  exact ⟨(differentiable_concatObjective hφ hφ_top d).continuous,
    concatObjective_ge_neg_div_eight hφ hφ_top d⟩

end ConcatenatedObjective

end Papers.arxiv_2503_03526
