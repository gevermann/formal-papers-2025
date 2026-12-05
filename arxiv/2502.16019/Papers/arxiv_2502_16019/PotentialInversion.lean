module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter M. Koolen, Muriel Felipe
   Pérez-Ortiz, Tyron Lardy, "A Generalisation of Ville's Inequality to Monotonic Lower Bounds
   and Thresholds", arXiv:2502.16019, https://arxiv.org/abs/2502.16019. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2502_16019.PotentialLowerBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Convex Tangent Inversion and Remainders for the Error-Function Potential

This module formalizes convex tangent inversion of `potentialLowerBound` and the properties of
the exact remainder `invertRemainder` and printed remainder `printedInvertRemainder`, yielding
`\label{lem:invert_ell}` and `\label{lem:invert_I}` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_16019.invertRemainder`,
  `Papers.arxiv_2502_16019.printedInvertRemainder`
* `Papers.arxiv_2502_16019.abs_le_of_potentialLowerBound_le`,
  `Papers.arxiv_2502_16019.abs_le_sqrt_add_invertRemainder_of_potentialLowerBound_le`
* `Papers.arxiv_2502_16019.invertRemainder_le_inv_sqrt_two`,
  `Papers.arxiv_2502_16019.strictMonoOn_invertRemainder_Ioi`,
  `Papers.arxiv_2502_16019.isEquivalent_invertRemainder_sub_atTop`
* `Papers.arxiv_2502_16019.printedInvertRemainder_le_inv_sqrt_two`,
  `Papers.arxiv_2502_16019.not_monotoneOn_printedInvertRemainder_Ioi`
* `Papers.arxiv_2502_16019.abs_le_of_erfPotential_integral_le`,
  `Papers.arxiv_2502_16019.abs_le_printed_of_erfPotential_integral_le`,
  `Papers.arxiv_2502_16019.abs_le_inv_sqrt_two_of_erfPotential_integral_le`

## Formalization Notes

* In `\label{lem:invert_I}` (`main.tex` lines 771–788) and `\label{lem:invert_ell}` (`main.tex`
  lines 958–976), evaluating `(τ - ℓ(ξ)) / ℓ'(ξ)` at `ξ = √(2 ln(1 + √2 τ))` yields
  `√(τ / (τ + 1 / √2))` (`invertRemainder`), whereas the printed display writes
  `√(τ / (τ + 2√2))` (`printedInvertRemainder`). While
  `invertRemainder τ < printedInvertRemainder τ ≤ 1 / √2` for all `τ > 0`, `printedInvertRemainder`
  is not monotone on `(0, ∞)` (`not_monotoneOn_printedInvertRemainder_Ioi`), whereas
  `invertRemainder` is strictly increasing (`strictMonoOn_invertRemainder_Ioi`).
* In the proof of `\label{lem:lower_bound_I}` (`main.tex` lines 1025 and 1036), `sech(w)` and
  `exp(-v(x) w²)` are typographical slips for `sech²(w)` and `exp(-v(x) w² / 2)`.
* In the proof of `\label{lem:invert_ell}` (`main.tex` lines 1107–1108), the numerator of the
  displayed specialization writes `√(2 ln(1 + √2 τ)) - ℓ(...)` in place of `τ - ℓ(...)`.
-/

public section

open MeasureTheory Filter Set Real Asymptotics
open scoped Topology

namespace Papers.arxiv_2502_16019

private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
  have h : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
  exact h.exp.congr_deriv (by ring)

private lemma one_lt_add_exp_neg {x : ℝ} (hx : 0 < x) : 1 < x + Real.exp (-x) := by
  have h1 : 1 - x < Real.exp (-x) := by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')]
  linarith

/-- Exact remainder `(τ - ℓ(ξ)) / ℓ'(ξ)` from convex tangent inversion of `potentialLowerBound`
at `ξ = √(2 log(1 + √2 τ))`. -/
noncomputable def invertRemainder (τ : ℝ) : ℝ :=
  let L := Real.log (1 + Real.sqrt 2 * τ)
  let s := Real.sqrt (τ / (τ + 1 / Real.sqrt 2))
  τ * (1 - s / Real.sqrt L) /
    ((1 / (2 * L)) * ((1 + Real.sqrt 2 * τ) * (2 * L - 1) + L + 1) * s)

/-- Defining formula for `invertRemainder`. -/
theorem invertRemainder_def (τ : ℝ) :
    invertRemainder τ =
      let L := Real.log (1 + Real.sqrt 2 * τ)
      let s := Real.sqrt (τ / (τ + 1 / Real.sqrt 2))
      τ * (1 - s / Real.sqrt L) /
        ((1 / (2 * L)) * ((1 + Real.sqrt 2 * τ) * (2 * L - 1) + L + 1) * s) := by
  rfl

/-- Printed remainder expression from the source paper, where `2√2` appears in place of `1 / √2`
inside `√(τ / (τ + 2√2))`. -/
noncomputable def printedInvertRemainder (τ : ℝ) : ℝ :=
  let L := Real.log (1 + Real.sqrt 2 * τ)
  let s := Real.sqrt (τ / (τ + 2 * Real.sqrt 2))
  τ * (1 - s / Real.sqrt L) /
    ((1 / (2 * L)) * ((1 + Real.sqrt 2 * τ) * (2 * L - 1) + L + 1) * s)

/-- Defining formula for `printedInvertRemainder`. -/
theorem printedInvertRemainder_def (τ : ℝ) :
    printedInvertRemainder τ =
      let L := Real.log (1 + Real.sqrt 2 * τ)
      let s := Real.sqrt (τ / (τ + 2 * Real.sqrt 2))
      τ * (1 - s / Real.sqrt L) /
        ((1 / (2 * L)) * ((1 + Real.sqrt 2 * τ) * (2 * L - 1) + L + 1) * s) := by
  rfl


/-! ### Section 4: Convex tangent inversion and properties of `invertRemainder` -/

/-- General convex tangent inversion of `potentialLowerBound`: if `potentialLowerBound x ≤ τ` and
`0 < ξ`, then `|x| ≤ ξ + (τ - potentialLowerBound ξ) / deriv potentialLowerBound ξ`. -/
theorem abs_le_of_potentialLowerBound_le {τ x ξ : ℝ}
    (hx : potentialLowerBound x ≤ τ) (hξ : 0 < ξ) :
    |x| ≤ ξ + (τ - potentialLowerBound ξ) / deriv potentialLowerBound ξ := by
  have habs_eq : potentialLowerBound |x| = potentialLowerBound x := by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, potentialLowerBound_neg]
  have htan := potentialLowerBound_tangent_le ξ |x|
  rw [habs_eq] at htan
  have hd_pos : 0 < deriv potentialLowerBound ξ := deriv_potentialLowerBound_pos hξ
  have hbound : deriv potentialLowerBound ξ * (|x| - ξ) ≤ τ - potentialLowerBound ξ := by linarith
  rw [← le_div_iff₀' hd_pos] at hbound
  linarith

/-- At `ξ = √(2 log(1 + √2 τ))` (`0 < τ`), the tangent-inversion remainder
`(τ - potentialLowerBound ξ) / deriv potentialLowerBound ξ` equals `invertRemainder τ`. -/
theorem tangent_remainder_eq_invertRemainder {τ : ℝ} (hτ : 0 < τ) :
    let ξ := Real.sqrt (2 * Real.log (1 + Real.sqrt 2 * τ))
    (τ - potentialLowerBound ξ) / deriv potentialLowerBound ξ = invertRemainder τ := by
  intro ξ
  set L : ℝ := Real.log (1 + Real.sqrt 2 * τ)
  have h1_lt : 1 < 1 + Real.sqrt 2 * τ := by
    have : 0 < Real.sqrt 2 * τ := by positivity
    linarith
  have hL_pos : 0 < L := Real.log_pos h1_lt
  have hξ_pos : 0 < ξ := by simp only [ξ]; positivity
  have hξ_sq : ξ ^ 2 = 2 * L := Real.sq_sqrt (by positivity)
  have hξ_half : ξ ^ 2 / 2 = L := by linarith
  have hexp_L : Real.exp L = 1 + Real.sqrt 2 * τ := Real.exp_log (by linarith)
  set s : ℝ := Real.sqrt (τ / (τ + 1 / Real.sqrt 2))
  have hs_eq : Real.sqrt (1 - Real.exp (-L)) = s := by
    simp only [s]; congr 1; rw [Real.exp_neg, hexp_L]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp; nlinarith [hs2]
  have hs_eq2 : Real.sqrt ((Real.exp L - 1) / Real.exp L) = s := by
    rw [← hs_eq]; congr 1; rw [Real.exp_neg]; field_simp
  have hplb : potentialLowerBound ξ = τ * (s / Real.sqrt L) := by
    rw [potentialLowerBound_eq_of_pos hξ_pos, hξ_half, hs_eq, hexp_L,
      show ξ = Real.sqrt 2 * Real.sqrt L from Real.sqrt_mul two_pos.le L]
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
    field_simp; ring
  have hderiv : deriv potentialLowerBound ξ =
      (1 / (2 * L)) * ((1 + Real.sqrt 2 * τ) * (2 * L - 1) + L + 1) * s := by
    rw [deriv_potentialLowerBound, Real.sign_of_pos hξ_pos, hξ_half, hξ_sq, hs_eq2, hexp_L]
    ring
  rw [hplb, hderiv, invertRemainder_def]
  dsimp only
  change (τ - τ * (s / Real.sqrt L)) /
      (1 / (2 * L) * ((1 + Real.sqrt 2 * τ) * (2 * L - 1) + L + 1) * s) =
    τ * (1 - s / Real.sqrt L) /
      (1 / (2 * L) * ((1 + Real.sqrt 2 * τ) * (2 * L - 1) + L + 1) * s)
  ring

/-- Specialization of convex tangent inversion at `ξ = √(2 log(1 + √2 τ))`: if `0 < τ` and
`potentialLowerBound x ≤ τ`, then `|x| ≤ √(2 log(1 + √2 τ)) + invertRemainder τ`. -/
theorem abs_le_sqrt_add_invertRemainder_of_potentialLowerBound_le {τ x : ℝ}
    (hτ : 0 < τ) (hx : potentialLowerBound x ≤ τ) :
    |x| ≤ Real.sqrt (2 * Real.log (1 + Real.sqrt 2 * τ)) + invertRemainder τ := by
  have h1_lt : 1 < 1 + Real.sqrt 2 * τ := by
    have : 0 < Real.sqrt 2 * τ := by positivity
    linarith
  have hL_pos : 0 < Real.log (1 + Real.sqrt 2 * τ) := Real.log_pos h1_lt
  have h := abs_le_of_potentialLowerBound_le hx
    (show 0 < Real.sqrt (2 * Real.log (1 + Real.sqrt 2 * τ)) by positivity)
  rwa [tangent_remainder_eq_invertRemainder hτ] at h

private noncomputable def psiRem (L : ℝ) : ℝ :=
  (L * Real.sqrt (1 - Real.exp (-L)) - Real.sqrt L * (1 - Real.exp (-L))) /
    (2 * L - 1 + (L + 1) * Real.exp (-L))

private lemma psiRem_den_pos {L : ℝ} (hL : 0 < L) :
    0 < 2 * L - 1 + (L + 1) * Real.exp (-L) := by
  have h := exp_mul_two_mul_sub_one_add_pos hL
  have hprod : Real.exp L * Real.exp (-L) = 1 := by rw [← Real.exp_add]; simp
  calc 0 < (Real.exp L * (2 * L - 1) + L + 1) * Real.exp (-L) := mul_pos h (Real.exp_pos (-L))
    _ = (Real.exp L * Real.exp (-L)) * (2 * L - 1) + (L + 1) * Real.exp (-L) := by ring
    _ = 2 * L - 1 + (L + 1) * Real.exp (-L) := by rw [hprod, one_mul]

private lemma invertRemainder_eq_sqrt_two_mul_psiRem {τ : ℝ} (hτ : 0 < τ) :
    invertRemainder τ = Real.sqrt 2 * psiRem (Real.log (1 + Real.sqrt 2 * τ)) := by
  rw [invertRemainder_def]
  dsimp only
  set L : ℝ := Real.log (1 + Real.sqrt 2 * τ)
  have h1_lt : 1 < 1 + Real.sqrt 2 * τ := by
    have : 0 < Real.sqrt 2 * τ := by positivity
    linarith
  have hL_pos : 0 < L := Real.log_pos h1_lt
  have hexp_L : Real.exp L = 1 + Real.sqrt 2 * τ := Real.exp_log (by linarith)
  set r : ℝ := Real.sqrt (1 - Real.exp (-L))
  have hr_pos : 0 < 1 - Real.exp (-L) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
  have hr_sq : r ^ 2 = 1 - Real.exp (-L) := Real.sq_sqrt hr_pos.le
  have hs_eq : Real.sqrt (τ / (τ + 1 / Real.sqrt 2)) = r := by
    simp only [r]; congr 1; rw [Real.exp_neg, hexp_L]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp; nlinarith [hs2]
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hsL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
  have hsL_sq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_pos.le
  have hden_pos : 0 < 2 * L - 1 + (L + 1) * Real.exp (-L) := psiRem_den_pos hL_pos
  have hτ_eq : τ = Real.exp L * r ^ 2 / Real.sqrt 2 := by
    rw [hr_sq, Real.exp_neg, hexp_L]; field_simp; ring
  have hden_exp : (1 + Real.sqrt 2 * τ) * (2 * L - 1) + L + 1 =
      Real.exp L * (2 * L - 1 + (L + 1) * Real.exp (-L)) := by
    rw [← hexp_L, Real.exp_neg]; field_simp; ring
  change τ * (1 - Real.sqrt (τ / (τ + 1 / Real.sqrt 2)) / Real.sqrt L) /
      (1 / (2 * L) * ((1 + Real.sqrt 2 * τ) * (2 * L - 1) + L + 1) *
        Real.sqrt (τ / (τ + 1 / Real.sqrt 2))) =
    Real.sqrt 2 * ((L * r - Real.sqrt L * (1 - Real.exp (-L))) /
      (2 * L - 1 + (L + 1) * Real.exp (-L)))
  rw [hs_eq, hden_exp, hτ_eq, ← hr_sq]
  have hexp_ne : Real.exp L ≠ 0 := (Real.exp_pos L).ne'
  have hden_ne : 2 * L - 1 + (L + 1) * Real.exp (-L) ≠ 0 := hden_pos.ne'
  field_simp
  linear_combination
    (r * Real.sqrt L - L) * Real.sqrt L * hs2_sq + 2 * r * hsL_sq

/-- `invertRemainder τ` is strictly positive for all `0 < τ`. -/
theorem invertRemainder_pos {τ : ℝ} (hτ : 0 < τ) : 0 < invertRemainder τ := by
  rw [invertRemainder_eq_sqrt_two_mul_psiRem hτ, psiRem]
  set L : ℝ := Real.log (1 + Real.sqrt 2 * τ)
  have h1_lt : 1 < 1 + Real.sqrt 2 * τ := by
    have : 0 < Real.sqrt 2 * τ := by positivity
    linarith
  have hL_pos : 0 < L := Real.log_pos h1_lt
  have hr_pos : 0 < 1 - Real.exp (-L) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hr_lt_L : 1 - Real.exp (-L) < L := by linarith [one_lt_add_exp_neg hL_pos]
  have hsqrt_lt : Real.sqrt (1 - Real.exp (-L)) < Real.sqrt L := Real.sqrt_lt_sqrt hr_pos.le hr_lt_L
  have hnum_pos : 0 < L * Real.sqrt (1 - Real.exp (-L)) - Real.sqrt L * (1 - Real.exp (-L)) := by
    have hsL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_pos.le
    have hsr : Real.sqrt (1 - Real.exp (-L)) ^ 2 = 1 - Real.exp (-L) := Real.sq_sqrt hr_pos.le
    have hfact : L * Real.sqrt (1 - Real.exp (-L)) - Real.sqrt L * (1 - Real.exp (-L)) =
        Real.sqrt L * Real.sqrt (1 - Real.exp (-L)) *
          (Real.sqrt L - Real.sqrt (1 - Real.exp (-L))) := by
      linear_combination -Real.sqrt (1 - Real.exp (-L)) * hsL + Real.sqrt L * hsr
    rw [hfact]
    have : 0 < Real.sqrt L - Real.sqrt (1 - Real.exp (-L)) := sub_pos.mpr hsqrt_lt
    positivity
  have hden_pos : 0 < 2 * L - 1 + (L + 1) * Real.exp (-L) := psiRem_den_pos hL_pos
  positivity

/-- Strict upper bound `invertRemainder τ < 1 / √2` for all `0 < τ`. -/
theorem invertRemainder_lt_inv_sqrt_two {τ : ℝ} (hτ : 0 < τ) :
    invertRemainder τ < 1 / Real.sqrt 2 := by
  rw [invertRemainder_eq_sqrt_two_mul_psiRem hτ, psiRem]
  set L : ℝ := Real.log (1 + Real.sqrt 2 * τ)
  have h1_lt : 1 < 1 + Real.sqrt 2 * τ := by
    have : 0 < Real.sqrt 2 * τ := by positivity
    linarith
  have hL_pos : 0 < L := Real.log_pos h1_lt
  set r : ℝ := Real.sqrt (1 - Real.exp (-L))
  have hr2_pos : 0 < 1 - Real.exp (-L) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : r ^ 2 = 1 - Real.exp (-L) := Real.sq_sqrt hr2_pos.le
  have hr_lt_one : r < 1 := by
    have : r ^ 2 < 1 ^ 2 := by rw [hr_sq]; linarith [Real.exp_pos (-L)]
    nlinarith
  have hden_pos : 0 < 2 * L - 1 + (L + 1) * Real.exp (-L) := psiRem_den_pos hL_pos
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  suffices hpsi : (L * r - Real.sqrt L * (1 - Real.exp (-L))) /
      (2 * L - 1 + (L + 1) * Real.exp (-L)) < 1 / 2 by
    have hmul := mul_lt_mul_of_pos_left hpsi hs2_pos
    have hhalf : Real.sqrt 2 * (1 / 2) = 1 / Real.sqrt 2 := by field_simp; linarith [hs2_sq]
    linarith
  rw [div_lt_iff₀ hden_pos]
  have hexp_eq : Real.exp (-L) = 1 - r ^ 2 := by linarith [hr_sq]
  have hsL_sq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_pos.le
  have hdiff : 1 / 2 * (2 * L - 1 + (L + 1) * Real.exp (-L)) -
      (L * r - Real.sqrt L * (1 - Real.exp (-L))) =
      (3 * L - 2 * L * r - (Real.sqrt L - 1) ^ 2 * r ^ 2) / 2 := by
    rw [hexp_eq]
    linear_combination (1 / 2) * r ^ 2 * hsL_sq
  suffices hpos : 0 < 3 * L - 2 * L * r - (Real.sqrt L - 1) ^ 2 * r ^ 2 by linarith
  rcases le_or_gt L 1 with hL1 | hL1
  · have hsL_le1 : Real.sqrt L ≤ 1 := by
      have : Real.sqrt L ^ 2 ≤ 1 ^ 2 := by linarith [hsL_sq]
      nlinarith [Real.sqrt_nonneg L]
    have hsq_le1 : (Real.sqrt L - 1) ^ 2 ≤ 1 := by nlinarith [Real.sqrt_nonneg L]
    have hr2_le_L : r ^ 2 ≤ L := by rw [hr_sq]; linarith [Real.add_one_le_exp (-L)]
    have hterm1 : (Real.sqrt L - 1) ^ 2 * r ^ 2 ≤ L := by
      calc (Real.sqrt L - 1) ^ 2 * r ^ 2 ≤ 1 * r ^ 2 := by gcongr
        _ ≤ L := by linarith
    have hterm2 : 2 * L * r < 2 * L := by nlinarith
    linarith
  · have hsL_gt1 : 1 < Real.sqrt L := by
      have : 1 ^ 2 < Real.sqrt L ^ 2 := by linarith [hsL_sq]
      nlinarith [Real.sqrt_nonneg L]
    have hid : 3 * L - 2 * L * r - (Real.sqrt L - 1) ^ 2 * r ^ 2 =
        L * (1 - r) * (3 + r) + (2 * Real.sqrt L - 1) * r ^ 2 := by
      linear_combination -r ^ 2 * hsL_sq
    rw [hid]
    have h1 : 0 < 1 - r := by linarith
    have h2 : 0 < 3 + r := by linarith
    have h3 : 0 < 2 * Real.sqrt L - 1 := by linarith
    positivity

/-- Upper bound `invertRemainder τ ≤ 1 / √2` for all `0 < τ`. -/
theorem invertRemainder_le_inv_sqrt_two {τ : ℝ} (hτ : 0 < τ) :
    invertRemainder τ ≤ 1 / Real.sqrt 2 :=
  (invertRemainder_lt_inv_sqrt_two hτ).le

private lemma strictMonoOn_psiRem_Ioi : StrictMonoOn psiRem (Ioi 0) := by
  set P : ℝ → ℝ := fun L ↦
    -2 + (4 * L ^ 2 + L + 4) * Real.exp (-L) - (L ^ 2 + L + 2) * Real.exp (-2 * L)
  set Q : ℝ → ℝ := fun L ↦
    -(2 * L + 1) + (6 * L ^ 2 + L + 2) * Real.exp (-L) + (L - 1) * Real.exp (-2 * L)
  have hpsi_deriv : ∀ L ∈ Ioi (0 : ℝ),
      HasDerivAt psiRem
        ((Real.sqrt L * P L - Real.sqrt (1 - Real.exp (-L)) * Q L) /
          (2 * Real.sqrt (1 - Real.exp (-L)) * Real.sqrt L *
            (2 * L - 1 + (L + 1) * Real.exp (-L)) ^ 2)) L := by
    intro L hL
    have hL_pos : 0 < L := hL
    have hr2_pos : 0 < 1 - Real.exp (-L) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
    set r : ℝ := Real.sqrt (1 - Real.exp (-L))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
    have hr_sq : r ^ 2 = 1 - Real.exp (-L) := Real.sq_sqrt hr2_pos.le
    have hsL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have hsL_sq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_pos.le
    have hden_pos : 0 < 2 * L - 1 + (L + 1) * Real.exp (-L) := psiRem_den_pos hL_pos
    have hin : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-L)) L := by
      simpa using (hasDerivAt_exp_neg L).const_sub 1
    have hr_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - Real.exp (-t)))
        (Real.exp (-L) / (2 * r)) L :=
      (hin.sqrt hr2_pos.ne').congr_deriv (by simp only [r])
    have hnum_deriv : HasDerivAt
        (fun t : ℝ ↦ t * Real.sqrt (1 - Real.exp (-t)) - Real.sqrt t * (1 - Real.exp (-t)))
        ((r + L * (Real.exp (-L) / (2 * r))) -
          (1 / (2 * Real.sqrt L) * (1 - Real.exp (-L)) + Real.sqrt L * Real.exp (-L))) L := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.sqrt (1 - Real.exp (-t)))
          (1 * r + L * (Real.exp (-L) / (2 * r))) L := (hasDerivAt_id L).mul hr_deriv
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt t * (1 - Real.exp (-t)))
          (1 / (2 * Real.sqrt L) * (1 - Real.exp (-L)) + Real.sqrt L * Real.exp (-L)) L :=
        (hasDerivAt_sqrt hL_pos.ne').mul hin
      exact (h1.sub h2).congr_deriv (by ring)
    have hden_deriv : HasDerivAt (fun t : ℝ ↦ 2 * t - 1 + (t + 1) * Real.exp (-t))
        (2 - L * Real.exp (-L)) L := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 L := by
        simpa using ((hasDerivAt_id L).const_mul 2).sub_const 1
      have h2 : HasDerivAt (fun t : ℝ ↦ (t + 1) * Real.exp (-t))
          (1 * Real.exp (-L) + (L + 1) * (-Real.exp (-L))) L :=
        ((hasDerivAt_id L).add_const 1).mul (hasDerivAt_exp_neg L)
      exact (h1.add h2).congr_deriv (by ring)
    refine (hnum_deriv.div hden_deriv hden_pos.ne').congr_deriv ?_
    have hexp2 : Real.exp (-2 * L) = Real.exp (-L) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have hr_def : Real.sqrt (1 - Real.exp (-L)) = r := rfl
    simp only [P, Q, hexp2, hr_def]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hsL_ne : Real.sqrt L ≠ 0 := hsL_pos.ne'
    have hden_ne : 2 * L - 1 + (L + 1) * Real.exp (-L) ≠ 0 := hden_pos.ne'
    have hem : Real.exp (-L) = 1 - r ^ 2 := by linarith [hr_sq]
    have hmul_eq :
        ((r + L * (Real.exp (-L) / (2 * r)) -
            (1 / (2 * Real.sqrt L) * (1 - Real.exp (-L)) + Real.sqrt L * Real.exp (-L))) *
            (2 * L - 1 + (L + 1) * Real.exp (-L)) -
          (L * r - Real.sqrt L * (1 - Real.exp (-L))) * (2 - L * Real.exp (-L))) *
          (2 * r * Real.sqrt L) =
        Real.sqrt L *
          (-2 + (4 * L ^ 2 + L + 4) * Real.exp (-L) - (L ^ 2 + L + 2) * Real.exp (-L) ^ 2) -
        r *
          (-(2 * L + 1) + (6 * L ^ 2 + L + 2) * Real.exp (-L) + (L - 1) * Real.exp (-L) ^ 2) := by
      rw [hem]
      set s := Real.sqrt L
      have hs_ne : s ≠ 0 := hsL_ne
      have hterm :
          (r + L * ((1 - r ^ 2) / (2 * r)) -
            (1 / (2 * s) * (1 - (1 - r ^ 2)) + s * (1 - r ^ 2))) * (2 * r * s) =
          s * (2 * r ^ 2 + L * (1 - r ^ 2)) - r * (r ^ 2 + 2 * s ^ 2 * (1 - r ^ 2)) := by
        field_simp; ring
      have hterm2 :
          (r + L * ((1 - r ^ 2) / (2 * r)) -
              (1 / (2 * s) * (1 - (1 - r ^ 2)) + s * (1 - r ^ 2))) * (2 * r * s) =
            s * (2 * r ^ 2 + L * (1 - r ^ 2)) - r * (r ^ 2 + 2 * L * (1 - r ^ 2)) := by
        rw [hterm, hsL_sq]
      calc
        ((r + L * ((1 - r ^ 2) / (2 * r)) -
            (1 / (2 * s) * (1 - (1 - r ^ 2)) + s * (1 - r ^ 2))) *
            (2 * L - 1 + (L + 1) * (1 - r ^ 2)) -
          (L * r - s * (1 - (1 - r ^ 2))) * (2 - L * (1 - r ^ 2))) *
          (2 * r * s)
        = (r + L * ((1 - r ^ 2) / (2 * r)) -
            (1 / (2 * s) * (1 - (1 - r ^ 2)) + s * (1 - r ^ 2))) * (2 * r * s) *
            (2 * L - 1 + (L + 1) * (1 - r ^ 2)) -
          (L * r - s * (1 - (1 - r ^ 2))) * (2 - L * (1 - r ^ 2)) * (2 * r * s) := by ring
      _ = (s * (2 * r ^ 2 + L * (1 - r ^ 2)) -
            r * (r ^ 2 + 2 * L * (1 - r ^ 2))) *
            (2 * L - 1 + (L + 1) * (1 - r ^ 2)) -
          (L * r - s * r ^ 2) * (2 - L * (1 - r ^ 2)) * (2 * r * s) := by
            rw [hterm2]; ring_nf
      _ = s *
            (-2 + (4 * L ^ 2 + L + 4) * (1 - r ^ 2) - (L ^ 2 + L + 2) * (1 - r ^ 2) ^ 2) -
          r *
            (-(2 * L + 1) + (6 * L ^ 2 + L + 2) * (1 - r ^ 2) + (L - 1) * (1 - r ^ 2) ^ 2) := by
            linear_combination 2 * r ^ 3 * (2 - L * (1 - r ^ 2)) * hsL_sq
    have hden_all_ne :
        2 * r * Real.sqrt L * (2 * L - 1 + (L + 1) * Real.exp (-L)) ^ 2 ≠ 0 := by positivity
    rw [div_eq_div_iff (pow_ne_zero 2 hden_ne) hden_all_ne]
    calc ((r + L * (Real.exp (-L) / (2 * r)) -
            (1 / (2 * Real.sqrt L) * (1 - Real.exp (-L)) + Real.sqrt L * Real.exp (-L))) *
            (2 * L - 1 + (L + 1) * Real.exp (-L)) -
          (L * r - Real.sqrt L * (1 - Real.exp (-L))) * (2 - L * Real.exp (-L))) *
          (2 * r * Real.sqrt L * (2 * L - 1 + (L + 1) * Real.exp (-L)) ^ 2)
        = ((r + L * (Real.exp (-L) / (2 * r)) -
              (1 / (2 * Real.sqrt L) * (1 - Real.exp (-L)) + Real.sqrt L * Real.exp (-L))) *
              (2 * L - 1 + (L + 1) * Real.exp (-L)) -
            (L * r - Real.sqrt L * (1 - Real.exp (-L))) * (2 - L * Real.exp (-L))) *
            (2 * r * Real.sqrt L) * (2 * L - 1 + (L + 1) * Real.exp (-L)) ^ 2 := by ring
      _ = (Real.sqrt L *
            (-2 + (4 * L ^ 2 + L + 4) * Real.exp (-L) - (L ^ 2 + L + 2) * Real.exp (-L) ^ 2) -
          r *
            (-(2 * L + 1) + (6 * L ^ 2 + L + 2) * Real.exp (-L) + (L - 1) * Real.exp (-L) ^ 2)) *
          (2 * L - 1 + (L + 1) * Real.exp (-L)) ^ 2 := by rw [hmul_eq]
  have hPQ_diff : ∀ L > 0, Q L < P L := by
    intro L hL
    have hexp2 : Real.exp (-2 * L) = Real.exp (-L) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have hfact : P L - Q L =
        (1 - (1 + L) * Real.exp (-L)) * (2 * L - 1 + (L + 1) * Real.exp (-L)) := by
      simp only [P, Q, hexp2]; ring
    rw [← sub_pos, hfact]
    have h2 : 0 < 2 * L - 1 + (L + 1) * Real.exp (-L) := psiRem_den_pos hL
    have h1 : 0 < 1 - (1 + L) * Real.exp (-L) := by
      have hsum := Real.sum_le_exp_of_nonneg hL.le 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one,
        Nat.factorial_succ, Nat.mul_one] at hsum
      have hexp_gt : 1 + L < Real.exp L := by
        have hsq : 0 < L ^ 2 := sq_pos_of_pos hL
        norm_num at hsum; linarith
      have hm := mul_lt_mul_of_pos_right hexp_gt (Real.exp_pos (-L))
      have hprod : Real.exp L * Real.exp (-L) = 1 := by rw [← Real.exp_add]; simp
      linarith
    exact mul_pos h1 h2
  have hP_pos_le_three : ∀ L, 0 < L → L ≤ 3 → 0 < P L := by
    set H : ℝ → ℝ :=
      fun L ↦ -2 * Real.exp L + (4 * L ^ 2 + L + 4) - (L ^ 2 + L + 2) * Real.exp (-L)
    set H1 : ℝ → ℝ := fun L ↦ -2 * Real.exp L + (8 * L + 1) + (L ^ 2 - L + 1) * Real.exp (-L)
    set H2 : ℝ → ℝ := fun L ↦ -2 * Real.exp L + 8 + (-L ^ 2 + 3 * L - 2) * Real.exp (-L)
    have hH_deriv : ∀ L : ℝ, HasDerivAt H (H1 L) L := by
      intro L
      have h1 := (Real.hasDerivAt_exp L).const_mul (-2)
      have h2 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2 + t + 4) (8 * L + 1) L :=
        ((((hasDerivAt_pow 2 L).const_mul 4).add (hasDerivAt_id L)).add_const 4).congr_deriv
          (by ring)
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 + t + 2) (2 * L + 1) L :=
        (((hasDerivAt_pow 2 L).add (hasDerivAt_id L)).add_const 2).congr_deriv (by ring)
      have h3 := hp.mul (hasDerivAt_exp_neg L)
      exact ((h1.add h2).sub h3).congr_deriv (by simp only [H1]; ring)
    have hH1_deriv : ∀ L : ℝ, HasDerivAt H1 (H2 L) L := by
      intro L
      have h1 := (Real.hasDerivAt_exp L).const_mul (-2)
      have h2 : HasDerivAt (fun t : ℝ ↦ 8 * t + 1) 8 L := by
        simpa using ((hasDerivAt_id L).const_mul 8).add_const 1
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 - t + 1) (2 * L - 1) L :=
        (((hasDerivAt_pow 2 L).sub (hasDerivAt_id L)).add_const 1).congr_deriv (by ring)
      have h3 := hp.mul (hasDerivAt_exp_neg L)
      exact ((h1.add h2).add h3).congr_deriv (by simp only [H2]; ring)
    have hH2_pos_Icc : ∀ L ∈ Icc (0 : ℝ) 1, 0 < H2 L := by
      intro L ⟨hL0, hL1⟩
      have he_ub : Real.exp L ≤ Real.exp 1 := Real.exp_le_exp.mpr hL1
      have he1_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hemL_le : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hemL_pos : 0 < Real.exp (-L) := Real.exp_pos (-L)
      have hq : -2 ≤ -L ^ 2 + 3 * L - 2 := by nlinarith
      have hq_le : -L ^ 2 + 3 * L - 2 ≤ 0 := by nlinarith
      simp only [H2]; nlinarith
    have hH1_mono_01 : StrictMonoOn H1 (Icc 0 1) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
        (fun L _ ↦ (hH1_deriv L).continuousAt.continuousWithinAt)
        (fun L _ ↦ (hH1_deriv L).hasDerivWithinAt) ?_
      intro L hL; rw [interior_Icc] at hL; exact hH2_pos_Icc L ⟨hL.1.le, hL.2.le⟩
    have hH1_pos_01 : ∀ L ∈ Ioc (0 : ℝ) 1, 0 < H1 L := by
      intro L ⟨hL0, hL1⟩
      have h0 : H1 0 = 0 := by simp [H1]; norm_num
      linarith [hH1_mono_01 ⟨le_rfl, zero_le_one⟩ ⟨hL0.le, hL1⟩ hL0]
    have he3_gt : (4.4 : ℝ) ^ 2 < Real.exp 3 := by
      calc (4.4 : ℝ) ^ 2 < (2.71 : ℝ) ^ 3 := by norm_num
        _ < Real.exp 1 ^ 3 := by gcongr; exact lt_trans (by norm_num) Real.exp_one_gt_d9
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; ring_nf
    have he3_lt : Real.exp 3 < (4.5 : ℝ) ^ 2 := by
      calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; ring_nf
        _ < (2.72 : ℝ) ^ 3 := by gcongr; exact lt_trans Real.exp_one_lt_d9 (by norm_num)
        _ < (4.5 : ℝ) ^ 2 := by norm_num
    have he_3_2_sq : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; ring_nf
    have he_3_2_gt : 4.4 < Real.exp (3 / 2) := by nlinarith [Real.exp_pos (3 / 2)]
    have he_3_2_lt : Real.exp (3 / 2) < 4.5 := by nlinarith [Real.exp_pos (3 / 2)]
    have hH1_pos_1_32 : ∀ L ∈ Icc (1 : ℝ) (3 / 2), 0 < H1 L := by
      intro L ⟨hL1, hL32⟩
      have heL : Real.exp L ≤ Real.exp (3 / 2) := Real.exp_le_exp.mpr hL32
      have hq : 0 < (L ^ 2 - L + 1) * Real.exp (-L) := by
        have : 0 < L ^ 2 - L + 1 := by nlinarith [sq_nonneg (L - 1 / 2)]
        positivity
      simp only [H1]; linarith
    have hH_mono_0_32 : StrictMonoOn H (Icc 0 (3 / 2)) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (3 / 2))
        (fun L _ ↦ (hH_deriv L).continuousAt.continuousWithinAt)
        (fun L _ ↦ (hH_deriv L).hasDerivWithinAt) ?_
      intro L hL; rw [interior_Icc] at hL
      rcases le_or_gt L 1 with hL1 | hL1
      · exact hH1_pos_01 L ⟨hL.1, hL1⟩
      · exact hH1_pos_1_32 L ⟨hL1.le, hL.2.le⟩
    have hH0 : H 0 = 0 := by simp [H]; norm_num
    have hH_32_pos : 0 < H (3 / 2) := by
      have := hH_mono_0_32 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
        (by norm_num : (0 : ℝ) < 3 / 2)
      linarith
    have hH3_val_pos : 0 < H 3 := by
      have he3_lt' : Real.exp 3 < 20.09 := by
        calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; ring_nf
          _ < (2.7183 : ℝ) ^ 3 := by gcongr; exact lt_trans Real.exp_one_lt_d9 (by norm_num)
          _ < 20.09 := by norm_num
      have hem3_lt : Real.exp (-3) < 1 / 19 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 3) (by norm_num)]
        linarith [he3_gt, show (19 : ℝ) < (4.4 : ℝ) ^ 2 by norm_num]
      simp only [H]; nlinarith
    have hH2_neg_32_3 : ∀ L ∈ Icc (3 / 2 : ℝ) 3, H2 L < 0 := by
      intro L ⟨hL32, hL3⟩
      have heL : Real.exp (3 / 2) ≤ Real.exp L := Real.exp_le_exp.mpr hL32
      have hemL_le : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hemL_pos : 0 < Real.exp (-L) := Real.exp_pos (-L)
      have hq : -L ^ 2 + 3 * L - 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (L - 3 / 2)]
      have hq_exp : (-L ^ 2 + 3 * L - 2) * Real.exp (-L) ≤ 1 / 4 := by
        by_cases hs : -L ^ 2 + 3 * L - 2 ≤ 0
        · linarith [mul_nonpos_of_nonpos_of_nonneg hs hemL_pos.le]
        · nlinarith
      simp only [H2]; linarith
    have hH1_anti_32_3 : StrictAntiOn H1 (Icc (3 / 2) 3) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc (3 / 2) 3)
        (fun L _ ↦ (hH1_deriv L).continuousAt.continuousWithinAt)
        (fun L _ ↦ (hH1_deriv L).hasDerivWithinAt) ?_
      intro L hL; rw [interior_Icc] at hL; exact hH2_neg_32_3 L ⟨hL.1.le, hL.2.le⟩
    have hH_conc : StrictConcaveOn ℝ (Icc (3 / 2) 3) H := by
      refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc (3 / 2) 3)
        (fun L _ ↦ (hH_deriv L).continuousAt.continuousWithinAt) ?_
      rw [interior_Icc]
      intro a ha b hb hab
      rw [(hH_deriv a).deriv, (hH_deriv b).deriv]
      exact hH1_anti_32_3 ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ hab
    intro L hL_pos hL3
    have hHP : Real.exp L * P L = H L := by
      have hexp2 : Real.exp (-2 * L) = Real.exp (-L) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
      have hprod : Real.exp L * Real.exp (-L) = 1 := by rw [← Real.exp_add]; simp
      simp only [P, H, hexp2]
      linear_combination (4 * L ^ 2 + L + 4) * hprod - (L ^ 2 + L + 2) * Real.exp (-L) * hprod
    suffices hH_pos : 0 < H L by have := Real.exp_pos L; nlinarith
    rcases le_or_gt L (3 / 2) with hL32 | hL32
    · linarith [hH_mono_0_32 ⟨le_rfl, by norm_num⟩ ⟨hL_pos.le, hL32⟩ hL_pos]
    · set θ : ℝ := (3 - L) / (3 / 2)
      have hθ0 : 0 ≤ θ := by simp only [θ]; linarith
      have hθ1 : 0 ≤ 1 - θ := by simp only [θ]; linarith
      have hθ_sum : θ + (1 - θ) = 1 := by ring
      have hL_comb : θ * (3 / 2) + (1 - θ) * 3 = L := by simp only [θ]; ring
      have hconc_ineq := hH_conc.concaveOn.2
        (⟨le_rfl, by norm_num⟩ : (3 / 2 : ℝ) ∈ Icc (3 / 2) 3)
        (⟨by norm_num, le_rfl⟩ : (3 : ℝ) ∈ Icc (3 / 2) 3)
        hθ0 hθ1 hθ_sum
      simp only [smul_eq_mul] at hconc_ineq
      rw [hL_comb] at hconc_ineq
      rcases eq_or_lt_of_le hL3 with rfl | hlt3
      · exact hH3_val_pos
      · have hθ_pos : 0 < θ := by simp only [θ]; positivity
        nlinarith
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
    (fun L hL ↦ (hpsi_deriv L hL).continuousAt.continuousWithinAt)
    (fun L hL ↦ (hpsi_deriv L (interior_subset hL)).hasDerivWithinAt) ?_
  intro L hL
  rw [interior_Ioi] at hL
  have hL_pos : 0 < L := hL
  have hr2_pos : 0 < 1 - Real.exp (-L) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
  set r : ℝ := Real.sqrt (1 - Real.exp (-L))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hsL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hden_pos : 0 < 2 * L - 1 + (L + 1) * Real.exp (-L) := psiRem_den_pos hL_pos
  suffices hnum_pos : 0 < Real.sqrt L * P L - r * Q L by positivity
  rcases le_or_gt L 3 with hL3 | hL3
  · have hPp : 0 < P L := hP_pos_le_three L hL_pos hL3
    have hr_lt_sL : r < Real.sqrt L :=
      Real.sqrt_lt_sqrt hr2_pos.le (by linarith [one_lt_add_exp_neg hL_pos])
    have hQP : Q L < P L := hPQ_diff L hL_pos
    nlinarith
  · have hP_gt_neg2 : -2 < P L := by
      have hexp2 : Real.exp (-2 * L) = Real.exp (-L) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
      simp only [P, hexp2]
      have hem_le1 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hem_pos : 0 < Real.exp (-L) := Real.exp_pos (-L)
      have hquad : 0 < 4 * L ^ 2 + L + 4 - (L ^ 2 + L + 2) * Real.exp (-L) := by
        have h1 : (L ^ 2 + L + 2) * Real.exp (-L) ≤ L ^ 2 + L + 2 :=
          mul_le_of_le_one_right (by positivity) hem_le1
        have h2 : 0 < 3 * L ^ 2 + 2 := by positivity
        linarith
      have hmul := mul_pos hquad hem_pos
      linarith
    set T5 : ℝ := 1 + L + L ^ 2 / 2 + L ^ 3 / 6 + L ^ 4 / 24 + L ^ 5 / 120
    have hT5 : T5 ≤ Real.exp L := by
      have h := Real.sum_le_exp_of_nonneg hL_pos.le 6
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one,
        Nat.factorial_succ, Nat.mul_one] at h
      norm_num at h
      simp only [T5]; linarith
    have hT5_gt18 : 18 < T5 := by
      have hid : T5 - 18 = 2 / 5 + 131 / 8 * (L - 3) + 13 / 2 * (L - 3) ^ 2 +
          17 / 12 * (L - 3) ^ 3 + 1 / 6 * (L - 3) ^ 4 + 1 / 120 * (L - 3) ^ 5 := by
        simp only [T5]; ring
      have hd : 0 < L - 3 := sub_pos.mpr hL3
      have hpos : 0 < T5 - 18 := by rw [hid]; positivity
      linarith
    have hem_le_inv : Real.exp (-L) ≤ 1 / T5 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) hT5
    have hem_lt_18 : Real.exp (-L) < 1 / 18 := lt_of_le_of_lt hem_le_inv (by
      rw [one_div_lt_one_div (by linarith) (by norm_num)]; exact hT5_gt18)
    have hr_sq_gt : 17 / 18 < r ^ 2 := by rw [Real.sq_sqrt hr2_pos.le]; linarith
    have hnegQ_gt : L + 3 / 5 < -Q L := by
      have hexp2 : Real.exp (-2 * L) = Real.exp (-L) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
      have h1 : (L - 1) * Real.exp (-L) ^ 2 ≤ (L - 1) / 18 * Real.exp (-L) := by
        have hem_pos : 0 < Real.exp (-L) := Real.exp_pos (-L)
        have h1a : (L - 1) * Real.exp (-L) ≤ (L - 1) * (1 / 18) :=
          mul_le_mul_of_nonneg_left hem_lt_18.le (by linarith)
        have h1b : (L - 1) * Real.exp (-L) * Real.exp (-L) ≤ (L - 1) / 18 * Real.exp (-L) :=
          mul_le_mul_of_nonneg_right (by linarith) hem_pos.le
        have hsq_rw : (L - 1) * Real.exp (-L) ^ 2 = (L - 1) * Real.exp (-L) * Real.exp (-L) := by
          ring
        linarith [hsq_rw]
      have h2 : (6 * L ^ 2 + L + 2 + (L - 1) / 18) * Real.exp (-L) < L + 2 / 5 := by
        have hcoeff_pos : 0 < 6 * L ^ 2 + L + 2 + (L - 1) / 18 := by
          have : 0 < L - 1 := by linarith
          positivity
        calc (6 * L ^ 2 + L + 2 + (L - 1) / 18) * Real.exp (-L)
            ≤ (6 * L ^ 2 + L + 2 + (L - 1) / 18) * (1 / T5) := by gcongr
          _ < L + 2 / 5 := by
              rw [mul_one_div, div_lt_iff₀ (by linarith)]
              have hid : (L + 2 / 5) * T5 - (6 * L ^ 2 + L + 2 + (L - 1) / 18) =
                  776 / 225 + 13327 / 360 * (L - 3) + 1299 / 40 * (L - 3) ^ 2 +
                    679 / 60 * (L - 3) ^ 3 + 119 / 60 * (L - 3) ^ 4 + 39 / 200 * (L - 3) ^ 5 +
                    1 / 120 * (L - 3) ^ 6 := by
                simp only [T5]; ring
              have hd : 0 < L - 3 := sub_pos.mpr hL3
              have hpos : 0 < (L + 2 / 5) * T5 - (6 * L ^ 2 + L + 2 + (L - 1) / 18) := by
                rw [hid]; positivity
              linarith
      have hQ_def : Q L =
          -(2 * L + 1) + (6 * L ^ 2 + L + 2) * Real.exp (-L) + (L - 1) * Real.exp (-L) ^ 2 := by
        simp only [Q, hexp2]
      rw [hQ_def]; linarith
    have hsq_gt : 4 * L < r ^ 2 * (-Q L) ^ 2 := by
      have hL_quad : 72 / 17 * L < (L + 3 / 5) ^ 2 := by
        have hd : 0 < L - 3 := sub_pos.mpr hL3
        have hid : (L + 3 / 5) ^ 2 - 72 / 17 * L =
            108 / 425 + 252 / 85 * (L - 3) + (L - 3) ^ 2 := by ring
        have hpos : 0 < 108 / 425 + 252 / 85 * (L - 3) + (L - 3) ^ 2 := by positivity
        linarith
      have hpos1 : 0 < L + 3 / 5 := by linarith
      have hsq1 : (L + 3 / 5) ^ 2 < (-Q L) ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hpos1, abs_of_pos (by linarith)]; exact hnegQ_gt)
      calc 4 * L = (17 / 18) * (72 / 17 * L) := by ring
        _ < r ^ 2 * (-Q L) ^ 2 :=
            mul_lt_mul'' hr_sq_gt (hL_quad.trans hsq1) (by positivity) (by positivity)
    have hrQ_gt : 2 * Real.sqrt L < r * (-Q L) := by
      have hlhs_sq : (2 * Real.sqrt L) ^ 2 = 4 * L := by
        rw [mul_pow, Real.sq_sqrt hL_pos.le]; ring
      have hrhs_pos : 0 < r * (-Q L) := mul_pos hr_pos (by linarith)
      have hpow : (2 * Real.sqrt L) ^ 2 < (r * (-Q L)) ^ 2 := by
        rw [hlhs_sq, mul_pow]; exact hsq_gt
      have hdiff_pos : 0 < (r * (-Q L) - 2 * Real.sqrt L) * (r * (-Q L) + 2 * Real.sqrt L) := by
        linarith
      have hsum_pos : 0 < r * (-Q L) + 2 * Real.sqrt L := by positivity
      linarith [pos_of_mul_pos_left hdiff_pos hsum_pos.le]
    have h1 : -2 * Real.sqrt L < Real.sqrt L * P L := by
      have := mul_lt_mul_of_pos_left hP_gt_neg2 hsL_pos
      linarith
    linarith

/-- `invertRemainder` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_invertRemainder_Ioi : StrictMonoOn invertRemainder (Ioi 0) := by
  intro a ha b hb hab
  rw [invertRemainder_eq_sqrt_two_mul_psiRem ha, invertRemainder_eq_sqrt_two_mul_psiRem hb]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have ha_pos : 0 < a := ha
  have hb_pos : 0 < b := hb
  have h1a : 1 < 1 + Real.sqrt 2 * a := by nlinarith
  have h1b : 1 < 1 + Real.sqrt 2 * b := by nlinarith
  have hlog_lt : Real.log (1 + Real.sqrt 2 * a) < Real.log (1 + Real.sqrt 2 * b) :=
    Real.log_lt_log (by positivity) (by nlinarith)
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_psiRem_Ioi (Real.log_pos h1a) (Real.log_pos h1b) hlog_lt) hs2

/-- `invertRemainder` is monotone increasing on `(0, ∞)`. -/
theorem monotoneOn_invertRemainder_Ioi : MonotoneOn invertRemainder (Ioi 0) :=
  strictMonoOn_invertRemainder_Ioi.monotoneOn

/-! ### Asymptotics of `invertRemainder` as `τ → ∞` -/

private lemma tendsto_log_one_add_sqrt_two_mul_atTop :
    Tendsto (fun τ : ℝ ↦ Real.log (1 + Real.sqrt 2 * τ)) atTop atTop :=
  Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr two_pos)))

private lemma tendsto_psiRem_atTop : Tendsto psiRem atTop (𝓝 (1 / 2)) := by
  have heq : psiRem =ᶠ[atTop] fun L : ℝ ↦
      (Real.sqrt (1 - Real.exp (-L)) - (1 - Real.exp (-L)) / Real.sqrt L) /
        (2 - 1 / L + (1 + 1 / L) * Real.exp (-L)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    simp only [psiRem]
    have hsL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    have hsL_sq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
    have hL_ne : L ≠ 0 := hL.ne'
    have hnum : (L * Real.sqrt (1 - Real.exp (-L)) - Real.sqrt L * (1 - Real.exp (-L))) / L =
        Real.sqrt (1 - Real.exp (-L)) - (1 - Real.exp (-L)) / Real.sqrt L := by
      field_simp; linear_combination -(1 - Real.exp (-L)) * hsL_sq
    have hden : (2 * L - 1 + (L + 1) * Real.exp (-L)) / L =
        2 - 1 / L + (1 + 1 / L) * Real.exp (-L) := by field_simp
    rw [← hnum, ← hden, div_div_div_cancel_right₀ hL_ne]
  refine Tendsto.congr' heq.symm ?_
  have hexp0 : Tendsto (fun L : ℝ ↦ Real.exp (-L)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h1_sub : Tendsto (fun L : ℝ ↦ 1 - Real.exp (-L)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hexp0
  have hr1 : Tendsto (fun L : ℝ ↦ Real.sqrt (1 - Real.exp (-L))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h1_sub
  have hinvL : Tendsto (fun L : ℝ ↦ 1 / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hinv_sL : Tendsto (fun L : ℝ ↦ (Real.sqrt L)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hterm2 : Tendsto (fun L : ℝ ↦ (1 - Real.exp (-L)) / Real.sqrt L) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using h1_sub.mul hinv_sL
  have hnum_lim : Tendsto
      (fun L : ℝ ↦ Real.sqrt (1 - Real.exp (-L)) - (1 - Real.exp (-L)) / Real.sqrt L)
      atTop (𝓝 1) := by simpa using hr1.sub hterm2
  have hden_lim : Tendsto
      (fun L : ℝ ↦ 2 - 1 / L + (1 + 1 / L) * Real.exp (-L)) atTop (𝓝 2) := by
    have h1 : Tendsto (fun L : ℝ ↦ 2 - 1 / L) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.sub hinvL
    have h2 : Tendsto (fun L : ℝ ↦ (1 + 1 / L) * Real.exp (-L)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.add hinvL).mul hexp0
    simpa using h1.add h2
  exact hnum_lim.div hden_lim two_ne_zero

private lemma tendsto_half_sub_psiRem_mul_two_sqrt_atTop :
    Tendsto (fun L : ℝ ↦ (1 / 2 - psiRem L) * (2 * Real.sqrt L)) atTop (𝓝 1) := by
  have heq : (fun L : ℝ ↦ (1 / 2 - psiRem L) * (2 * Real.sqrt L)) =ᶠ[atTop]
      fun L : ℝ ↦
        (2 * (1 - Real.exp (-L)) +
          2 * (Real.sqrt L * Real.exp (-L)) / (1 + Real.sqrt (1 - Real.exp (-L))) -
          1 / Real.sqrt L +
          (Real.sqrt L + 1 / Real.sqrt L) * Real.exp (-L)) /
        (2 - 1 / L + (1 + 1 / L) * Real.exp (-L)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    simp only [psiRem]
    set r : ℝ := Real.sqrt (1 - Real.exp (-L))
    have hr2_pos : 0 < 1 - Real.exp (-L) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
    have hr_sq : r ^ 2 = 1 - Real.exp (-L) := Real.sq_sqrt hr2_pos.le
    have hsL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
    have hsL_sq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
    have hden_pos : 0 < 2 * L - 1 + (L + 1) * Real.exp (-L) := psiRem_den_pos hL
    have h1r_pos : 0 < 1 + r := by linarith
    have hL_ne : L ≠ 0 := hL.ne'
    have hsL_ne : Real.sqrt L ≠ 0 := hsL_pos.ne'
    have hden_ne : 2 * L - 1 + (L + 1) * Real.exp (-L) ≠ 0 := hden_pos.ne'
    have hden2_ne : 2 - 1 / L + (1 + 1 / L) * Real.exp (-L) ≠ 0 := by
      have : 2 - 1 / L + (1 + 1 / L) * Real.exp (-L) =
          (2 * L - 1 + (L + 1) * Real.exp (-L)) / L := by field_simp
      rw [this]; exact div_ne_zero hden_ne hL_ne
    have h1r_ne : 1 + r ≠ 0 := h1r_pos.ne'
    have hem : Real.exp (-L) = 1 - r ^ 2 := by linarith [hr_sq]
    have hnum_lhs :
        (1 / 2 - (L * r - Real.sqrt L * (1 - Real.exp (-L))) /
          (2 * L - 1 + (L + 1) * Real.exp (-L))) * (2 * Real.sqrt L) =
        (Real.sqrt L * ((2 * L - 1 + (L + 1) * Real.exp (-L)) -
          2 * (L * r - Real.sqrt L * (1 - Real.exp (-L))))) /
        (2 * L - 1 + (L + 1) * Real.exp (-L)) := by
      have h1 :
          1 / 2 - (L * r - Real.sqrt L * (1 - Real.exp (-L))) /
            (2 * L - 1 + (L + 1) * Real.exp (-L)) =
          ((2 * L - 1 + (L + 1) * Real.exp (-L)) -
            2 * (L * r - Real.sqrt L * (1 - Real.exp (-L)))) /
            (2 * (2 * L - 1 + (L + 1) * Real.exp (-L))) := by
        rw [div_sub_div _ _ two_ne_zero hden_ne]; ring
      rw [h1, div_mul_eq_mul_div, mul_comm _ (2 * Real.sqrt L)]
      calc (2 * Real.sqrt L) * ((2 * L - 1 + (L + 1) * Real.exp (-L)) -
              2 * (L * r - Real.sqrt L * (1 - Real.exp (-L)))) /
            (2 * (2 * L - 1 + (L + 1) * Real.exp (-L)))
          = (2 * (Real.sqrt L * ((2 * L - 1 + (L + 1) * Real.exp (-L)) -
              2 * (L * r - Real.sqrt L * (1 - Real.exp (-L)))))) /
            (2 * (2 * L - 1 + (L + 1) * Real.exp (-L))) := by ring
        _ = (Real.sqrt L * ((2 * L - 1 + (L + 1) * Real.exp (-L)) -
              2 * (L * r - Real.sqrt L * (1 - Real.exp (-L))))) /
            (2 * L - 1 + (L + 1) * Real.exp (-L)) := mul_div_mul_left _ _ two_ne_zero
    set S : ℝ := Real.sqrt L
    have hS : S ^ 2 = L := hsL_sq
    have hS_ne : S ≠ 0 := hsL_ne
    have hnum_rhs :
        (2 * (1 - Real.exp (-L)) + 2 * (S * Real.exp (-L)) / (1 + r) -
          1 / S + (S + 1 / S) * Real.exp (-L)) /
          (2 - 1 / L + (1 + 1 / L) * Real.exp (-L)) =
        ((2 * (1 - Real.exp (-L)) * (1 + r) * S + 2 * L * Real.exp (-L) -
            (1 + r) + (L + 1) * (1 + r) * Real.exp (-L)) * S) /
          ((1 + r) * (2 * L - 1 + (L + 1) * Real.exp (-L))) := by
      have hid1 : 2 * (1 - Real.exp (-L)) + 2 * (S * Real.exp (-L)) / (1 + r) -
          1 / S + (S + 1 / S) * Real.exp (-L) =
          (2 * (1 - Real.exp (-L)) * (1 + r) * S + 2 * L * Real.exp (-L) -
            (1 + r) + (L + 1) * (1 + r) * Real.exp (-L)) / ((1 + r) * S) := by
        field_simp [h1r_ne, hS_ne]
        rw [← hS]; ring
      have hid2 : 2 - 1 / L + (1 + 1 / L) * Real.exp (-L) =
          (2 * L - 1 + (L + 1) * Real.exp (-L)) / L := by field_simp [hL_ne]
      rw [hid1, hid2]
      have hmul_den : (1 + r) * S * (2 * L - 1 + (L + 1) * Real.exp (-L)) ≠ 0 := by positivity
      have hden_rhs : (1 + r) * (2 * L - 1 + (L + 1) * Real.exp (-L)) ≠ 0 := by positivity
      rw [div_div_div_eq, div_eq_div_iff hmul_den hden_rhs, ← hS]
      ring
    rw [hnum_lhs, hnum_rhs]
    have hden_lhs_ne : 2 * L - 1 + (L + 1) * Real.exp (-L) ≠ 0 := hden_ne
    have hden_rhs_ne : (1 + r) * (2 * L - 1 + (L + 1) * Real.exp (-L)) ≠ 0 := by positivity
    rw [div_eq_div_iff hden_lhs_ne hden_rhs_ne]
    change (S * ((2 * L - 1 + (L + 1) * Real.exp (-L)) -
        2 * (L * r - S * (1 - Real.exp (-L))))) *
        ((1 + r) * (2 * L - 1 + (L + 1) * Real.exp (-L))) =
      ((2 * (1 - Real.exp (-L)) * (1 + r) * S + 2 * L * Real.exp (-L) -
        (1 + r) + (L + 1) * (1 + r) * Real.exp (-L)) * S) *
        (2 * L - 1 + (L + 1) * Real.exp (-L))
    rw [hem, ← hS]; ring
  refine Tendsto.congr' heq.symm ?_
  have hexp0 : Tendsto (fun L : ℝ ↦ Real.exp (-L)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h1_sub : Tendsto (fun L : ℝ ↦ 1 - Real.exp (-L)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hexp0
  have hr1 : Tendsto (fun L : ℝ ↦ Real.sqrt (1 - Real.exp (-L))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h1_sub
  have hinvL : Tendsto (fun L : ℝ ↦ 1 / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hinv_sL : Tendsto (fun L : ℝ ↦ 1 / Real.sqrt L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hsL_exp : Tendsto (fun L : ℝ ↦ Real.sqrt L * Real.exp (-L)) atTop (𝓝 0) := by
    have hL_exp : Tendsto (fun L : ℝ ↦ L * Real.exp (-L)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    refine squeeze_zero' (Eventually.of_forall fun L ↦ by positivity) ?_ hL_exp
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL1
    have hsL_le : Real.sqrt L ≤ L := by
      have hsL_sq : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg L]
    exact mul_le_mul_of_nonneg_right hsL_le (Real.exp_pos (-L)).le
  have hnum1 : Tendsto (fun L : ℝ ↦ 2 * (1 - Real.exp (-L))) atTop (𝓝 2) := by
    simpa using h1_sub.const_mul 2
  have hnum2 : Tendsto
      (fun L : ℝ ↦ 2 * (Real.sqrt L * Real.exp (-L)) / (1 + Real.sqrt (1 - Real.exp (-L))))
      atTop (𝓝 0) := by
    have h1_add_r : Tendsto (fun L : ℝ ↦ 1 + Real.sqrt (1 - Real.exp (-L))) atTop (𝓝 (1 + 1)) :=
      tendsto_const_nhds.add hr1
    have h : Tendsto
        (fun L : ℝ ↦ 2 * (Real.sqrt L * Real.exp (-L)) / (1 + Real.sqrt (1 - Real.exp (-L))))
        atTop (𝓝 (2 * 0 / (1 + 1))) :=
      (hsL_exp.const_mul 2).div h1_add_r (by norm_num)
    simpa only [mul_zero, zero_div] using h
  have hnum4 : Tendsto
      (fun L : ℝ ↦ (Real.sqrt L + 1 / Real.sqrt L) * Real.exp (-L)) atTop (𝓝 0) := by
    have heq4 : (fun L : ℝ ↦ (Real.sqrt L + 1 / Real.sqrt L) * Real.exp (-L)) =
        fun L : ℝ ↦ Real.sqrt L * Real.exp (-L) + (1 / Real.sqrt L) * Real.exp (-L) := by
      funext L; ring
    rw [heq4]
    simpa using hsL_exp.add (hinv_sL.mul hexp0)
  have hnum_lim : Tendsto
      (fun L : ℝ ↦ 2 * (1 - Real.exp (-L)) +
        2 * (Real.sqrt L * Real.exp (-L)) / (1 + Real.sqrt (1 - Real.exp (-L))) -
        1 / Real.sqrt L +
        (Real.sqrt L + 1 / Real.sqrt L) * Real.exp (-L)) atTop (𝓝 2) := by
    simpa using ((hnum1.add hnum2).sub hinv_sL).add hnum4
  have hden_lim : Tendsto
      (fun L : ℝ ↦ 2 - 1 / L + (1 + 1 / L) * Real.exp (-L)) atTop (𝓝 2) := by
    have h1 : Tendsto (fun L : ℝ ↦ 2 - 1 / L) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.sub hinvL
    have h2 : Tendsto (fun L : ℝ ↦ (1 + 1 / L) * Real.exp (-L)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.add hinvL).mul hexp0
    simpa using h1.add h2
  have hquot := hnum_lim.div hden_lim two_ne_zero
  rwa [div_self two_ne_zero] at hquot

private lemma tendsto_log_one_add_sqrt_two_mul_div_log :
    Tendsto (fun τ : ℝ ↦ Real.log (1 + Real.sqrt 2 * τ) / Real.log τ) atTop (𝓝 1) := by
  have heq : (fun τ : ℝ ↦ Real.log (1 + Real.sqrt 2 * τ) / Real.log τ) =ᶠ[atTop]
      fun τ : ℝ ↦ 1 + Real.log (1 / τ + Real.sqrt 2) / Real.log τ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ1
    have hτ_pos : 0 < τ := zero_lt_one.trans hτ1
    have hlog_ne : Real.log τ ≠ 0 := (Real.log_pos hτ1).ne'
    have hprod : 1 + Real.sqrt 2 * τ = τ * (1 / τ + Real.sqrt 2) := by field_simp
    rw [hprod, Real.log_mul hτ_pos.ne' (by positivity), add_div, div_self hlog_ne]
  refine Tendsto.congr' heq.symm ?_
  have hin : Tendsto (fun τ : ℝ ↦ 1 / τ + Real.sqrt 2) atTop (𝓝 (0 + Real.sqrt 2)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  rw [zero_add] at hin
  have hlog_in : Tendsto (fun τ : ℝ ↦ Real.log (1 / τ + Real.sqrt 2)) atTop
      (𝓝 (Real.log (Real.sqrt 2))) :=
    (Real.continuousAt_log (Real.sqrt_pos.mpr two_pos).ne').tendsto.comp hin
  have hdiv : Tendsto (fun τ : ℝ ↦ Real.log (1 / τ + Real.sqrt 2) / Real.log τ) atTop (𝓝 0) :=
    hlog_in.div_atTop Real.tendsto_log_atTop
  simpa using tendsto_const_nhds.add hdiv

/-- `invertRemainder τ` tends to `1 / √2` as `τ → ∞`. -/
theorem tendsto_invertRemainder_atTop :
    Tendsto invertRemainder atTop (𝓝 (1 / Real.sqrt 2)) := by
  have heq : invertRemainder =ᶠ[atTop]
      fun τ : ℝ ↦ Real.sqrt 2 * psiRem (Real.log (1 + Real.sqrt 2 * τ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    exact invertRemainder_eq_sqrt_two_mul_psiRem hτ
  have hlim := (tendsto_psiRem_atTop.comp tendsto_log_one_add_sqrt_two_mul_atTop).const_mul
    (Real.sqrt 2)
  have hval : Real.sqrt 2 * (1 / 2) = 1 / Real.sqrt 2 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    field_simp; linarith
  rw [hval] at hlim
  exact Tendsto.congr' heq.symm hlim

/-- Second-order limit `(1 / √2 - invertRemainder τ) * √(2 log τ) → 1` as `τ → ∞`. -/
theorem tendsto_sub_invertRemainder_mul_sqrt_two_mul_log :
    Tendsto (fun τ : ℝ ↦ (1 / Real.sqrt 2 - invertRemainder τ) * Real.sqrt (2 * Real.log τ))
      atTop (𝓝 1) := by
  have h1 := tendsto_half_sub_psiRem_mul_two_sqrt_atTop.comp tendsto_log_one_add_sqrt_two_mul_atTop
  have hratio : Tendsto
      (fun τ : ℝ ↦ Real.sqrt (Real.log τ / Real.log (1 + Real.sqrt 2 * τ))) atTop (𝓝 1) := by
    have hinv := tendsto_log_one_add_sqrt_two_mul_div_log.inv₀ one_ne_zero
    simpa [Function.comp_def, inv_div] using Real.continuous_sqrt.continuousAt.tendsto.comp hinv
  have hprod := h1.mul hratio
  rw [mul_one] at hprod
  refine Tendsto.congr' ?_ hprod
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ1
  have hτ : 0 < τ := zero_lt_one.trans hτ1
  set L : ℝ := Real.log (1 + Real.sqrt 2 * τ)
  have h1_lt : 1 < 1 + Real.sqrt 2 * τ := by
    have : 0 < Real.sqrt 2 * τ := by positivity
    linarith
  have hL_pos : 0 < L := Real.log_pos h1_lt
  have hlogτ_pos : 0 < Real.log τ := Real.log_pos hτ1
  simp only [Function.comp_apply]
  change (1 / 2 - psiRem L) * (2 * Real.sqrt L) * Real.sqrt (Real.log τ / L) =
    (1 / Real.sqrt 2 - invertRemainder τ) * Real.sqrt (2 * Real.log τ)
  rw [invertRemainder_eq_sqrt_two_mul_psiRem hτ, Real.sqrt_mul two_pos.le,
    Real.sqrt_div hlogτ_pos.le]
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hsL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
  field_simp [hs2_ne, hsL_ne]
  linear_combination psiRem L * hs2_sq

/-- Second-order asymptotic equivalence
`(invertRemainder τ - 1 / √2) ~[atTop] (-1 / (√2 √(log τ)))` as `τ → ∞`. -/
theorem isEquivalent_invertRemainder_sub_atTop :
    (fun τ : ℝ ↦ invertRemainder τ - 1 / Real.sqrt 2) ~[atTop]
      (fun τ : ℝ ↦ -1 / (Real.sqrt 2 * Real.sqrt (Real.log τ))) := by
  refine isEquivalent_of_tendsto_one ?_
  refine Tendsto.congr' ?_ tendsto_sub_invertRemainder_mul_sqrt_two_mul_log
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ1
  have hlog_pos : 0 < Real.log τ := Real.log_pos hτ1
  simp only [Pi.div_apply]
  rw [Real.sqrt_mul two_pos.le]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hslog : Real.sqrt (Real.log τ) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
  field_simp; ring

/-- First-order asymptotic equivalence
`invertRemainder τ ~[atTop] (1 / √2) * (1 - 1 / √(log τ))` as `τ → ∞`, matching the displayed
relation `R(τ) ~ (1 / √2) (1 - 1 / √(ln τ))`. -/
theorem isEquivalent_invertRemainder_atTop :
    invertRemainder ~[atTop]
      (fun τ : ℝ ↦ (1 / Real.sqrt 2) * (1 - 1 / Real.sqrt (Real.log τ))) := by
  have htarget : Tendsto (fun τ : ℝ ↦ (1 / Real.sqrt 2) * (1 - 1 / Real.sqrt (Real.log τ)))
      atTop (𝓝 (1 / Real.sqrt 2)) := by
    have hinv : Tendsto (fun τ : ℝ ↦ 1 / Real.sqrt (Real.log τ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
    have hsub : Tendsto (fun τ : ℝ ↦ 1 - 1 / Real.sqrt (Real.log τ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv
    simpa using hsub.const_mul (1 / Real.sqrt 2)
  have hne : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hdiv := tendsto_invertRemainder_atTop.div htarget hne
  rw [div_self hne] at hdiv
  exact isEquivalent_of_tendsto_one hdiv

/-- Ratio form of the asymptotic relation:
`invertRemainder τ / ((1 / √2) * (1 - 1 / √(log τ))) → 1` as `τ → ∞`. -/
theorem tendsto_invertRemainder_div_asymptotic_atTop :
    Tendsto
      (fun τ : ℝ ↦ invertRemainder τ / ((1 / Real.sqrt 2) * (1 - 1 / Real.sqrt (Real.log τ))))
      atTop (𝓝 1) := by
  refine (isEquivalent_iff_tendsto_one ?_).mp isEquivalent_invertRemainder_atTop
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with τ hτ
  have hlog_gt1 : 1 < Real.log τ := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hτ
  have hsqrt_gt1 : 1 < Real.sqrt (Real.log τ) := by
    have : 1 ^ 2 < Real.sqrt (Real.log τ) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; linarith
    nlinarith [Real.sqrt_nonneg (Real.log τ)]
  have hdiv_lt1 : 1 / Real.sqrt (Real.log τ) < 1 := (div_lt_one (by linarith)).mpr hsqrt_gt1
  have hpos : 0 < (1 / Real.sqrt 2) * (1 - 1 / Real.sqrt (Real.log τ)) := by
    have : 0 < 1 - 1 / Real.sqrt (Real.log τ) := by linarith
    positivity
  exact hpos.ne'

/-! ### Section 5: Comparison with `printedInvertRemainder` and full potential inversion -/

/-- For every `0 < τ`, the exact remainder is strictly smaller than the printed remainder:
`invertRemainder τ < printedInvertRemainder τ`. -/
theorem invertRemainder_lt_printedInvertRemainder {τ : ℝ} (hτ : 0 < τ) :
    invertRemainder τ < printedInvertRemainder τ := by
  rw [invertRemainder_def, printedInvertRemainder_def]
  dsimp only
  set L : ℝ := Real.log (1 + Real.sqrt 2 * τ)
  have h1_lt : 1 < 1 + Real.sqrt 2 * τ := by
    have : 0 < Real.sqrt 2 * τ := by positivity
    linarith
  have hL_pos : 0 < L := Real.log_pos h1_lt
  set s₁ : ℝ := Real.sqrt (τ / (τ + 1 / Real.sqrt 2))
  set s₂ : ℝ := Real.sqrt (τ / (τ + 2 * Real.sqrt 2))
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hden_lt : τ + 1 / Real.sqrt 2 < τ + 2 * Real.sqrt 2 := by
    have : 1 / Real.sqrt 2 < 2 * Real.sqrt 2 := by rw [div_lt_iff₀ hs2_pos]; nlinarith
    linarith
  have hfrac_lt : τ / (τ + 2 * Real.sqrt 2) < τ / (τ + 1 / Real.sqrt 2) :=
    div_lt_div_of_pos_left hτ (by positivity) hden_lt
  have hs_lt : s₂ < s₁ := Real.sqrt_lt_sqrt (by positivity) hfrac_lt
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr (by positivity)
  have hs₁_pos : 0 < s₁ := hs₂_pos.trans hs_lt
  set D : ℝ := (1 / (2 * L)) * ((1 + Real.sqrt 2 * τ) * (2 * L - 1) + L + 1)
  have hD_pos : 0 < D := by
    simp only [D]
    have hexp_L : Real.exp L = 1 + Real.sqrt 2 * τ := Real.exp_log (by linarith)
    have h := exp_mul_two_mul_sub_one_add_pos hL_pos
    rw [hexp_L] at h; positivity
  change τ * (1 - s₁ / Real.sqrt L) / (D * s₁) < τ * (1 - s₂ / Real.sqrt L) / (D * s₂)
  have hrewrite : ∀ s > 0,
      τ * (1 - s / Real.sqrt L) / (D * s) = (τ / D) * (1 / s - 1 / Real.sqrt L) := by
    intro s hs
    have hs_ne : s ≠ 0 := hs.ne'
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have hsL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
    field_simp
  rw [hrewrite s₁ hs₁_pos, hrewrite s₂ hs₂_pos]
  exact mul_lt_mul_of_pos_left
    (sub_lt_sub_right (one_div_lt_one_div_of_lt hs₂_pos hs_lt) _) (by positivity)

/-- Weak form of `invertRemainder_lt_printedInvertRemainder`:
`invertRemainder τ ≤ printedInvertRemainder τ` for `0 < τ`. -/
theorem invertRemainder_le_printedInvertRemainder {τ : ℝ} (hτ : 0 < τ) :
    invertRemainder τ ≤ printedInvertRemainder τ :=
  (invertRemainder_lt_printedInvertRemainder hτ).le

/-- Exact rationalized form of `printedInvertRemainder τ` in terms of `L = log(1 + √2 τ)` and
`s = √(τ / (τ + 2√2))`. -/
theorem printedInvertRemainder_eq_fraction {τ : ℝ} (hτ : 0 < τ) :
    let L : ℝ := Real.log (1 + Real.sqrt 2 * τ)
    let s : ℝ := Real.sqrt (τ / (τ + 2 * Real.sqrt 2))
    printedInvertRemainder τ =
      (1 / Real.sqrt 2) * (8 * Real.sqrt L * s * (Real.sqrt L - s) /
        (3 * L + (5 * L - 4) * s ^ 2)) := by
  intro L s
  have h1_lt : 1 < 1 + Real.sqrt 2 * τ := by
    have : 0 < Real.sqrt 2 * τ := by positivity
    linarith
  have hL_pos : 0 < L := Real.log_pos h1_lt
  have hexp_L : Real.exp L = 1 + Real.sqrt 2 * τ := Real.exp_log (by linarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq_eq : s ^ 2 = (Real.exp L - 1) / (Real.exp L + 3) := by
    simp only [s]; rw [Real.sq_sqrt (by positivity), hexp_L]
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp; nlinarith [hs2_sq]
  have hs_lt_one : s < 1 := by
    have : s ^ 2 < 1 := by rw [hs_sq_eq, div_lt_one (by positivity)]; linarith
    nlinarith
  have hexp_from_s : Real.exp L = (1 + 3 * s ^ 2) / (1 - s ^ 2) := by
    have h1s : 1 - s ^ 2 ≠ 0 := by nlinarith [hs_lt_one, hs_pos]
    have hexp3 : Real.exp L + 3 ≠ 0 := by positivity
    rw [eq_div_iff h1s]
    have h := hs_sq_eq; rw [eq_div_iff hexp3] at h; linarith
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hsL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsL_sq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_pos.le
  have hden_pos : 0 < 3 * L + (5 * L - 4) * s ^ 2 := by
    have h1s_pos : 0 < 1 - s ^ 2 := by nlinarith [hs_lt_one, hs_pos]
    have hf_pos : 0 < Real.exp L * (2 * L - 1) + L + 1 := exp_mul_two_mul_sub_one_add_pos hL_pos
    have hrel : 3 * L + (5 * L - 4) * s ^ 2 =
        (1 - s ^ 2) * (Real.exp L * (2 * L - 1) + L + 1) := by
      rw [hexp_from_s]; field_simp; ring
    rw [hrel]; exact mul_pos h1s_pos hf_pos
  rw [printedInvertRemainder_def]
  dsimp only
  change τ * (1 - s / Real.sqrt L) /
      ((1 / (2 * L)) * ((1 + Real.sqrt 2 * τ) * (2 * L - 1) + L + 1) * s) =
    (1 / Real.sqrt 2) * (8 * Real.sqrt L * s * (Real.sqrt L - s) /
      (3 * L + (5 * L - 4) * s ^ 2))
  have h1_eq : 1 + Real.sqrt 2 * τ = (1 + 3 * s ^ 2) / (1 - s ^ 2) := by
    rw [← hexp_L, hexp_from_s]
  have hτ_eq : τ = 4 * s ^ 2 / (Real.sqrt 2 * (1 - s ^ 2)) := by
    have : Real.sqrt 2 * τ = (1 + 3 * s ^ 2) / (1 - s ^ 2) - 1 := by linarith [h1_eq]
    have h1s : 1 - s ^ 2 ≠ 0 := by nlinarith [hs_lt_one, hs_pos]
    have hs2_ne : Real.sqrt 2 ≠ 0 := hs2_pos.ne'
    rw [eq_div_iff (mul_ne_zero hs2_ne h1s)]
    have h' : Real.sqrt 2 * τ * (1 - s ^ 2) = 4 * s ^ 2 := by
      have := congrArg (· * (1 - s ^ 2)) this
      simp only [sub_mul, one_mul, div_mul_cancel₀ _ h1s] at this; linarith
    linarith
  have h1s : 1 - s ^ 2 ≠ 0 := by nlinarith [hs_lt_one, hs_pos]
  have hden_rew : (1 + Real.sqrt 2 * τ) * (2 * L - 1) + L + 1 =
      (3 * L + (5 * L - 4) * s ^ 2) / (1 - s ^ 2) := by
    rw [h1_eq]; field_simp; ring
  rw [hden_rew, hτ_eq]
  have hs2_ne : Real.sqrt 2 ≠ 0 := hs2_pos.ne'
  have hsL_ne : Real.sqrt L ≠ 0 := hsL_pos.ne'
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hden_ne : 3 * L + (5 * L - 4) * s ^ 2 ≠ 0 := hden_pos.ne'
  field_simp [hs2_ne, hsL_ne, hs_ne, hden_ne]
  rw [hsL_sq]; ring

/-- Strict upper bound `printedInvertRemainder τ < 1 / √2` for all `0 < τ`, confirming that the
printed remainder still satisfies the `1 / √2` bound used in the simplified LIL. -/
theorem printedInvertRemainder_lt_inv_sqrt_two {τ : ℝ} (hτ : 0 < τ) :
    printedInvertRemainder τ < 1 / Real.sqrt 2 := by
  set L : ℝ := Real.log (1 + Real.sqrt 2 * τ)
  have h1_lt : 1 < 1 + Real.sqrt 2 * τ := by
    have : 0 < Real.sqrt 2 * τ := by positivity
    linarith
  have hL_pos : 0 < L := Real.log_pos h1_lt
  have hexp_L : Real.exp L = 1 + Real.sqrt 2 * τ := Real.exp_log (by linarith)
  set s : ℝ := Real.sqrt (τ / (τ + 2 * Real.sqrt 2))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq_eq : s ^ 2 = (Real.exp L - 1) / (Real.exp L + 3) := by
    simp only [s]; rw [Real.sq_sqrt (by positivity), hexp_L]
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp; nlinarith [hs2_sq]
  have hs_lt_one : s < 1 := by
    have : s ^ 2 < 1 := by rw [hs_sq_eq, div_lt_one (by positivity)]; linarith
    nlinarith
  have hexp_from_s : Real.exp L = (1 + 3 * s ^ 2) / (1 - s ^ 2) := by
    have h1s : 1 - s ^ 2 ≠ 0 := by nlinarith [hs_lt_one, hs_pos]
    have hexp3 : Real.exp L + 3 ≠ 0 := by positivity
    rw [eq_div_iff h1s]
    have h := hs_sq_eq; rw [eq_div_iff hexp3] at h; linarith
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hsL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsL_sq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_pos.le
  have hden_pos : 0 < 3 * L + (5 * L - 4) * s ^ 2 := by
    have h1s_pos : 0 < 1 - s ^ 2 := by nlinarith [hs_lt_one, hs_pos]
    have hf_pos : 0 < Real.exp L * (2 * L - 1) + L + 1 := exp_mul_two_mul_sub_one_add_pos hL_pos
    have hrel : 3 * L + (5 * L - 4) * s ^ 2 =
        (1 - s ^ 2) * (Real.exp L * (2 * L - 1) + L + 1) := by
      rw [hexp_from_s]; field_simp; ring
    rw [hrel]; exact mul_pos h1s_pos hf_pos
  have hval : printedInvertRemainder τ =
      (1 / Real.sqrt 2) * (8 * Real.sqrt L * s * (Real.sqrt L - s) /
        (3 * L + (5 * L - 4) * s ^ 2)) :=
    printedInvertRemainder_eq_fraction hτ
  rw [hval]
  suffices hfrac : 8 * Real.sqrt L * s * (Real.sqrt L - s) /
      (3 * L + (5 * L - 4) * s ^ 2) < 1 by
    have := mul_lt_mul_of_pos_left hfrac (show 0 < 1 / Real.sqrt 2 by positivity)
    linarith
  rw [div_lt_one hden_pos]
  suffices hquad : 0 < 3 * L - 8 * L * s + (5 * L + 8 * Real.sqrt L - 4) * s ^ 2 by
    nlinarith [hsL_sq]
  rcases lt_or_ge (1 / 4 : ℝ) L with hL_gt | hL_le
  · have hid : 3 * L - 8 * L * s + (5 * L + 8 * Real.sqrt L - 4) * s ^ 2 =
        L * (1 - s) * (3 - 5 * s) + (8 * Real.sqrt L - 4) * s ^ 2 := by ring
    rw [hid]
    rcases le_or_gt L 1 with hL1 | hL1
    · have hsqrt_gt : 1 / 2 < Real.sqrt L := by
        have : (1 / 2 : ℝ) ^ 2 < Real.sqrt L ^ 2 := by rw [hsL_sq]; norm_num; exact hL_gt
        nlinarith [Real.sqrt_nonneg L]
      have hs_lt_35 : s < 3 / 5 := by
        have he_le3 : Real.exp L < 3 :=
          lt_of_le_of_lt (Real.exp_le_exp.mpr hL1) Real.exp_one_lt_three
        have : s ^ 2 < (3 / 5 : ℝ) ^ 2 := by rw [hs_sq_eq, div_lt_iff₀ (by positivity)]; nlinarith
        nlinarith
      have h1 : 0 < 1 - s := by linarith
      have h2 : 0 < 3 - 5 * s := by linarith
      have h3 : 0 < 8 * Real.sqrt L - 4 := by linarith
      positivity
    · have hsqrt_gt1 : 1 < Real.sqrt L := by
        have : 1 ^ 2 < Real.sqrt L ^ 2 := by rw [hsL_sq]; linarith
        nlinarith [Real.sqrt_nonneg L]
      have hs_gt_half : 1 / 2 < s := by
        have he_gt : 271 / 100 < Real.exp L :=
          lt_trans (lt_trans (by norm_num) Real.exp_one_gt_d9) (Real.exp_lt_exp.mpr hL1)
        have : (1 / 2 : ℝ) ^ 2 < s ^ 2 := by rw [hs_sq_eq, lt_div_iff₀ (by positivity)]; nlinarith
        nlinarith
      have h1s_eq : 1 - s ^ 2 = 4 / (Real.exp L + 3) := by rw [hs_sq_eq]; field_simp; ring
      have h1s_ub : 1 - s < 8 / (3 * (Real.exp L + 3)) := by
        have hprod : (1 + s) * (1 - s) = 4 / (Real.exp L + 3) := by linarith [h1s_eq]
        have hgt : 3 / 2 * (1 - s) < 4 / (Real.exp L + 3) := by nlinarith
        rw [lt_div_iff₀ (by positivity)] at hgt ⊢
        linarith
      have hterm1 : -(16 * L / (3 * (Real.exp L + 3))) < L * (1 - s) * (3 - 5 * s) := by
        have h35 : -2 < 3 - 5 * s := by linarith
        have hLs_pos : 0 < L * (1 - s) := mul_pos hL_pos (sub_pos.mpr hs_lt_one)
        have ha : L * (1 - s) * (-2) < L * (1 - s) * (3 - 5 * s) :=
          mul_lt_mul_of_pos_left h35 hLs_pos
        have hb : L * (1 - s) < L * (8 / (3 * (Real.exp L + 3))) :=
          mul_lt_mul_of_pos_left h1s_ub hL_pos
        have hc : L * (8 / (3 * (Real.exp L + 3))) * (-2) = -(16 * L / (3 * (Real.exp L + 3))) := by
          ring
        linarith
      have hterm2 : 4 * (Real.exp L - 1) / (Real.exp L + 3) < (8 * Real.sqrt L - 4) * s ^ 2 := by
        have hs2_pos' : 0 < s ^ 2 := sq_pos_of_pos hs_pos
        have h48 : 4 < 8 * Real.sqrt L - 4 := by linarith
        have hm := mul_lt_mul_of_pos_right h48 hs2_pos'
        rw [hs_sq_eq] at hm
        calc 4 * (Real.exp L - 1) / (Real.exp L + 3)
            = 4 * ((Real.exp L - 1) / (Real.exp L + 3)) := by ring
          _ < (8 * Real.sqrt L - 4) * ((Real.exp L - 1) / (Real.exp L + 3)) := hm
          _ = (8 * Real.sqrt L - 4) * s ^ 2 := by rw [← hs_sq_eq]
      have hexp_dom : 16 * L < 12 * (Real.exp L - 1) := by
        have hsum := Real.sum_le_exp_of_nonneg hL_pos.le 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one,
          Nat.factorial_succ, Nat.mul_one] at hsum
        norm_num at hsum
        have hid2 : 12 * (L + L ^ 2 / 2 + L ^ 3 / 6) - 16 * L =
            4 + 14 * (L - 1) + 12 * (L - 1) ^ 2 + 2 * (L - 1) ^ 3 := by ring
        have hd : 0 < L - 1 := sub_pos.mpr hL1
        have hp : 0 < 4 + 14 * (L - 1) + 12 * (L - 1) ^ 2 + 2 * (L - 1) ^ 3 := by positivity
        linarith
      have hdiff_pos : 0 < 4 * (Real.exp L - 1) / (Real.exp L + 3) -
          16 * L / (3 * (Real.exp L + 3)) := by
        have hrew : 4 * (Real.exp L - 1) / (Real.exp L + 3) - 16 * L / (3 * (Real.exp L + 3)) =
            (12 * (Real.exp L - 1) - 16 * L) / (3 * (Real.exp L + 3)) := by field_simp; ring
        rw [hrew]
        exact div_pos (by linarith) (by positivity)
      linarith
  · have hs_le : s ≤ 3 / 5 * Real.sqrt L := by
      have h1L : 1 - L ≤ Real.exp (-L) := by linarith only [Real.add_one_le_exp (-L)]
      have hprod : Real.exp L * Real.exp (-L) = 1 := by rw [← Real.exp_add]; simp
      have hexp_ub : (1 - L) * Real.exp L ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_right h1L (Real.exp_pos L).le
        linarith only [hmul, hprod]
      have hs2_le : s ^ 2 ≤ (3 / 5 * Real.sqrt L) ^ 2 := by
        rw [hs_sq_eq, mul_pow, hsL_sq, div_le_iff₀ (by positivity)]
        have hexp_lt : Real.exp L ≤ 4 / 3 := by
          have hle : 3 / 4 ≤ 1 - L := by linarith only [hL_le]
          have hm := mul_le_mul_of_nonneg_right hle (Real.exp_pos L).le
          linarith only [hm, hexp_ub]
        have hmul_lt : L * Real.exp L ≤ 4 / 3 * L :=
          (mul_le_mul_of_nonneg_left hexp_lt hL_pos.le).trans_eq (mul_comm _ _)
        have hexp_ge1 : 1 ≤ Real.exp L := Real.one_le_exp hL_pos.le
        have hdiff : Real.exp L - 1 ≤ L * Real.exp L := by linarith only [hexp_ub]
        linarith only [hdiff, hmul_lt, hexp_ge1, hL_pos]
      have hdiff_sq : (3 / 5 * Real.sqrt L - s) * (3 / 5 * Real.sqrt L + s) =
          (3 / 5 * Real.sqrt L) ^ 2 - s ^ 2 := by ring
      have hsum_pos : 0 < 3 / 5 * Real.sqrt L + s := by positivity
      have hnonneg : 0 ≤ (3 / 5 * Real.sqrt L - s) * (3 / 5 * Real.sqrt L + s) := by
        linarith only [hdiff_sq, hs2_le]
      have hsub_nonneg : 0 ≤ 3 / 5 * Real.sqrt L - s :=
        nonneg_of_mul_nonneg_left hnonneg hsum_pos
      linarith only [hsub_nonneg]
    have h1L : 1 - L ≤ Real.exp (-L) := by linarith only [Real.add_one_le_exp (-L)]
    have hprod : Real.exp L * Real.exp (-L) = 1 := by rw [← Real.exp_add]; simp
    have hexp_ub : (1 - L) * Real.exp L ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right h1L (Real.exp_pos L).le
      linarith only [hmul, hprod]
    have hexp_lt : Real.exp L ≤ 4 / 3 := by
      have hle : 3 / 4 ≤ 1 - L := by linarith only [hL_le]
      have hm := mul_le_mul_of_nonneg_right hle (Real.exp_pos L).le
      linarith only [hm, hexp_ub]
    have hmul_lt : L * Real.exp L ≤ 4 / 3 * L :=
      (mul_le_mul_of_nonneg_left hexp_lt hL_pos.le).trans_eq (mul_comm _ _)
    have hexp_sub_le : Real.exp L - 1 ≤ 4 / 3 * L := by
      have hdiff : Real.exp L - 1 ≤ L * Real.exp L := by linarith only [hexp_ub]
      linarith only [hdiff, hmul_lt]
    have hs2_le_L3 : s ^ 2 ≤ L / 3 := by
      rw [hs_sq_eq, div_le_iff₀ (by positivity)]
      have hexp_ge1 : 1 ≤ Real.exp L := Real.one_le_exp hL_pos.le
      have hnum : 3 * (Real.exp L - 1) ≤ 4 * L := by linarith only [hexp_sub_le]
      have hden : 4 * L ≤ L * (Real.exp L + 3) := by
        calc 4 * L = L * (1 + 3) := by ring
          _ ≤ L * (Real.exp L + 3) :=
            mul_le_mul_of_nonneg_left (by linarith only [hexp_ge1]) hL_pos.le
      linarith only [hnum, hden]
    have hsqrt_le : Real.sqrt L ≤ 1 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; exact hL_le⟩
    have h4s2 : 4 * s ^ 2 ≤ 4 / 3 * L := by linarith only [hs2_le_L3]
    rcases le_or_gt L (1 / 16) with hL16 | hL16
    · have hsqrt_le16 : Real.sqrt L ≤ 1 / 4 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; exact hL16⟩
      have h8ls : 8 * L * s ≤ 6 / 5 * L := by
        have h1 : 8 * L * s ≤ 8 * L * (3 / 5 * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left hs_le (by positivity)
        have h2a : 3 / 5 * Real.sqrt L ≤ 3 / 5 * (1 / 4) :=
          mul_le_mul_of_nonneg_left hsqrt_le16 (by positivity)
        have h2 : 8 * L * (3 / 5 * Real.sqrt L) ≤ 8 * L * (3 / 5 * (1 / 4)) :=
          mul_le_mul_of_nonneg_left h2a (by positivity)
        linarith only [h1, h2]
      have hpos_part : 0 ≤ (5 * L + 8 * Real.sqrt L) * s ^ 2 := by positivity
      linarith only [hL_pos, h8ls, h4s2, hpos_part]
    · have hsqrt_gt16 : 1 / 4 < Real.sqrt L :=
        Real.lt_sqrt_of_sq_lt (by norm_num; exact hL16)
      have hcoeff_lb : -(27 / 16) ≤ 5 * L + 8 * Real.sqrt L - 4 := by
        linarith only [hL16, hsqrt_gt16]
      have hterm_s2 : -(9 / 16) * L ≤ (5 * L + 8 * Real.sqrt L - 4) * s ^ 2 := by
        have hs2_nonneg : 0 ≤ s ^ 2 := sq_nonneg s
        have hstep1 : -(27 / 16) * s ^ 2 ≤ (5 * L + 8 * Real.sqrt L - 4) * s ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff_lb hs2_nonneg
        have hstep2 : -(27 / 16) * (L / 3) ≤ -(27 / 16) * s ^ 2 := by linarith only [hs2_le_L3]
        linarith only [hstep1, hstep2]
      have h8ls : 8 * L * s ≤ 12 / 5 * L := by
        have h1 : 8 * L * s ≤ 8 * L * (3 / 5 * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left hs_le (by positivity)
        have h2a : 3 / 5 * Real.sqrt L ≤ 3 / 5 * (1 / 2) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        have h2 : 8 * L * (3 / 5 * Real.sqrt L) ≤ 8 * L * (3 / 5 * (1 / 2)) :=
          mul_le_mul_of_nonneg_left h2a (by positivity)
        linarith only [h1, h2]
      linarith only [hL_pos, h8ls, hterm_s2]

/-- Weak upper bound `printedInvertRemainder τ ≤ 1 / √2` for all `0 < τ`. -/
theorem printedInvertRemainder_le_inv_sqrt_two {τ : ℝ} (hτ : 0 < τ) :
    printedInvertRemainder τ ≤ 1 / Real.sqrt 2 :=
  (printedInvertRemainder_lt_inv_sqrt_two hτ).le

/-- Counterexample showing that `printedInvertRemainder` (carrying the printed `2√2` factor) is
not monotone increasing on `(0, ∞)`: `printedInvertRemainder τ₄ < printedInvertRemainder τ₁` at
`τ₁ = (exp 1 - 1) / √2 < (exp 4 - 1) / √2 = τ₄`. -/
theorem not_monotoneOn_printedInvertRemainder_Ioi :
    ¬ MonotoneOn printedInvertRemainder (Ioi 0) := by
  intro hmono
  set τ₁ : ℝ := (Real.exp 1 - 1) / Real.sqrt 2
  set τ₄ : ℝ := (Real.exp 4 - 1) / Real.sqrt 2
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs2_ne : Real.sqrt 2 ≠ 0 := hs2_pos.ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have he1_gt : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he1_lt : Real.exp 1 < 2719 / 1000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he4_eq : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; ring_nf
  have he4_gt : (2718 / 1000 : ℝ) ^ 4 < Real.exp 4 := by rw [he4_eq]; gcongr
  have he4_lt : Real.exp 4 < (2719 / 1000 : ℝ) ^ 4 := by rw [he4_eq]; gcongr
  have hτ₁_pos : 0 < τ₁ := div_pos (by linarith) hs2_pos
  have hτ₄_pos : 0 < τ₄ := div_pos (by nlinarith) hs2_pos
  have hτ_lt : τ₁ < τ₄ :=
    div_lt_div_of_pos_right (sub_lt_sub_right (Real.exp_lt_exp.mpr (by norm_num)) 1) hs2_pos
  have hle := hmono hτ₁_pos hτ₄_pos hτ_lt.le
  have hL₁ : Real.log (1 + Real.sqrt 2 * τ₁) = 1 := by
    simp only [τ₁]; rw [mul_div_cancel₀ _ hs2_ne, add_sub_cancel, Real.log_exp]
  have hL₄ : Real.log (1 + Real.sqrt 2 * τ₄) = 4 := by
    simp only [τ₄]; rw [mul_div_cancel₀ _ hs2_ne, add_sub_cancel, Real.log_exp]
  set s₁ : ℝ := Real.sqrt (τ₁ / (τ₁ + 2 * Real.sqrt 2))
  set s₄ : ℝ := Real.sqrt (τ₄ / (τ₄ + 2 * Real.sqrt 2))
  have hs₁_sq : s₁ ^ 2 = (Real.exp 1 - 1) / (Real.exp 1 + 3) := by
    simp only [s₁, τ₁]; rw [Real.sq_sqrt (by positivity)]
    have hden1 : (Real.exp 1 - 1) / Real.sqrt 2 + 2 * Real.sqrt 2 =
        (Real.exp 1 + 3) / Real.sqrt 2 := by field_simp; linear_combination 2 * hs2_sq
    rw [hden1, div_div_div_cancel_right₀ hs2_ne]
  have hs₄_sq : s₄ ^ 2 = (Real.exp 4 - 1) / (Real.exp 4 + 3) := by
    simp only [s₄, τ₄]; rw [Real.sq_sqrt (by positivity)]
    have hden4 : (Real.exp 4 - 1) / Real.sqrt 2 + 2 * Real.sqrt 2 =
        (Real.exp 4 + 3) / Real.sqrt 2 := by field_simp; linear_combination 2 * hs2_sq
    rw [hden4, div_div_div_cancel_right₀ hs2_ne]
  have hs₁_lt : s₁ < 549 / 1000 := by
    have : s₁ ^ 2 < (549 / 1000 : ℝ) ^ 2 := by rw [hs₁_sq, div_lt_iff₀ (by positivity)]; nlinarith
    nlinarith [Real.sqrt_nonneg (τ₁ / (τ₁ + 2 * Real.sqrt 2))]
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
  have hs₄_gt : 964 / 1000 < s₄ := by
    have : (964 / 1000 : ℝ) ^ 2 < s₄ ^ 2 := by rw [hs₄_sq, lt_div_iff₀ (by positivity)]; nlinarith
    nlinarith [Real.sqrt_nonneg (τ₄ / (τ₄ + 2 * Real.sqrt 2))]
  have hs₄_pos : 0 < s₄ := Real.sqrt_pos.mpr (by positivity)
  have hR₁ : printedInvertRemainder τ₁ * Real.sqrt 2 =
      2 * (Real.exp 1 - 1) * (1 / s₁ - 1) / (Real.exp 1 + 2) := by
    rw [printedInvertRemainder_def]
    dsimp only
    rw [hL₁, Real.sqrt_one, div_one]
    change τ₁ * (1 - s₁) / ((1 / (2 * 1)) * ((1 + Real.sqrt 2 * τ₁) * (2 * 1 - 1) + 1 + 1) * s₁) *
        Real.sqrt 2 = _
    have h1 : 1 + Real.sqrt 2 * τ₁ = Real.exp 1 := by
      simp only [τ₁]; rw [mul_div_cancel₀ _ hs2_ne]; ring
    rw [h1]; simp only [τ₁]
    have hs₁_ne : s₁ ≠ 0 := hs₁_pos.ne'
    have he1_2 : Real.exp 1 + 2 ≠ 0 := by positivity
    field_simp; ring
  have hR₄ : printedInvertRemainder τ₄ * Real.sqrt 2 =
      8 * (Real.exp 4 - 1) * (1 / s₄ - 1 / 2) / (7 * Real.exp 4 + 5) := by
    rw [printedInvertRemainder_def]
    dsimp only
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hL₄, hsqrt4]
    change τ₄ * (1 - s₄ / 2) /
        ((1 / (2 * 4)) * ((1 + Real.sqrt 2 * τ₄) * (2 * 4 - 1) + 4 + 1) * s₄) *
        Real.sqrt 2 = _
    have h4 : 1 + Real.sqrt 2 * τ₄ = Real.exp 4 := by
      simp only [τ₄]; rw [mul_div_cancel₀ _ hs2_ne]; ring
    rw [h4]; simp only [τ₄]
    have hs₄_ne : s₄ ≠ 0 := hs₄_pos.ne'
    have he4_den : 7 * Real.exp 4 + 5 ≠ 0 := by positivity
    field_simp; ring
  have hR₁_lb : 598 / 1000 < printedInvertRemainder τ₁ * Real.sqrt 2 := by
    rw [hR₁, lt_div_iff₀ (by positivity)]
    have hinv₁ : 1000 / 549 < 1 / s₁ := by rw [div_lt_div_iff₀ (by norm_num) hs₁_pos]; linarith
    nlinarith
  have hR₄_ub : printedInvertRemainder τ₄ * Real.sqrt 2 < 596 / 1000 := by
    rw [hR₄, div_lt_iff₀ (by positivity)]
    have hinv₄ : 1 / s₄ < 1000 / 964 := by rw [div_lt_div_iff₀ hs₄_pos (by norm_num)]; linarith
    nlinarith
  linarith [mul_le_mul_of_nonneg_right hle hs2_pos.le]

/-- Explicit inversion of the error-function potential with `invertRemainder`: if `0 < τ` and
`∫ u in 0..x, exp(u² / 2) erf(u / √2) ≤ τ`, then
`|x| ≤ √(2 log(1 + √2 τ)) + invertRemainder τ`. -/
theorem abs_le_of_erfPotential_integral_le {τ x : ℝ} (hτ : 0 < τ)
    (hx : (∫ u in (0 : ℝ)..x, Real.exp (u ^ 2 / 2) * TauCeti.Real.erf (u / Real.sqrt 2)) ≤ τ) :
    |x| ≤ Real.sqrt (2 * Real.log (1 + Real.sqrt 2 * τ)) + invertRemainder τ :=
  abs_le_sqrt_add_invertRemainder_of_potentialLowerBound_le hτ
    ((potentialLowerBound_le_erfPotential_integral x).trans hx)

/-- Explicit inversion of the error-function potential with `printedInvertRemainder`: if `0 < τ`
and `∫ u in 0..x, exp(u² / 2) erf(u / √2) ≤ τ`, then
`|x| ≤ √(2 log(1 + √2 τ)) + printedInvertRemainder τ`. -/
theorem abs_le_printed_of_erfPotential_integral_le {τ x : ℝ} (hτ : 0 < τ)
    (hx : (∫ u in (0 : ℝ)..x, Real.exp (u ^ 2 / 2) * TauCeti.Real.erf (u / Real.sqrt 2)) ≤ τ) :
    |x| ≤ Real.sqrt (2 * Real.log (1 + Real.sqrt 2 * τ)) + printedInvertRemainder τ :=
  (abs_le_of_erfPotential_integral_le hτ hx).trans
    (add_le_add_right (invertRemainder_le_printedInvertRemainder hτ) _)

/-- Simplified explicit inversion of the error-function potential with constant remainder `1 / √2`:
if `0 < τ` and `∫ u in 0..x, exp(u² / 2) erf(u / √2) ≤ τ`, then
`|x| ≤ √(2 log(1 + √2 τ)) + 1 / √2`. -/
theorem abs_le_inv_sqrt_two_of_erfPotential_integral_le {τ x : ℝ} (hτ : 0 < τ)
    (hx : (∫ u in (0 : ℝ)..x, Real.exp (u ^ 2 / 2) * TauCeti.Real.erf (u / Real.sqrt 2)) ≤ τ) :
    |x| ≤ Real.sqrt (2 * Real.log (1 + Real.sqrt 2 * τ)) + 1 / Real.sqrt 2 :=
  (abs_le_of_erfPotential_integral_le hτ hx).trans
    (add_le_add_right (invertRemainder_le_inv_sqrt_two hτ) _)

end Papers.arxiv_2502_16019

