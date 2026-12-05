module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bart Rosenzweig and Jonathan Stanfill,
"An elementary approach to integral inequalities involving higher order derivatives",
arXiv:2509.14513 (v1), https://arxiv.org/abs/2509.14513. Original paper copyright (c) 2025
Bart Rosenzweig, Jonathan Stanfill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import Papers.arxiv_2509_14513.MainInequality

import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power-Weighted Distance-to-Boundary Bessel Refinements

This file formalizes Example 4.5 (Example `\label{ex4.3}`) of Rosenzweig and Stanfill
(`arXiv:2509.14513v1`), covering the distance-to-boundary function `d_{(a, b)}`, the Robin-type
Bessel function `G_{γ, μ, ν}` and its first positive zero `λ_{γ, μ, ν, 1}`, the symmetric
half-interval Sturm–Liouville solution `u_{γ, μ, ν}`, and the sharp repaired power-weighted
distance-to-boundary Bessel refinement under the non-oscillation guard
`0 < 1 - γ + (2 + μ - γ) * ν`. (See `BoundaryDistBesselCounterexample` for the lower bound
`3 < λ_{2, 1, 0, 1}` and explicit smooth compactly supported counterexample when the guard fails.)

## Main declarations

* `boundaryDist`, `boundaryDist_def`, `boundaryDist_apply`, `boundaryDist_eq_min`,
  `boundaryDist_pos_of_mem_Ioo`, `boundaryDist_le_half_sub`, `continuous_boundaryDist`,
  `hasDerivAt_boundaryDist_left`, `hasDerivAt_boundaryDist_right`, `boundaryDist_midpoint`,
  `boundaryDist_symm`: the distance `d_{(a, b)}(x) = min(x - a, b - x)` to the boundary of `(a, b)`.
* `besselRobinFunc`, `besselRobinFunc_def`, `besselRobinFunc_apply`, `besselRobinFunc_eq_sub_div`,
  `besselRobinFunc_eq_sub_besselJ_add_one`, `firstBesselRobinZero`, `firstBesselRobinZero_def`,
  `firstBesselRobinZero_mem_Ioo`, `besselRobinFunc_firstBesselRobinZero`,
  `besselRobinFunc_pos_of_lt_firstBesselRobinZero`, `besselJ_pos_of_le_firstBesselRobinZero`:
  the Robin-type Bessel combination `G_{γ, μ, ν}(z) = (1 - γ) J_ν(z) + (2 + μ - γ) z J_ν'(z)`
  and existence, location `0 < λ_{γ, μ, ν, 1} < j_{ν, 1}`, and positivity properties of its first
  positive zero under `-1 < ν`, `0 < 2 + μ - γ`, and `0 < 1 - γ + (2 + μ - γ) * ν`.
* `boundaryDistBesselSol`, `boundaryDistBesselSol_def`, `boundaryDistBesselSol_apply`,
  `besselMidpointCoeffA`, `besselMidpointCoeffB`,
  `besselMidpointCoeffA_eq_one_of_besselRobinFunc_eq_zero`,
  `besselMidpointCoeffB_eq_zero_of_besselRobinFunc_eq_zero`, `boundaryDistBesselSol_pos_of_mem_Ioo`,
  `contDiffOn_boundaryDistBesselSol`, `differentiableOn_boundaryDist_rpow_mul_deriv_sol`,
  `boundaryDistBesselSol_sturmLiouville_ode`: symmetric half-interval solution `u_{γ, μ, ν}`,
  midpoint matching (`A = 1`, `B = 0`), `C^1` regularity across `(b + a) / 2`, differentiability
  of `d_{(a, b)}^γ u'_{γ, μ, ν}`, and verification of the Sturm–Liouville equation on `(a, b)`.
* `integral_boundaryDist_bessel_hardy_le`, `integral_boundaryDist_bessel_hardy_le_testFunction`:
  the sharp repaired distance-to-boundary Bessel integral inequality under `a < b`, `0 ≤ ν`,
  `0 < 2 + μ - γ`, and `0 < 1 - γ + (2 + μ - γ) * ν`.

## Source correspondence

* `RS-Factorizations1D.tex` (`arXiv:2509.14513v1`):
  * Example `\label{ex4.3}`, Eq. `\label{4.22a}` (`boundaryDist`, `boundaryDist_eq_min`,
    `boundaryDist_pos_of_mem_Ioo`, `continuous_boundaryDist`, `hasDerivAt_boundaryDist_left`,
    `hasDerivAt_boundaryDist_right`, `boundaryDist_midpoint`, `boundaryDist_symm`)
  * Eqs. `\label{lambdafunc}`–`\label{4.32}` (`besselRobinFunc`, `besselRobinFunc_eq_sub_div`,
    `firstBesselRobinZero`, `firstBesselRobinZero_mem_Ioo`,
    `besselRobinFunc_firstBesselRobinZero`, `besselRobinFunc_pos_of_lt_firstBesselRobinZero`,
    `besselJ_pos_of_le_firstBesselRobinZero`, `besselMidpointCoeffA`, `besselMidpointCoeffB`,
    `besselMidpointCoeffA_eq_one_of_besselRobinFunc_eq_zero`,
    `besselMidpointCoeffB_eq_zero_of_besselRobinFunc_eq_zero`)
  * Eqs. `\label{4.23a}`–`\label{4.24a}` (`boundaryDistBesselSol`,
    `boundaryDistBesselSol_pos_of_mem_Ioo`, `contDiffOn_boundaryDistBesselSol`,
    `differentiableOn_boundaryDist_rpow_mul_deriv_sol`,
    `boundaryDistBesselSol_sturmLiouville_ode`)
  * Eq. `\label{4.20a}` and line 838 (`integral_boundaryDist_bessel_hardy_le`,
    `integral_boundaryDist_bessel_hardy_le_testFunction`)
-/

public section

open scoped ContDiff Distributions Topology

namespace Papers.arxiv_2509_14513

open MeasureTheory Real

/-! ### Distance to the boundary `d_{(a, b)}(x)` -/

/-- Distance to the boundary `d_{(a, b)}(x)` of `(a, b)`, defined as `x - a` for
`x ≤ (b + a) / 2` and `b - x` for `(b + a) / 2 < x`. -/
noncomputable def boundaryDist (a b x : ℝ) : ℝ :=
  if x ≤ (b + a) / 2 then x - a else b - x

/-- Unfolding formula for `boundaryDist a b x`. -/
theorem boundaryDist_def (a b x : ℝ) :
    boundaryDist a b x = if x ≤ (b + a) / 2 then x - a else b - x := by
  unfold boundaryDist; rfl

/-- Simplification formula for `boundaryDist a b x`. -/
@[simp]
theorem boundaryDist_apply (a b x : ℝ) :
    boundaryDist a b x = if x ≤ (b + a) / 2 then x - a else b - x := by
  unfold boundaryDist; rfl

/-- Equivalence `boundaryDist a b x = min (x - a) (b - x)`. -/
theorem boundaryDist_eq_min (a b x : ℝ) :
    boundaryDist a b x = min (x - a) (b - x) := by
  rw [boundaryDist_def]
  split_ifs with h
  · exact (min_eq_left (by linarith)).symm
  · exact (min_eq_right (by linarith)).symm

/-- Strict positivity `0 < boundaryDist a b x` for every `x ∈ (a, b)`. -/
theorem boundaryDist_pos_of_mem_Ioo {a b x : ℝ} (hx : x ∈ Set.Ioo a b) :
    0 < boundaryDist a b x := by
  rw [boundaryDist_def]
  split_ifs <;> linarith [hx.1, hx.2]

/-- Global upper bound `boundaryDist a b x ≤ (b - a) / 2`. -/
theorem boundaryDist_le_half_sub (a b x : ℝ) :
    boundaryDist a b x ≤ (b - a) / 2 := by
  rw [boundaryDist_def]
  split_ifs <;> linarith

/-- Global continuity of `boundaryDist a b` on `ℝ`. -/
theorem continuous_boundaryDist (a b : ℝ) : Continuous (boundaryDist a b) := by
  have h : boundaryDist a b = fun x ↦ min (x - a) (b - x) :=
    funext (boundaryDist_eq_min a b)
  rw [h]
  fun_prop

/-- Left-half derivative `HasDerivAt (boundaryDist a b) 1 x` for `x < (b + a) / 2`. -/
theorem hasDerivAt_boundaryDist_left {a b x : ℝ} (hx : x < (b + a) / 2) :
    HasDerivAt (boundaryDist a b) 1 x := by
  have hev : boundaryDist a b =ᶠ[𝓝 x] fun y ↦ y - a := by
    filter_upwards [eventually_lt_nhds hx] with y hy
    rw [boundaryDist_def, ite_eq_left_iff.mpr fun h ↦ absurd hy.le h]
  exact (((hasDerivAt_id' x).sub_const a).congr_deriv (by ring)).congr_of_eventuallyEq hev

/-- Right-half derivative `HasDerivAt (boundaryDist a b) (-1) x` for `(b + a) / 2 < x`. -/
theorem hasDerivAt_boundaryDist_right {a b x : ℝ} (hx : (b + a) / 2 < x) :
    HasDerivAt (boundaryDist a b) (-1) x := by
  have hev : boundaryDist a b =ᶠ[𝓝 x] fun y ↦ b - y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [boundaryDist_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy)]
  exact (((hasDerivAt_const x b).sub (hasDerivAt_id' x)).congr_deriv
    (by ring)).congr_of_eventuallyEq hev

/-- Midpoint value `boundaryDist a b ((b + a) / 2) = (b - a) / 2`. -/
theorem boundaryDist_midpoint (a b : ℝ) :
    boundaryDist a b ((b + a) / 2) = (b - a) / 2 := by
  rw [boundaryDist_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  ring

/-- Reflection symmetry `boundaryDist a b (a + b - x) = boundaryDist a b x`. -/
theorem boundaryDist_symm (a b x : ℝ) :
    boundaryDist a b (a + b - x) = boundaryDist a b x := by
  rw [boundaryDist_eq_min, boundaryDist_eq_min, min_comm]
  congr 1 <;> ring

/-! ### Robin-type Bessel function `G_{γ, μ, ν}` and first positive zero `λ_{γ, μ, ν, 1}` -/

/-- The Robin-type Bessel combination
`G_{γ, μ, ν}(z) = (1 - γ) J_ν(z) + (2 + μ - γ) z J_ν'(z)`. -/
noncomputable def besselRobinFunc (γ μ ν z : ℝ) : ℝ :=
  (1 - γ) * Real.besselJ ν z + (2 + μ - γ) * z * deriv (Real.besselJ ν) z

/-- Unfolding formula for `besselRobinFunc γ μ ν z`. -/
theorem besselRobinFunc_def (γ μ ν z : ℝ) :
    besselRobinFunc γ μ ν z =
      (1 - γ) * Real.besselJ ν z + (2 + μ - γ) * z * deriv (Real.besselJ ν) z := by
  unfold besselRobinFunc; rfl

/-- Simplification formula for `besselRobinFunc γ μ ν z`. -/
@[simp]
theorem besselRobinFunc_apply (γ μ ν z : ℝ) :
    besselRobinFunc γ μ ν z =
      (1 - γ) * Real.besselJ ν z + (2 + μ - γ) * z * deriv (Real.besselJ ν) z := by
  unfold besselRobinFunc; rfl

/-- Contiguous Bessel representation of `besselRobinFunc γ μ ν z` on `(0, ∞)`:
`G_{γ, μ, ν}(z) = (1 - γ) J_ν(z) + ((2 + μ - γ) / 2) z (J_{ν - 1}(z) - J_{ν + 1}(z))`. -/
theorem besselRobinFunc_eq_sub_div (γ μ ν : ℝ) {z : ℝ} (hz : 0 < z) :
    besselRobinFunc γ μ ν z =
      (1 - γ) * Real.besselJ ν z +
        ((2 + μ - γ) / 2) * z * (Real.besselJ (ν - 1) z - Real.besselJ (ν + 1) z) := by
  rw [besselRobinFunc_def, Real.deriv_besselJ_eq_sub_div ν hz]
  ring

/-- Order-raising Bessel representation of `besselRobinFunc γ μ ν z` on `(0, ∞)`:
`G_{γ, μ, ν}(z) = (1 - γ + (2 + μ - γ) * ν) J_ν(z) - (2 + μ - γ) z J_{ν + 1}(z)`. -/
theorem besselRobinFunc_eq_sub_besselJ_add_one (γ μ ν : ℝ) {z : ℝ} (hz : 0 < z) :
    besselRobinFunc γ μ ν z =
      (1 - γ + (2 + μ - γ) * ν) * Real.besselJ ν z -
        (2 + μ - γ) * z * Real.besselJ (ν + 1) z := by
  rw [besselRobinFunc_def, Real.deriv_besselJ ν hz]
  field_simp [hz.ne']
  ring

/-- Strict positivity of `Real.besselJ ν r` on `(0, j_{ν, 1})` for every `ν > -1`. -/
theorem besselJ_pos_of_mem_Ioo_first_zero {ν r : ℝ} (hν : -1 < ν)
    (hr : r ∈ Set.Ioo 0 (Real.besselJOrderZero ν 1)) : 0 < Real.besselJ ν r := by
  by_contra! hler
  have hgam_pos : 0 < (Real.Gamma (ν + 1))⁻¹ :=
    inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
  have htend := Real.tendsto_div_two_rpow_neg_mul_besselJ_nhdsGT_zero ν
  have hev_pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < (x / 2) ^ (-ν) * Real.besselJ ν x :=
    htend.eventually (lt_mem_nhds hgam_pos)
  obtain ⟨x₀, hx₀_mem, hx₀_prod⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT hr.1) hev_pos).exists
  have hx₀_rpow : 0 < (x₀ / 2) ^ (-ν) := Real.rpow_pos_of_pos (half_pos hx₀_mem.1) _
  have hx₀_pos : 0 < Real.besselJ ν x₀ :=
    pos_of_mul_pos_right hx₀_prod hx₀_rpow.le
  have hcont : ContinuousOn (Real.besselJ ν) (Set.Icc x₀ r) :=
    (Real.contDiffOn_besselJ ν).continuousOn.mono fun _ hx ↦ hx₀_mem.1.trans_le hx.1
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx₀_mem.2.le hcont ⟨hler, hx₀_pos.le⟩
  have hc_pos : 0 < c := hx₀_mem.1.trans_le hc.1
  obtain ⟨m, hm1, rfl⟩ :=
    (Real.besselJ_eq_zero_iff_exists_besselJOrderZero hν hc_pos).mp hc0
  have hmono := (Real.strictMono_besselJOrderZero hν).monotone hm1
  linarith [hc.2, hr.2]

/-- First positive zero `λ_{γ, μ, ν, 1}` of `besselRobinFunc γ μ ν`. -/
noncomputable def firstBesselRobinZero (γ μ ν : ℝ) : ℝ :=
  sInf {z : ℝ | 0 < z ∧ besselRobinFunc γ μ ν z = 0}

/-- Unfolding formula for `firstBesselRobinZero γ μ ν`. -/
theorem firstBesselRobinZero_def (γ μ ν : ℝ) :
    firstBesselRobinZero γ μ ν = sInf {z : ℝ | 0 < z ∧ besselRobinFunc γ μ ν z = 0} := by
  unfold firstBesselRobinZero; rfl

private lemma continuousOn_besselRobinFunc (γ μ ν : ℝ) :
    ContinuousOn (besselRobinFunc γ μ ν) (Set.Ioi 0) := by
  refine ContinuousOn.congr ?_ (fun _ hz ↦ besselRobinFunc_eq_sub_besselJ_add_one γ μ ν hz)
  exact (continuousOn_const.mul (Real.contDiffOn_besselJ ν).continuousOn).sub
    ((continuousOn_const.mul continuousOn_id).mul
      (Real.contDiffOn_besselJ (ν + 1)).continuousOn)

private lemma rpow_neg_mul_besselRobinFunc_eq (γ μ ν : ℝ) {z : ℝ} (hz : 0 < z) :
    (z / 2) ^ (-ν) * besselRobinFunc γ μ ν z =
      (1 - γ + (2 + μ - γ) * ν) * Real.besselJOrderReduced ν (z ^ 2) -
        (2 + μ - γ) * (z ^ 2 / 2) * Real.besselJOrderReduced (ν + 1) (z ^ 2) := by
  have hz2 : 0 < z / 2 := half_pos hz
  rw [besselRobinFunc_eq_sub_besselJ_add_one γ μ ν hz,
    Real.besselJ_eq_rpow_mul_besselJOrderReduced ν z,
    Real.besselJ_eq_rpow_mul_besselJOrderReduced (ν + 1) z]
  have hp1 : (z / 2) ^ (-ν) * ((z / 2) ^ ν * Real.besselJOrderReduced ν (z ^ 2)) =
      Real.besselJOrderReduced ν (z ^ 2) := by
    rw [← mul_assoc, ← Real.rpow_add hz2, neg_add_cancel, Real.rpow_zero, one_mul]
  have hp2 : (z / 2) ^ (-ν) * (z * ((z / 2) ^ (ν + 1) *
      Real.besselJOrderReduced (ν + 1) (z ^ 2))) =
      (z ^ 2 / 2) * Real.besselJOrderReduced (ν + 1) (z ^ 2) := by
    have hpow : (z / 2) ^ (-ν) * (z / 2) ^ (ν + 1) = z / 2 := by
      rw [← Real.rpow_add hz2, show -ν + (ν + 1) = 1 by ring, Real.rpow_one]
    calc
      (z / 2) ^ (-ν) * (z * ((z / 2) ^ (ν + 1) * Real.besselJOrderReduced (ν + 1) (z ^ 2))) =
          z * ((z / 2) ^ (-ν) * (z / 2) ^ (ν + 1)) * Real.besselJOrderReduced (ν + 1) (z ^ 2) := by
        ring
      _ = (z ^ 2 / 2) * Real.besselJOrderReduced (ν + 1) (z ^ 2) := by
        rw [hpow]; ring
  linear_combination
    (1 - γ + (2 + μ - γ) * ν) * hp1 - (2 + μ - γ) * hp2

private lemma exists_pos_besselRobinFunc_pos_on_Ioo {γ μ ν : ℝ} (hν : -1 < ν)
    (hκ : 0 < 1 - γ + (2 + μ - γ) * ν) :
    ∃ δ > 0, ∀ z ∈ Set.Ioo 0 δ, 0 < besselRobinFunc γ μ ν z := by
  let Φ : ℝ → ℝ := fun z ↦
    (1 - γ + (2 + μ - γ) * ν) * Real.besselJOrderReduced ν (z ^ 2) -
      (2 + μ - γ) * (z ^ 2 / 2) * Real.besselJOrderReduced (ν + 1) (z ^ 2)
  have hΦ_cont : Continuous Φ := by
    dsimp only [Φ]
    have hc1 := (Real.contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2)
    have hc2 := (Real.contDiff_besselJOrderReduced (ν + 1)).continuous.comp (continuous_pow 2)
    fun_prop
  have hΦ0 : 0 < Φ 0 := by
    dsimp only [Φ]
    rw [zero_pow two_ne_zero, Real.besselJOrderReduced_zero]
    simp only [zero_div, mul_zero, zero_mul, sub_zero]
    exact mul_pos hκ (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hΦ_cont.continuousAt (Φ 0 / 2) (half_pos hΦ0)
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  have hdist : dist z 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]
    exact hz.2
  have hΦz_pos : 0 < Φ z := by
    have hlt := abs_lt.mp (hδ hdist)
    linarith
  have hrel := rpow_neg_mul_besselRobinFunc_eq γ μ ν hz.1
  have hpow_pos : 0 < (z / 2) ^ (-ν) := Real.rpow_pos_of_pos (half_pos hz.1) (-ν)
  exact pos_of_mul_pos_right (hrel ▸ hΦz_pos) hpow_pos.le

private lemma besselRobinFunc_besselJOrderZero_one_neg {γ μ ν : ℝ} (hν : -1 < ν)
    (hσ : 0 < 2 + μ - γ) :
    besselRobinFunc γ μ ν (Real.besselJOrderZero ν 1) < 0 := by
  set j₁ := Real.besselJOrderZero ν 1
  have hj₁_pos : 0 < j₁ := Real.besselJOrderZero_pos hν le_rfl
  have hj₁_zero : Real.besselJ ν j₁ = 0 := Real.besselJ_besselJOrderZero hν le_rfl
  have hj₁_lt : j₁ < Real.besselJOrderZero (ν + 1) 1 :=
    (Real.besselJOrderZero_lt_add_one_lt_succ hν le_rfl).1
  have hJ_next_pos : 0 < Real.besselJ (ν + 1) j₁ :=
    besselJ_pos_of_mem_Ioo_first_zero (by linarith) ⟨hj₁_pos, hj₁_lt⟩
  rw [besselRobinFunc_eq_sub_besselJ_add_one γ μ ν hj₁_pos, hj₁_zero, mul_zero, zero_sub,
    neg_lt_zero]
  exact mul_pos (mul_pos hσ hj₁_pos) hJ_next_pos

/-- Under `-1 < ν`, `0 < 2 + μ - γ`, and `0 < 1 - γ + (2 + μ - γ) * ν`, the first positive zero
`λ_{γ, μ, ν, 1}` lies strictly in `(0, j_{ν, 1})`. -/
theorem firstBesselRobinZero_mem_Ioo {γ μ ν : ℝ} (hν : -1 < ν) (hσ : 0 < 2 + μ - γ)
    (hκ : 0 < 1 - γ + (2 + μ - γ) * ν) :
    firstBesselRobinZero γ μ ν ∈ Set.Ioo 0 (Real.besselJOrderZero ν 1) := by
  set S : Set ℝ := {z : ℝ | 0 < z ∧ besselRobinFunc γ μ ν z = 0}
  set j₁ := Real.besselJOrderZero ν 1
  have hj₁_pos : 0 < j₁ := Real.besselJOrderZero_pos hν le_rfl
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_besselRobinFunc_pos_on_Ioo hν hκ
  set z₀ := min (δ / 2) (j₁ / 2)
  have hz₀_pos : 0 < z₀ := lt_min (half_pos hδ_pos) (half_pos hj₁_pos)
  have hz₀_lt_δ : z₀ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hz₀_lt_j₁ : z₀ < j₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hj₁_pos)
  have hGz₀ : 0 < besselRobinFunc γ μ ν z₀ := hδ z₀ ⟨hz₀_pos, hz₀_lt_δ⟩
  have hGj₁ : besselRobinFunc γ μ ν j₁ < 0 := besselRobinFunc_besselJOrderZero_one_neg hν hσ
  have hcont : ContinuousOn (besselRobinFunc γ μ ν) (Set.Icc z₀ j₁) :=
    (continuousOn_besselRobinFunc γ μ ν).mono fun _ hz ↦ hz₀_pos.trans_le hz.1
  obtain ⟨z₁, hz₁_mem, hz₁_zero⟩ :=
    intermediate_value_Icc' hz₀_lt_j₁.le hcont ⟨hGj₁.le, hGz₀.le⟩
  have hz₁_pos : 0 < z₁ := hz₀_pos.trans_le hz₁_mem.1
  have hz₁_lt_j₁ : z₁ < j₁ := lt_of_le_of_ne hz₁_mem.2 fun h ↦ by
    rw [← h, hz₁_zero] at hGj₁
    exact lt_irrefl 0 hGj₁
  have hz₁_in_S : z₁ ∈ S := ⟨hz₁_pos, hz₁_zero⟩
  have hS_ne : S.Nonempty := ⟨z₁, hz₁_in_S⟩
  have hδ_lb : ∀ z ∈ S, δ ≤ z := by
    intro z hz
    by_contra! hlt
    exact (hδ z ⟨hz.1, hlt⟩).ne' hz.2
  have hS_bdd : BddBelow S := ⟨δ, hδ_lb⟩
  have h_le_sInf : δ ≤ sInf S := le_csInf hS_ne hδ_lb
  have hsInf_lt : sInf S < j₁ := lt_of_le_of_lt (csInf_le hS_bdd hz₁_in_S) hz₁_lt_j₁
  rw [firstBesselRobinZero_def]
  exact ⟨hδ_pos.trans_le h_le_sInf, hsInf_lt⟩

/-- `firstBesselRobinZero γ μ ν` is an actual zero of `besselRobinFunc γ μ ν`. -/
theorem besselRobinFunc_firstBesselRobinZero {γ μ ν : ℝ} (hν : -1 < ν) (hσ : 0 < 2 + μ - γ)
    (hκ : 0 < 1 - γ + (2 + μ - γ) * ν) :
    besselRobinFunc γ μ ν (firstBesselRobinZero γ μ ν) = 0 := by
  by_contra hne
  set S : Set ℝ := {z : ℝ | 0 < z ∧ besselRobinFunc γ μ ν z = 0}
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_besselRobinFunc_pos_on_Ioo hν hκ
  have hδ_lb : ∀ z ∈ S, δ ≤ z := fun z hz ↦ by
    by_contra! hlt
    exact (hδ z ⟨hz.1, hlt⟩).ne' hz.2
  have hS_eq : S = {z ∈ Set.Ici (δ / 2) | besselRobinFunc γ μ ν z = 0} := by
    ext z
    simp only [S, Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun ⟨hz0, hGz⟩ ↦ ⟨by linarith [hδ_lb z ⟨hz0, hGz⟩], hGz⟩,
      fun ⟨hzδ, hGz⟩ ↦ ⟨by linarith, hGz⟩⟩
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact (continuousOn_besselRobinFunc γ μ ν |>.mono fun z hz ↦ by
      simp only [Set.mem_Ici] at hz
      simp only [Set.mem_Ioi]
      linarith).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  set j₁ := Real.besselJOrderZero ν 1
  have hj₁_pos : 0 < j₁ := Real.besselJOrderZero_pos hν le_rfl
  set z₀ := min (δ / 2) (j₁ / 2)
  have hz₀_pos : 0 < z₀ := lt_min (half_pos hδ_pos) (half_pos hj₁_pos)
  have hz₀_lt_δ : z₀ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hz₀_lt_j₁ : z₀ < j₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hj₁_pos)
  obtain ⟨z₁, hz₁_mem, hz₁_zero⟩ := intermediate_value_Icc' hz₀_lt_j₁.le
    ((continuousOn_besselRobinFunc γ μ ν).mono fun _ hz ↦ hz₀_pos.trans_le hz.1)
    ⟨(besselRobinFunc_besselJOrderZero_one_neg hν hσ).le, (hδ z₀ ⟨hz₀_pos, hz₀_lt_δ⟩).le⟩
  have hz₁_in_S : z₁ ∈ S := ⟨hz₀_pos.trans_le hz₁_mem.1, hz₁_zero⟩
  have hcs := (hS_closed.csInf_mem ⟨z₁, hz₁_in_S⟩ ⟨0, fun _ hz ↦ hz.1.le⟩).2
  rw [firstBesselRobinZero_def] at hne
  exact hne hcs

/-- Strict positivity `0 < besselRobinFunc γ μ ν z` on `(0, λ_{γ, μ, ν, 1})`. -/
theorem besselRobinFunc_pos_of_lt_firstBesselRobinZero {γ μ ν : ℝ} (hν : -1 < ν)
    (hκ : 0 < 1 - γ + (2 + μ - γ) * ν) {z : ℝ}
    (hz : z ∈ Set.Ioo 0 (firstBesselRobinZero γ μ ν)) :
    0 < besselRobinFunc γ μ ν z := by
  by_contra! hle
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_besselRobinFunc_pos_on_Ioo hν hκ
  set w := min (δ / 2) (z / 2)
  have hw_pos : 0 < w := lt_min (half_pos hδ_pos) (half_pos hz.1)
  have hw_lt_δ : w < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hw_lt_z : w < z := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hz.1)
  have hcont : ContinuousOn (besselRobinFunc γ μ ν) (Set.Icc w z) :=
    (continuousOn_besselRobinFunc γ μ ν).mono fun _ hx ↦ hw_pos.trans_le hx.1
  obtain ⟨c, hc_mem, hc_zero⟩ :=
    intermediate_value_Icc' hw_lt_z.le hcont ⟨hle, (hδ w ⟨hw_pos, hw_lt_δ⟩).le⟩
  have hc_pos : 0 < c := hw_pos.trans_le hc_mem.1
  have hle_c : firstBesselRobinZero γ μ ν ≤ c :=
    csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hc_pos, hc_zero⟩
  linarith [hc_mem.2, hz.2]

/-- Strict positivity `0 < Real.besselJ ν z` on `(0, λ_{γ, μ, ν, 1}]`. -/
theorem besselJ_pos_of_le_firstBesselRobinZero {γ μ ν : ℝ} (hν : -1 < ν) (hσ : 0 < 2 + μ - γ)
    (hκ : 0 < 1 - γ + (2 + μ - γ) * ν) {z : ℝ}
    (hz : z ∈ Set.Ioc 0 (firstBesselRobinZero γ μ ν)) :
    0 < Real.besselJ ν z :=
  besselJ_pos_of_mem_Ioo_first_zero hν
    ⟨hz.1, hz.2.trans_lt (firstBesselRobinZero_mem_Ioo hν hσ hκ).2⟩

/-! ### Symmetric half-interval Sturm–Liouville solution and sharp Eq. `(4.20a)` -/

/-- Symmetric half-interval Sturm–Liouville eigenfunction `u_{γ, μ, ν}` on `(a, b)` for
Example `\label{ex4.3}` (Eqs. `\label{4.24a}` and `\label{4.32}`):
`u_{γ, μ, ν}(x) =`
`d_{(a, b)}(x)^{(1 - γ) / 2}`
`J_ν(λ_{γ, μ, ν, 1} (d_{(a, b)}(x) / ((b - a) / 2))^{(2 + μ - γ) / 2})`. -/
noncomputable def boundaryDistBesselSol (a b γ μ ν x : ℝ) : ℝ :=
  boundaryDist a b x ^ ((1 - γ) / 2) *
    Real.besselJ ν (firstBesselRobinZero γ μ ν *
      (boundaryDist a b x / ((b - a) / 2)) ^ ((2 + μ - γ) / 2))

/-- Unfolding formula for `boundaryDistBesselSol a b γ μ ν x`. -/
theorem boundaryDistBesselSol_def (a b γ μ ν x : ℝ) :
    boundaryDistBesselSol a b γ μ ν x =
      boundaryDist a b x ^ ((1 - γ) / 2) *
        Real.besselJ ν (firstBesselRobinZero γ μ ν *
          (boundaryDist a b x / ((b - a) / 2)) ^ ((2 + μ - γ) / 2)) := by
  unfold boundaryDistBesselSol; rfl

/-- Simplification formula for `boundaryDistBesselSol a b γ μ ν x`. -/
@[simp]
theorem boundaryDistBesselSol_apply (a b γ μ ν x : ℝ) :
    boundaryDistBesselSol a b γ μ ν x =
      boundaryDist a b x ^ ((1 - γ) / 2) *
        Real.besselJ ν (firstBesselRobinZero γ μ ν *
          (boundaryDist a b x / ((b - a) / 2)) ^ ((2 + μ - γ) / 2)) := by
  unfold boundaryDistBesselSol; rfl

/-- Algebraic midpoint-matching coefficient `A_{γ, μ, ν, c}` from line 808 of
`RS-Factorizations1D.tex`, parameterized by `yVal` representing `Y_ν(...)`. -/
noncomputable def besselMidpointCoeffA (a b γ μ ν c yVal : ℝ) : ℝ :=
  1 - (2 * π / (γ - μ - 2)) * ((b - a) / 2) ^ ((γ + 1) / 2) * yVal *
    deriv (fun x ↦ (x - a) ^ ((1 - γ) / 2) *
      Real.besselJ ν (2 * √c * (x - a) ^ ((2 + μ - γ) / 2) / (2 + μ - γ))) ((b + a) / 2)

/-- Algebraic midpoint-matching coefficient `B_{γ, μ, ν, c}` from line 812 of
`RS-Factorizations1D.tex`. -/
noncomputable def besselMidpointCoeffB (a b γ μ ν c : ℝ) : ℝ :=
  (2 * π / (γ - μ - 2)) * ((b - a) / 2) ^ ((γ + 1) / 2) *
    Real.besselJ ν (2 * √c * ((b - a) / 2) ^ ((2 + μ - γ) / 2) / (2 + μ - γ)) *
    deriv (fun x ↦ (x - a) ^ ((1 - γ) / 2) *
      Real.besselJ ν (2 * √c * (x - a) ^ ((2 + μ - γ) / 2) / (2 + μ - γ))) ((b + a) / 2)

private lemma hasDerivAt_leftHalfBessel {a γ μ ν c x : ℝ} (hx : a < x) (hc : 0 < c)
    (hσ : 0 < 2 + μ - γ) :
    HasDerivAt (fun y ↦ (y - a) ^ ((1 - γ) / 2) *
        Real.besselJ ν (2 * √c * (y - a) ^ ((2 + μ - γ) / 2) / (2 + μ - γ)))
      ((1 / 2) * (x - a) ^ ((-1 - γ) / 2) *
        besselRobinFunc γ μ ν (2 * √c * (x - a) ^ ((2 + μ - γ) / 2) / (2 + μ - γ))) x := by
  have hxa : 0 < x - a := sub_pos.mpr hx
  have hsub : HasDerivAt (fun y ↦ y - a) 1 x := (hasDerivAt_id' x).sub_const a
  have hpow1 : HasDerivAt (fun y ↦ (y - a) ^ ((1 - γ) / 2))
      (((1 - γ) / 2) * (x - a) ^ ((1 - γ) / 2 - 1)) x := by
    simpa using (hsub.rpow_const (Or.inl hxa.ne'))
  set z : ℝ := 2 * √c * (x - a) ^ ((2 + μ - γ) / 2) / (2 + μ - γ)
  have hz_pos : 0 < z := by
    dsimp only [z]
    have h1 : 0 < √c := Real.sqrt_pos.mpr hc
    have h2 : 0 < (x - a) ^ ((2 + μ - γ) / 2) := Real.rpow_pos_of_pos hxa _
    positivity
  have harg : HasDerivAt (fun y ↦ 2 * √c * (y - a) ^ ((2 + μ - γ) / 2) / (2 + μ - γ))
      (((2 + μ - γ) / 2) * z / (x - a)) x := by
    have hpow2 : HasDerivAt (fun y ↦ (y - a) ^ ((2 + μ - γ) / 2))
        (((2 + μ - γ) / 2) * (x - a) ^ ((2 + μ - γ) / 2 - 1)) x := by
      simpa using (hsub.rpow_const (Or.inl hxa.ne'))
    refine ((hpow2.const_mul (2 * √c)).div_const (2 + μ - γ)).congr_deriv ?_
    have hpow_rel : (x - a) ^ ((2 + μ - γ) / 2) = (x - a) ^ ((2 + μ - γ) / 2 - 1) * (x - a) := by
      rw [← Real.rpow_add_one hxa.ne']
      congr 1
      ring
    dsimp only [z]
    rw [hpow_rel]
    field_simp [hσ.ne', hxa.ne']
  have hJ := (Real.hasDerivAt_besselJ ν hz_pos).differentiableAt.hasDerivAt.comp x harg
  refine (hpow1.mul hJ).congr_deriv ?_
  have hp1 : (x - a) ^ ((1 - γ) / 2 - 1) = (x - a) ^ ((-1 - γ) / 2) := by
    congr 1; ring
  have hp2 : (x - a) ^ ((1 - γ) / 2) / (x - a) = (x - a) ^ ((-1 - γ) / 2) := by
    rw [← Real.rpow_sub_one hxa.ne', show (1 - γ) / 2 - 1 = (-1 - γ) / 2 by ring]
  simp only [Function.comp_apply]
  rw [hp1, besselRobinFunc_def]
  calc
    (1 - γ) / 2 * (x - a) ^ ((-1 - γ) / 2) * Real.besselJ ν z +
        (x - a) ^ ((1 - γ) / 2) * (deriv (Real.besselJ ν) z * (((2 + μ - γ) / 2) * z / (x - a))) =
      ((1 - γ) / 2) * (x - a) ^ ((-1 - γ) / 2) * Real.besselJ ν z +
        ((x - a) ^ ((1 - γ) / 2) / (x - a)) *
          (((2 + μ - γ) / 2) * z * deriv (Real.besselJ ν) z) := by
      ring
    _ = (1 / 2) * (x - a) ^ ((-1 - γ) / 2) *
          ((1 - γ) * Real.besselJ ν z + (2 + μ - γ) * z * deriv (Real.besselJ ν) z) := by
      rw [hp2]; ring

/-- When `c` satisfies Eq. `\label{4.32}`
(`c = ((b - a) / 2) ^ (γ - 2 - μ) * ((2 + μ - γ) ^ 2 / 4) * λ ^ 2`) with `G_{γ, μ, ν}(λ) = 0`,
the shared midpoint derivative vanishes and `A_{γ, μ, ν, c} = 1`. -/
theorem besselMidpointCoeffA_eq_one_of_besselRobinFunc_eq_zero {a b γ μ ν c yVal : ℝ}
    (hab : a < b) (hσ : 0 < 2 + μ - γ) (hc : 0 < c)
    (hG : besselRobinFunc γ μ ν (2 * √c * ((b - a) / 2) ^ ((2 + μ - γ) / 2) / (2 + μ - γ)) = 0) :
    besselMidpointCoeffA a b γ μ ν c yVal = 1 := by
  have hm : a < (b + a) / 2 := by linarith
  have hd := (hasDerivAt_leftHalfBessel (a := a) (γ := γ) (μ := μ) (ν := ν) hm hc hσ).deriv
  have hmid_sub : (b + a) / 2 - a = (b - a) / 2 := by ring
  rw [hmid_sub, hG, mul_zero] at hd
  rw [besselMidpointCoeffA, hd, mul_zero, sub_zero]

/-- When `c` satisfies Eq. `\label{4.32}` with `G_{γ, μ, ν}(λ) = 0`, the shared midpoint derivative
vanishes and `B_{γ, μ, ν, c} = 0`. -/
theorem besselMidpointCoeffB_eq_zero_of_besselRobinFunc_eq_zero {a b γ μ ν c : ℝ}
    (hab : a < b) (hσ : 0 < 2 + μ - γ) (hc : 0 < c)
    (hG : besselRobinFunc γ μ ν (2 * √c * ((b - a) / 2) ^ ((2 + μ - γ) / 2) / (2 + μ - γ)) = 0) :
    besselMidpointCoeffB a b γ μ ν c = 0 := by
  have hm : a < (b + a) / 2 := by linarith
  have hd := (hasDerivAt_leftHalfBessel (a := a) (γ := γ) (μ := μ) (ν := ν) hm hc hσ).deriv
  have hmid_sub : (b + a) / 2 - a = (b - a) / 2 := by ring
  rw [hmid_sub, hG, mul_zero] at hd
  rw [besselMidpointCoeffB, hd, mul_zero]

private noncomputable def halfBesselSol (γ μ ν lam L r : ℝ) : ℝ :=
  r ^ ((1 - γ) / 2) * Real.besselJ ν (lam * (r / L) ^ ((2 + μ - γ) / 2))

private lemma hasDerivAt_halfBesselSol {γ μ ν lam L r : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hlam : 0 < lam) :
    HasDerivAt (halfBesselSol γ μ ν lam L)
      ((1 / 2) * r ^ ((-1 - γ) / 2) *
        besselRobinFunc γ μ ν (lam * (r / L) ^ ((2 + μ - γ) / 2))) r := by
  have hpow1 : HasDerivAt (fun y : ℝ ↦ y ^ ((1 - γ) / 2))
      (((1 - γ) / 2) * r ^ ((1 - γ) / 2 - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  set z : ℝ := lam * (r / L) ^ ((2 + μ - γ) / 2)
  have hz_pos : 0 < z := mul_pos hlam (Real.rpow_pos_of_pos (div_pos hr hL) _)
  have harg : HasDerivAt (fun y : ℝ ↦ lam * (y / L) ^ ((2 + μ - γ) / 2))
      (((2 + μ - γ) / 2) * z / r) r := by
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / L) (1 / L) r := by
      simpa using (hasDerivAt_id' r).div_const L
    have hpow2 : HasDerivAt (fun y : ℝ ↦ (y / L) ^ ((2 + μ - γ) / 2))
        ((1 / L) * ((2 + μ - γ) / 2) * (r / L) ^ ((2 + μ - γ) / 2 - 1)) r :=
      hdiv.rpow_const (Or.inl (div_pos hr hL).ne')
    refine (hpow2.const_mul lam).congr_deriv ?_
    have hpow_rel : (r / L) ^ ((2 + μ - γ) / 2) = (r / L) ^ ((2 + μ - γ) / 2 - 1) * (r / L) := by
      rw [← Real.rpow_add_one (div_pos hr hL).ne']
      congr 1; ring
    dsimp only [z]
    rw [hpow_rel]
    field_simp [hr.ne', hL.ne']
  have hJ := (Real.hasDerivAt_besselJ ν hz_pos).differentiableAt.hasDerivAt.comp r harg
  refine (hpow1.mul hJ).congr_deriv ?_
  have hp1 : r ^ ((1 - γ) / 2 - 1) = r ^ ((-1 - γ) / 2) := by congr 1; ring
  have hp2 : r ^ ((1 - γ) / 2) / r = r ^ ((-1 - γ) / 2) := by
    rw [← Real.rpow_sub_one hr.ne', show (1 - γ) / 2 - 1 = (-1 - γ) / 2 by ring]
  simp only [Function.comp_apply]
  rw [hp1, besselRobinFunc_def]
  calc
    (1 - γ) / 2 * r ^ ((-1 - γ) / 2) * Real.besselJ ν z +
        r ^ ((1 - γ) / 2) * (deriv (Real.besselJ ν) z * (((2 + μ - γ) / 2) * z / r)) =
      ((1 - γ) / 2) * r ^ ((-1 - γ) / 2) * Real.besselJ ν z +
        (r ^ ((1 - γ) / 2) / r) * (((2 + μ - γ) / 2) * z * deriv (Real.besselJ ν) z) := by ring
    _ = (1 / 2) * r ^ ((-1 - γ) / 2) *
          ((1 - γ) * Real.besselJ ν z + (2 + μ - γ) * z * deriv (Real.besselJ ν) z) := by
      rw [hp2]; ring

private lemma hasDerivAt_besselRobinFunc (γ μ ν : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (besselRobinFunc γ μ ν)
      ((1 - γ) * deriv (Real.besselJ ν) z +
        (2 + μ - γ) * ((ν ^ 2 - z ^ 2) / z) * Real.besselJ ν z) z := by
  have hJ1 : HasDerivAt (Real.besselJ ν) (deriv (Real.besselJ ν) z) z :=
    (Real.hasDerivAt_besselJ ν hz).differentiableAt.hasDerivAt
  have hev : deriv (Real.besselJ ν) =ᶠ[𝓝 z]
      fun w ↦ (Real.besselJ (ν - 1) w - Real.besselJ (ν + 1) w) / 2 := by
    filter_upwards [eventually_gt_nhds hz] with w hw
    exact Real.deriv_besselJ_eq_sub_div ν hw
  have hJ2 : HasDerivAt (deriv (Real.besselJ ν)) (deriv (deriv (Real.besselJ ν)) z) z :=
    ((((Real.hasDerivAt_besselJ (ν - 1) hz).differentiableAt.hasDerivAt.sub
      (Real.hasDerivAt_besselJ (ν + 1) hz).differentiableAt.hasDerivAt).div_const 2
      ).congr_of_eventuallyEq hev).differentiableAt.hasDerivAt
  have hprod : HasDerivAt (fun w : ℝ ↦ (2 + μ - γ) * w * deriv (Real.besselJ ν) w)
      ((2 + μ - γ) * 1 * deriv (Real.besselJ ν) z +
        (2 + μ - γ) * z * deriv (deriv (Real.besselJ ν)) z) z :=
    ((hasDerivAt_id' z).const_mul (2 + μ - γ)).mul hJ2
  refine ((hJ1.const_mul (1 - γ)).add hprod).congr_deriv ?_
  have hode := Real.sq_mul_deriv_deriv_besselJ_add ν hz
  field_simp [hz.ne']
  linear_combination (2 + μ - γ) * hode

private lemma hasDerivAt_rpow_mul_deriv_halfBesselSol {γ μ ν lam L r : ℝ} (hr : 0 < r)
    (hL : 0 < L) (hlam : 0 < lam) :
    HasDerivAt
      (fun y : ℝ ↦ (1 / 2) * y ^ ((γ - 1) / 2) *
        besselRobinFunc γ μ ν (lam * (y / L) ^ ((2 + μ - γ) / 2)))
      (-(((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4 * r ^ (γ - 2) +
        (L ^ (γ - μ - 2) * ((2 + μ - γ) ^ 2 / 4) * lam ^ 2) * r ^ μ) *
        halfBesselSol γ μ ν lam L r) r := by
  have hpow : HasDerivAt (fun y : ℝ ↦ (1 / 2) * y ^ ((γ - 1) / 2))
      ((1 / 2) * (((γ - 1) / 2) * r ^ ((γ - 1) / 2 - 1))) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul (1 / 2)
  set z : ℝ := lam * (r / L) ^ ((2 + μ - γ) / 2)
  have hz_pos : 0 < z := mul_pos hlam (Real.rpow_pos_of_pos (div_pos hr hL) _)
  have harg : HasDerivAt (fun y : ℝ ↦ lam * (y / L) ^ ((2 + μ - γ) / 2))
      (((2 + μ - γ) / 2) * z / r) r := by
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / L) (1 / L) r := by
      simpa using (hasDerivAt_id' r).div_const L
    have hpow2 : HasDerivAt (fun y : ℝ ↦ (y / L) ^ ((2 + μ - γ) / 2))
        ((1 / L) * ((2 + μ - γ) / 2) * (r / L) ^ ((2 + μ - γ) / 2 - 1)) r :=
      hdiv.rpow_const (Or.inl (div_pos hr hL).ne')
    refine (hpow2.const_mul lam).congr_deriv ?_
    have hpow_rel : (r / L) ^ ((2 + μ - γ) / 2) = (r / L) ^ ((2 + μ - γ) / 2 - 1) * (r / L) := by
      rw [← Real.rpow_add_one (div_pos hr hL).ne']
      congr 1; ring
    dsimp only [z]
    rw [hpow_rel]
    field_simp [hr.ne', hL.ne']
  have hG := (hasDerivAt_besselRobinFunc γ μ ν hz_pos).comp r harg
  refine (hpow.mul hG).congr_deriv ?_
  have hp_g3 : r ^ ((γ - 1) / 2 - 1) = r ^ ((γ - 3) / 2) := by congr 1; ring
  have hp_div : r ^ ((γ - 1) / 2) / r = r ^ ((γ - 3) / 2) := by
    rw [← Real.rpow_sub_one hr.ne', show (γ - 1) / 2 - 1 = (γ - 3) / 2 by ring]
  have hp_g2 : r ^ (γ - 2) * r ^ ((1 - γ) / 2) = r ^ ((γ - 3) / 2) := by
    rw [← Real.rpow_add hr]
    congr 1; ring
  have hp_mu : r ^ μ * r ^ ((1 - γ) / 2) = r ^ ((γ - 3) / 2) * r ^ (2 + μ - γ) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1; ring
  have hz_sq : z ^ 2 = lam ^ 2 * L ^ (γ - μ - 2) * r ^ (2 + μ - γ) := by
    dsimp only [z]
    rw [mul_pow, ← Real.rpow_natCast ((r / L) ^ ((2 + μ - γ) / 2)) 2,
      ← Real.rpow_mul (div_pos hr hL).le,
      show (2 + μ - γ) / 2 * ((2 : ℕ) : ℝ) = 2 + μ - γ by push_cast; ring,
      Real.div_rpow hr.le hL.le, div_eq_mul_inv, ← Real.rpow_neg hL.le,
      show -(2 + μ - γ) = γ - μ - 2 by ring]
    ring
  simp only [Function.comp_apply]
  rw [hp_g3, besselRobinFunc_def, halfBesselSol]
  have hstep1 :
      (1 / 2) * (((γ - 1) / 2) * r ^ ((γ - 3) / 2)) *
          ((1 - γ) * Real.besselJ ν z + (2 + μ - γ) * z * deriv (Real.besselJ ν) z) +
        (1 / 2) * r ^ ((γ - 1) / 2) *
          (((1 - γ) * deriv (Real.besselJ ν) z +
            (2 + μ - γ) * ((ν ^ 2 - z ^ 2) / z) * Real.besselJ ν z) *
            (((2 + μ - γ) / 2) * z / r)) =
      r ^ ((γ - 3) / 2) * Real.besselJ ν z *
        (-((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4 -
          ((2 + μ - γ) ^ 2 / 4) * z ^ 2) := by
    have hz_ne : z ≠ 0 := hz_pos.ne'
    have hsplit : (1 / 2) * r ^ ((γ - 1) / 2) *
        (((1 - γ) * deriv (Real.besselJ ν) z +
          (2 + μ - γ) * ((ν ^ 2 - z ^ 2) / z) * Real.besselJ ν z) *
          (((2 + μ - γ) / 2) * z / r)) =
      (r ^ ((γ - 1) / 2) / r) * ((1 / 2) * ((2 + μ - γ) / 2) *
        ((1 - γ) * z * deriv (Real.besselJ ν) z +
          (2 + μ - γ) * (ν ^ 2 - z ^ 2) * Real.besselJ ν z)) := by
      field_simp [hz_ne, hr.ne']
    rw [hsplit, hp_div]
    ring
  rw [hstep1, hz_sq]
  calc
    r ^ ((γ - 3) / 2) * Real.besselJ ν z *
        (-((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4 -
          ((2 + μ - γ) ^ 2 / 4) * (lam ^ 2 * L ^ (γ - μ - 2) * r ^ (2 + μ - γ))) =
      -((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4 *
          (r ^ ((γ - 3) / 2)) * Real.besselJ ν z -
        (L ^ (γ - μ - 2) * ((2 + μ - γ) ^ 2 / 4) * lam ^ 2) *
          (r ^ ((γ - 3) / 2) * r ^ (2 + μ - γ)) * Real.besselJ ν z := by ring
    _ = -(((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4 * r ^ (γ - 2) +
          (L ^ (γ - μ - 2) * ((2 + μ - γ) ^ 2 / 4) * lam ^ 2) * r ^ μ) *
        (r ^ ((1 - γ) / 2) * Real.besselJ ν z) := by
      rw [← hp_mu, ← hp_g2]
      ring

private lemma hasDerivAt_of_left_right {f : ℝ → ℝ} {m f' : ℝ}
    (hl : HasDerivWithinAt f f' (Set.Iic m) m)
    (hr : HasDerivWithinAt f f' (Set.Ici m) m) :
    HasDerivAt f f' m := by
  have hu := hl.union hr
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu

/-- Strict positivity `0 < boundaryDistBesselSol a b γ μ ν x` for every `x ∈ (a, b)` under
`a < b`, `-1 < ν`, `0 < 2 + μ - γ`, and `0 < 1 - γ + (2 + μ - γ) * ν`. -/
theorem boundaryDistBesselSol_pos_of_mem_Ioo {a b γ μ ν x : ℝ} (hab : a < b) (hν : -1 < ν)
    (hσ : 0 < 2 + μ - γ) (hκ : 0 < 1 - γ + (2 + μ - γ) * ν) (hx : x ∈ Set.Ioo a b) :
    0 < boundaryDistBesselSol a b γ μ ν x := by
  have hd_pos : 0 < boundaryDist a b x := boundaryDist_pos_of_mem_Ioo hx
  have hd_le : boundaryDist a b x ≤ (b - a) / 2 := boundaryDist_le_half_sub a b x
  have hL_pos : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  have hlam_pos : 0 < firstBesselRobinZero γ μ ν :=
    (firstBesselRobinZero_mem_Ioo hν hσ hκ).1
  have hratio_pos : 0 < boundaryDist a b x / ((b - a) / 2) := div_pos hd_pos hL_pos
  have hratio_le : boundaryDist a b x / ((b - a) / 2) ≤ 1 := (div_le_one hL_pos).mpr hd_le
  have hrpow_pos : 0 < (boundaryDist a b x / ((b - a) / 2)) ^ ((2 + μ - γ) / 2) :=
    Real.rpow_pos_of_pos hratio_pos _
  have hrpow_le : (boundaryDist a b x / ((b - a) / 2)) ^ ((2 + μ - γ) / 2) ≤ 1 :=
    Real.rpow_le_one hratio_pos.le hratio_le (half_pos hσ).le
  have harg_mem : firstBesselRobinZero γ μ ν *
      (boundaryDist a b x / ((b - a) / 2)) ^ ((2 + μ - γ) / 2) ∈
      Set.Ioc 0 (firstBesselRobinZero γ μ ν) :=
    ⟨mul_pos hlam_pos hrpow_pos, mul_le_of_le_one_right hlam_pos.le hrpow_le⟩
  rw [boundaryDistBesselSol_def]
  exact mul_pos (Real.rpow_pos_of_pos hd_pos _)
    (besselJ_pos_of_le_firstBesselRobinZero hν hσ hκ harg_mem)

private noncomputable def boundaryDistBesselSolDeriv (a b γ μ ν x : ℝ) : ℝ :=
  if x ≤ (b + a) / 2 then
    (1 / 2) * (x - a) ^ ((-1 - γ) / 2) *
      besselRobinFunc γ μ ν (firstBesselRobinZero γ μ ν *
        ((x - a) / ((b - a) / 2)) ^ ((2 + μ - γ) / 2))
  else
    -(1 / 2) * (b - x) ^ ((-1 - γ) / 2) *
      besselRobinFunc γ μ ν (firstBesselRobinZero γ μ ν *
        ((b - x) / ((b - a) / 2)) ^ ((2 + μ - γ) / 2))

private lemma hasDerivAt_boundaryDistBesselSol {a b γ μ ν x : ℝ} (hab : a < b) (hν : -1 < ν)
    (hσ : 0 < 2 + μ - γ) (hκ : 0 < 1 - γ + (2 + μ - γ) * ν) (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (boundaryDistBesselSol a b γ μ ν) (boundaryDistBesselSolDeriv a b γ μ ν x) x := by
  set m := (b + a) / 2
  set L := (b - a) / 2
  set lam := firstBesselRobinZero γ μ ν
  have hL : 0 < L := half_pos (sub_pos.mpr hab)
  have hlam : 0 < lam := (firstBesselRobinZero_mem_Ioo hν hσ hκ).1
  have hGlam : besselRobinFunc γ μ ν lam = 0 := besselRobinFunc_firstBesselRobinZero hν hσ hκ
  rcases lt_trichotomy x m with hlt | rfl | hgt
  · have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hd_left : HasDerivAt (fun y ↦ halfBesselSol γ μ ν lam L (y - a))
        ((1 / 2) * (x - a) ^ ((-1 - γ) / 2) *
          besselRobinFunc γ μ ν (lam * ((x - a) / L) ^ ((2 + μ - γ) / 2))) x := by
      have hd := (hasDerivAt_halfBesselSol (γ := γ) (μ := μ) (ν := ν) hxa hL hlam).comp x
        ((hasDerivAt_id' x).sub_const a)
      rw [mul_one] at hd
      exact hd
    have hev : boundaryDistBesselSol a b γ μ ν =ᶠ[𝓝 x]
        fun y ↦ halfBesselSol γ μ ν lam L (y - a) := by
      filter_upwards [eventually_lt_nhds hlt] with y hy
      rw [boundaryDistBesselSol_def, halfBesselSol, boundaryDist_def,
        ite_eq_left_iff.mpr fun h ↦ absurd hy.le h]
    dsimp only [boundaryDistBesselSolDeriv]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    exact hd_left.congr_of_eventuallyEq hev
  · have hm_sub_a : m - a = L := by dsimp only [m, L]; ring
    have hb_sub_m : b - m = L := by dsimp only [m, L]; ring
    have hL_div : L / L = 1 := div_self hL.ne'
    have hval0 : (1 / 2) * L ^ ((-1 - γ) / 2) *
        besselRobinFunc γ μ ν (lam * (L / L) ^ ((2 + μ - γ) / 2)) = 0 := by
      rw [hL_div, Real.one_rpow, mul_one, hGlam, mul_zero]
    have hd_left_at : HasDerivAt (fun y ↦ halfBesselSol γ μ ν lam L (y - a)) 0 m := by
      have hd := (hasDerivAt_halfBesselSol (γ := γ) (μ := μ) (ν := ν)
        (hm_sub_a ▸ hL) hL hlam).comp m ((hasDerivAt_id' m).sub_const a)
      rw [mul_one, hm_sub_a, hval0] at hd
      exact hd
    have hd_right_at : HasDerivAt (fun y ↦ halfBesselSol γ μ ν lam L (b - y)) 0 m := by
      have hd := (hasDerivAt_halfBesselSol (γ := γ) (μ := μ) (ν := ν)
        (r := b - m) (hb_sub_m.symm ▸ hL) hL hlam).comp m
        (HasDerivAt.sub (hasDerivAt_const m b) (hasDerivAt_id' m) :
          HasDerivAt (fun y ↦ b - y) (0 - 1) m)
      rw [zero_sub, mul_neg_one, hb_sub_m, hval0, neg_zero] at hd
      exact hd
    have hl : HasDerivWithinAt (boundaryDistBesselSol a b γ μ ν) 0 (Set.Iic m) m :=
      hd_left_at.hasDerivWithinAt.congr
        (fun y (hy : y ≤ m) ↦ by
          rw [boundaryDistBesselSol_def, halfBesselSol, boundaryDist_def,
            ite_eq_left_iff.mpr fun h ↦ absurd hy h])
        (by rw [boundaryDistBesselSol_def, halfBesselSol, boundaryDist_midpoint, hm_sub_a])
    have hr : HasDerivWithinAt (boundaryDistBesselSol a b γ μ ν) 0 (Set.Ici m) m :=
      hd_right_at.hasDerivWithinAt.congr
        (fun y (hy : m ≤ y) ↦ by
          rcases hy.eq_or_lt with rfl | hmy
          · rw [boundaryDistBesselSol_def, halfBesselSol, boundaryDist_midpoint, hb_sub_m]
          · rw [boundaryDistBesselSol_def, halfBesselSol, boundaryDist_def,
              ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hmy)])
        (by rw [boundaryDistBesselSol_def, halfBesselSol, boundaryDist_midpoint, hb_sub_m])
    dsimp only [boundaryDistBesselSolDeriv]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hm_sub_a, hval0]
    exact hasDerivAt_of_left_right hl hr
  · have hbx : 0 < b - x := sub_pos.mpr hx.2
    have hd_right : HasDerivAt (fun y ↦ halfBesselSol γ μ ν lam L (b - y))
        (-(1 / 2) * (b - x) ^ ((-1 - γ) / 2) *
          besselRobinFunc γ μ ν (lam * ((b - x) / L) ^ ((2 + μ - γ) / 2))) x := by
      have hd := (hasDerivAt_halfBesselSol (γ := γ) (μ := μ) (ν := ν) hbx hL hlam).comp x
        ((hasDerivAt_const x b).sub (hasDerivAt_id' x))
      refine hd.congr_deriv ?_
      ring
    have hev : boundaryDistBesselSol a b γ μ ν =ᶠ[𝓝 x]
        fun y ↦ halfBesselSol γ μ ν lam L (b - y) := by
      filter_upwards [eventually_gt_nhds hgt] with y hy
      rw [boundaryDistBesselSol_def, halfBesselSol, boundaryDist_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy)]
    dsimp only [boundaryDistBesselSolDeriv]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
    exact hd_right.congr_of_eventuallyEq hev

/-- Continuous differentiability `ContDiffOn ℝ 1 (boundaryDistBesselSol a b γ μ ν) (Set.Ioo a b)`
across the midpoint `(b + a) / 2` under `a < b`, `-1 < ν`, `0 < 2 + μ - γ`, and
`0 < 1 - γ + (2 + μ - γ) * ν`. -/
theorem contDiffOn_boundaryDistBesselSol {a b γ μ ν : ℝ} (hab : a < b) (hν : -1 < ν)
    (hσ : 0 < 2 + μ - γ) (hκ : 0 < 1 - γ + (2 + μ - γ) * ν) :
    ContDiffOn ℝ 1 (boundaryDistBesselSol a b γ μ ν) (Set.Ioo a b) := by
  set m := (b + a) / 2
  set L := (b - a) / 2
  set lam := firstBesselRobinZero γ μ ν
  have hL : 0 < L := half_pos (sub_pos.mpr hab)
  have hlam : 0 < lam := (firstBesselRobinZero_mem_Ioo hν hσ hκ).1
  have hGlam : besselRobinFunc γ μ ν lam = 0 := besselRobinFunc_firstBesselRobinZero hν hσ hκ
  have hm_sub_a : m - a = L := by dsimp only [m, L]; ring
  have hb_sub_m : b - m = L := by dsimp only [m, L]; ring
  have hL_div : L / L = 1 := div_self hL.ne'
  have hval0 : (1 / 2) * L ^ ((-1 - γ) / 2) *
      besselRobinFunc γ μ ν (lam * (L / L) ^ ((2 + μ - γ) / 2)) = 0 := by
    rw [hL_div, Real.one_rpow, mul_one, hGlam, mul_zero]
  have hcont_left : ContinuousOn
      (fun y ↦ (1 / 2) * (y - a) ^ ((-1 - γ) / 2) *
        besselRobinFunc γ μ ν (lam * ((y - a) / L) ^ ((2 + μ - γ) / 2))) (Set.Ioo a b) := by
    refine ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
      fun _ (hy : _ ∈ Set.Ioo a b) ↦ Or.inl (sub_pos.mpr hy.1).ne'))).mul ?_
    refine (continuousOn_besselRobinFunc γ μ ν).comp ?_ fun y hy ↦ ?_
    · exact continuousOn_const.mul
        (((continuousOn_id.sub continuousOn_const).div_const L).rpow_const
          fun _ (hy : _ ∈ Set.Ioo a b) ↦ Or.inl (div_pos (sub_pos.mpr hy.1) hL).ne')
    · exact mul_pos hlam (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hy.1) hL) _)
  have hcont_right : ContinuousOn
      (fun y ↦ -(1 / 2) * (b - y) ^ ((-1 - γ) / 2) *
        besselRobinFunc γ μ ν (lam * ((b - y) / L) ^ ((2 + μ - γ) / 2))) (Set.Ioo a b) := by
    refine ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
      fun _ (hy : _ ∈ Set.Ioo a b) ↦ Or.inl (sub_pos.mpr hy.2).ne'))).mul ?_
    refine (continuousOn_besselRobinFunc γ μ ν).comp ?_ fun y hy ↦ ?_
    · exact continuousOn_const.mul
        (((continuousOn_const.sub continuousOn_id).div_const L).rpow_const
          fun _ (hy : _ ∈ Set.Ioo a b) ↦ Or.inl (div_pos (sub_pos.mpr hy.2) hL).ne')
    · exact mul_pos hlam (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hy.2) hL) _)
  have hcont_deriv : ContinuousOn (boundaryDistBesselSolDeriv a b γ μ ν) (Set.Ioo a b) := by
    refine (hcont_left.mono Set.inter_subset_left).if ?_ (hcont_right.mono Set.inter_subset_left)
    intro y hy
    have hym : y = m := by
      have hfr := frontier_Iic_subset (a := m) hy.2
      simp only [Set.mem_singleton_iff] at hfr
      exact hfr
    subst hym
    change (1 / 2) * (m - a) ^ ((-1 - γ) / 2) *
        besselRobinFunc γ μ ν (lam * ((m - a) / L) ^ ((2 + μ - γ) / 2)) =
      -(1 / 2) * (b - m) ^ ((-1 - γ) / 2) *
        besselRobinFunc γ μ ν (lam * ((b - m) / L) ^ ((2 + μ - γ) / 2))
    rw [hm_sub_a, hb_sub_m]
    linarith [hval0]
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx ↦
    (hasDerivAt_boundaryDistBesselSol hab hν hσ hκ hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  exact contDiffOn_zero.mpr (hcont_deriv.congr fun x hx ↦
    (hasDerivAt_boundaryDistBesselSol hab hν hσ hκ hx).deriv)

private noncomputable def boundaryDistBesselFlux (a b γ μ ν x : ℝ) : ℝ :=
  if x ≤ (b + a) / 2 then
    (1 / 2) * (x - a) ^ ((γ - 1) / 2) *
      besselRobinFunc γ μ ν (firstBesselRobinZero γ μ ν *
        ((x - a) / ((b - a) / 2)) ^ ((2 + μ - γ) / 2))
  else
    -(1 / 2) * (b - x) ^ ((γ - 1) / 2) *
      besselRobinFunc γ μ ν (firstBesselRobinZero γ μ ν *
        ((b - x) / ((b - a) / 2)) ^ ((2 + μ - γ) / 2))

private lemma eqOn_boundaryDist_rpow_mul_deriv_sol {a b γ μ ν : ℝ} (hab : a < b) (hν : -1 < ν)
    (hσ : 0 < 2 + μ - γ) (hκ : 0 < 1 - γ + (2 + μ - γ) * ν) :
    Set.EqOn
      (fun x ↦ boundaryDist a b x ^ γ * deriv (boundaryDistBesselSol a b γ μ ν) x)
      (boundaryDistBesselFlux a b γ μ ν) (Set.Ioo a b) := by
  intro x hx
  dsimp only
  rw [(hasDerivAt_boundaryDistBesselSol hab hν hσ hκ hx).deriv, boundaryDist_def]
  dsimp only [boundaryDistBesselSolDeriv, boundaryDistBesselFlux]
  split_ifs with h
  · have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hp : (x - a) ^ γ * (x - a) ^ ((-1 - γ) / 2) = (x - a) ^ ((γ - 1) / 2) := by
      rw [← Real.rpow_add hxa]
      congr 1; ring
    calc
      (x - a) ^ γ * ((1 / 2) * (x - a) ^ ((-1 - γ) / 2) *
          besselRobinFunc γ μ ν (firstBesselRobinZero γ μ ν *
            ((x - a) / ((b - a) / 2)) ^ ((2 + μ - γ) / 2))) =
        (1 / 2) * ((x - a) ^ γ * (x - a) ^ ((-1 - γ) / 2)) *
          besselRobinFunc γ μ ν (firstBesselRobinZero γ μ ν *
            ((x - a) / ((b - a) / 2)) ^ ((2 + μ - γ) / 2)) := by ring
      _ = (1 / 2) * (x - a) ^ ((γ - 1) / 2) *
          besselRobinFunc γ μ ν (firstBesselRobinZero γ μ ν *
            ((x - a) / ((b - a) / 2)) ^ ((2 + μ - γ) / 2)) := by rw [hp]
  · have hbx : 0 < b - x := sub_pos.mpr hx.2
    have hp : (b - x) ^ γ * (b - x) ^ ((-1 - γ) / 2) = (b - x) ^ ((γ - 1) / 2) := by
      rw [← Real.rpow_add hbx]
      congr 1; ring
    calc
      (b - x) ^ γ * (-(1 / 2) * (b - x) ^ ((-1 - γ) / 2) *
          besselRobinFunc γ μ ν (firstBesselRobinZero γ μ ν *
            ((b - x) / ((b - a) / 2)) ^ ((2 + μ - γ) / 2))) =
        -(1 / 2) * ((b - x) ^ γ * (b - x) ^ ((-1 - γ) / 2)) *
          besselRobinFunc γ μ ν (firstBesselRobinZero γ μ ν *
            ((b - x) / ((b - a) / 2)) ^ ((2 + μ - γ) / 2)) := by ring
      _ = -(1 / 2) * (b - x) ^ ((γ - 1) / 2) *
          besselRobinFunc γ μ ν (firstBesselRobinZero γ μ ν *
            ((b - x) / ((b - a) / 2)) ^ ((2 + μ - γ) / 2)) := by rw [hp]

private lemma hasDerivAt_boundaryDistBesselFlux {a b γ μ ν x : ℝ} (hab : a < b) (hν : -1 < ν)
    (hσ : 0 < 2 + μ - γ) (hκ : 0 < 1 - γ + (2 + μ - γ) * ν) (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (boundaryDistBesselFlux a b γ μ ν)
      (-(((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4 * boundaryDist a b x ^ (γ - 2) +
        (((b - a) / 2) ^ (γ - μ - 2) * ((2 + μ - γ) ^ 2 / 4) *
          (firstBesselRobinZero γ μ ν) ^ 2) * boundaryDist a b x ^ μ) *
        boundaryDistBesselSol a b γ μ ν x) x := by
  set m := (b + a) / 2
  set L := (b - a) / 2
  set lam := firstBesselRobinZero γ μ ν
  set c_eq : ℝ := L ^ (γ - μ - 2) * ((2 + μ - γ) ^ 2 / 4) * lam ^ 2
  have hL : 0 < L := half_pos (sub_pos.mpr hab)
  have hlam : 0 < lam := (firstBesselRobinZero_mem_Ioo hν hσ hκ).1
  have hGlam : besselRobinFunc γ μ ν lam = 0 := besselRobinFunc_firstBesselRobinZero hν hσ hκ
  rcases lt_trichotomy x m with hlt | rfl | hgt
  · have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hd_left : HasDerivAt
        (fun y : ℝ ↦ (1 / 2) * (y - a) ^ ((γ - 1) / 2) *
          besselRobinFunc γ μ ν (lam * ((y - a) / L) ^ ((2 + μ - γ) / 2)))
        (-(((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4 * (x - a) ^ (γ - 2) +
          c_eq * (x - a) ^ μ) * halfBesselSol γ μ ν lam L (x - a)) x := by
      have hd := (hasDerivAt_rpow_mul_deriv_halfBesselSol (γ := γ) (μ := μ) (ν := ν)
        hxa hL hlam).comp x ((hasDerivAt_id' x).sub_const a)
      rw [mul_one] at hd
      exact hd
    have hev : boundaryDistBesselFlux a b γ μ ν =ᶠ[𝓝 x]
        fun y : ℝ ↦ (1 / 2) * (y - a) ^ ((γ - 1) / 2) *
          besselRobinFunc γ μ ν (lam * ((y - a) / L) ^ ((2 + μ - γ) / 2)) := by
      filter_upwards [eventually_lt_nhds hlt] with y hy
      dsimp only [boundaryDistBesselFlux]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hy.le h]
    rw [boundaryDistBesselSol_def, boundaryDist_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    exact hd_left.congr_of_eventuallyEq hev
  · have hm_sub_a : m - a = L := by dsimp only [m, L]; ring
    have hb_sub_m : b - m = L := by dsimp only [m, L]; ring
    have hL_div : L / L = 1 := div_self hL.ne'
    have hflux0 : (1 / 2) * L ^ ((γ - 1) / 2) *
        besselRobinFunc γ μ ν (lam * (L / L) ^ ((2 + μ - γ) / 2)) = 0 := by
      rw [hL_div, Real.one_rpow, mul_one, hGlam, mul_zero]
    set rhs_m : ℝ :=
      -(((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4 * L ^ (γ - 2) + c_eq * L ^ μ) *
        halfBesselSol γ μ ν lam L L
    have hd_left_at : HasDerivAt
        (fun y : ℝ ↦ (1 / 2) * (y - a) ^ ((γ - 1) / 2) *
          besselRobinFunc γ μ ν (lam * ((y - a) / L) ^ ((2 + μ - γ) / 2))) rhs_m m := by
      have hd := (hasDerivAt_rpow_mul_deriv_halfBesselSol (γ := γ) (μ := μ) (ν := ν)
        (hm_sub_a ▸ hL) hL hlam).comp m ((hasDerivAt_id' m).sub_const a)
      rw [mul_one, hm_sub_a] at hd
      exact hd
    have hd_right_at : HasDerivAt
        (fun y : ℝ ↦ -(1 / 2) * (b - y) ^ ((γ - 1) / 2) *
          besselRobinFunc γ μ ν (lam * ((b - y) / L) ^ ((2 + μ - γ) / 2))) rhs_m m := by
      have hd := ((hasDerivAt_rpow_mul_deriv_halfBesselSol (γ := γ) (μ := μ) (ν := ν)
        (r := b - m) (hb_sub_m.symm ▸ hL) hL hlam).comp m
        (HasDerivAt.sub (hasDerivAt_const m b) (hasDerivAt_id' m) :
          HasDerivAt (fun y ↦ b - y) (0 - 1) m)).neg
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by
          change -(1 / 2) * (b - y) ^ ((γ - 1) / 2) *
              besselRobinFunc γ μ ν (lam * ((b - y) / L) ^ ((2 + μ - γ) / 2)) =
            -(1 / 2 * (b - y) ^ ((γ - 1) / 2) *
              besselRobinFunc γ μ ν (lam * ((b - y) / L) ^ ((2 + μ - γ) / 2)))
          ring)).congr_deriv ?_
      rw [zero_sub, mul_neg_one, neg_neg, hb_sub_m]
    have hl : HasDerivWithinAt (boundaryDistBesselFlux a b γ μ ν) rhs_m (Set.Iic m) m :=
      hd_left_at.hasDerivWithinAt.congr
        (fun y (hy : y ≤ m) ↦ by
          dsimp only [boundaryDistBesselFlux]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h])
        (by
          dsimp only [boundaryDistBesselFlux]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hm_sub_a])
    have hr : HasDerivWithinAt (boundaryDistBesselFlux a b γ μ ν) rhs_m (Set.Ici m) m :=
      hd_right_at.hasDerivWithinAt.congr
        (fun y (hy : m ≤ y) ↦ by
          rcases hy.eq_or_lt with rfl | hmy
          · dsimp only [boundaryDistBesselFlux]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
            change (1 / 2) * (m - a) ^ ((γ - 1) / 2) *
                besselRobinFunc γ μ ν (lam * ((m - a) / L) ^ ((2 + μ - γ) / 2)) =
              -(1 / 2) * (b - m) ^ ((γ - 1) / 2) *
                besselRobinFunc γ μ ν (lam * ((b - m) / L) ^ ((2 + μ - γ) / 2))
            rw [hm_sub_a, hb_sub_m]
            linarith [hflux0]
          · dsimp only [boundaryDistBesselFlux]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hmy)])
        (by
          dsimp only [boundaryDistBesselFlux]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
          change (1 / 2) * (m - a) ^ ((γ - 1) / 2) *
              besselRobinFunc γ μ ν (lam * ((m - a) / L) ^ ((2 + μ - γ) / 2)) =
            -(1 / 2) * (b - m) ^ ((γ - 1) / 2) *
              besselRobinFunc γ μ ν (lam * ((b - m) / L) ^ ((2 + μ - γ) / 2))
          rw [hm_sub_a, hb_sub_m]
          linarith [hflux0])
    rw [boundaryDistBesselSol_def, boundaryDist_midpoint]
    exact hasDerivAt_of_left_right hl hr
  · have hbx : 0 < b - x := sub_pos.mpr hx.2
    have hd_right : HasDerivAt
        (fun y : ℝ ↦ -(1 / 2) * (b - y) ^ ((γ - 1) / 2) *
          besselRobinFunc γ μ ν (lam * ((b - y) / L) ^ ((2 + μ - γ) / 2)))
        (-(((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4 * (b - x) ^ (γ - 2) +
          c_eq * (b - x) ^ μ) * halfBesselSol γ μ ν lam L (b - x)) x := by
      have hd := ((hasDerivAt_rpow_mul_deriv_halfBesselSol (γ := γ) (μ := μ) (ν := ν)
        (r := b - x) hbx hL hlam).comp x
        (HasDerivAt.sub (hasDerivAt_const x b) (hasDerivAt_id' x) :
          HasDerivAt (fun y ↦ b - y) (0 - 1) x)).neg
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by
          change -(1 / 2) * (b - y) ^ ((γ - 1) / 2) *
              besselRobinFunc γ μ ν (lam * ((b - y) / L) ^ ((2 + μ - γ) / 2)) =
            -(1 / 2 * (b - y) ^ ((γ - 1) / 2) *
              besselRobinFunc γ μ ν (lam * ((b - y) / L) ^ ((2 + μ - γ) / 2)))
          ring)).congr_deriv ?_
      rw [zero_sub, mul_neg_one, neg_neg]
    have hev : boundaryDistBesselFlux a b γ μ ν =ᶠ[𝓝 x]
        fun y : ℝ ↦ -(1 / 2) * (b - y) ^ ((γ - 1) / 2) *
          besselRobinFunc γ μ ν (lam * ((b - y) / L) ^ ((2 + μ - γ) / 2)) := by
      filter_upwards [eventually_gt_nhds hgt] with y hy
      dsimp only [boundaryDistBesselFlux]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy)]
    rw [boundaryDistBesselSol_def, boundaryDist_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
    exact hd_right.congr_of_eventuallyEq hev

/-- Differentiability of `x ↦ d_{(a, b)}(x) ^ γ * u'_{γ, μ, ν}(x)` across `(a, b)` (including the
midpoint `(b + a) / 2`) under `a < b`, `-1 < ν`, `0 < 2 + μ - γ`, and
`0 < 1 - γ + (2 + μ - γ) * ν`. -/
theorem differentiableOn_boundaryDist_rpow_mul_deriv_sol {a b γ μ ν : ℝ} (hab : a < b)
    (hν : -1 < ν) (hσ : 0 < 2 + μ - γ) (hκ : 0 < 1 - γ + (2 + μ - γ) * ν) :
    DifferentiableOn ℝ
      (fun x ↦ boundaryDist a b x ^ γ * deriv (boundaryDistBesselSol a b γ μ ν) x)
      (Set.Ioo a b) := by
  refine DifferentiableOn.congr ?_ (eqOn_boundaryDist_rpow_mul_deriv_sol hab hν hσ hκ)
  exact fun x hx ↦
    (hasDerivAt_boundaryDistBesselFlux hab hν hσ hκ hx).differentiableAt.differentiableWithinAt

/-- Verification of the Sturm–Liouville equation (`\label{4.23a}`) for `u_{γ, μ, ν}` at every
`x ∈ (a, b)`:
`-(d_{(a, b)}^γ u')'(x) - (((1 - γ)^2 - (2 + μ - γ)^2 ν^2) / 4 * d_{(a, b)}^{γ - 2}(x) +`
`((b - a) / 2)^{γ - μ - 2} ((2 + μ - γ)^2 / 4) λ_{γ, μ, ν, 1}^2 d_{(a, b)}^μ(x)) u(x) = 0`. -/
theorem boundaryDistBesselSol_sturmLiouville_ode {a b γ μ ν : ℝ} (hab : a < b) (hν : -1 < ν)
    (hσ : 0 < 2 + μ - γ) (hκ : 0 < 1 - γ + (2 + μ - γ) * ν) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    -deriv (fun y ↦ boundaryDist a b y ^ γ * deriv (boundaryDistBesselSol a b γ μ ν) y) x -
      (((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4 * boundaryDist a b x ^ (γ - 2) +
        (((b - a) / 2) ^ (γ - μ - 2) * ((2 + μ - γ) ^ 2 / 4) *
          (firstBesselRobinZero γ μ ν) ^ 2) * boundaryDist a b x ^ μ) *
        boundaryDistBesselSol a b γ μ ν x = 0 := by
  have hev : (fun y ↦ boundaryDist a b y ^ γ * deriv (boundaryDistBesselSol a b γ μ ν) y) =ᶠ[𝓝 x]
      boundaryDistBesselFlux a b γ μ ν :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
      (eqOn_boundaryDist_rpow_mul_deriv_sol hab hν hσ hκ)
  rw [hev.deriv_eq, (hasDerivAt_boundaryDistBesselFlux hab hν hσ hκ hx).deriv]
  ring

private lemma integrableOn_mul_norm_sq_of_continuousOn_Ioo {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioo a b)) {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {f : ℝ → 𝕜}
    (hf : Continuous f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Set.Ioo a b) :
    IntegrableOn (fun x ↦ g x * ‖f x‖ ^ 2) (Set.Ioo a b) := by
  have hcont : Continuous (fun x ↦ g x * ‖f x‖ ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Set.Ioo a b
    · exact (hg.continuousAt (isOpen_Ioo.mem_nhds hx)).mul ((hf.norm.pow 2).continuousAt)
    · have hx_not : x ∉ tsupport f := fun hxt ↦ hx (ht hxt)
      have hev : (fun y ↦ g y * ‖f y‖ ^ 2) =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx_not] with y hy
        simp [hy]
      exact continuousAt_const.congr hev.symm
  have hcs : HasCompactSupport (fun x ↦ g x * ‖f x‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦
      subset_tsupport f fun hfx ↦ hx (by simp [hfx])
  exact hcont.integrable_of_hasCompactSupport hcs |>.integrableOn

/-- **Sharp repaired distance-to-boundary Bessel refinement (Eq. `\label{4.20a}`)**: for
`a < b`, `0 ≤ ν`, `0 < 2 + μ - γ`, and the non-oscillation guard `0 < 1 - γ + (2 + μ - γ) * ν`,
every smooth compactly supported `f : ℝ → 𝕜` with `tsupport f ⊆ (a, b)` satisfies
`((1 - γ)^2 - (2 + μ - γ)^2 ν^2) / 4 * ∫_{(a, b)} d_{(a, b)}^{γ - 2} ‖f‖^2 +`
`((b - a) / 2)^{γ - μ - 2} ((2 + μ - γ)^2 / 4) λ_{γ, μ, ν, 1}^2 *`
`∫_{(a, b)} d_{(a, b)}^μ ‖f‖^2 ≤ ∫_{(a, b)} d_{(a, b)}^γ ‖f'‖^2`
with all three weighted `L²` integrals finite. -/
theorem integral_boundaryDist_bessel_hardy_le {a b γ μ ν : ℝ} (hab : a < b) (hν : 0 ≤ ν)
    (hσ : 0 < 2 + μ - γ) (hκ : 0 < 1 - γ + (2 + μ - γ) * ν)
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Set.Ioo a b) :
    IntegrableOn (fun x ↦ boundaryDist a b x ^ (γ - 2) * ‖f x‖ ^ 2) (Set.Ioo a b) ∧
      IntegrableOn (fun x ↦ boundaryDist a b x ^ μ * ‖f x‖ ^ 2) (Set.Ioo a b) ∧
      IntegrableOn (fun x ↦ boundaryDist a b x ^ γ * ‖deriv f x‖ ^ 2) (Set.Ioo a b) ∧
      (((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4) *
          (∫ x in Set.Ioo a b, boundaryDist a b x ^ (γ - 2) * ‖f x‖ ^ 2) +
        (((b - a) / 2) ^ (γ - μ - 2) * ((2 + μ - γ) ^ 2 / 4) *
          (firstBesselRobinZero γ μ ν) ^ 2) *
          (∫ x in Set.Ioo a b, boundaryDist a b x ^ μ * ‖f x‖ ^ 2) ≤
        ∫ x in Set.Ioo a b, boundaryDist a b x ^ γ * ‖deriv f x‖ ^ 2 := by
  have hν' : -1 < ν := by linarith
  let c₁ : ℝ := ((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4
  let c₂ : ℝ :=
    ((b - a) / 2) ^ (γ - μ - 2) * ((2 + μ - γ) ^ 2 / 4) * (firstBesselRobinZero γ μ ν) ^ 2
  let a₁ : ℝ → ℝ := fun x ↦ boundaryDist a b x ^ (γ / 2)
  let g : ℝ → ℝ := fun x ↦ c₁ * boundaryDist a b x ^ (γ - 2) + c₂ * boundaryDist a b x ^ μ
  let u : ℝ → ℝ := boundaryDistBesselSol a b γ μ ν
  have hd_cont : ContinuousOn (boundaryDist a b) (Set.Ioo a b) :=
    (continuous_boundaryDist a b).continuousOn
  have hd_ne : ∀ x ∈ Set.Ioo a b, boundaryDist a b x ≠ 0 :=
    fun x hx ↦ (boundaryDist_pos_of_mem_Ioo hx).ne'
  have ha₁ : ContinuousOn a₁ (Set.Ioo a b) := hd_cont.rpow_const fun x hx ↦ Or.inl (hd_ne x hx)
  have hg_pow1 : ContinuousOn (fun x ↦ boundaryDist a b x ^ (γ - 2)) (Set.Ioo a b) :=
    hd_cont.rpow_const fun x hx ↦ Or.inl (hd_ne x hx)
  have hg_pow2 : ContinuousOn (fun x ↦ boundaryDist a b x ^ μ) (Set.Ioo a b) :=
    hd_cont.rpow_const fun x hx ↦ Or.inl (hd_ne x hx)
  have hg : ContinuousOn g (Set.Ioo a b) :=
    (continuousOn_const.mul hg_pow1).add (continuousOn_const.mul hg_pow2)
  have hu : ContDiffOn ℝ 1 u (Set.Ioo a b) := contDiffOn_boundaryDistBesselSol hab hν' hσ hκ
  have hu_ne : ∀ x ∈ Set.Ioo a b, u x ≠ 0 :=
    fun x hx ↦ (boundaryDistBesselSol_pos_of_mem_Ioo hab hν' hσ hκ hx).ne'
  have ha₁_sq : ∀ x ∈ Set.Ioo a b, a₁ x ^ 2 = boundaryDist a b x ^ γ := fun x hx ↦ by
    dsimp only [a₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (boundaryDist_pos_of_mem_Ioo hx).le]
    congr 1; ring
  have hdiff : DifferentiableOn ℝ (fun x ↦ a₁ x ^ 2 * deriv u x) (Set.Ioo a b) :=
    (differentiableOn_boundaryDist_rpow_mul_deriv_sol hab hν' hσ hκ).congr
      fun x hx ↦ by
        change a₁ x ^ 2 * deriv u x = boundaryDist a b x ^ γ * deriv u x
        rw [ha₁_sq x hx]
  have hode : ∀ x ∈ Set.Ioo a b, -deriv (fun y ↦ a₁ y ^ 2 * deriv u y) x - g x * u x = 0 := by
    intro x hx
    have hev : (fun y ↦ a₁ y ^ 2 * deriv u y) =ᶠ[𝓝 x]
        fun y ↦ boundaryDist a b y ^ γ * deriv u y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [ha₁_sq y hy]
    rw [hev.deriv_eq]
    exact boundaryDistBesselSol_sturmLiouville_ode hab hν' hσ hκ hx
  have hab_er : (a : EReal) < (b : EReal) := EReal.coe_lt_coe_iff.mpr hab
  obtain ⟨_, hint_rhs, hineq⟩ := integral_first_order_of_sturmLiouville hab_er
    (erealOpenInterval_coe_coe a b ▸ ha₁)
    (erealOpenInterval_coe_coe a b ▸ hg)
    (erealOpenInterval_coe_coe a b ▸ hu)
    (erealOpenInterval_coe_coe a b ▸ hu_ne)
    (erealOpenInterval_coe_coe a b ▸ hdiff)
    (erealOpenInterval_coe_coe a b ▸ hode)
    hf hsupp (erealOpenInterval_coe_coe a b ▸ ht)
  rw [erealOpenInterval_coe_coe] at hint_rhs hineq
  have hrhs_eq : Set.EqOn (fun x ↦ a₁ x ^ 2 * ‖deriv f x‖ ^ 2)
      (fun x ↦ boundaryDist a b x ^ γ * ‖deriv f x‖ ^ 2) (Set.Ioo a b) := fun x hx ↦ by
    dsimp only; rw [ha₁_sq x hx]
  have hint_1 : IntegrableOn (fun x ↦ boundaryDist a b x ^ (γ - 2) * ‖f x‖ ^ 2) (Set.Ioo a b) :=
    integrableOn_mul_norm_sq_of_continuousOn_Ioo hg_pow1 hf.continuous hsupp ht
  have hint_2 : IntegrableOn (fun x ↦ boundaryDist a b x ^ μ * ‖f x‖ ^ 2) (Set.Ioo a b) :=
    integrableOn_mul_norm_sq_of_continuousOn_Ioo hg_pow2 hf.continuous hsupp ht
  have hlhs_eq : (fun x ↦ g x * ‖f x‖ ^ 2) =
      fun x ↦ c₁ * (boundaryDist a b x ^ (γ - 2) * ‖f x‖ ^ 2) +
        c₂ * (boundaryDist a b x ^ μ * ‖f x‖ ^ 2) := by
    ext x
    change (c₁ * boundaryDist a b x ^ (γ - 2) + c₂ * boundaryDist a b x ^ μ) * ‖f x‖ ^ 2 = _
    ring
  refine ⟨hint_1, hint_2, hint_rhs.congr_fun hrhs_eq measurableSet_Ioo, ?_⟩
  rw [hlhs_eq, integral_add (hint_1.const_mul c₁) (hint_2.const_mul c₂), integral_const_mul,
    integral_const_mul, setIntegral_congr_fun measurableSet_Ioo hrhs_eq] at hineq
  exact hineq

/-- Sharp repaired distance-to-boundary Bessel refinement (Eq. `\label{4.20a}`) for bundled
complex test functions `f ∈ 𝓓(⟨Set.Ioo a b, isOpen_Ioo⟩, ℂ)`. -/
theorem integral_boundaryDist_bessel_hardy_le_testFunction {a b γ μ ν : ℝ} (hab : a < b)
    (hν : 0 ≤ ν) (hσ : 0 < 2 + μ - γ) (hκ : 0 < 1 - γ + (2 + μ - γ) * ν)
    (f : 𝓓(⟨Set.Ioo a b, isOpen_Ioo⟩, ℂ)) :
    (((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4) *
        (∫ x in Set.Ioo a b, boundaryDist a b x ^ (γ - 2) * ‖(f : ℝ → ℂ) x‖ ^ 2) +
      (((b - a) / 2) ^ (γ - μ - 2) * ((2 + μ - γ) ^ 2 / 4) *
        (firstBesselRobinZero γ μ ν) ^ 2) *
        (∫ x in Set.Ioo a b, boundaryDist a b x ^ μ * ‖(f : ℝ → ℂ) x‖ ^ 2) ≤
      ∫ x in Set.Ioo a b, boundaryDist a b x ^ γ * ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_boundaryDist_bessel_hardy_le hab hν hσ hκ
    f.contDiff f.hasCompactSupport f.tsupport_subset).2.2.2

end Papers.arxiv_2509_14513
