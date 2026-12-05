module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misir J. Mardanov, Telman K. Melikov, Samin
   T. Malik, "On sufficient conditions in the classical problem of the calculus of variations",
   arXiv:2512.21918, https://arxiv.org/abs/2512.21918. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2512_21918.SufficientConditions

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Degenerate Example 5.3, Corner Counterexample to `(1.5)`, and Multi-Dimensional Witness

This module formalizes Example 5.3 (`(5.6)`) of Mardanov, Melikov, and Malik,
*"On sufficient conditions in the classical problem of the calculus of variations"*,
`arXiv:2512.21918v1`, together with a polynomial weak-local-minimum counterexample to the second
Weierstrass--Erdmann corner equality in `(1.5)` and a coupled two-dimensional vector joint
non-vacuity witness (Examples 2.1, 5.1, and 5.2 are in `Papers.arxiv_2512_21918.Examples`):

1. **Example 5.3 (`(5.6)`)**: `∫ t in 0..t₁, (x(t)^(4/3) - x(t)^(5/3) * (deriv x t)^2)` (`t₁ > 0`)
   with `x(0) = x(t₁) = 0`. Along `xbar(t) = 0`, both the Weierstrass and Legendre conditions
   degenerate identically to `0`, yet Theorem 4.1 with `Q = 0` and `δ = 1 / 2` establishes
   `IsWeakLocalMin`.
2. **Weak-minimum corner counterexample to `(1.5)`**: `L(t, x, y) = 3 y^4 - 2 y^3 - 6 y^2 + 6 y`
   on `[-1, 1]` with `x(-1) = x(1) = 1`. The broken extremal `xbar(t) = |t|` is a weak local
   minimum (by Theorem 4.3 with `δ = 1 / 2`) whose momentum `gradY L` vanishes identically, yet
   its Hamiltonian jumps from `-7` on `(-1, 0)` to `1` on `(0, 1)` across `τ₀ = 0` (so `xbar` is
   also not a strong local minimum by `weierstrassErdmann_hamiltonian_of_isStrongLocalMin`).
3. **Coupled 2D vector joint non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)` over `[0, 1]`
   with non-diagonal skew-symmetric coupling `B = (1/2) J`, `A = id`, `C = (1/4) id`, `Q = 0`, the
   curve `xbar(t) = (cos(t / 2), sin(t / 2))` (`xbar(0) ≠ xbar(1)`) jointly inhabits
   `IsExtremal`, `IsAbsMin`, `IsStrongLocalMin`, `IsWeakLocalMin`, the Riccati equation
   criterion, and all necessary conditions.

## Source correspondence

Formalizes Example 5.3 (`(5.6)`) of `elsarticle-template_09.tex`
(`arXiv:2512.21918v1`).

## Formalization notes

See `README.md#formalization-notes` for details on the weak-vs-strong local minimum distinction
in the second Weierstrass--Erdmann corner equality `(1.5)`.
-/

@[expose] public section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2512_21918

section RealHelpers

/-- Helper: real inner product on `ℝ` is ordinary multiplication. -/
private theorem real_inner_eq_mul (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by
  simp [RCLike.inner_apply, mul_comm]

/-- Helper: on `E = ℝ`, `HasDerivAt` yields `gradX`. -/
private theorem gradX_real_of_hasDerivAt {L : ℝ → ℝ → ℝ → ℝ} {t x y d : ℝ}
    (hd : HasDerivAt (fun x' : ℝ ↦ L t x' y) d x) :
    gradX L t x y = d := by
  refine gradX_eq_of_hasFDerivAt ?_
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext
  simp

/-- Helper: on `E = ℝ`, `HasDerivAt` yields `gradY`. -/
private theorem gradY_real_of_hasDerivAt {L : ℝ → ℝ → ℝ → ℝ} {t x y d : ℝ}
    (hd : HasDerivAt (fun y' : ℝ ↦ L t x y') d y) :
    gradY L t x y = d := by
  refine gradY_eq_of_hasFDerivAt ?_
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext
  simp

/-- Helper: on `E = ℝ`, `HasDerivAt` of `gradY` yields `hessY = d • id`. -/
private theorem hessY_real_of_hasDerivAt {L : ℝ → ℝ → ℝ → ℝ} {t x y d : ℝ}
    (hd : HasDerivAt (fun y' : ℝ ↦ gradY L t x y') d y) :
    hessY L t x y = d • ContinuousLinearMap.id ℝ ℝ := by
  refine hessY_eq_of_hasFDerivAt ?_
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext
  simp

end RealHelpers

section Example53

/-- Odd real cube root `x ↦ x^(1/3)` defined on all of `ℝ`. -/
noncomputable def cbrtReal (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ))

/-- `cbrtReal x ^ 3 = x` for every `x : ℝ`. -/
private theorem cbrtReal_cube (x : ℝ) : cbrtReal x ^ 3 = x := by
  by_cases hx : 0 ≤ x
  · simp only [cbrtReal, hx, ite_true]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  · have hx' : 0 ≤ -x := by linarith
    simp only [cbrtReal, hx, ite_false]
    have hneg : ∀ a : ℝ, (-a) ^ 3 = -(a ^ 3) := fun a ↦ by ring
    rw [hneg, ← Real.rpow_natCast, ← Real.rpow_mul hx']
    norm_num

/-- `cbrtReal 0 = 0`. -/
private theorem cbrtReal_zero : cbrtReal 0 = 0 := by
  simp [cbrtReal]

/-- Continuity of `cbrtReal` on `ℝ`. -/
private theorem continuous_cbrtReal : Continuous cbrtReal := by
  have h1 : Continuous (fun x : ℝ ↦ x ^ (1 / 3 : ℝ)) :=
    Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by norm_num)
  have h2 : Continuous (fun x : ℝ ↦ -((-x) ^ (1 / 3 : ℝ))) :=
    Continuous.neg (Continuous.rpow_const continuous_neg fun _ ↦ Or.inr (by norm_num))
  refine Continuous.if ?_ h1 h2
  intro x hx
  change x ∈ frontier (Ici (0 : ℝ)) at hx
  rw [frontier_Ici, mem_singleton_iff] at hx
  subst hx
  simp

/-- Derivative of `x ↦ cbrtReal x ^ 4` everywhere on `ℝ` is `(4 / 3) * cbrtReal x`. -/
private theorem hasDerivAt_cbrtReal_pow_four (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ cbrtReal z ^ 4) ((4 / 3 : ℝ) * cbrtReal x) x := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hev : (fun z : ℝ ↦ cbrtReal z ^ 4) =ᶠ[𝓝 x]
        fun z : ℝ ↦ (-z) ^ (4 / 3 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx_neg] with z (hz : z < 0)
      have hnz : 0 ≤ -z := by linarith
      have hneg : ¬ (0 : ℝ) ≤ z := not_le.2 hz
      simp only [cbrtReal, hneg, ite_false]
      have hpow4 : ∀ a : ℝ, (-a) ^ 4 = a ^ 4 := fun a ↦ by ring
      rw [hpow4, ← Real.rpow_natCast, ← Real.rpow_mul hnz]
      norm_num
    have hd : HasDerivAt (fun z : ℝ ↦ (-z) ^ (4 / 3 : ℝ))
        ((4 / 3 : ℝ) * (-x) ^ ((4 / 3 : ℝ) - 1) * (-1)) x :=
      ((hasDerivAt_neg x).rpow_const (p := (4 / 3 : ℝ))
        (Or.inl (neg_pos.2 hx_neg).ne')).congr_deriv (by ring)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    have hsub : (4 / 3 : ℝ) - 1 = 1 / 3 := by norm_num
    have hneg : ¬ (0 : ℝ) ≤ x := not_le.2 hx_neg
    simp only [hsub, cbrtReal, hneg, ite_false]
    ring
  · rw [cbrtReal_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have htend : Tendsto cbrtReal (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa [cbrtReal_zero] using
        (continuous_cbrtReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
          Tendsto cbrtReal (𝓝[≠] (0 : ℝ)) (𝓝 (cbrtReal 0)))
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, cbrtReal_zero, zero_pow (by decide : 4 ≠ 0), sub_zero, smul_eq_mul]
    have h4 : cbrtReal h ^ 4 = cbrtReal h * cbrtReal h ^ 3 := by ring
    rw [h4, cbrtReal_cube]
    field_simp
  · have hev : (fun z : ℝ ↦ cbrtReal z ^ 4) =ᶠ[𝓝 x]
        fun z : ℝ ↦ z ^ (4 / 3 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx_pos] with z (hz : 0 < z)
      simp only [cbrtReal, hz.le, ite_true]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
      norm_num
    have hd := (hasDerivAt_id x).rpow_const (p := (4 / 3 : ℝ)) (Or.inl hx_pos.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    have hsub : (4 / 3 : ℝ) - 1 = 1 / 3 := by norm_num
    simp only [hsub, cbrtReal, hx_pos.le, ite_true, id_eq]
    ring

/-- Derivative of `x ↦ cbrtReal x ^ 5` everywhere on `ℝ` is `(5 / 3) * cbrtReal x ^ 2`. -/
private theorem hasDerivAt_cbrtReal_pow_five (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ cbrtReal z ^ 5) ((5 / 3 : ℝ) * cbrtReal x ^ 2) x := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hev : (fun z : ℝ ↦ cbrtReal z ^ 5) =ᶠ[𝓝 x]
        fun z : ℝ ↦ -((-z) ^ (5 / 3 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hx_neg] with z (hz : z < 0)
      have hnz : 0 ≤ -z := by linarith
      have hneg : ¬ (0 : ℝ) ≤ z := not_le.2 hz
      simp only [cbrtReal, hneg, ite_false]
      have hpow5 : ∀ a : ℝ, (-a) ^ 5 = -(a ^ 5) := fun a ↦ by ring
      rw [hpow5, ← Real.rpow_natCast, ← Real.rpow_mul hnz]
      norm_num
    have hd : HasDerivAt (fun z : ℝ ↦ -((-z) ^ (5 / 3 : ℝ)))
        (-((5 / 3 : ℝ) * (-x) ^ ((5 / 3 : ℝ) - 1) * (-1))) x :=
      (((hasDerivAt_neg x).rpow_const (p := (5 / 3 : ℝ))
        (Or.inl (neg_pos.2 hx_neg).ne')).neg).congr_deriv (by ring)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    have hsub : (5 / 3 : ℝ) - 1 = 2 / 3 := by norm_num
    have h23 : (-x) ^ (2 / 3 : ℝ) = ((-x) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (neg_pos.2 hx_neg).le]
      norm_num
    have hneg : ¬ (0 : ℝ) ≤ x := not_le.2 hx_neg
    simp only [hsub, h23, cbrtReal, hneg, ite_false]
    ring
  · rw [cbrtReal_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have htend : Tendsto (fun h : ℝ ↦ cbrtReal h ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc2 : Continuous (fun h : ℝ ↦ cbrtReal h ^ 2) := continuous_cbrtReal.pow 2
      simpa [cbrtReal_zero] using
        (hc2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
          Tendsto (fun h : ℝ ↦ cbrtReal h ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (cbrtReal 0 ^ 2)))
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, cbrtReal_zero, zero_pow (by decide : 5 ≠ 0), sub_zero, smul_eq_mul]
    have h5 : cbrtReal h ^ 5 = cbrtReal h ^ 2 * cbrtReal h ^ 3 := by ring
    rw [h5, cbrtReal_cube]
    field_simp
  · have hev : (fun z : ℝ ↦ cbrtReal z ^ 5) =ᶠ[𝓝 x]
        fun z : ℝ ↦ z ^ (5 / 3 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx_pos] with z (hz : 0 < z)
      simp only [cbrtReal, hz.le, ite_true]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
      norm_num
    have hd := (hasDerivAt_id x).rpow_const (p := (5 / 3 : ℝ)) (Or.inl hx_pos.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    have hsub : (5 / 3 : ℝ) - 1 = 2 / 3 := by norm_num
    have h23 : x ^ (2 / 3 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      norm_num
    simp only [hsub, h23, cbrtReal, hx_pos.le, ite_true, id_eq]
    ring

/-- Degenerate fractional-power integrand `L(t, x, y) = x^(4/3) - x^(5/3) * y^2` defined via
`cbrtReal`. -/
noncomputable def example53L (_t x y : ℝ) : ℝ :=
  cbrtReal x ^ 4 - cbrtReal x ^ 5 * y ^ 2

/-- `example53L` is `C¹` on `[0, t₁] × ℝ × ℝ`. -/
private theorem example53L_C1 (t₁ : ℝ) : IsIntegrandC1On example53L 0 t₁ := by
  have hgx : ∀ t x y : ℝ, gradX example53L t x y =
      (4 / 3 : ℝ) * cbrtReal x - (5 / 3 : ℝ) * cbrtReal x ^ 2 * y ^ 2 := fun t x y ↦
    gradX_real_of_hasDerivAt
      ((hasDerivAt_cbrtReal_pow_four x).sub ((hasDerivAt_cbrtReal_pow_five x).mul_const (y ^ 2)))
  have hgy : ∀ t x y : ℝ, gradY example53L t x y = -2 * cbrtReal x ^ 5 * y := fun t x y ↦
    gradY_real_of_hasDerivAt (((hasDerivAt_const y (cbrtReal x ^ 4)).sub
      (((hasDerivAt_id y).pow 2).const_mul (cbrtReal x ^ 5))).congr_deriv (by simp; ring))
  refine ⟨?_, ?_, ?_, fun t _ x y ↦ ?_, fun t _ x y ↦ ?_, fun t _ p ↦ ?_⟩
  · have hc_x : Continuous (fun p : ℝ × ℝ × ℝ ↦ cbrtReal p.2.1) :=
      continuous_cbrtReal.comp (continuous_fst.comp continuous_snd)
    have hc_y : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) :=
      continuous_snd.comp continuous_snd
    exact ((hc_x.pow 4).sub ((hc_x.pow 5).mul (hc_y.pow 2))).continuousOn
  · have hc_x : Continuous (fun p : ℝ × ℝ × ℝ ↦ cbrtReal p.2.1) :=
      continuous_cbrtReal.comp (continuous_fst.comp continuous_snd)
    have hc_y : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) :=
      continuous_snd.comp continuous_snd
    have hc : Continuous (fun p : ℝ × ℝ × ℝ ↦
        (4 / 3 : ℝ) * cbrtReal p.2.1 - (5 / 3 : ℝ) * cbrtReal p.2.1 ^ 2 * p.2.2 ^ 2) :=
      (continuous_const.mul hc_x).sub (((continuous_const.mul (hc_x.pow 2)).mul (hc_y.pow 2)))
    refine hc.continuousOn.congr ?_
    rintro ⟨t, x, y⟩ _
    exact hgx t x y
  · have hc_x : Continuous (fun p : ℝ × ℝ × ℝ ↦ cbrtReal p.2.1) :=
      continuous_cbrtReal.comp (continuous_fst.comp continuous_snd)
    have hc_y : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) :=
      continuous_snd.comp continuous_snd
    have hc : Continuous (fun p : ℝ × ℝ × ℝ ↦ -2 * cbrtReal p.2.1 ^ 5 * p.2.2) :=
      (continuous_const.mul (hc_x.pow 5)).mul hc_y
    refine hc.continuousOn.congr ?_
    rintro ⟨t, x, y⟩ _
    exact hgy t x y
  · exact ((hasDerivAt_cbrtReal_pow_four x).sub
      ((hasDerivAt_cbrtReal_pow_five x).mul_const (y ^ 2))).differentiableAt
  · exact ((hasDerivAt_const y (cbrtReal x ^ 4)).sub
      (((hasDerivAt_id y).pow 2).const_mul (cbrtReal x ^ 5))).differentiableAt
  · have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ cbrtReal q.1 ^ 4) p :=
      (hasDerivAt_cbrtReal_pow_four p.1).differentiableAt.comp p differentiableAt_fst
    have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ cbrtReal q.1 ^ 5) p :=
      (hasDerivAt_cbrtReal_pow_five p.1).differentiableAt.comp p differentiableAt_fst
    exact h1.sub (h2.mul (differentiableAt_snd.pow 2))

/-- The zero curve `xbar = 0` is an admissible extremal for `example53L` on `[0, t₁]`. -/
theorem example53_extremal (t₁ : ℝ) :
    IsExtremal example53L 0 t₁ (0 : ℝ) (0 : ℝ) 0 := by
  have hadm : IsAdmissible 0 t₁ (0 : ℝ) (0 : ℝ) 0 :=
    ⟨IsPiecewiseSmooth.of_contDiffOn contDiffOn_const, rfl, rfl⟩
  refine ⟨hadm, fun dx _ ↦ ?_⟩
  have hgx : ∀ t y : ℝ, gradX example53L t 0 y = 0 := fun t y ↦
    gradX_real_of_hasDerivAt
      (((hasDerivAt_cbrtReal_pow_four 0).sub ((hasDerivAt_cbrtReal_pow_five 0).mul_const (y ^ 2)))
        |>.congr_deriv (by simp [cbrtReal_zero]))
  have hgy : ∀ t y : ℝ, gradY example53L t 0 y = 0 := fun t y ↦
    gradY_real_of_hasDerivAt
      ((((hasDerivAt_const y (cbrtReal 0 ^ 4)).sub
        (((hasDerivAt_id y).pow 2).const_mul (cbrtReal 0 ^ 5))).congr_deriv
          (by simp [cbrtReal_zero])))
  rw [firstVariation_def]
  simp [hgx, hgy]

/-- For `example53L`, both the Weierstrass excess function and the Legendre quadratic form
vanish identically along `xbar = 0`. -/
theorem example53_degenerate (t ξ η : ℝ) :
    weierstrassAlong example53L (0 : ℝ → ℝ) t ξ = 0 ∧
      ⟪η, hessY example53L t 0 0 η⟫_ℝ = 0 := by
  have hgy0 : ∀ y : ℝ, gradY example53L t 0 y = 0 := fun y ↦
    gradY_real_of_hasDerivAt
      ((((hasDerivAt_const y (cbrtReal 0 ^ 4)).sub
        (((hasDerivAt_id y).pow 2).const_mul (cbrtReal 0 ^ 5))).congr_deriv
          (by simp [cbrtReal_zero])))
  have hhy0 : hessY example53L t 0 0 = 0 := by
    have hfun : (fun y' : ℝ ↦ gradY example53L t 0 y') = 0 := funext hgy0
    rw [hessY_real_of_hasDerivAt (by rw [hfun]; exact hasDerivAt_const 0 (0 : ℝ))]
    simp
  constructor
  · rw [weierstrassAlong_def]
    simp only [Pi.zero_apply]
    rw [hgy0, real_inner_eq_mul]
    simp [example53L, cbrtReal_zero]
  · rw [hhy0]
    simp

/-- Via `isWeakLocalMin_of_firstOrder_riccati_ineq` with `Q = 0` and `δ = 1 / 2`, the extremal
`xbar = 0` is a weak local minimum of `example53L` on `[0, t₁]` for every `t₁ > 0`. -/
theorem example53_isWeakLocalMin {t₁ : ℝ} (ht₁ : 0 < t₁) :
    IsWeakLocalMin example53L 0 t₁ (0 : ℝ) (0 : ℝ) 0 := by
  refine isWeakLocalMin_of_firstOrder_riccati_ineq ht₁ (example53L_C1 t₁)
    (example53_extremal t₁) (hasBoundaryLimitCondition_zero 0 t₁)
    ∅ (δ := 1 / 2) (by norm_num) fun t _ θ hθmem ξ hξ η hη ↦ ?_
  have hw0 : weierstrassAlong example53L (0 : ℝ → ℝ) t ξ = 0 := (example53_degenerate t ξ 0).1
  have hgx0 : gradX example53L t 0 (deriv (0 : ℝ → ℝ) t) = 0 :=
    gradX_real_of_hasDerivAt
      (((hasDerivAt_cbrtReal_pow_four 0).sub
        ((hasDerivAt_cbrtReal_pow_five 0).mul_const (deriv (0 : ℝ → ℝ) t ^ 2))).congr_deriv
          (by simp [cbrtReal_zero]))
  have hgx1 : gradX example53L t (θ • η) (deriv (0 : ℝ → ℝ) t + ξ) =
      (4 / 3 : ℝ) * cbrtReal (θ * η) - (5 / 3 : ℝ) * cbrtReal (θ * η) ^ 2 * ξ ^ 2 := by
    have hz : deriv (0 : ℝ → ℝ) t + ξ = ξ := by simp
    rw [hz, smul_eq_mul]
    exact gradX_real_of_hasDerivAt ((hasDerivAt_cbrtReal_pow_four (θ * η)).sub
      ((hasDerivAt_cbrtReal_pow_five (θ * η)).mul_const (ξ ^ 2)))
  have hzero : (deriv (0 : ℝ → ℝ →L[ℝ] ℝ)) = 0 := deriv_zero
  rw [firstOrderSufficientExpr_def]
  simp only [Pi.zero_apply, zero_apply, inner_zero_left, inner_zero_right, zero_add, hzero,
    mul_zero, add_zero]
  rw [hw0, hgx0, hgx1, sub_zero, zero_add, real_inner_eq_mul]
  let u : ℝ := cbrtReal (θ * η)
  have hu3 : u ^ 3 = θ * η := cbrtReal_cube (θ * η)
  have hθpos : 0 < θ := hθmem.1
  have hθlt : θ < 1 := hθmem.2
  have hξ_abs : |ξ| ≤ 1 / 2 := by simpa [mem_closedBall, dist_zero_right] using hξ
  have hη_abs : |η| ≤ 1 / 2 := by simpa [mem_closedBall, dist_zero_right] using hη
  have hξ_sq : ξ ^ 2 ≤ 1 / 4 := by
    nlinarith [abs_le.1 hξ_abs]
  have hu_le : u ≤ 1 := by
    by_contra! hu_gt
    have h1 : 1 < u ^ 3 := by nlinarith
    have h2 : θ * η ≤ 1 / 2 := by nlinarith [(abs_le.1 hη_abs).2]
    linarith [hu3]
  have hfac : ((4 / 3 : ℝ) * u - (5 / 3 : ℝ) * u ^ 2 * ξ ^ 2) * η =
      (u ^ 4 / (3 * θ)) * (4 - 5 * u * ξ ^ 2) := by
    have hη_eq : η = u ^ 3 / θ := by
      have hθne : θ ≠ 0 := hθpos.ne'
      field_simp
      rw [mul_comm, hu3]
    rw [hη_eq]
    have hθne : θ ≠ 0 := hθpos.ne'
    field_simp
  rw [hfac]
  have h_pref : 0 ≤ u ^ 4 / (3 * θ) :=
    div_nonneg (by positivity) (by linarith)
  have h_main : 0 ≤ 4 - 5 * u * ξ ^ 2 := by
    have h5u : 5 * u * ξ ^ 2 ≤ 5 * 1 * (1 / 4 : ℝ) := by
      have h1 : 5 * u ≤ 5 * 1 := by linarith
      have h2 : 0 ≤ ξ ^ 2 := sq_nonneg ξ
      nlinarith
    linarith
  exact mul_nonneg h_pref h_main

end Example53

section StrongCornerCounterexample

/-- Polynomial Lagrangian `L(t, x, y) = 3 y^4 - 2 y^3 - 6 y^2 + 6 y` demonstrating that the second
Weierstrass--Erdmann Hamiltonian corner equality holds for strong local minima (as proved in
`weierstrassErdmann_hamiltonian_of_isStrongLocalMin`) but can fail for weak local minima. -/
def weCounterL (_t _x y : ℝ) : ℝ :=
  3 * y ^ 4 - 2 * y ^ 3 - 6 * y ^ 2 + 6 * y

/-- Broken extremal `xbar(t) = |t|` on `[-1, 1]` with interior corner point `τ₀ = 0`. -/
noncomputable def weCounterXbar (t : ℝ) : ℝ :=
  if t ≤ 0 then -t else t

/-- Helper: exact velocity partial derivative of `weCounterL`. -/
private theorem gradY_weCounterL (t x y : ℝ) :
    gradY weCounterL t x y = 12 * y ^ 3 - 6 * y ^ 2 - 12 * y + 6 :=
  gradY_real_of_hasDerivAt (by
    have h1 := ((hasDerivAt_id y).pow 4).const_mul (3 : ℝ)
    have h2 := ((hasDerivAt_id y).pow 3).const_mul (2 : ℝ)
    have h3 := ((hasDerivAt_id y).pow 2).const_mul (6 : ℝ)
    have h4 := (hasDerivAt_id y).const_mul (6 : ℝ)
    exact (((h1.sub h2).sub h3).add h4).congr_deriv (by simp; ring))

/-- `weCounterL` is `C¹` on `[-1, 1] × ℝ × ℝ`. -/
private theorem weCounterL_C1 : IsIntegrandC1On weCounterL (-1) 1 := by
  have hgx : ∀ t x y : ℝ, gradX weCounterL t x y = 0 := fun t x y ↦
    gradX_real_of_hasDerivAt (hasDerivAt_const x _)
  refine ⟨?_, ?_, ?_, fun t _ x y ↦ ?_, fun t _ x y ↦ ?_, fun t _ p ↦ ?_⟩
  · have hc : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := continuous_snd.comp continuous_snd
    exact ((((continuous_const.mul (hc.pow 4)).sub (continuous_const.mul (hc.pow 3))).sub
      (continuous_const.mul (hc.pow 2))).add (continuous_const.mul hc)).continuousOn
  · refine (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ)) _).congr ?_
    rintro ⟨t, x, y⟩ _
    exact hgx t x y
  · have hc : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := continuous_snd.comp continuous_snd
    have hc_gy : Continuous (fun p : ℝ × ℝ × ℝ ↦
        12 * p.2.2 ^ 3 - 6 * p.2.2 ^ 2 - 12 * p.2.2 + 6) :=
      (((continuous_const.mul (hc.pow 3)).sub (continuous_const.mul (hc.pow 2))).sub
        (continuous_const.mul hc)).add continuous_const
    refine hc_gy.continuousOn.congr ?_
    rintro ⟨t, x, y⟩ _
    exact gradY_weCounterL t x y
  · exact (hasDerivAt_const x _).differentiableAt
  · have h1 := ((hasDerivAt_id y).pow 4).const_mul (3 : ℝ)
    have h2 := ((hasDerivAt_id y).pow 3).const_mul (2 : ℝ)
    have h3 := ((hasDerivAt_id y).pow 2).const_mul (6 : ℝ)
    have h4 := (hasDerivAt_id y).const_mul (6 : ℝ)
    exact (((h1.sub h2).sub h3).add h4).differentiableAt
  · have hpoly : Differentiable ℝ (fun y : ℝ ↦ 3 * y ^ 4 - 2 * y ^ 3 - 6 * y ^ 2 + 6 * y) := by
      intro y
      have h1 := ((hasDerivAt_id y).pow 4).const_mul (3 : ℝ)
      have h2 := ((hasDerivAt_id y).pow 3).const_mul (2 : ℝ)
      have h3 := ((hasDerivAt_id y).pow 2).const_mul (6 : ℝ)
      have h4 := (hasDerivAt_id y).const_mul (6 : ℝ)
      exact (((h1.sub h2).sub h3).add h4).differentiableAt
    exact (hpoly p.2).comp p differentiableAt_snd

/-- `weCounterXbar` is admissible on `[-1, 1]` with `x(-1) = 1, x(1) = 1`. -/
theorem weCounterXbar_admissible :
    IsAdmissible (-1) 1 (1 : ℝ) (1 : ℝ) weCounterXbar := by
  refine ⟨?_, by simp [weCounterXbar], by simp [weCounterXbar]⟩
  exact (IsPiecewiseSmooth.of_contDiffOn contDiff_neg.contDiffOn).if_le
    (IsPiecewiseSmooth.of_contDiffOn contDiff_id.contDiffOn)
    (by norm_num) (by norm_num) (by simp)

/-- Left derivative of `weCounterXbar` on `(-1, 0)` is `-1`, and right derivative on `(0, 1)`
is `+1`. -/
private theorem deriv_weCounterXbar_neg {t : ℝ} (ht : t < 0) :
    deriv weCounterXbar t = -1 := by
  have hev : weCounterXbar =ᶠ[𝓝 t] fun s : ℝ ↦ -s := by
    filter_upwards [Iio_mem_nhds ht] with s (hs : s < 0)
    simp [weCounterXbar, hs.le]
  exact ((hasDerivAt_neg t).congr_of_eventuallyEq hev).deriv

private theorem deriv_weCounterXbar_pos {t : ℝ} (ht : 0 < t) :
    deriv weCounterXbar t = 1 := by
  have hev : weCounterXbar =ᶠ[𝓝 t] fun s : ℝ ↦ s := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    simp [weCounterXbar, not_le.2 hs]
  exact ((hasDerivAt_id t).congr_of_eventuallyEq hev).deriv

/-- `weCounterXbar` is an extremal of `weCounterL` on `[-1, 1]` because the momentum
`gradY weCounterL` vanishes at both slopes `-1` and `+1`. -/
theorem weCounterXbar_extremal :
    IsExtremal weCounterL (-1) 1 (1 : ℝ) (1 : ℝ) weCounterXbar := by
  refine ⟨weCounterXbar_admissible, fun dx _ ↦ ?_⟩
  have hgx : ∀ t x y : ℝ, gradX weCounterL t x y = 0 := fun t x y ↦
    gradX_real_of_hasDerivAt (hasDerivAt_const x _)
  rw [firstVariation_def]
  simp only [hgx, inner_zero_left, zero_add]
  have hnull : volume {t : ℝ | ¬ t ≠ 0} = 0 := by
    simp only [ne_eq, Decidable.not_not]
    exact measure_singleton (0 : ℝ)
  have hae : (fun t ↦ ⟪gradY weCounterL t (weCounterXbar t) (deriv weCounterXbar t),
      deriv dx t⟫_ℝ) =ᵐ[volume] 0 := by
    filter_upwards [ae_iff.2 hnull] with t ht
    simp only [Pi.zero_apply, real_inner_eq_mul]
    rw [gradY_weCounterL]
    rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
    · rw [deriv_weCounterXbar_neg ht_neg]
      ring
    · rw [deriv_weCounterXbar_pos ht_pos]
      ring
  rw [intervalIntegral.integral_congr_ae (hae.mono fun t ht _ ↦ ht)]
  simp only [Pi.zero_apply, intervalIntegral.integral_zero]

/-- The broken extremal `xbar(t) = |t|` is a weak local minimum of `weCounterL` on `[-1, 1]`,
yet its Hamiltonian `L - y · L_y` approaches `-7` as `t → 0⁻` and `+1` as `t → 0⁺`, so the
second Weierstrass--Erdmann Hamiltonian corner equality fails at `τ₀ = 0`. -/
theorem weCounter_weakLocalMin_and_hamiltonian_jump :
    IsWeakLocalMin weCounterL (-1) 1 (1 : ℝ) (1 : ℝ) weCounterXbar ∧
      ((({0} : Finset ℝ) : Set ℝ) ⊆ Ioo (-1) 1 ∧
        (∀ t ∈ Ioo (-1 : ℝ) 1 \ (({0} : Finset ℝ) : Set ℝ),
          DifferentiableAt ℝ weCounterXbar t) ∧
        ContinuousOn (deriv weCounterXbar)
          (Ioo (-1 : ℝ) 1 \ (({0} : Finset ℝ) : Set ℝ))) ∧
      Tendsto
        (fun t ↦ weCounterL t (weCounterXbar t) (deriv weCounterXbar t) -
          ⟪deriv weCounterXbar t,
            gradY weCounterL t (weCounterXbar t) (deriv weCounterXbar t)⟫_ℝ)
        (𝓝[<] (0 : ℝ)) (𝓝 (-7 : ℝ)) ∧
      Tendsto
        (fun t ↦ weCounterL t (weCounterXbar t) (deriv weCounterXbar t) -
          ⟪deriv weCounterXbar t,
            gradY weCounterL t (weCounterXbar t) (deriv weCounterXbar t)⟫_ℝ)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) ∧
      (¬ ∃ h : ℝ,
        Tendsto
          (fun t ↦ weCounterL t (weCounterXbar t) (deriv weCounterXbar t) -
            ⟪deriv weCounterXbar t,
              gradY weCounterL t (weCounterXbar t) (deriv weCounterXbar t)⟫_ℝ)
          (𝓝[<] (0 : ℝ)) (𝓝 h) ∧
        Tendsto
          (fun t ↦ weCounterL t (weCounterXbar t) (deriv weCounterXbar t) -
            ⟪deriv weCounterXbar t,
              gradY weCounterL t (weCounterXbar t) (deriv weCounterXbar t)⟫_ℝ)
          (𝓝[>] (0 : ℝ)) (𝓝 h)) := by
  let L₀ : ℝ → ℝ → ℝ := fun _ y ↦ weCounterL 0 0 y
  have hL_eq : (fun t x y ↦ L₀ t y + ⟪(0 : ℝ), x⟫_ℝ) = weCounterL := by
    funext t x y
    simp [L₀, weCounterL]
  have hweak : IsWeakLocalMin weCounterL (-1) 1 (1 : ℝ) (1 : ℝ) weCounterXbar := by
    rw [← hL_eq]
    refine isWeakLocalMin_of_linearState_weierstrass (q := fun _ ↦ (0 : ℝ))
      (by norm_num : (-1 : ℝ) < 1) ?_ ?_ ?_
      continuousOn_const (hL_eq ▸ weCounterXbar_extremal) {0}
      (δ := 1 / 2) (by norm_num) fun t htmem ξ hξ ↦ ?_
    · have hc : Continuous (fun p : ℝ × ℝ ↦ L₀ p.1 p.2) :=
        (((continuous_const.mul (continuous_snd.pow 4)).sub
          (continuous_const.mul (continuous_snd.pow 3))).sub
          (continuous_const.mul (continuous_snd.pow 2))).add
          (continuous_const.mul continuous_snd)
      exact hc.continuousOn
    · have hfd : ∀ p : ℝ × ℝ,
          (InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ (fun y' : ℝ ↦ L₀ p.1 y') p.2) =
            12 * p.2 ^ 3 - 6 * p.2 ^ 2 - 12 * p.2 + 6 := fun p ↦ by
        have hd : HasDerivAt (fun y' : ℝ ↦ L₀ p.1 y')
            (12 * p.2 ^ 3 - 6 * p.2 ^ 2 - 12 * p.2 + 6) p.2 := by
          have h1 := ((hasDerivAt_id p.2).pow 4).const_mul (3 : ℝ)
          have h2 := ((hasDerivAt_id p.2).pow 3).const_mul (2 : ℝ)
          have h3 := ((hasDerivAt_id p.2).pow 2).const_mul (6 : ℝ)
          have h4 := (hasDerivAt_id p.2).const_mul (6 : ℝ)
          exact (((h1.sub h2).sub h3).add h4).congr_deriv (by simp; ring)
        have hfd' : fderiv ℝ (fun y' : ℝ ↦ L₀ p.1 y') p.2 =
            innerSL ℝ (12 * p.2 ^ 3 - 6 * p.2 ^ 2 - 12 * p.2 + 6) := by
          refine hd.hasFDerivAt.fderiv.trans ?_
          ext
          simp
        rw [hfd']
        exact (InnerProductSpace.toDual ℝ ℝ).symm_apply_apply _
      have hc : Continuous (fun p : ℝ × ℝ ↦
          12 * p.2 ^ 3 - 6 * p.2 ^ 2 - 12 * p.2 + 6) :=
        (((continuous_const.mul (continuous_snd.pow 3)).sub
          (continuous_const.mul (continuous_snd.pow 2))).sub
          (continuous_const.mul continuous_snd)).add continuous_const
      refine hc.continuousOn.congr ?_
      intro p _
      dsimp only
      exact hfd p
    · intro t _ y
      have h1 := ((hasDerivAt_id y).pow 4).const_mul (3 : ℝ)
      have h2 := ((hasDerivAt_id y).pow 3).const_mul (2 : ℝ)
      have h3 := ((hasDerivAt_id y).pow 2).const_mul (6 : ℝ)
      have h4 := (hasDerivAt_id y).const_mul (6 : ℝ)
      exact (((h1.sub h2).sub h3).add h4).differentiableAt
    · have htne : t ≠ 0 := by simpa using htmem.2
      have hξ_abs : |ξ| ≤ 1 / 2 := by simpa [mem_closedBall, dist_zero_right] using hξ
      have hξ_bounds := abs_le.1 hξ_abs
      have hgy0 : gradY (fun t x y ↦ L₀ t y + ⟪(0 : ℝ), x⟫_ℝ) t (weCounterXbar t)
          (deriv weCounterXbar t) = 12 * deriv weCounterXbar t ^ 3 -
          6 * deriv weCounterXbar t ^ 2 - 12 * deriv weCounterXbar t + 6 :=
        gradY_real_of_hasDerivAt (by
          have h1 := ((hasDerivAt_id (deriv weCounterXbar t)).pow 4).const_mul (3 : ℝ)
          have h2 := ((hasDerivAt_id (deriv weCounterXbar t)).pow 3).const_mul (2 : ℝ)
          have h3 := ((hasDerivAt_id (deriv weCounterXbar t)).pow 2).const_mul (6 : ℝ)
          have h4 := (hasDerivAt_id (deriv weCounterXbar t)).const_mul (6 : ℝ)
          exact ((((h1.sub h2).sub h3).add h4).add_const (⟪(0 : ℝ), weCounterXbar t⟫_ℝ)).congr_deriv
            (by simp; ring))
      rw [weierstrassAlong_def, hgy0]
      simp only [L₀, weCounterL, inner_zero_left, add_zero, real_inner_eq_mul]
      rcases lt_or_gt_of_ne htne with ht_neg | ht_pos
      · rw [deriv_weCounterXbar_neg ht_neg]
        have hfac : (3 * (-1 + ξ) ^ 4 - 2 * (-1 + ξ) ^ 3 - 6 * (-1 + ξ) ^ 2 + 6 * (-1 + ξ)) -
            (3 * (-1) ^ 4 - 2 * (-1) ^ 3 - 6 * (-1) ^ 2 + 6 * (-1)) -
            (12 * (-1) ^ 3 - 6 * (-1) ^ 2 - 12 * (-1) + 6) * ξ =
            ξ ^ 2 * (3 * ξ ^ 2 - 14 * ξ + 18) := by
          ring
        rw [hfac]
        have hpos : 0 ≤ 3 * ξ ^ 2 - 14 * ξ + 18 := by
          nlinarith [sq_nonneg ξ]
        exact mul_nonneg (sq_nonneg ξ) hpos
      · rw [deriv_weCounterXbar_pos ht_pos]
        have hfac : (3 * (1 + ξ) ^ 4 - 2 * (1 + ξ) ^ 3 - 6 * (1 + ξ) ^ 2 + 6 * (1 + ξ)) -
            (3 * (1 : ℝ) ^ 4 - 2 * (1 : ℝ) ^ 3 - 6 * (1 : ℝ) ^ 2 + 6 * (1 : ℝ)) -
            (12 * (1 : ℝ) ^ 3 - 6 * (1 : ℝ) ^ 2 - 12 * (1 : ℝ) + 6) * ξ =
            ξ ^ 2 * (3 * ξ ^ 2 + 10 * ξ + 6) := by
          ring
        rw [hfac]
        have hpos : 0 ≤ 3 * ξ ^ 2 + 10 * ξ + 6 := by
          nlinarith [sq_nonneg ξ]
        exact mul_nonneg (sq_nonneg ξ) hpos
  have hτsub : (({0} : Finset ℝ) : Set ℝ) ⊆ Ioo (-1) 1 := by
    simp
  have hdiff : ∀ t ∈ Ioo (-1 : ℝ) 1 \ (({0} : Finset ℝ) : Set ℝ),
      DifferentiableAt ℝ weCounterXbar t := by
    intro t htmem
    have htne : t ≠ 0 := by simpa using htmem.2
    rcases lt_or_gt_of_ne htne with ht_neg | ht_pos
    · have hev : weCounterXbar =ᶠ[𝓝 t] fun s : ℝ ↦ -s := by
        filter_upwards [Iio_mem_nhds ht_neg] with s (hs : s < 0)
        simp [weCounterXbar, hs.le]
      exact ((hasDerivAt_neg t).congr_of_eventuallyEq hev).differentiableAt
    · have hev : weCounterXbar =ᶠ[𝓝 t] fun s : ℝ ↦ s := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s (hs : 0 < s)
        simp [weCounterXbar, not_le.2 hs]
      exact ((hasDerivAt_id t).congr_of_eventuallyEq hev).differentiableAt
  have hcont : ContinuousOn (deriv weCounterXbar)
      (Ioo (-1 : ℝ) 1 \ (({0} : Finset ℝ) : Set ℝ)) := by
    intro t htmem
    have htne : t ≠ 0 := by simpa using htmem.2
    rcases lt_or_gt_of_ne htne with ht_neg | ht_pos
    · have hev : deriv weCounterXbar =ᶠ[𝓝 t] fun _ : ℝ ↦ (-1 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht_neg] with s hs
        exact deriv_weCounterXbar_neg hs
      exact ((continuousAt_const.congr hev.symm).continuousWithinAt)
    · have hev : deriv weCounterXbar =ᶠ[𝓝 t] fun _ : ℝ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        exact deriv_weCounterXbar_pos hs
      exact ((continuousAt_const.congr hev.symm).continuousWithinAt)
  have htend_l : Tendsto
      (fun t ↦ weCounterL t (weCounterXbar t) (deriv weCounterXbar t) -
        ⟪deriv weCounterXbar t,
          gradY weCounterL t (weCounterXbar t) (deriv weCounterXbar t)⟫_ℝ)
      (𝓝[<] (0 : ℝ)) (𝓝 (-7 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [gradY_weCounterL, deriv_weCounterXbar_neg ht]
    simp only [weCounterL, real_inner_eq_mul]
    ring
  have htend_r : Tendsto
      (fun t ↦ weCounterL t (weCounterXbar t) (deriv weCounterXbar t) -
        ⟪deriv weCounterXbar t,
          gradY weCounterL t (weCounterXbar t) (deriv weCounterXbar t)⟫_ℝ)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [gradY_weCounterL, deriv_weCounterXbar_pos ht]
    simp only [weCounterL, real_inner_eq_mul]
    ring
  refine ⟨hweak, ⟨hτsub, hdiff, hcont⟩, htend_l, htend_r, ?_⟩
  rintro ⟨h, hl, hr⟩
  have h1 : h = -7 := tendsto_nhds_unique hl htend_l
  have h2 : h = 1 := tendsto_nhds_unique hr htend_r
  linarith

/-- Consequently, `weCounterXbar` is not a strong local minimum of `weCounterL` on `[-1, 1]`. -/
theorem weCounter_not_isStrongLocalMin :
    ¬ IsStrongLocalMin weCounterL (-1) 1 (1 : ℝ) (1 : ℝ) weCounterXbar := by
  intro hstrong
  obtain ⟨_, ⟨hτsub, _, hcont⟩, _, _, hno⟩ := weCounter_weakLocalMin_and_hamiltonian_jump
  exact hno (weierstrassErdmann_hamiltonian_of_isStrongLocalMin (by norm_num : (-1 : ℝ) < 1)
    weCounterL_C1 hstrong hτsub hcont 0 (Finset.mem_singleton_self 0))

end StrongCornerCounterexample

section CoupledVectorNonVacuity

/-- Two-dimensional Euclidean state space `ℝ²`. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Skew-symmetric `90°` rotation operator `J(x₀, x₁) = (-x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def skewRot2D : Vec2 →L[ℝ] Vec2 :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
    ({ toFun := fun x i ↦ if i = 0 then -x 1 else x 0
       map_add' := fun x y ↦ by
         ext i
         fin_cases i <;> simp [add_comm]
       map_smul' := fun c x ↦ by
         ext i
         fin_cases i <;> simp } : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) |>.comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap |>.toContinuousLinearMap

@[simp]
private theorem skewRot2D_apply (x : Vec2) (i : Fin 2) :
    skewRot2D x i = if i = 0 then -x 1 else x 0 := by
  simp [skewRot2D]

private theorem skewRot2D_inner_skew (u v : Vec2) :
    ⟪skewRot2D u, v⟫_ℝ = -⟪u, skewRot2D v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, star_trivial,
    dotProduct, skewRot2D_apply, ↓reduceIte, one_ne_zero]
  ring

private theorem skewRot2D_adjoint :
    ContinuousLinearMap.adjoint skewRot2D = -skewRot2D := by
  apply ContinuousLinearMap.ext fun u ↦ ?_
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left,
    skewRot2D_inner_skew u v, neg_neg, real_inner_comm]

private theorem skewRot2D_comp_self :
    skewRot2D ∘L skewRot2D = -ContinuousLinearMap.id ℝ Vec2 := by
  ext x i
  fin_cases i <;> simp

/-- Coupled non-diagonal 2D quadratic Lagrangian
`L(t, x, y) = ‖y‖^2 + ⟪skewRot2D y, x⟫_ℝ + (1 / 4) * ‖x‖^2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coupledVecL : ℝ → Vec2 → Vec2 → ℝ :=
  quadraticLagrangian
    (fun _ ↦ ContinuousLinearMap.id ℝ Vec2)
    (fun _ ↦ (1 / 2 : ℝ) • skewRot2D)
    (fun _ ↦ (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ Vec2)

/-- Non-constant curved extremal `xbar(t) = (cos(t / 2), sin(t / 2))` in `EuclideanSpace ℝ (Fin 2)`
with distinct endpoints `xbar(0) ≠ xbar(1)`. -/
noncomputable def coupledVecXbar (t : ℝ) : Vec2 :=
  !₂[Real.cos (t / 2), Real.sin (t / 2)]

private theorem coupledVecXbar_hasDerivAt (t : ℝ) :
    HasDerivAt coupledVecXbar ((1 / 2 : ℝ) • skewRot2D (coupledVecXbar t)) t := by
  let f : ℝ → Fin 2 → ℝ := fun s ↦ ![Real.cos (s / 2), Real.sin (s / 2)]
  have hpi := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt (x := f t)
  have hf0 : HasDerivAt (fun s ↦ Real.cos (s / 2)) (-(1 / 2 : ℝ) * Real.sin (t / 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := (hasDerivAt_id' t).div_const (2 : ℝ)
    exact ((Real.hasDerivAt_cos (t / 2)).comp t h1).congr_deriv
      (by rw [neg_mul, mul_comm, ← neg_mul])
  have hf1 : HasDerivAt (fun s ↦ Real.sin (s / 2)) ((1 / 2 : ℝ) * Real.cos (t / 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := (hasDerivAt_id' t).div_const (2 : ℝ)
    exact ((Real.hasDerivAt_sin (t / 2)).comp t h1).congr_deriv (by rw [mul_comm])
  have hf : HasDerivAt f
      ![-((1 / 2 : ℝ) * Real.sin (t / 2)), (1 / 2 : ℝ) * Real.cos (t / 2)] t := by
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [f] using hasDerivAt_iff_tendsto_slope_zero.1 hf0
    · simpa [f] using hasDerivAt_iff_tendsto_slope_zero.1 hf1
  have hcomp : HasDerivAt ((EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ f)
      ((1 / 2 : ℝ) • skewRot2D (coupledVecXbar t)) t :=
    (hpi.comp_hasDerivAt t hf).congr_deriv (by
      ext i
      fin_cases i <;> simp [coupledVecXbar])
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  ext i
  fin_cases i <;> rfl

/-- Joint intended-domain non-vacuity witness on a genuine multi-dimensional inner product space
`EuclideanSpace ℝ (Fin 2)`: `coupledVecXbar` has distinct endpoints `x₀ ≠ x₁`, is an extremal of
the non-diagonal coupled quadratic problem `coupledVecL`, achieves an absolute minimum (and hence
strong and weak local minima) via the Riccati operator equation `isAbsMin_of_riccati_eq`, and
satisfies the Weierstrass and Legendre conditions. -/
theorem coupledVec_joint_nonvacuity :
    let x₀ : Vec2 := coupledVecXbar 0
    let x₁ : Vec2 := coupledVecXbar 1
    x₀ ≠ x₁ ∧
      IsExtremal coupledVecL 0 1 x₀ x₁ coupledVecXbar ∧
      IsAbsMin coupledVecL 0 1 x₀ x₁ coupledVecXbar ∧
      IsStrongLocalMin coupledVecL 0 1 x₀ x₁ coupledVecXbar ∧
      IsWeakLocalMin coupledVecL 0 1 x₀ x₁ coupledVecXbar := by
  intro x₀ x₁
  have hne : x₀ ≠ x₁ := by
    intro heq
    have h0 : x₀ 0 = x₁ 0 := congrArg (fun v : Vec2 ↦ v 0) heq
    simp only [x₀, x₁, coupledVecXbar, Matrix.cons_val_zero, zero_div, Real.cos_zero] at h0
    have hsin_pos : 0 < Real.sin (1 / 2 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    have hid : Real.sin (1 / 2 : ℝ) ^ 2 + Real.cos (1 / 2 : ℝ) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (1 / 2 : ℝ)
    nlinarith
  let A : ℝ → Vec2 →L[ℝ] Vec2 := fun _ ↦ ContinuousLinearMap.id ℝ Vec2
  let B : ℝ → Vec2 →L[ℝ] Vec2 := fun _ ↦ (1 / 2 : ℝ) • skewRot2D
  let C : ℝ → Vec2 →L[ℝ] Vec2 := fun _ ↦ (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ Vec2
  have hA_symm : ∀ t ∈ Icc (0 : ℝ) 1, (A t).IsSymmetric := fun _ _ u v ↦ by
    simp [A]
  have hC_symm : ∀ t ∈ Icc (0 : ℝ) 1, (C t).IsSymmetric := fun _ _ u v ↦ by
    simp [C, inner_smul_left, inner_smul_right]
  have hadm : IsAdmissible 0 1 x₀ x₁ coupledVecXbar := by
    refine ⟨?_, rfl, rfl⟩
    have hcont_xb : Continuous coupledVecXbar :=
      continuous_iff_continuousAt.2 fun t ↦
        (coupledVecXbar_hasDerivAt t).differentiableAt.continuousAt
    have hcd : ContDiff ℝ 1 coupledVecXbar := by
      rw [contDiff_one_iff_fderiv]
      refine ⟨fun t ↦ (coupledVecXbar_hasDerivAt t).differentiableAt, ?_⟩
      have hfderiv : (fun t ↦ fderiv ℝ coupledVecXbar t) = fun t ↦
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            ((1 / 2 : ℝ) • skewRot2D (coupledVecXbar t)) :=
        funext fun t ↦ (coupledVecXbar_hasDerivAt t).hasFDerivAt.fderiv
      change Continuous (fun t ↦ fderiv ℝ coupledVecXbar t)
      rw [hfderiv]
      exact (ContinuousLinearMap.smulRightL ℝ ℝ Vec2 (1 : ℝ →L[ℝ] ℝ)).continuous.comp
        ((continuous_const (y := (1 / 2 : ℝ))).smul (skewRot2D.continuous.comp hcont_xb))
    exact IsPiecewiseSmooth.of_contDiffOn hcd.contDiffOn
  have hext : IsExtremal coupledVecL 0 1 x₀ x₁ coupledVecXbar := by
    constructor
    · exact hadm
    · intro dx _
      rw [firstVariation_def]
      have hae : ∀ t ∈ Icc (0 : ℝ) 1,
          ⟪gradX coupledVecL t (coupledVecXbar t) (deriv coupledVecXbar t), dx t⟫_ℝ +
            ⟪gradY coupledVecL t (coupledVecXbar t) (deriv coupledVecXbar t),
              deriv dx t⟫_ℝ = 0 := by
        intro t ht
        have hdxbar : deriv coupledVecXbar t =
            (1 / 2 : ℝ) • skewRot2D (coupledVecXbar t) :=
          (coupledVecXbar_hasDerivAt t).deriv
        have hgx : gradX coupledVecL t (coupledVecXbar t) (deriv coupledVecXbar t) = 0 := by
          dsimp only [coupledVecL]
          rw [gradX_quadraticLagrangian (hC_symm t ht), hdxbar]
          dsimp only [B, C]
          rw [smul_apply, ContinuousLinearMap.map_smul,
            smul_apply, ContinuousLinearMap.id_apply, smul_smul]
          have hsq : skewRot2D (skewRot2D (coupledVecXbar t)) = -coupledVecXbar t :=
            congrArg (fun T : Vec2 →L[ℝ] Vec2 ↦ T (coupledVecXbar t)) skewRot2D_comp_self
          rw [hsq, smul_neg, ← neg_smul, smul_smul, smul_smul, ← add_smul]
          norm_num
        have hgy : gradY coupledVecL t (coupledVecXbar t) (deriv coupledVecXbar t) = 0 := by
          dsimp only [coupledVecL]
          rw [gradY_quadraticLagrangian (hA_symm t ht), hdxbar]
          dsimp only [A, B]
          rw [ContinuousLinearMap.id_apply, map_smul, skewRot2D_adjoint,
            smul_apply, neg_apply,
            smul_neg, smul_neg, smul_smul, add_neg_cancel]
        simp [hgx, hgy]
      have hint_zero : ∫ t in (0 : ℝ)..1,
          (⟪gradX coupledVecL t (coupledVecXbar t) (deriv coupledVecXbar t), dx t⟫_ℝ +
            ⟪gradY coupledVecL t (coupledVecXbar t) (deriv coupledVecXbar t), deriv dx t⟫_ℝ) =
          ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ by
          rw [uIoc_of_le zero_le_one] at ht
          exact hae t (Ioc_subset_Icc_self ht))
      rw [hint_zero, intervalIntegral.integral_zero]
  have habs : IsAbsMin coupledVecL 0 1 x₀ x₁ coupledVecXbar := by
    have hext' : IsExtremal (quadraticLagrangian A B C) 0 1 x₀ x₁ coupledVecXbar := hext
    dsimp only [coupledVecL]
    refine isAbsMin_of_riccati_eq zero_lt_one continuousOn_const continuousOn_const
      continuousOn_const hA_symm hC_symm hext'
      (hasBoundaryLimitCondition_zero (0 : ℝ) 1) ∅ fun t _ ↦ ?_
    refine ⟨fun u ↦ real_inner_self_nonneg, ContinuousLinearMap.id ℝ Vec2,
      ContinuousLinearMap.id_comp _, ?_⟩
    have hz : deriv (0 : ℝ → Vec2 →L[ℝ] Vec2) t = 0 := congrFun deriv_zero t
    have hop : (2 : ℝ) • C t =
        (2 : ℝ) • (B t ∘L ContinuousLinearMap.id ℝ Vec2 ∘L ContinuousLinearMap.adjoint (B t)) := by
      ext v
      dsimp only [B, C]
      rw [ContinuousLinearMap.id_comp, map_smul, skewRot2D_adjoint,
        smul_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
        smul_apply, smul_apply, ContinuousLinearMap.map_smul,
        neg_apply, ContinuousLinearMap.map_neg, ContinuousLinearMap.id_apply]
      have hsq : skewRot2D (skewRot2D v) = -v :=
        congrArg (fun T : Vec2 →L[ℝ] Vec2 ↦ T v) skewRot2D_comp_self
      rw [hsq, neg_neg, smul_smul, smul_smul, smul_smul]
      norm_num
    rw [hz, Pi.zero_apply, smul_zero, zero_add]
    ext v i
    have hop' := congrArg (fun T : Vec2 →L[ℝ] Vec2 ↦ T v i) hop
    dsimp only [B, C] at hop'
    simpa [zero_add] using hop'
  exact ⟨hne, hext, habs, habs.isStrongLocalMin, habs.isWeakLocalMin⟩

end CoupledVectorNonVacuity

end Papers.arxiv_2512_21918
