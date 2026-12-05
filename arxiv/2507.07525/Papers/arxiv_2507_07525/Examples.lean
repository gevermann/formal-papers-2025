module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "Marginals of the
   planar symmetric Markov random flight on long time intervals behave like the Goldstein-Kac
   telegraph process", arXiv:2507.07525, https://arxiv.org/abs/2507.07525. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07525.Asymptotics
public import Papers.arxiv_2507_07525.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
import PaperLib.Analysis.SpecialFunctions.ModifiedStruve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Numerical Benchmark Setup, Origin Comparison, and Errata Verification

Section 4 examples, origin comparison, and errata verification for `arXiv:2507.07525`:
1. **Table 1 benchmark (`λ = 1, c = 2, x = 5, t ≥ 5`)**: verifies that `x = 5` lies outside
   `(-2 t, 2 t)` at `t = 2` (Fig. 1, left) and strictly inside `(-2 t, 2 t)` for all `t ≥ 5`,
   that both densities `telegraphAcDensity 2 1 5 t` and `planarMarginalDensity 2 1 5 t` are
   strictly positive for `t ≥ 5`, and that their difference decays at rate `O(t⁻¹)`.
2. **Origin comparison (`x = 0`, Section 4)**: derives the closed-form difference
   `g(0, t) - f_{ac}(0, t)` and proves strict positivity `f_{ac}(0, t) < g(0, t)` for all
   `c > 0`, `λ > 0`, and `t > 0`.
3. **Errata verification for Eq. 11**: exhibits the counterexample
   `c = 1, λ = 1, t = 1, x = 0 ∈ (-c t, c t)` where
   `exp(-λ t + λ t √(1 - x^2 / (c^2 t^2))) = 1`, and packages the sharp uniform bound `≤ 1` on
   `(-c t, c t)` and strict inequality `< 1` on `(-c t, c t) \ {0}`.

## Main declarations

* `Papers.arxiv_2507_07525.benchmark_outside_lightCone_at_two`: vanishing of both interior
  densities at `(c, λ, x, t) = (2, 1, 5, 2)`.
* `Papers.arxiv_2507_07525.benchmark_telegraphAcDensity_pos`,
  `Papers.arxiv_2507_07525.benchmark_planarMarginalDensity_pos`: strict positivity of both
  densities on the Table 1 domain `λ = 1, c = 2, x = 5, t ≥ 5`.
* `Papers.arxiv_2507_07525.benchmark_theorem_2_decay`: `O(t⁻¹)` asymptotic equivalence on
  the Table 1 domain.
* `Papers.arxiv_2507_07525.origin_planarMarginalDensity_sub_telegraphAcDensity`,
  `Papers.arxiv_2507_07525.origin_telegraphAcDensity_lt_planarMarginalDensity`: closed-form
  difference and strict ordering `f_{ac}(0, t) < g(0, t)` at the origin `x = 0`.
* `Papers.arxiv_2507_07525.counterexample_unEst_strict_at_zero`,
  `Papers.arxiv_2507_07525.repaired_unEst_le_one`,
  `Papers.arxiv_2507_07525.repaired_unEst_lt_one_of_ne_zero`: counterexample and sharp repair
  for Eq. 11.

## Source correspondence

* `Telegraph-Projection2D.tex`:
  - Section 4, Table 1 (`λ = 1, c = 2, x = 5`): `benchmark_outside_lightCone_at_two`,
    `benchmark_mem_lightCone`, `benchmark_telegraphAcDensity_pos`,
    `benchmark_planarMarginalDensity_pos`, `benchmark_theorem_2_decay`.
  - Section 4, line 470 (`x = 0` difference):
    `origin_planarMarginalDensity_sub_telegraphAcDensity`,
    `origin_telegraphAcDensity_lt_planarMarginalDensity`.
  - Section 3, Eq. 11: `counterexample_unEst_strict_at_zero`,
    `repaired_unEst_le_one`, `repaired_unEst_lt_one_of_ne_zero`.

## Formalization Notes

See `README.md#formalization-notes` for Eq. 11, formalized by
`counterexample_unEst_strict_at_zero` and `repaired_unEst_le_one`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real Asymptotics

namespace Papers.arxiv_2507_07525

/-! ### Section 4 Table 1 benchmark (`λ = 1, c = 2, x = 5`) -/

/-- At `t = 2` with `c = 2`, the point `x = 5` lies outside the support `(-4, 4)`, so both
interior densities vanish (cf. Fig. 1, left, of `arXiv:2507.07525`). -/
theorem benchmark_outside_lightCone_at_two :
    telegraphAcDensity 2 1 5 2 = 0 ∧ planarMarginalDensity 2 1 5 2 = 0 := by
  have hx : ¬ |(5 : ℝ)| < 2 * 2 := by norm_num
  exact ⟨telegraphAcDensity_of_not_lt hx, planarMarginalDensity_of_not_lt hx⟩

/-- For every `t ≥ 5` with `c = 2`, the Table 1 evaluation point `x = 5` lies strictly inside
the light cone `(-2 t, 2 t)`. -/
theorem benchmark_mem_lightCone {t : ℝ} (ht : 5 ≤ t) : |(5 : ℝ)| < 2 * t := by
  norm_num
  linarith

/-- Strict positivity of the Goldstein–Kac telegraph density `f_{ac}(5, t)` on the Table 1
domain `λ = 1, c = 2, t ≥ 5`. -/
theorem benchmark_telegraphAcDensity_pos {t : ℝ} (ht : 5 ≤ t) :
    0 < telegraphAcDensity 2 1 5 t := by
  have hx := benchmark_mem_lightCone ht
  rw [telegraphAcDensity_of_lt hx]
  have hdisc : 0 < (2 : ℝ) ^ 2 * t ^ 2 - 5 ^ 2 := lightCone_discriminant_pos hx
  have hz : 0 < (1 : ℝ) / 2 * Real.sqrt ((2 : ℝ) ^ 2 * t ^ 2 - 5 ^ 2) := by positivity
  have hI0 : 0 < Real.besselI 0 ((1 : ℝ) / 2 * Real.sqrt ((2 : ℝ) ^ 2 * t ^ 2 - 5 ^ 2)) :=
    Real.besselI_zero_left_pos _
  have hI1 : 0 < Real.besselI 1 ((1 : ℝ) / 2 * Real.sqrt ((2 : ℝ) ^ 2 * t ^ 2 - 5 ^ 2)) :=
    Real.besselI_pos (by norm_num) hz
  positivity

/-- Strict positivity of the planar random flight marginal density `g(5, t)` on the Table 1
domain `λ = 1, c = 2, t ≥ 5`. -/
theorem benchmark_planarMarginalDensity_pos {t : ℝ} (ht : 5 ≤ t) :
    0 < planarMarginalDensity 2 1 5 t := by
  have hx := benchmark_mem_lightCone ht
  rw [planarMarginalDensity_of_lt hx]
  have hdisc : 0 < (2 : ℝ) ^ 2 * t ^ 2 - 5 ^ 2 := lightCone_discriminant_pos hx
  have hz : 0 < (1 : ℝ) / 2 * Real.sqrt ((2 : ℝ) ^ 2 * t ^ 2 - 5 ^ 2) := by positivity
  have hI0 : 0 < Real.besselI 0 ((1 : ℝ) / 2 * Real.sqrt ((2 : ℝ) ^ 2 * t ^ 2 - 5 ^ 2)) :=
    Real.besselI_zero_left_pos _
  have hL0 : 0 < Real.modStruveL 0 ((1 : ℝ) / 2 * Real.sqrt ((2 : ℝ) ^ 2 * t ^ 2 - 5 ^ 2)) :=
    Real.modStruveL_pos (by norm_num) hz
  positivity

/-- Asymptotic `O(t⁻¹)` decay of `|f_{ac}(5, t) - g(5, t)|` for the Table 1 parameters
`λ = 1, c = 2, x = 5` (Section 4 of `arXiv:2507.07525`). -/
theorem benchmark_theorem_2_decay :
    (fun t : ℝ ↦ |telegraphAcDensity 2 1 5 t - planarMarginalDensity 2 1 5 t|) =O[atTop]
      fun t : ℝ ↦ t ^ (-1 : ℝ) :=
  theorem_2 (by norm_num) (by norm_num) 5

/-! ### Origin comparison (`x = 0`, Section 4) -/

private lemma besselI_one_eq_two_div_pi_integral (z : ℝ) :
    Real.besselI 1 z = (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sinh (z * Real.cos θ) * Real.cos θ := by
  have h0 := Real.besselI_int_eq_integral 1 z
  rw [Int.cast_one] at h0
  simp only [one_mul] at h0
  have hcont : Continuous (fun θ : ℝ ↦ Real.exp (z * Real.cos θ) * Real.cos θ) := by fun_prop
  have hsplit : ∫ θ in (0 : ℝ)..Real.pi, Real.exp (z * Real.cos θ) * Real.cos θ =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (z * Real.cos θ) * Real.cos θ) +
        ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (z * Real.cos θ) * Real.cos θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (Real.pi / 2))
      (hcont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  have hrefl : ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (z * Real.cos θ) * Real.cos θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (-Real.exp (-z * Real.cos θ)) * Real.cos θ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ Real.exp (z * Real.cos θ) * Real.cos θ) Real.pi
      (a := (0 : ℝ)) (b := Real.pi / 2)
    have hpi : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    have h0' : Real.pi - 0 = Real.pi := sub_zero Real.pi
    rw [hpi, h0'] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cos_pi_sub]
    ring_nf
  rw [h0, hsplit, hrefl, ← intervalIntegral.integral_add
    (hcont.intervalIntegrable 0 (Real.pi / 2))
    ((by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2))]
  have hcomb : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.exp (z * Real.cos θ) * Real.cos θ +
          -Real.exp (-z * Real.cos θ) * Real.cos θ) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sinh (z * Real.cos θ) * Real.cos θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.sinh_eq, neg_mul]
    ring_nf
  rw [hcomb]
  ring

/-- Closed-form difference `g(0, t) - f_{ac}(0, t)` at the spatial origin `x = 0` for `c > 0`
and `t > 0` (Section 4, line 470 of `arXiv:2507.07525`). -/
theorem origin_planarMarginalDensity_sub_telegraphAcDensity {c lam t : ℝ} (hc : 0 < c)
    (ht : 0 < t) :
    planarMarginalDensity c lam 0 t - telegraphAcDensity c lam 0 t =
      Real.exp (-lam * t) / (Real.pi * c * t) +
        (lam * Real.exp (-lam * t) / (2 * c)) *
          (Real.modStruveL 0 (lam * t) - Real.besselI 1 (lam * t)) := by
  have hx : |(0 : ℝ)| < c * t := by simp [mul_pos hc ht]
  have hsq : Real.sqrt (c ^ 2 * t ^ 2 - 0 ^ 2) = c * t := by
    rw [show c ^ 2 * t ^ 2 - 0 ^ 2 = (c * t) ^ 2 by ring, Real.sqrt_sq (mul_pos hc ht).le]
  have hz : lam / c * (c * t) = lam * t := by field_simp [hc.ne']
  rw [planarMarginalDensity_of_lt hx, telegraphAcDensity_of_lt hx, hsq, hz]
  have hct : c * t / (c * t) = 1 := div_self (mul_pos hc ht).ne'
  rw [hct]
  field_simp [hc.ne', ht.ne', Real.pi_ne_zero]
  ring

/-- At the spatial origin `x = 0`, the planar flight marginal density strictly exceeds the
telegraph density (`f_{ac}(0, t) < g(0, t)`) for every `c > 0`, `λ > 0`, and `t > 0`. -/
theorem origin_telegraphAcDensity_lt_planarMarginalDensity {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) :
    telegraphAcDensity c lam 0 t < planarMarginalDensity c lam 0 t := by
  rw [← sub_pos, origin_planarMarginalDensity_sub_telegraphAcDensity hc ht]
  have hz : 0 < lam * t := mul_pos hlam ht
  have hdiff : 0 < Real.modStruveL 0 (lam * t) - Real.besselI 1 (lam * t) := by
    rw [Real.modStruveL_zero_eq_intervalIntegral, besselI_one_eq_two_div_pi_integral, ← mul_sub]
    refine mul_pos (by positivity) ?_
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2))
      ((by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2))]
    refine intervalIntegral.integral_pos (by positivity)
      ((by fun_prop : Continuous _).continuousOn)
      (fun θ hθ ↦ ?_)
      ⟨Real.pi / 4, by constructor <;> linarith [Real.pi_pos], ?_⟩
    · have hcos_nn : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
      have hsinh_nn : 0 ≤ Real.sinh (lam * t * Real.cos θ) := by
        rw [Real.sinh_eq]
        have harg : -(lam * t * Real.cos θ) ≤ lam * t * Real.cos θ := by
          linarith [mul_nonneg hz.le hcos_nn]
        linarith [Real.exp_le_exp.mpr harg]
      have hsub_nn : 0 ≤ Real.sinh (lam * t * Real.cos θ) * (1 - Real.cos θ) :=
        mul_nonneg hsinh_nn (sub_nonneg.mpr hcos_le)
      linarith
    · have hcos_pos : 0 < Real.cos (Real.pi / 4) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hcos_lt : Real.cos (Real.pi / 4) < 1 := by
        rw [Real.cos_pi_div_four]
        have hsqrt2 : Real.sqrt 2 < 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      have hsinh_pos : 0 < Real.sinh (lam * t * Real.cos (Real.pi / 4)) := by
        rw [Real.sinh_eq]
        have harg : -(lam * t * Real.cos (Real.pi / 4)) < lam * t * Real.cos (Real.pi / 4) := by
          linarith [mul_pos hz hcos_pos]
        linarith [Real.exp_lt_exp.mpr harg]
      have hsub_pos : 0 < Real.sinh (lam * t * Real.cos (Real.pi / 4)) *
          (1 - Real.cos (Real.pi / 4)) :=
        mul_pos hsinh_pos (sub_pos.mpr hcos_lt)
      linarith
  positivity

/-! ### Errata verification for Eq. 11 -/

/-- Counterexample showing that Eq. 11 (`\label{UnEst}`, line 320 of `Telegraph-Projection2D.tex`)
fails as a strict inequality `< 1` at `x = 0 ∈ (-c t, c t)`: for `c = 1, λ = 1, t = 1, x = 0`,
the exponential equals `1`. -/
theorem counterexample_unEst_strict_at_zero :
    ∃ c lam t x : ℝ, 0 < c ∧ 0 < lam ∧ 0 < t ∧ x ∈ Ioo (-c * t) (c * t) ∧
      ¬ (Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) < 1) := by
  refine ⟨1, 1, 1, 0, zero_lt_one, zero_lt_one, zero_lt_one, ?_, ?_⟩
  · norm_num
  · norm_num

/-- Sharp uniform repair of Eq. 11: for all `c > 0`, `λ ≥ 0`, `t > 0`, and
`|x| < c * t`, the exponential is bounded above by `1`. -/
theorem repaired_unEst_le_one {c lam x t : ℝ} (hc : 0 < c) (hlam : 0 ≤ lam) (ht : 0 < t)
    (hx : |x| < c * t) :
    Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) ≤ 1 :=
  exp_neg_add_sqrt_one_sub_le_one hc hlam ht hx

/-- Strict inequality `< 1` holds in Eq. 11 whenever `x ≠ 0` in addition to
`0 < c`, `0 < λ`, `0 < t`, and `|x| < c * t`. -/
theorem repaired_unEst_lt_one_of_ne_zero {c lam x t : ℝ} (hc : 0 < c) (hlam : 0 < lam) (ht : 0 < t)
    (hx : |x| < c * t) (hx0 : x ≠ 0) :
    Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) < 1 :=
  exp_neg_add_sqrt_one_sub_lt_one_of_ne_zero hc hlam ht hx hx0

end Papers.arxiv_2507_07525

end
