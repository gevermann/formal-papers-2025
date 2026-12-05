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

public import Papers.arxiv_2507_07525.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
import PaperLib.Analysis.SpecialFunctions.ModifiedStruveAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Telegraph PDE, Coordinate Projection, and Long-Time Asymptotic Equivalence

Formalization of the telegraph partial differential equation (Section 2, Eq. 1), the 2D-to-1D
coordinate marginal projection (Section 2, Eqs. 5–6), and the main asymptotic equivalence results
(Section 3, Theorems 1 and 2) of `arXiv:2507.07525`:
1. **Hyperbolic telegraph PDE (`telegraphAcDensity_satisfies_telegraph_pde`)**: on `0 < t` and
   `|x| < c * t`, the interior density `f_{ac}(x, t)` satisfies
   `∂_t^2 f_{ac}(x, t) + 2 λ ∂_t f_{ac}(x, t) - c^2 ∂_x^2 f_{ac}(x, t) = 0`.
2. **Coordinate marginal projection (`planarMarginalDensity_eq_singular_add_integral`)**: for
   `c > 0` and `|x| < c * t`, integrating `planarFlightAcDensity c lam !₂[x, x₂] t` over
   `x₂ ∈ (-√(c^2 t^2 - x^2), √(c^2 t^2 - x^2))` yields the Bessel-plus-Struve volume term of
   `planarMarginalDensity c lam x t`.
3. **Uniform exponential bounds (`exp_neg_add_sqrt_one_sub_le_one`)**: establishes the uniform
   bound `exp(-λ t + λ t √(1 - x^2 / (c^2 t^2))) ≤ 1` on `(-c t, c t)` (with strict inequality
   `< 1` whenever `x ≠ 0`) and its `O(t⁻¹)` asymptotic rate as `t → ∞`.
4. **Theorem 1 (`theorem_1_telegraphRemainder`, `theorem_1_marginalRemainder`, `theorem_1`)**:
   proves that at any fixed `x ∈ ℝ`, as `t → ∞`,
   `R(x, t) = (1 / (2 c)) √(λ / (2 π t)) + O(t^{-3/2})` and
   `Q(x, t) = (1 / (2 c)) √(λ / (2 π t)) + O(t⁻¹)`.
5. **Theorem 2 (`theorem_2`, `theorem_2_eventually_bound`)**: deduces
   `|f_{ac}(x, t) - g(x, t)| = O(t⁻¹)` as `t → ∞` and the explicit bound
   `|f_{ac}(x, t) - g(x, t)| ≤ C / t` for sufficiently large `t`.

## Main declarations

* `Papers.arxiv_2507_07525.telegraphAcDensity_satisfies_telegraph_pde`: verification of the
  hyperbolic telegraph equation (Eq. 1).
* `Papers.arxiv_2507_07525.planarMarginalDensity_eq_singular_add_integral`: derivation of the
  1D marginal density from the 2D planar flight density (Eqs. 5–6, `\label{3.1.9}`–`\label{4.2.6}`).
* `Papers.arxiv_2507_07525.exp_neg_add_sqrt_one_sub_le_one`,
  `Papers.arxiv_2507_07525.exp_neg_add_sqrt_one_sub_lt_one_of_ne_zero`: corrected uniform
  exponential estimate on `(-c t, c t)` (Eq. 11).
* `Papers.arxiv_2507_07525.modStruveL_zero_eq_tsum_besselI_odd`: Neumann–Bessel series for
  `L_0` (Eq. 12).
* `Papers.arxiv_2507_07525.theorem_1_telegraphRemainder`,
  `Papers.arxiv_2507_07525.theorem_1_marginalRemainder`,
  `Papers.arxiv_2507_07525.theorem_1`: Theorem 1 (Eqs. 14–15).
* `Papers.arxiv_2507_07525.theorem_2`,
  `Papers.arxiv_2507_07525.theorem_2_eventually_bound`: Theorem 2 (Eq. 16).

## Source correspondence

* `Telegraph-Projection2D.tex`:
  - `\label{tel2}` (Eq. 1): `telegraphAcDensity_satisfies_telegraph_pde`.
  - `\label{3.1.9}`, `\label{4.2.6}` (Eqs. 5–6):
    `planarMarginalDensity_eq_singular_add_integral`.
  - `\label{UnEst}` (Eq. 11): `exp_neg_add_sqrt_one_sub_le_one`,
    `exp_neg_add_sqrt_one_sub_lt_one_of_ne_zero`, `exp_neg_add_sqrt_one_sub_sub_one_isBigO`.
  - `\label{L0}` (Eq. 12): `modStruveL_zero_eq_tsum_besselI_odd`.
  - `\label{First Term}` (Eq. 13): `marginalSingularArc_isBigO`.
  - Theorem 1, `\label{AsymptoticsMarginals1}` (Eqs. 14–15):
    `theorem_1_telegraphRemainder`, `theorem_1_marginalRemainder`, `theorem_1`.
  - Theorem 2, `\label{BasicAsymptotic}` (Eq. 16): `theorem_2`, `theorem_2_eventually_bound`.

## Formalization Notes

See `README.md#formalization-notes` for Eq. 11, which holds with `≤ 1` on
all of `(-c t, c t)` (`exp_neg_add_sqrt_one_sub_le_one`) and `< 1` on `(-c t, c t) \ {0}`
(`exp_neg_add_sqrt_one_sub_lt_one_of_ne_zero`).
-/

public section

noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Topology Real

namespace Papers.arxiv_2507_07525

/-! ### Hyperbolic telegraph PDE (`\label{tel2}`, Eq. 1) -/

private lemma hasDerivAt_besselI_one {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (Real.besselI 1) (Real.besselI 0 z - Real.besselI 1 z / z) z := by
  have h1 := Real.hasDerivAt_besselI 1 hz
  have h2 := Real.besselI_sub_besselI 1 hz
  simp only [sub_self] at h2
  refine h1.congr_deriv ?_
  linear_combination -h2

private def telegraphSmoothExpr (c lam y s : ℝ) : ℝ :=
  (lam * Real.exp (-lam * s) / (2 * c)) *
    (Real.besselI 0 (lam / c * Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2)) +
      (c * s / Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2)) *
        Real.besselI 1 (lam / c * Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2)))

private def telegraphDtExpr (c lam y s : ℝ) : ℝ :=
  let r := Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2)
  let z := lam / c * r
  Real.exp (-lam * s) *
    (((lam ^ 2 * c * s ^ 2) / (2 * r ^ 2) - lam ^ 2 / (2 * c)) * Real.besselI 0 z +
      (lam / (2 * r) - lam * c ^ 2 * s ^ 2 / r ^ 3) * Real.besselI 1 z)

private def telegraphDxExpr (c lam y s : ℝ) : ℝ :=
  let r := Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2)
  let z := lam / c * r
  Real.exp (-lam * s) *
    (-(lam ^ 2 * s * y) / (2 * c * r ^ 2) * Real.besselI 0 z +
      (lam * s * y / r ^ 3 - lam ^ 2 * y / (2 * c ^ 2 * r)) * Real.besselI 1 z)

private lemma hasDerivAt_lightCone_t_parts {c lam y s : ℝ} (hc : 0 < c) (hlam : lam ≠ 0)
    (hy : |y| < c * s) :
    let r := Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2)
    let z := lam / c * r
    HasDerivAt (fun u : ℝ ↦ Real.sqrt (c ^ 2 * u ^ 2 - y ^ 2)) (c ^ 2 * s / r) s ∧
    HasDerivAt (fun u : ℝ ↦ Real.besselI 0 (lam / c * Real.sqrt (c ^ 2 * u ^ 2 - y ^ 2)))
      ((lam * c * s / r) * Real.besselI 1 z) s ∧
    HasDerivAt (fun u : ℝ ↦ Real.besselI 1 (lam / c * Real.sqrt (c ^ 2 * u ^ 2 - y ^ 2)))
      ((lam * c * s / r) * Real.besselI 0 z - (c ^ 2 * s / r ^ 2) * Real.besselI 1 z) s ∧
    HasDerivAt (fun u : ℝ ↦ Real.exp (-lam * u)) (-lam * Real.exp (-lam * s)) s := by
  have hdisc : 0 < c ^ 2 * s ^ 2 - y ^ 2 := lightCone_discriminant_pos hy
  have hsq_pos : 0 < Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2) := Real.sqrt_pos.mpr hdisc
  set r := Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2)
  set z := lam / c * r
  have hz_ne : z ≠ 0 := mul_ne_zero (div_ne_zero hlam hc.ne') hsq_pos.ne'
  have hr_d : HasDerivAt (fun u : ℝ ↦ Real.sqrt (c ^ 2 * u ^ 2 - y ^ 2)) (c ^ 2 * s / r) s := by
    have h1 := (((hasDerivAt_pow 2 s).const_mul (c ^ 2)).sub_const (y ^ 2)).sqrt hdisc.ne'
    refine h1.congr_deriv ?_
    field_simp [hsq_pos.ne']
    ring
  have hz_d : HasDerivAt (fun u : ℝ ↦ lam / c * Real.sqrt (c ^ 2 * u ^ 2 - y ^ 2))
      (lam * c * s / r) s := by
    refine (hr_d.const_mul (lam / c)).congr_deriv ?_
    field_simp [hc.ne', hsq_pos.ne']
  have hI0_d : HasDerivAt (fun u : ℝ ↦ Real.besselI 0 (lam / c * Real.sqrt (c ^ 2 * u ^ 2 - y ^ 2)))
      ((lam * c * s / r) * Real.besselI 1 z) s := by
    refine ((Real.hasDerivAt_besselI 0 hz_ne).comp s hz_d).congr_deriv ?_
    simp only [zero_add, zero_div, zero_mul, add_zero, z]
    ring
  have hI1_d : HasDerivAt (fun u : ℝ ↦ Real.besselI 1 (lam / c * Real.sqrt (c ^ 2 * u ^ 2 - y ^ 2)))
      ((lam * c * s / r) * Real.besselI 0 z - (c ^ 2 * s / r ^ 2) * Real.besselI 1 z) s := by
    refine ((hasDerivAt_besselI_one hz_ne).comp s hz_d).congr_deriv ?_
    dsimp [z]
    field_simp [hlam, hc.ne', hsq_pos.ne']
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-lam * u)) (-lam * Real.exp (-lam * s)) s := by
    have hl : HasDerivAt (fun u : ℝ ↦ -lam * u) (-lam) s := by
      simpa using (hasDerivAt_id' s).const_mul (-lam)
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-lam * s)).comp s hl
  exact ⟨hr_d, hI0_d, hI1_d, hexp⟩

private lemma hasDerivAt_lightCone_x_parts {c lam y s : ℝ} (hc : 0 < c) (hlam : lam ≠ 0)
    (hy : |y| < c * s) :
    let r := Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2)
    let z := lam / c * r
    HasDerivAt (fun v : ℝ ↦ Real.sqrt (c ^ 2 * s ^ 2 - v ^ 2)) (-y / r) y ∧
    HasDerivAt (fun v : ℝ ↦ Real.besselI 0 (lam / c * Real.sqrt (c ^ 2 * s ^ 2 - v ^ 2)))
      (-(lam * y / (c * r)) * Real.besselI 1 z) y ∧
    HasDerivAt (fun v : ℝ ↦ Real.besselI 1 (lam / c * Real.sqrt (c ^ 2 * s ^ 2 - v ^ 2)))
      (-(lam * y / (c * r)) * Real.besselI 0 z + (y / r ^ 2) * Real.besselI 1 z) y := by
  have hdisc : 0 < c ^ 2 * s ^ 2 - y ^ 2 := lightCone_discriminant_pos hy
  have hsq_pos : 0 < Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2) := Real.sqrt_pos.mpr hdisc
  set r := Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2)
  set z := lam / c * r
  have hz_ne : z ≠ 0 := mul_ne_zero (div_ne_zero hlam hc.ne') hsq_pos.ne'
  have hr_d : HasDerivAt (fun v : ℝ ↦ Real.sqrt (c ^ 2 * s ^ 2 - v ^ 2)) (-y / r) y := by
    have h1 := ((hasDerivAt_const y (c ^ 2 * s ^ 2)).sub (hasDerivAt_pow 2 y)).sqrt hdisc.ne'
    simp only [Pi.sub_apply] at h1
    refine h1.congr_deriv ?_
    field_simp [hsq_pos.ne']
    ring
  have hz_d : HasDerivAt (fun v : ℝ ↦ lam / c * Real.sqrt (c ^ 2 * s ^ 2 - v ^ 2))
      (-(lam * y / (c * r))) y := by
    refine (hr_d.const_mul (lam / c)).congr_deriv ?_
    field_simp [hc.ne', hsq_pos.ne']
  have hI0_d : HasDerivAt (fun v : ℝ ↦ Real.besselI 0 (lam / c * Real.sqrt (c ^ 2 * s ^ 2 - v ^ 2)))
      (-(lam * y / (c * r)) * Real.besselI 1 z) y := by
    refine ((Real.hasDerivAt_besselI 0 hz_ne).comp y hz_d).congr_deriv ?_
    simp only [zero_add, zero_div, zero_mul, add_zero, z]
    ring
  have hI1_d : HasDerivAt (fun v : ℝ ↦ Real.besselI 1 (lam / c * Real.sqrt (c ^ 2 * s ^ 2 - v ^ 2)))
      (-(lam * y / (c * r)) * Real.besselI 0 z + (y / r ^ 2) * Real.besselI 1 z) y := by
    refine ((hasDerivAt_besselI_one hz_ne).comp y hz_d).congr_deriv ?_
    dsimp [z]
    field_simp [hlam, hc.ne', hsq_pos.ne']
    ring
  exact ⟨hr_d, hI0_d, hI1_d⟩

private lemma hasDerivAt_telegraphSmoothExpr_t {c lam y s : ℝ} (hc : 0 < c) (hlam : lam ≠ 0)
    (hy : |y| < c * s) :
    HasDerivAt (fun u : ℝ ↦ telegraphSmoothExpr c lam y u) (telegraphDtExpr c lam y s) s := by
  set r := Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2)
  have hsq_pos : 0 < Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2) :=
    Real.sqrt_pos.mpr (lightCone_discriminant_pos hy)
  set z := lam / c * r
  obtain ⟨hr_d, hI0_d, hI1_d, hexp⟩ := hasDerivAt_lightCone_t_parts hc hlam hy
  change HasDerivAt _ (c ^ 2 * s / r) s at hr_d
  change HasDerivAt _ ((lam * c * s / r) * Real.besselI 1 z) s at hI0_d
  change HasDerivAt _ ((lam * c * s / r) * Real.besselI 0 z -
    (c ^ 2 * s / r ^ 2) * Real.besselI 1 z) s at hI1_d
  have hquot_d : HasDerivAt (fun u : ℝ ↦ c * u / Real.sqrt (c ^ 2 * u ^ 2 - y ^ 2))
      (c / r - c ^ 3 * s ^ 2 / r ^ 3) s := by
    have hnum : HasDerivAt (fun u : ℝ ↦ c * u) c s := by
      simpa using (hasDerivAt_id' s).const_mul c
    refine (hnum.div hr_d hsq_pos.ne').congr_deriv ?_
    dsimp only [r]
    field_simp [hsq_pos.ne']
  have hpref_d : HasDerivAt (fun u : ℝ ↦ lam * Real.exp (-lam * u) / (2 * c))
      (-lam ^ 2 * Real.exp (-lam * s) / (2 * c)) s := by
    refine ((hexp.const_mul lam).div_const (2 * c)).congr_deriv ?_
    field_simp [hc.ne']
  have hall := hpref_d.mul (hI0_d.add (hquot_d.mul hI1_d))
  refine hall.congr_deriv ?_
  dsimp [telegraphDtExpr, r, z]
  field_simp [hc.ne', hsq_pos.ne']
  rw [show s ^ 2 * c ^ 2 = c ^ 2 * s ^ 2 by ring]
  field_simp [hc.ne', hsq_pos.ne']
  ring

private lemma hasDerivAt_telegraphDtExpr_t {c lam y s : ℝ} (hc : 0 < c) (hlam : lam ≠ 0)
    (hy : |y| < c * s) :
    ∃ ftt : ℝ, HasDerivAt (fun u : ℝ ↦ telegraphDtExpr c lam y u) ftt s ∧
      ftt =
        let r := Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2)
        let z := lam / c * r
        Real.exp (-lam * s) *
          (((lam ^ 3 / (2 * c) - lam ^ 3 * c * s ^ 2 / (2 * r ^ 2) +
              (3 * lam ^ 2 * c * s) / (2 * r ^ 2) - (2 * lam ^ 2 * c ^ 3 * s ^ 3) / r ^ 4)) *
              Real.besselI 0 z +
            ((lam ^ 3 * c ^ 2 * s ^ 3 / (2 * r ^ 3) - lam ^ 3 * s / (2 * r) -
              lam ^ 2 / (2 * r) + (lam ^ 2 * c ^ 2 * s ^ 2) / r ^ 3 -
              (3 * lam * c ^ 2 * s) / r ^ 3 +
              (4 * lam * c ^ 4 * s ^ 3) / r ^ 5)) * Real.besselI 1 z) := by
  set r := Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2)
  have hsq_pos : 0 < Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2) :=
    Real.sqrt_pos.mpr (lightCone_discriminant_pos hy)
  set z := lam / c * r
  obtain ⟨hr_d, hI0_d, hI1_d, hexp⟩ := hasDerivAt_lightCone_t_parts hc hlam hy
  change HasDerivAt _ (c ^ 2 * s / r) s at hr_d
  change HasDerivAt _ ((lam * c * s / r) * Real.besselI 1 z) s at hI0_d
  change HasDerivAt _ ((lam * c * s / r) * Real.besselI 0 z -
    (c ^ 2 * s / r ^ 2) * Real.besselI 1 z) s at hI1_d
  have hA_d : HasDerivAt
      (fun u : ℝ ↦ (lam ^ 2 * c * u ^ 2) / (2 * Real.sqrt (c ^ 2 * u ^ 2 - y ^ 2) ^ 2) -
        lam ^ 2 / (2 * c))
      ((lam ^ 2 * c * s) / r ^ 2 - (lam ^ 2 * c ^ 3 * s ^ 3) / r ^ 4) s := by
    have hnum : HasDerivAt (fun u : ℝ ↦ lam ^ 2 * c * u ^ 2) (2 * lam ^ 2 * c * s) s := by
      refine ((hasDerivAt_pow 2 s).const_mul (lam ^ 2 * c)).congr_deriv ?_
      ring
    have hden : HasDerivAt (fun u : ℝ ↦ 2 * Real.sqrt (c ^ 2 * u ^ 2 - y ^ 2) ^ 2)
        (4 * c ^ 2 * s) s := by
      refine ((hr_d.pow 2).const_mul 2).congr_deriv ?_
      dsimp only [r]
      field_simp [hsq_pos.ne']
      ring
    refine ((hnum.div hden (by positivity)).sub_const _).congr_deriv ?_
    dsimp only [r]
    field_simp [hsq_pos.ne']
    ring
  have hB_d : HasDerivAt
      (fun u : ℝ ↦ lam / (2 * Real.sqrt (c ^ 2 * u ^ 2 - y ^ 2)) -
        lam * c ^ 2 * u ^ 2 / Real.sqrt (c ^ 2 * u ^ 2 - y ^ 2) ^ 3)
      (-(lam * c ^ 2 * s) / (2 * r ^ 3) - (2 * lam * c ^ 2 * s) / r ^ 3 +
        (3 * lam * c ^ 4 * s ^ 3) / r ^ 5) s := by
    have h1 := (hasDerivAt_const s lam).div (hr_d.const_mul 2) (by positivity)
    have hnum2 : HasDerivAt (fun u : ℝ ↦ lam * c ^ 2 * u ^ 2) (2 * lam * c ^ 2 * s) s := by
      refine ((hasDerivAt_pow 2 s).const_mul (lam * c ^ 2)).congr_deriv ?_
      ring
    have hden2 : HasDerivAt (fun u : ℝ ↦ Real.sqrt (c ^ 2 * u ^ 2 - y ^ 2) ^ 3)
        (3 * c ^ 2 * s * r) s := by
      refine (hr_d.pow 3).congr_deriv ?_
      dsimp only [r]
      field_simp [hsq_pos.ne']
      ring
    have h2 := hnum2.div hden2 (by positivity)
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [r]
    field_simp [hsq_pos.ne']
    ring
  have hall := hexp.mul ((hA_d.mul hI0_d).add (hB_d.mul hI1_d))
  refine ⟨_, hall, ?_⟩
  dsimp [r, z]
  field_simp [hc.ne', hsq_pos.ne']
  rw [show s ^ 2 * c ^ 2 = c ^ 2 * s ^ 2 by ring]
  field_simp [hc.ne', hsq_pos.ne']
  ring

private lemma hasDerivAt_telegraphSmoothExpr_x {c lam y s : ℝ} (hc : 0 < c) (hlam : lam ≠ 0)
    (hy : |y| < c * s) :
    HasDerivAt (fun v : ℝ ↦ telegraphSmoothExpr c lam v s) (telegraphDxExpr c lam y s) y := by
  set r := Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2)
  have hsq_pos : 0 < Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2) :=
    Real.sqrt_pos.mpr (lightCone_discriminant_pos hy)
  set z := lam / c * r
  obtain ⟨hr_d, hI0_d, hI1_d⟩ := hasDerivAt_lightCone_x_parts hc hlam hy
  change HasDerivAt _ (-y / r) y at hr_d
  change HasDerivAt _ (-(lam * y / (c * r)) * Real.besselI 1 z) y at hI0_d
  change HasDerivAt _ (-(lam * y / (c * r)) * Real.besselI 0 z +
    (y / r ^ 2) * Real.besselI 1 z) y at hI1_d
  have hquot_d : HasDerivAt (fun v : ℝ ↦ c * s / Real.sqrt (c ^ 2 * s ^ 2 - v ^ 2))
      (c * s * y / r ^ 3) y := by
    refine ((hasDerivAt_const y (c * s)).div hr_d hsq_pos.ne').congr_deriv ?_
    dsimp only [r]
    field_simp [hsq_pos.ne']
    ring
  have hall := (hI0_d.add (hquot_d.mul hI1_d)).const_mul (lam * Real.exp (-lam * s) / (2 * c))
  refine hall.congr_deriv ?_
  dsimp [telegraphDxExpr, r, z]
  field_simp [hc.ne', hsq_pos.ne']
  ring

private lemma hasDerivAt_telegraphDxExpr_x {c lam y s : ℝ} (hc : 0 < c) (hlam : lam ≠ 0)
    (hy : |y| < c * s) :
    ∃ fxx : ℝ, HasDerivAt (fun v : ℝ ↦ telegraphDxExpr c lam v s) fxx y ∧
      fxx =
        let r := Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2)
        let z := lam / c * r
        Real.exp (-lam * s) *
          ((-(lam ^ 2 * s) / (2 * c * r ^ 2) - (2 * lam ^ 2 * s * y ^ 2) / (c * r ^ 4) +
              (lam ^ 3 * y ^ 2) / (2 * c ^ 3 * r ^ 2)) * Real.besselI 0 z +
            ((lam ^ 3 * s * y ^ 2) / (2 * c ^ 2 * r ^ 3) + (lam * s) / r ^ 3 +
              (4 * lam * s * y ^ 2) / r ^ 5 - (lam ^ 2) / (2 * c ^ 2 * r) -
              (lam ^ 2 * y ^ 2) / (c ^ 2 * r ^ 3)) * Real.besselI 1 z) := by
  set r := Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2)
  have hsq_pos : 0 < Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2) :=
    Real.sqrt_pos.mpr (lightCone_discriminant_pos hy)
  have hr_pos : 0 < r := hsq_pos
  set z := lam / c * r
  obtain ⟨hr_d, hI0_d, hI1_d⟩ := hasDerivAt_lightCone_x_parts hc hlam hy
  change HasDerivAt _ (-y / r) y at hr_d
  change HasDerivAt _ (-(lam * y / (c * r)) * Real.besselI 1 z) y at hI0_d
  change HasDerivAt _ (-(lam * y / (c * r)) * Real.besselI 0 z +
    (y / r ^ 2) * Real.besselI 1 z) y at hI1_d
  have hC_d : HasDerivAt
      (fun v : ℝ ↦ -(lam ^ 2 * s * v) / (2 * c * Real.sqrt (c ^ 2 * s ^ 2 - v ^ 2) ^ 2))
      (-(lam ^ 2 * s) / (2 * c * r ^ 2) - (lam ^ 2 * s * y ^ 2) / (c * r ^ 4)) y := by
    have hnum : HasDerivAt (fun v : ℝ ↦ -(lam ^ 2 * s * v)) (-(lam ^ 2 * s)) y := by
      simpa using (hasDerivAt_id' y).const_mul (-(lam ^ 2 * s))
    have hden : HasDerivAt (fun v : ℝ ↦ 2 * c * Real.sqrt (c ^ 2 * s ^ 2 - v ^ 2) ^ 2)
        (-4 * c * y) y := by
      refine ((hr_d.pow 2).const_mul (2 * c)).congr_deriv ?_
      field_simp [hsq_pos.ne']
      ring
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    field_simp [hc.ne', hsq_pos.ne']
    rw [show s ^ 2 * c ^ 2 = c ^ 2 * s ^ 2 by ring,
      show Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2) = r from rfl]
    field_simp [hr_pos.ne']
    ring
  have hD_d : HasDerivAt
      (fun v : ℝ ↦ lam * s * v / Real.sqrt (c ^ 2 * s ^ 2 - v ^ 2) ^ 3 -
        lam ^ 2 * v / (2 * c ^ 2 * Real.sqrt (c ^ 2 * s ^ 2 - v ^ 2)))
      ((lam * s) / r ^ 3 + (3 * lam * s * y ^ 2) / r ^ 5 -
        (lam ^ 2) / (2 * c ^ 2 * r) - (lam ^ 2 * y ^ 2) / (2 * c ^ 2 * r ^ 3)) y := by
    have hnum1 : HasDerivAt (fun v : ℝ ↦ lam * s * v) (lam * s) y := by
      simpa using (hasDerivAt_id' y).const_mul (lam * s)
    have hden1 : HasDerivAt (fun v : ℝ ↦ Real.sqrt (c ^ 2 * s ^ 2 - v ^ 2) ^ 3)
        (-3 * y * r) y := by
      refine (hr_d.pow 3).congr_deriv ?_
      field_simp [hsq_pos.ne']
      ring
    have h1 := hnum1.div hden1 (by positivity)
    have hnum2 : HasDerivAt (fun v : ℝ ↦ lam ^ 2 * v) (lam ^ 2) y := by
      simpa using (hasDerivAt_id' y).const_mul (lam ^ 2)
    have hden2 : HasDerivAt (fun v : ℝ ↦ 2 * c ^ 2 * Real.sqrt (c ^ 2 * s ^ 2 - v ^ 2))
        (-2 * c ^ 2 * y / r) y := by
      refine (hr_d.const_mul (2 * c ^ 2)).congr_deriv ?_
      field_simp [hsq_pos.ne']
    have h2 := hnum2.div hden2 (by positivity)
    refine (h1.sub h2).congr_deriv ?_
    field_simp [hc.ne', hsq_pos.ne']
    rw [show s ^ 2 * c ^ 2 = c ^ 2 * s ^ 2 by ring,
      show Real.sqrt (c ^ 2 * s ^ 2 - y ^ 2) = r from rfl]
    field_simp [hr_pos.ne']
    ring
  have hall := ((hC_d.mul hI0_d).add (hD_d.mul hI1_d)).const_mul (Real.exp (-lam * s))
  refine ⟨_, hall, ?_⟩
  dsimp [r, z]
  field_simp [hc.ne', hsq_pos.ne']
  rw [show s ^ 2 * c ^ 2 = c ^ 2 * s ^ 2 by ring]
  field_simp [hc.ne', hsq_pos.ne']
  ring

/-- The interior density `f_{ac}(x, t)` of the Goldstein–Kac telegraph process satisfies the
classical second-order hyperbolic telegraph equation (Eq. 1, of `arXiv:2507.07525`)
on `0 < t` and `|x| < c * t`:
`∂_t^2 f_{ac}(x, t) + 2 λ ∂_t f_{ac}(x, t) - c^2 ∂_x^2 f_{ac}(x, t) = 0`. -/
theorem telegraphAcDensity_satisfies_telegraph_pde {c lam x t : ℝ} (hc : 0 < c)
    (hx : |x| < c * t) :
    deriv (deriv (fun s : ℝ ↦ telegraphAcDensity c lam x s)) t +
      2 * lam * deriv (fun s : ℝ ↦ telegraphAcDensity c lam x s) t -
      c ^ 2 * deriv (deriv (fun y : ℝ ↦ telegraphAcDensity c lam y t)) x = 0 := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp [telegraphAcDensity_def]
  · have ht_nhds : ∀ᶠ s in 𝓝 t, |x| < c * s :=
      (continuous_const.mul continuous_id').isOpen_preimage _ isOpen_Ioi |>.mem_nhds hx
    have hx_nhds : ∀ᶠ y in 𝓝 x, |y| < c * t :=
      (continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds hx
    have heq_t : (fun s : ℝ ↦ telegraphAcDensity c lam x s) =ᶠ[𝓝 t]
        fun s : ℝ ↦ telegraphSmoothExpr c lam x s :=
      ht_nhds.mono fun s hs ↦ @telegraphAcDensity_of_lt c lam x s hs
    have heq_dt : deriv (fun s : ℝ ↦ telegraphAcDensity c lam x s) =ᶠ[𝓝 t]
        fun s : ℝ ↦ telegraphDtExpr c lam x s := by
      refine ht_nhds.mono fun s hs ↦ ?_
      have hs_nhds : ∀ᶠ u in 𝓝 s, |x| < c * u :=
        (continuous_const.mul continuous_id').isOpen_preimage _ isOpen_Ioi |>.mem_nhds hs
      have hloc : (fun u : ℝ ↦ telegraphAcDensity c lam x u) =ᶠ[𝓝 s]
          fun u : ℝ ↦ telegraphSmoothExpr c lam x u :=
        hs_nhds.mono fun u hu ↦ @telegraphAcDensity_of_lt c lam x u hu
      rw [hloc.deriv_eq, (hasDerivAt_telegraphSmoothExpr_t hc hlam hs).deriv]
    have heq_dx : deriv (fun y : ℝ ↦ telegraphAcDensity c lam y t) =ᶠ[𝓝 x]
        fun y : ℝ ↦ telegraphDxExpr c lam y t := by
      refine hx_nhds.mono fun y hy ↦ ?_
      have hy_nhds : ∀ᶠ v in 𝓝 y, |v| < c * t :=
        (continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds hy
      have hloc : (fun v : ℝ ↦ telegraphAcDensity c lam v t) =ᶠ[𝓝 y]
          fun v : ℝ ↦ telegraphSmoothExpr c lam v t :=
        hy_nhds.mono fun v hv ↦ @telegraphAcDensity_of_lt c lam v t hv
      rw [hloc.deriv_eq, (hasDerivAt_telegraphSmoothExpr_x hc hlam hy).deriv]
    obtain ⟨ftt, hftt_d, hftt_eq⟩ := hasDerivAt_telegraphDtExpr_t hc hlam hx
    obtain ⟨fxx, hfxx_d, hfxx_eq⟩ := hasDerivAt_telegraphDxExpr_x hc hlam hx
    have hdt_val : deriv (fun s : ℝ ↦ telegraphAcDensity c lam x s) t = telegraphDtExpr c lam x t :=
      heq_dt.self_of_nhds
    have hdtt_val : deriv (deriv (fun s : ℝ ↦ telegraphAcDensity c lam x s)) t = ftt := by
      rw [heq_dt.deriv_eq, hftt_d.deriv]
    have hdxx_val : deriv (deriv (fun y : ℝ ↦ telegraphAcDensity c lam y t)) x = fxx := by
      rw [heq_dx.deriv_eq, hfxx_d.deriv]
    rw [hdtt_val, hdt_val, hdxx_val, hftt_eq, hfxx_eq]
    have hdisc : 0 < c ^ 2 * t ^ 2 - x ^ 2 := lightCone_discriminant_pos hx
    have hsq_pos : 0 < Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2) := Real.sqrt_pos.mpr hdisc
    have hr_sq_raw : Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2) ^ 2 = c ^ 2 * t ^ 2 - x ^ 2 :=
      Real.sq_sqrt hdisc.le
    dsimp only [telegraphDtExpr]
    generalize Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2) = r at hsq_pos hr_sq_raw ⊢
    rw [show x ^ 2 = c ^ 2 * t ^ 2 - r ^ 2 by linarith]
    field_simp [hc.ne', hsq_pos.ne']
    ring

/-! ### Coordinate projection of the planar random flight (`\label{3.1.9}` → `\label{4.2.6}`) -/

private lemma norm_sq_vec2 (x₁ x₂ : ℝ) : ‖!₂[x₁, x₂]‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma besselI_zero_eq_two_div_pi_integral (z : ℝ) :
    Real.besselI 0 z = (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.cosh (z * Real.cos θ) := by
  have h0 := Real.besselI_zero_eq_integral_cosh z
  have hcont : Continuous (fun θ : ℝ ↦ Real.cosh (z * Real.cos θ)) := by fun_prop
  have hsplit : ∫ θ in (0 : ℝ)..Real.pi, Real.cosh (z * Real.cos θ) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cosh (z * Real.cos θ)) +
        ∫ θ in (Real.pi / 2)..Real.pi, Real.cosh (z * Real.cos θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (Real.pi / 2))
      (hcont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  have hrefl : ∫ θ in (Real.pi / 2)..Real.pi, Real.cosh (z * Real.cos θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cosh (z * Real.cos θ) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ Real.cosh (z * Real.cos θ)) Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
    have hpi : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    have h0' : Real.pi - 0 = Real.pi := sub_zero Real.pi
    rw [hpi, h0'] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cos_pi_sub, mul_neg, Real.cosh_neg]
  rw [h0, hsplit, hrefl]
  ring

/-- Coordinate projection identity connecting the 2D planar random flight density `p_{ac}(x, t)`
(Eq. 5) to the 1D marginal density `g(x, t)` (Eq. 6): for `c > 0`
and `|x| < c * t`, adding the singular circumference arc density `e^{-λ t} / (π √(c^2 t^2 - x^2))`
to the vertical slice integral `∫ x₂ ∈ (-√(c^2 t^2 - x^2), √(c^2 t^2 - x^2)), p_{ac}((x, x₂), t)`
yields `g(x, t)`. -/
theorem planarMarginalDensity_eq_singular_add_integral {c lam x t : ℝ} (hc : 0 < c)
    (hx : |x| < c * t) :
    planarMarginalDensity c lam x t =
      Real.exp (-lam * t) / (Real.pi * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) +
        ∫ x₂ in Ioo (-Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) (Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)),
          planarFlightAcDensity c lam !₂[x, x₂] t := by
  have hdisc : 0 < c ^ 2 * t ^ 2 - x ^ 2 := lightCone_discriminant_pos hx
  set r := Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hdisc
  have hr_sq : r ^ 2 = c ^ 2 * t ^ 2 - x ^ 2 := Real.sq_sqrt hdisc.le
  set z := lam / c * r
  let φ : ℝ → ℝ := fun θ ↦ r * Real.sin θ
  let s : Set ℝ := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hs_meas : MeasurableSet s := measurableSet_Ioo
  have hφ_inj : InjOn φ s :=
    fun a ha b hb hab ↦
      (Real.strictMonoOn_sin.mono Ioo_subset_Icc_self).injOn ha hb (mul_left_cancel₀ hr_pos.ne' hab)
  have hφ_deriv : ∀ θ ∈ s, HasDerivWithinAt φ (r * Real.cos θ) s θ := fun θ _ ↦
    ((Real.hasDerivAt_sin θ).const_mul r).hasDerivWithinAt
  have hφ_image : φ '' s = Ioo (-r) r := by
    ext y
    simp only [mem_image, s, mem_Ioo, φ]
    constructor
    · rintro ⟨θ, ⟨hlo, hhi⟩, rfl⟩
      have hpi2 : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
      have hsin := Real.strictMonoOn_sin ⟨hlo.le, hhi.le⟩ (right_mem_Icc.mpr hpi2) hhi
      have hsin' := Real.strictMonoOn_sin (left_mem_Icc.mpr hpi2) ⟨hlo.le, hhi.le⟩ hlo
      rw [Real.sin_pi_div_two] at hsin
      rw [Real.sin_neg, Real.sin_pi_div_two] at hsin'
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hlo, hhi⟩
      have hdiv_gt : -1 < y / r := (lt_div_iff₀ hr_pos).mpr (by linarith)
      have hdiv_lt : y / r < 1 := (div_lt_iff₀ hr_pos).mpr (by linarith)
      refine ⟨Real.arcsin (y / r), ⟨?_, ?_⟩, ?_⟩
      · have hneg : -(Real.pi / 2) = Real.arcsin (-1) := by norm_num
        rw [hneg]
        exact Real.arcsin_lt_arcsin (by norm_num) hdiv_gt hdiv_lt.le
      · have hpos : Real.pi / 2 = Real.arcsin 1 := Real.arcsin_one.symm
        rw [hpos]
        exact Real.arcsin_lt_arcsin hdiv_gt.le hdiv_lt (by norm_num)
      · rw [Real.sin_arcsin hdiv_gt.le hdiv_lt.le]
        exact mul_div_cancel₀ y hr_pos.ne'
  have hcov := integral_image_eq_integral_abs_deriv_smul hs_meas hφ_deriv hφ_inj
    (fun x₂ : ℝ ↦ planarFlightAcDensity c lam !₂[x, x₂] t)
  rw [hφ_image] at hcov
  have hct_pos : 0 < c * t := lt_of_le_of_lt (abs_nonneg x) hx
  have hint_s : ∫ θ in s, |r * Real.cos θ| • planarFlightAcDensity c lam !₂[x, φ θ] t =
      (lam * Real.exp (-lam * t) / (2 * Real.pi * c)) *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (z * Real.cos θ) := by
    have hcongr : EqOn
        (fun θ : ℝ ↦ |r * Real.cos θ| • planarFlightAcDensity c lam !₂[x, φ θ] t)
        (fun θ : ℝ ↦ (lam * Real.exp (-lam * t) / (2 * Real.pi * c)) * Real.exp (z * Real.cos θ))
        s := by
      intro θ hθ
      dsimp only
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
      have hrcos_pos : 0 < r * Real.cos θ := mul_pos hr_pos hcos_pos
      have hdisc2 : c ^ 2 * t ^ 2 - ‖!₂[x, φ θ]‖ ^ 2 = (r * Real.cos θ) ^ 2 := by
        rw [norm_sq_vec2]
        dsimp [φ]
        have hsc := Real.sin_sq_add_cos_sq θ
        linear_combination hr_sq.symm - r ^ 2 * hsc
      have hsqrt2 : Real.sqrt (c ^ 2 * t ^ 2 - ‖!₂[x, φ θ]‖ ^ 2) = r * Real.cos θ := by
        rw [hdisc2, Real.sqrt_sq hrcos_pos.le]
      have hlt2 : ‖!₂[x, φ θ]‖ < c * t := by
        have hsq_lt : ‖!₂[x, φ θ]‖ ^ 2 < (c * t) ^ 2 := by
          have : 0 < (r * Real.cos θ) ^ 2 := sq_pos_of_pos hrcos_pos
          linarith
        nlinarith [norm_nonneg (!₂[x, φ θ])]
      rw [smul_eq_mul, abs_of_pos hrcos_pos, planarFlightAcDensity_of_lt hlt2, hsqrt2]
      dsimp [z]
      rw [Real.exp_add]
      field_simp [hc.ne', Real.pi_ne_zero, hr_pos.ne', hcos_pos.ne']
    rw [setIntegral_congr_fun hs_meas hcongr]
    dsimp only [s]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2),
      intervalIntegral.integral_const_mul]
  have hsym : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (z * Real.cos θ) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (z * Real.cos θ) := by
    have hcont : Continuous (fun θ : ℝ ↦ Real.exp (z * Real.cos θ)) := by fun_prop
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-(Real.pi / 2)) 0)
      (hcont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))).symm
    have hneg : ∫ θ in (-(Real.pi / 2))..(0 : ℝ), Real.exp (z * Real.cos θ) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (z * Real.cos θ) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun θ : ℝ ↦ Real.exp (z * Real.cos θ)) (a := (0 : ℝ)) (b := Real.pi / 2)
      simp only [neg_zero, Real.cos_neg] at hcomp
      exact hcomp.symm
    rw [hsplit, hneg, two_mul]
  have hexp_split : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (z * Real.cos θ) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cosh (z * Real.cos θ)) +
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sinh (z * Real.cos θ) := by
    rw [← intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 (Real.pi / 2))]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cosh_add_sinh]
  rw [planarMarginalDensity_of_lt hx, hcov, hint_s, hsym, hexp_split,
    besselI_zero_eq_two_div_pi_integral z, Real.modStruveL_zero_eq_intervalIntegral z]
  dsimp [r, z]
  field_simp [hc.ne', Real.pi_ne_zero]

/-! ### Uniform exponential bounds (`\label{UnEst}`, Eq. 11) and Neumann–Bessel series -/

/-- Uniform non-strict exponential estimate (corrected Eq. 11, of
`arXiv:2507.07525`): for `c > 0`, `λ ≥ 0`, `t > 0`, and `|x| < c * t`,
`exp(-λ t + λ t √(1 - x^2 / (c^2 t^2))) ≤ 1`. -/
theorem exp_neg_add_sqrt_one_sub_le_one {c lam x t : ℝ} (hc : 0 < c) (hlam : 0 ≤ lam)
    (ht : 0 < t) (hx : |x| < c * t) :
    Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have hdisc : 0 < c ^ 2 * t ^ 2 - x ^ 2 := lightCone_discriminant_pos hx
  have hct_sq : 0 < c ^ 2 * t ^ 2 := by positivity
  have hrad_le : 1 - x ^ 2 / (c ^ 2 * t ^ 2) ≤ 1 := by
    have : 0 ≤ x ^ 2 / (c ^ 2 * t ^ 2) := by positivity
    linarith
  have hsqrt_le : Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)) ≤ 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hrad_le
  have hlt : 0 ≤ lam * t := mul_nonneg hlam ht.le
  nlinarith

/-- Strict inequality `< 1` in Eq. 11 holds for every `x ∈ (-c * t, c * t)`
with `x ≠ 0` when `c > 0`, `λ > 0`, and `t > 0`. -/
theorem exp_neg_add_sqrt_one_sub_lt_one_of_ne_zero {c lam x t : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (ht : 0 < t) (hx : |x| < c * t) (hx0 : x ≠ 0) :
    Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) < 1 := by
  rw [Real.exp_lt_one_iff]
  have hdisc : 0 < c ^ 2 * t ^ 2 - x ^ 2 := lightCone_discriminant_pos hx
  have hct_sq : 0 < c ^ 2 * t ^ 2 := by positivity
  have hrad_nn : 0 ≤ 1 - x ^ 2 / (c ^ 2 * t ^ 2) := by
    rw [sub_nonneg, div_le_one hct_sq]
    linarith
  have hrad_lt : 1 - x ^ 2 / (c ^ 2 * t ^ 2) < 1 := by
    have : 0 < x ^ 2 / (c ^ 2 * t ^ 2) := div_pos (sq_pos_of_ne_zero hx0) hct_sq
    linarith
  have hsqrt_lt : Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)) < 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hrad_nn hrad_lt
  have hlt : 0 < lam * t := mul_pos hlam ht
  nlinarith

/-- Asymptotic rate `exp(-λ t + λ t √(1 - x^2 / (c^2 t^2))) - 1 = O(t⁻¹)` as `t → ∞` at any
fixed `x ∈ ℝ` (`c > 0`, `λ ≥ 0`). -/
theorem exp_neg_add_sqrt_one_sub_sub_one_isBigO {c lam : ℝ} (hc : 0 < c) (hlam : 0 ≤ lam)
    (x : ℝ) :
    (fun t : ℝ ↦ Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) - 1)
      =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
  rw [isBigO_iff]
  refine ⟨lam * x ^ 2 / c ^ 2 + 1, ?_⟩
  have hev : ∀ᶠ t : ℝ in atTop, max 1 (|x| / c + 1) ≤ t := eventually_ge_atTop _
  filter_upwards [hev] with t ht
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hx_lt : |x| < c * t := by
    have h1 : |x| / c + 1 ≤ t := (le_max_right _ _).trans ht
    rw [div_add_one hc.ne', div_le_iff₀ hc] at h1
    linarith
  have hdisc : 0 < c ^ 2 * t ^ 2 - x ^ 2 := lightCone_discriminant_pos hx_lt
  have hct_sq : 0 < c ^ 2 * t ^ 2 := by positivity
  set s := Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self 1 (by positivity))
  have hs_sq : s ^ 2 = 1 - x ^ 2 / (c ^ 2 * t ^ 2) := by
    dsimp [s]
    exact Real.sq_sqrt (by rw [sub_nonneg, div_le_one hct_sq]; linarith)
  set y := -lam * t + lam * t * s
  have hy_nonpos : y ≤ 0 := by
    have : 0 ≤ lam * t := mul_nonneg hlam ht_pos.le
    dsimp [y]
    nlinarith
  have hexp_ge : 1 + y ≤ Real.exp y := by
    simpa [add_comm] using Real.add_one_le_exp y
  have hexp_le : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy_nonpos
  have habs_exp : |Real.exp y - 1| ≤ -y := by
    rw [abs_of_nonpos (sub_nonpos.mpr hexp_le)]
    linarith
  have hy_eq : -y = lam * x ^ 2 / (c ^ 2 * t * (s + 1)) := by
    have hs1 : s + 1 ≠ 0 := by linarith
    have hdiff : 1 - s ^ 2 = x ^ 2 / (c ^ 2 * t ^ 2) := by linarith
    dsimp [y]
    have hmul : (-(-lam * t + lam * t * s)) * (c ^ 2 * t * (s + 1)) = lam * x ^ 2 := by
      have : (-(-lam * t + lam * t * s)) * (c ^ 2 * t * (s + 1)) =
          lam * c ^ 2 * t ^ 2 * (1 - s ^ 2) := by ring
      rw [this, hdiff]
      field_simp [hc.ne', ht_pos.ne']
    exact (eq_div_iff (by positivity)).mpr hmul
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg_one, abs_of_pos (inv_pos.mpr ht_pos)]
  calc |Real.exp y - 1|
      ≤ -y := habs_exp
    _ = (lam * x ^ 2 / (c ^ 2 * (s + 1))) * t⁻¹ := by
        rw [hy_eq]
        field_simp [hc.ne', ht_pos.ne', show s + 1 ≠ 0 by linarith]
    _ ≤ (lam * x ^ 2 / c ^ 2) * t⁻¹ := by
        have h1 : 1 ≤ s + 1 := by linarith
        have hnum_nn : 0 ≤ lam * x ^ 2 := by positivity
        gcongr
        nlinarith [sq_pos_of_pos hc]
    _ ≤ (lam * x ^ 2 / c ^ 2 + 1) * t⁻¹ := by
        have : 0 < t⁻¹ := inv_pos.mpr ht_pos
        linarith

/-- Neumann–Bessel series representation of `L_0(z)` (Eq. 12, of
`arXiv:2507.07525`). -/
theorem modStruveL_zero_eq_tsum_besselI_odd (z : ℝ) :
    Real.modStruveL 0 z =
      ∑' k : ℕ, (4 / Real.pi) * ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
        Real.besselI (2 * k + 1) z :=
  (Real.hasSum_besselI_odd_modStruveL_zero z).tsum_eq.symm

private lemma eventually_large_t_lightCone_bounds {c : ℝ} (hc : 0 < c) (x : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      1 ≤ t ∧ 0 < t ∧ 2 * |x| ≤ c * t ∧ x ^ 2 / (c ^ 2 * t ^ 2) ≤ 1 / 4 ∧
        c * t / 2 ≤ Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2) := by
  filter_upwards [eventually_ge_atTop (max 1 (2 * |x| / c + 1))] with t ht
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hct2_pos : 0 < c * t / 2 := by positivity
  have h2x : 2 * |x| ≤ c * t := by
    have h1 : 2 * |x| / c + 1 ≤ t := (le_max_right _ _).trans ht
    rw [div_add_one hc.ne', div_le_iff₀ hc] at h1
    linarith
  have hx_sq : x ^ 2 ≤ (c * t / 2) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hct2_pos]; linarith)
  have hct_sq : 0 < c ^ 2 * t ^ 2 := by positivity
  have hu_le : x ^ 2 / (c ^ 2 * t ^ 2) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hct_sq (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have hdisc_lb : (c * t / 2) ^ 2 ≤ c ^ 2 * t ^ 2 - x ^ 2 := by nlinarith
  have hsqrt_lb : c * t / 2 ≤ Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2) := by
    rw [← Real.sqrt_sq hct2_pos.le]
    exact Real.sqrt_le_sqrt hdisc_lb
  exact ⟨ht1, ht_pos, h2x, hu_le, hsqrt_lb⟩

/-- Decay bound for the singular boundary-arc term in `Q(x, t)` (Eq. 13,
of `arXiv:2507.07525`): `e^{-λ t} / (π √(c^2 t^2 - x^2)) = O(t⁻¹)` as `t → ∞`. -/
theorem marginalSingularArc_isBigO {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) :
    (fun t : ℝ ↦ Real.exp (-lam * t) / (Real.pi * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)))
      =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
  rw [isBigO_iff]
  refine ⟨2 / (Real.pi * c), ?_⟩
  filter_upwards [eventually_large_t_lightCone_bounds hc x] with t ⟨_, ht_pos, _, _, hsqrt_lb⟩
  have hct2_pos : 0 < c * t / 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2) := lt_of_lt_of_le hct2_pos hsqrt_lb
  have hexp_le : Real.exp (-lam * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg_one,
    abs_of_pos (by positivity), abs_of_pos (inv_pos.mpr ht_pos)]
  calc Real.exp (-lam * t) / (Real.pi * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2))
      ≤ 1 / (Real.pi * (c * t / 2)) := by gcongr
    _ = (2 / (Real.pi * c)) * t⁻¹ := by field_simp [Real.pi_ne_zero, hc.ne', ht_pos.ne']

/-! ### Theorem 1 and Theorem 2 (Section 3, Eqs. 14–16) -/

private lemma rpow_isBigO_rpow_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun t : ℝ ↦ t ^ a) =O[atTop] fun t : ℝ ↦ t ^ b := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ht_pos _), abs_of_pos (Real.rpow_pos_of_pos ht_pos _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le ht hab

private lemma rpow_neg_half_factor_sub_one_isBigO {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (fun t : ℝ ↦ (1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(1 / 2 : ℝ)) - 1)
      =O[atTop] fun t : ℝ ↦ t ^ (-2 : ℝ) := by
  rw [isBigO_iff]
  refine ⟨4 * x ^ 2 / c ^ 2 + 1, ?_⟩
  filter_upwards [eventually_large_t_lightCone_bounds hc x] with t ⟨_, ht_pos, _, hu_le, _⟩
  set u := x ^ 2 / (c ^ 2 * t ^ 2)
  have hu_nn : 0 ≤ u := by positivity
  have h1u_pos : 0 < 1 - u := by linarith
  set s := Real.sqrt (1 - u)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1u_pos
  have hs_ge : 1 / 2 ≤ s := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_le : s ≤ 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_sq : s ^ 2 = 1 - u := Real.sq_sqrt h1u_pos.le
  have hrpow_eq : (1 - u) ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
    rw [Real.rpow_neg h1u_pos.le, ← Real.sqrt_eq_rpow]
  have hdiff_nn : 0 ≤ s⁻¹ - 1 := by
    rw [sub_nonneg, one_le_inv₀ hs_pos]
    exact hs_le
  rw [hrpow_eq, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.rpow_neg ht_pos.le, Real.rpow_two, abs_of_pos (by positivity : 0 < (t ^ 2)⁻¹),
    abs_of_nonneg hdiff_nn]
  have halg : s⁻¹ - 1 = u / (s * (s + 1)) := by
    have h1 : (1 - s) * (s + 1) = u := by linarith
    have hs1 : s + 1 ≠ 0 := by linarith
    field_simp [hs_pos.ne', hs1]
    linarith
  calc s⁻¹ - 1
      = (x ^ 2 / (c ^ 2 * s * (s + 1))) * (t ^ 2)⁻¹ := by
        rw [halg]
        dsimp [u]
        field_simp [hc.ne', ht_pos.ne', hs_pos.ne', show s + 1 ≠ 0 by linarith]
    _ ≤ (4 * x ^ 2 / c ^ 2) * (t ^ 2)⁻¹ := by
        have hden : c ^ 2 / 4 ≤ c ^ 2 * s * (s + 1) := by
          have : 0 < c ^ 2 := sq_pos_of_pos hc
          nlinarith
        have hnum_nn : 0 ≤ x ^ 2 := sq_nonneg x
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc x ^ 2 / (c ^ 2 * s * (s + 1))
              ≤ x ^ 2 / (c ^ 2 / 4) := div_le_div_of_nonneg_left hnum_nn (by positivity) hden
            _ = 4 * x ^ 2 / c ^ 2 := by ring
    _ ≤ (4 * x ^ 2 / c ^ 2 + 1) * (t ^ 2)⁻¹ := by
        have : 0 < (t ^ 2)⁻¹ := by positivity
        linarith

private lemma rpow_neg_three_quarters_factor_sub_one_isBigO {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (fun t : ℝ ↦ (1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(3 / 4 : ℝ)) - 1)
      =O[atTop] fun t : ℝ ↦ t ^ (-2 : ℝ) := by
  rw [isBigO_iff]
  refine ⟨8 * x ^ 2 / c ^ 2 + 1, ?_⟩
  filter_upwards [eventually_large_t_lightCone_bounds hc x] with t ⟨_, ht_pos, _, hu_le, _⟩
  set u := x ^ 2 / (c ^ 2 * t ^ 2)
  have hu_nn : 0 ≤ u := by positivity
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_le : 1 - u ≤ 1 := by linarith
  have hrpow_ge : 1 ≤ (1 - u) ^ (-(3 / 4 : ℝ)) := by
    rw [Real.rpow_neg h1u_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos h1u_pos _)]
    exact Real.rpow_le_one h1u_pos.le h1u_le (by norm_num)
  have hrpow_le_inv : (1 - u) ^ (-(3 / 4 : ℝ)) ≤ (1 - u)⁻¹ := by
    rw [Real.rpow_neg h1u_pos.le]
    refine inv_anti₀ h1u_pos ?_
    calc 1 - u = (1 - u) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 - u) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h1u_pos h1u_le (by norm_num)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    Real.rpow_neg ht_pos.le, Real.rpow_two, abs_of_pos (by positivity : 0 < (t ^ 2)⁻¹),
    abs_of_nonneg (sub_nonneg.mpr hrpow_ge)]
  calc (1 - u) ^ (-(3 / 4 : ℝ)) - 1
      ≤ (1 - u)⁻¹ - 1 := by linarith
    _ = u / (1 - u) := by field_simp [h1u_pos.ne']; ring
    _ ≤ (4 / 3) * u := by
        rw [div_le_iff₀ h1u_pos]
        nlinarith
    _ = (4 * x ^ 2 / (3 * c ^ 2)) * (t ^ 2)⁻¹ := by dsimp [u]; ring
    _ ≤ (8 * x ^ 2 / c ^ 2 + 1) * (t ^ 2)⁻¹ := by
        have hnn : 0 ≤ x ^ 2 / c ^ 2 := by positivity
        have hle : 4 * x ^ 2 / (3 * c ^ 2) ≤ 8 * x ^ 2 / c ^ 2 + 1 := by
          have h1' : 4 * x ^ 2 / (3 * c ^ 2) = (4 / 3) * (x ^ 2 / c ^ 2) := by ring
          have h2' : 8 * x ^ 2 / c ^ 2 = 8 * (x ^ 2 / c ^ 2) := by ring
          linarith
        exact mul_le_mul_of_nonneg_right hle (by positivity)

private lemma leading_prefactor_sub_isBigO {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) :
    (fun t : ℝ ↦
      (1 / (2 * c)) * Real.sqrt (lam / (2 * Real.pi * t)) *
        ((1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(3 / 4 : ℝ)) *
          Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) - 1))
      =O[atTop] fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) := by
  have h1 := rpow_neg_three_quarters_factor_sub_one_isBigO hc x
  have h2 := exp_neg_add_sqrt_one_sub_sub_one_isBigO hc hlam.le x
  have h3 : (fun t : ℝ ↦ (1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(3 / 4 : ℝ)) *
        Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) - 1)
      =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
    have hsplit : ∀ t : ℝ,
        (1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(3 / 4 : ℝ)) *
          Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) - 1 =
        ((1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(3 / 4 : ℝ)) - 1) *
          Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) +
          (Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) - 1) := by
      intro t; ring
    simp_rw [hsplit]
    have h1_t1 : (fun t : ℝ ↦ (1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(3 / 4 : ℝ)) - 1)
        =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) :=
      h1.trans (rpow_isBigO_rpow_of_le (by norm_num : (-2 : ℝ) ≤ -1))
    have hexp_bdd : (fun t : ℝ ↦
        Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))))
        =O[atTop] (1 : ℝ → ℝ) := by
      rw [isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop (max 1 (|x| / c + 1))] with t ht
      have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
      have ht_pos : 0 < t := zero_lt_one.trans_le ht1
      have hx_lt : |x| < c * t := by
        have h1' : |x| / c + 1 ≤ t := (le_max_right _ _).trans ht
        rw [div_add_one hc.ne', div_le_iff₀ hc] at h1'
        linarith
      rw [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_neg_add_sqrt_one_sub_le_one hc hlam.le ht_pos hx_lt
    have hprod1 : (fun t : ℝ ↦
        ((1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(3 / 4 : ℝ)) - 1) *
          Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))))
        =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) :=
      (h1_t1.mul hexp_bdd).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)
    exact hprod1.add h2
  have hlead : (fun t : ℝ ↦ (1 / (2 * c)) * Real.sqrt (lam / (2 * Real.pi * t)))
      =O[atTop] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) := by
    rw [isBigO_iff]
    refine ⟨(1 / (2 * c)) * Real.sqrt (lam / (2 * Real.pi)), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity), abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
    have hsq : Real.sqrt (lam / (2 * Real.pi * t)) =
        Real.sqrt (lam / (2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) := by
      have : lam / (2 * Real.pi * t) = (lam / (2 * Real.pi)) * t⁻¹ := by ring
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_eq_rpow t,
        Real.rpow_neg ht_pos.le]
    rw [hsq]
    ring_nf
    exact le_rfl
  refine (hlead.mul h3).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← Real.rpow_add ht]
  norm_num

/-- **Theorem 1, first part** (Eq. 14, of `arXiv:2507.07525`):
for any fixed `x ∈ ℝ` (`c > 0`, `λ > 0`), as `t → ∞`,
`R(x, t) = (1 / (2 c)) √(λ / (2 π t)) + O(t^{-3/2})`. -/
theorem theorem_1_telegraphRemainder {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) :
    (fun t : ℝ ↦ telegraphRemainder c lam x t -
      (1 / (2 * c)) * Real.sqrt (lam / (2 * Real.pi * t)))
      =O[atTop] fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hI₁⟩ := Real.exists_abs_besselI_sub_leading_le_large 1
  have hmain : (fun t : ℝ ↦ telegraphRemainder c lam x t -
      (1 / (2 * c)) * Real.sqrt (lam / (2 * Real.pi * t)) *
        ((1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(3 / 4 : ℝ)) *
          Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)))))
      =O[atTop] fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) := by
    rw [isBigO_iff]
    refine ⟨(lam / c) * C₁ * (lam / 2) ^ (-(3 / 2 : ℝ)) + 1, ?_⟩
    have hT : ∃ T : ℝ, 1 ≤ T ∧ 2 * |x| / c + 1 ≤ T ∧ 2 / lam ≤ T :=
      ⟨max 1 (max (2 * |x| / c + 1) (2 / lam)),
        le_max_left _ _,
        (le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
    obtain ⟨T, hT1, hTx, hTz⟩ := hT
    filter_upwards [eventually_ge_atTop T] with t ht
    have ht1 : 1 ≤ t := hT1.trans ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hct2_pos : 0 < c * t / 2 := by positivity
    have h2x : 2 * |x| ≤ c * t := by
      have h1 : 2 * |x| / c + 1 ≤ t := hTx.trans ht
      rw [div_add_one hc.ne', div_le_iff₀ hc] at h1
      linarith
    have hx_lt : |x| < c * t := by linarith [abs_nonneg x]
    have hdisc_pos : 0 < c ^ 2 * t ^ 2 - x ^ 2 := lightCone_discriminant_pos hx_lt
    have hdisc_lb : (c * t / 2) ^ 2 ≤ c ^ 2 * t ^ 2 - x ^ 2 := by
      have hx_sq : x ^ 2 ≤ (c * t / 2) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hct2_pos]; linarith)
      nlinarith
    have hsqrt_lb : c * t / 2 ≤ Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2) := by
      rw [← Real.sqrt_sq hct2_pos.le]
      exact Real.sqrt_le_sqrt hdisc_lb
    have hsqrt_pos : 0 < Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2) := Real.sqrt_pos.mpr hdisc_pos
    set r := Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)
    set z := lam / c * r
    have hz1 : 1 ≤ z := by
      have h1 : 2 / lam ≤ t := hTz.trans ht
      rw [div_le_iff₀ hlam] at h1
      have h2 : c ≤ lam * (c * t / 2) := by
        calc c = 2 * (c / 2) := by ring
          _ ≤ (t * lam) * (c / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = lam * (c * t / 2) := by ring
      have h3 : lam * (c * t / 2) ≤ lam * r := mul_le_mul_of_nonneg_left hsqrt_lb hlam.le
      dsimp [z]
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    have hz_pos : 0 < z := zero_lt_one.trans_le hz1
    have hct_sq : 0 < c ^ 2 * t ^ 2 := by positivity
    have h1u_pos : 0 < 1 - x ^ 2 / (c ^ 2 * t ^ 2) := by
      rw [sub_pos, div_lt_one hct_sq]
      linarith
    have hr_eq : r = c * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)) := by
      have : c ^ 2 * t ^ 2 - x ^ 2 = (c * t) ^ 2 * (1 - x ^ 2 / (c ^ 2 * t ^ 2)) := by
        field_simp [hc.ne', ht_pos.ne']
      dsimp [r]
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hlead_eq :
        (lam * t / 2) * (Real.exp (-lam * t) / r) *
          ((2 * Real.pi * z) ^ (-(1 / 2 : ℝ)) * Real.exp z) =
        (1 / (2 * c)) * Real.sqrt (lam / (2 * Real.pi * t)) *
          ((1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(3 / 4 : ℝ)) *
            Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)))) := by
      have hs_pos : 0 < Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)) := Real.sqrt_pos.mpr h1u_pos
      have hz_eq : z = lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)) := by
        dsimp [z]; rw [hr_eq]; field_simp [hc.ne']
      have hexp_eq : Real.exp (-lam * t) * Real.exp z =
          Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) := by
        rw [← Real.exp_add, hz_eq]
      have hrpow_s : (1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(3 / 4 : ℝ)) =
          (Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)))⁻¹ *
            (Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow (1 - x ^ 2 / (c ^ 2 * t ^ 2)),
          ← Real.rpow_neg h1u_pos.le, ← Real.rpow_mul h1u_pos.le, ← Real.rpow_add h1u_pos]
        congr 1
        norm_num
      have hrpow_z : (2 * Real.pi * z) ^ (-(1 / 2 : ℝ)) =
          (2 * Real.pi * (lam * t)) ^ (-(1 / 2 : ℝ)) *
            (Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) ^ (-(1 / 2 : ℝ)) := by
        rw [hz_eq, ← mul_assoc, Real.mul_rpow (by positivity) hs_pos.le]
      have hsq_lt : Real.sqrt (lam / (2 * Real.pi * t)) =
          lam * (2 * Real.pi * (lam * t)) ^ (-(1 / 2 : ℝ)) := by
        have hpos : 0 < 2 * Real.pi * (lam * t) := by positivity
        rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
        conv_lhs => rw [show lam / (2 * Real.pi * t) = lam ^ 2 * (2 * Real.pi * (lam * t))⁻¹ by
          field_simp [hlam.ne', Real.pi_ne_zero, ht_pos.ne']]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]
      calc (lam * t / 2) * (Real.exp (-lam * t) / r) *
            ((2 * Real.pi * z) ^ (-(1 / 2 : ℝ)) * Real.exp z)
          = (lam * t / (2 * r)) * (2 * Real.pi * z) ^ (-(1 / 2 : ℝ)) *
              (Real.exp (-lam * t) * Real.exp z) := by ring
        _ = (1 / (2 * c)) * (lam * (2 * Real.pi * (lam * t)) ^ (-(1 / 2 : ℝ))) *
              ((Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)))⁻¹ *
                (Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) ^ (-(1 / 2 : ℝ)) *
                Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)))) := by
              rw [hr_eq, hrpow_z, hexp_eq]
              field_simp [hc.ne', ht_pos.ne', hs_pos.ne']
        _ = (1 / (2 * c)) * Real.sqrt (lam / (2 * Real.pi * t)) *
              ((1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(3 / 4 : ℝ)) *
                Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)))) := by
              rw [← hsq_lt, ← hrpow_s]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht_pos _), ← hlead_eq,
      telegraphRemainder_def, ← mul_sub, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < lam * t / 2),
      abs_of_pos (by positivity : 0 < Real.exp (-lam * t) / r)]
    have hz_lb : (lam / 2) * t ≤ z := by
      have hlr : lam * (c * t / 2) ≤ lam * r := mul_le_mul_of_nonneg_left hsqrt_lb hlam.le
      refine le_of_mul_le_mul_right ?_ hc
      have hlhs : (lam / 2) * t * c = lam * (c * t / 2) := by ring
      have hrhs : z * c = lam * r := by dsimp [z]; field_simp [hc.ne']
      linarith
    have hzr_le : z ^ (-(3 / 2 : ℝ)) ≤ ((lam / 2) * t) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hz_lb (by norm_num)
    have hexp_le1 : Real.exp (-lam * t) * Real.exp z ≤ 1 := by
      rw [← Real.exp_add]
      have hz_eq : -lam * t + z = -lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)) := by
        dsimp [z]; rw [hr_eq]; field_simp [hc.ne']
      rw [hz_eq]
      exact exp_neg_add_sqrt_one_sub_le_one hc hlam.le ht_pos hx_lt
    calc (lam * t / 2) * (Real.exp (-lam * t) / r) *
          |Real.besselI 1 z - (2 * Real.pi * z) ^ (-(1 / 2 : ℝ)) * Real.exp z|
        ≤ (lam * t / 2) * (Real.exp (-lam * t) / r) * (C₁ * z ^ (-(3 / 2 : ℝ)) * Real.exp z) := by
          gcongr
          exact hI₁ z hz1
      _ = (lam * t / (2 * r)) * C₁ * z ^ (-(3 / 2 : ℝ)) * (Real.exp (-lam * t) * Real.exp z) := by
          ring
      _ ≤ (lam * t / (2 * (c * t / 2))) * C₁ * (((lam / 2) * t) ^ (-(3 / 2 : ℝ))) * 1 := by
          gcongr
      _ = ((lam / c) * C₁ * (lam / 2) ^ (-(3 / 2 : ℝ))) * t ^ (-(3 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) ht_pos.le]
          field_simp [hc.ne', ht_pos.ne']
      _ ≤ ((lam / c) * C₁ * (lam / 2) ^ (-(3 / 2 : ℝ)) + 1) *
            t ^ (-(3 / 2 : ℝ)) := by
          have : 0 < t ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos ht_pos _
          linarith
  have hcomb := hmain.add (leading_prefactor_sub_isBigO hc hlam x)
  refine hcomb.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun t ↦ ?_
  ring

/-- **Theorem 1, second part** (Eq. 15, of `arXiv:2507.07525`):
for any fixed `x ∈ ℝ` (`c > 0`, `λ > 0`), as `t → ∞`,
`Q(x, t) = (1 / (2 c)) √(λ / (2 π t)) + O(t⁻¹)`. -/
theorem theorem_1_marginalRemainder {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) :
    (fun t : ℝ ↦ marginalRemainder c lam x t -
      (1 / (2 * c)) * Real.sqrt (lam / (2 * Real.pi * t)))
      =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
  obtain ⟨C₀, hC₀, hL₀⟩ := Real.exists_abs_modStruveL_zero_sub_leading_le_large
  have hstruve : (fun t : ℝ ↦
      (lam * Real.exp (-lam * t) / (2 * c)) *
        Real.modStruveL 0 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) -
      (1 / (2 * c)) * Real.sqrt (lam / (2 * Real.pi * t)) *
        ((1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(1 / 4 : ℝ)) *
          Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)))))
      =O[atTop] fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) := by
    rw [isBigO_iff]
    refine ⟨(lam / (2 * c)) * C₀ * (lam / 2) ^ (-(3 / 2 : ℝ)) + 1, ?_⟩
    have hT : ∃ T : ℝ, 1 ≤ T ∧ 2 * |x| / c + 1 ≤ T ∧ 2 / lam ≤ T :=
      ⟨max 1 (max (2 * |x| / c + 1) (2 / lam)),
        le_max_left _ _,
        (le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
    obtain ⟨T, hT1, hTx, hTz⟩ := hT
    filter_upwards [eventually_ge_atTop T] with t ht
    have ht1 : 1 ≤ t := hT1.trans ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hct2_pos : 0 < c * t / 2 := by positivity
    have h2x : 2 * |x| ≤ c * t := by
      have h1 : 2 * |x| / c + 1 ≤ t := hTx.trans ht
      rw [div_add_one hc.ne', div_le_iff₀ hc] at h1
      linarith
    have hx_lt : |x| < c * t := by linarith [abs_nonneg x]
    have hdisc_pos : 0 < c ^ 2 * t ^ 2 - x ^ 2 := lightCone_discriminant_pos hx_lt
    have hdisc_lb : (c * t / 2) ^ 2 ≤ c ^ 2 * t ^ 2 - x ^ 2 := by
      have hx_sq : x ^ 2 ≤ (c * t / 2) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hct2_pos]; linarith)
      nlinarith
    have hsqrt_lb : c * t / 2 ≤ Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2) := by
      rw [← Real.sqrt_sq hct2_pos.le]
      exact Real.sqrt_le_sqrt hdisc_lb
    have hsqrt_pos : 0 < Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2) := Real.sqrt_pos.mpr hdisc_pos
    set r := Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)
    set z := lam / c * r
    have hz1 : 1 ≤ z := by
      have h1 : 2 / lam ≤ t := hTz.trans ht
      rw [div_le_iff₀ hlam] at h1
      have h2 : c ≤ lam * (c * t / 2) := by
        calc c = 2 * (c / 2) := by ring
          _ ≤ (t * lam) * (c / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = lam * (c * t / 2) := by ring
      have h3 : lam * (c * t / 2) ≤ lam * r := mul_le_mul_of_nonneg_left hsqrt_lb hlam.le
      dsimp [z]
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    have hct_sq : 0 < c ^ 2 * t ^ 2 := by positivity
    have h1u_pos : 0 < 1 - x ^ 2 / (c ^ 2 * t ^ 2) := by
      rw [sub_pos, div_lt_one hct_sq]
      linarith
    have hr_eq : r = c * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)) := by
      have : c ^ 2 * t ^ 2 - x ^ 2 = (c * t) ^ 2 * (1 - x ^ 2 / (c ^ 2 * t ^ 2)) := by
        field_simp [hc.ne', ht_pos.ne']
      dsimp [r]
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hlead_eq :
        (lam * Real.exp (-lam * t) / (2 * c)) *
          ((2 * Real.pi * z) ^ (-(1 / 2 : ℝ)) * Real.exp z) =
        (1 / (2 * c)) * Real.sqrt (lam / (2 * Real.pi * t)) *
          ((1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(1 / 4 : ℝ)) *
            Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)))) := by
      have hs_pos : 0 < Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)) := Real.sqrt_pos.mpr h1u_pos
      have hz_eq : z = lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)) := by
        dsimp [z]; rw [hr_eq]; field_simp [hc.ne']
      have hexp_eq : Real.exp (-lam * t) * Real.exp z =
          Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) := by
        rw [← Real.exp_add, hz_eq]
      have hrpow_s : (1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(1 / 4 : ℝ)) =
          (Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow (1 - x ^ 2 / (c ^ 2 * t ^ 2)), ← Real.rpow_mul h1u_pos.le]
        congr 1
        norm_num
      have hrpow_z : (2 * Real.pi * z) ^ (-(1 / 2 : ℝ)) =
          (2 * Real.pi * (lam * t)) ^ (-(1 / 2 : ℝ)) *
            (Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) ^ (-(1 / 2 : ℝ)) := by
        rw [hz_eq, ← mul_assoc, Real.mul_rpow (by positivity) hs_pos.le]
      have hsq_lt : Real.sqrt (lam / (2 * Real.pi * t)) =
          lam * (2 * Real.pi * (lam * t)) ^ (-(1 / 2 : ℝ)) := by
        have hpos : 0 < 2 * Real.pi * (lam * t) := by positivity
        rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
        conv_lhs => rw [show lam / (2 * Real.pi * t) = lam ^ 2 * (2 * Real.pi * (lam * t))⁻¹ by
          field_simp [hlam.ne', Real.pi_ne_zero, ht_pos.ne']]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]
      calc (lam * Real.exp (-lam * t) / (2 * c)) *
            ((2 * Real.pi * z) ^ (-(1 / 2 : ℝ)) * Real.exp z)
          = (1 / (2 * c)) * (lam * (2 * Real.pi * (lam * t)) ^ (-(1 / 2 : ℝ))) *
              ((Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) ^ (-(1 / 2 : ℝ)) *
                (Real.exp (-lam * t) * Real.exp z)) := by
              rw [hrpow_z]
              ring
        _ = (1 / (2 * c)) * Real.sqrt (lam / (2 * Real.pi * t)) *
              ((1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(1 / 4 : ℝ)) *
                Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)))) := by
              rw [← hsq_lt, ← hrpow_s, hexp_eq]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht_pos _), ← hlead_eq,
      ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < lam * Real.exp (-lam * t) / (2 * c))]
    have hz_lb : (lam / 2) * t ≤ z := by
      have hlr : lam * (c * t / 2) ≤ lam * r := mul_le_mul_of_nonneg_left hsqrt_lb hlam.le
      refine le_of_mul_le_mul_right ?_ hc
      have hlhs : (lam / 2) * t * c = lam * (c * t / 2) := by ring
      have hrhs : z * c = lam * r := by dsimp [z]; field_simp [hc.ne']
      linarith
    have hzr_le : z ^ (-(3 / 2 : ℝ)) ≤ ((lam / 2) * t) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hz_lb (by norm_num)
    have hexp_le1 : Real.exp (-lam * t) * Real.exp z ≤ 1 := by
      rw [← Real.exp_add]
      have hz_eq : -lam * t + z = -lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2)) := by
        dsimp [z]; rw [hr_eq]; field_simp [hc.ne']
      rw [hz_eq]
      exact exp_neg_add_sqrt_one_sub_le_one hc hlam.le ht_pos hx_lt
    calc (lam * Real.exp (-lam * t) / (2 * c)) *
          |Real.modStruveL 0 z - (2 * Real.pi * z) ^ (-(1 / 2 : ℝ)) * Real.exp z|
        ≤ (lam * Real.exp (-lam * t) / (2 * c)) * (C₀ * z ^ (-(3 / 2 : ℝ)) * Real.exp z) := by
          gcongr
          exact hL₀ z hz1
      _ = (lam / (2 * c)) * C₀ * z ^ (-(3 / 2 : ℝ)) * (Real.exp (-lam * t) * Real.exp z) := by
          ring
      _ ≤ (lam / (2 * c)) * C₀ * (((lam / 2) * t) ^ (-(3 / 2 : ℝ))) * 1 := by
          gcongr
      _ = ((lam / (2 * c)) * C₀ * (lam / 2) ^ (-(3 / 2 : ℝ))) * t ^ (-(3 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) ht_pos.le]
          ring
      _ ≤ ((lam / (2 * c)) * C₀ * (lam / 2) ^ (-(3 / 2 : ℝ)) + 1) *
            t ^ (-(3 / 2 : ℝ)) := by
          have : 0 < t ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos ht_pos _
          linarith
  have h1 := rpow_neg_half_factor_sub_one_isBigO hc x
  have h2 := exp_neg_add_sqrt_one_sub_sub_one_isBigO hc hlam.le x
  have h3 : (fun t : ℝ ↦ (1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(1 / 4 : ℝ)) *
        Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) - 1)
      =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
    have h1_quarter : (fun t : ℝ ↦ (1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(1 / 4 : ℝ)) - 1)
        =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
      refine IsBigO.trans ?_ (h1.trans (rpow_isBigO_rpow_of_le (by norm_num : (-2 : ℝ) ≤ -1)))
      rw [isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop (max 1 (2 * |x| / c + 1))] with t ht
      have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
      have ht_pos : 0 < t := zero_lt_one.trans_le ht1
      have hct2_pos : 0 < c * t / 2 := by positivity
      have h2x : 2 * |x| ≤ c * t := by
        have h1' : 2 * |x| / c + 1 ≤ t := (le_max_right _ _).trans ht
        rw [div_add_one hc.ne', div_le_iff₀ hc] at h1'
        linarith
      have hct_sq : 0 < c ^ 2 * t ^ 2 := by positivity
      set u := x ^ 2 / (c ^ 2 * t ^ 2)
      have hu_nn : 0 ≤ u := by positivity
      have hu_le : u ≤ 1 / 4 := by
        have hx_sq : x ^ 2 ≤ (c * t / 2) ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hct2_pos]; linarith)
        dsimp [u]
        rw [div_le_div_iff₀ hct_sq (by norm_num : (0 : ℝ) < 4)]
        nlinarith
      have h1u_pos : 0 < 1 - u := by linarith
      have h1u_le : 1 - u ≤ 1 := by linarith
      have hge1 : 1 ≤ (1 - u) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg h1u_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos h1u_pos _)]
        exact Real.rpow_le_one h1u_pos.le h1u_le (by norm_num)
      have hge1' : 1 ≤ (1 - u) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg h1u_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos h1u_pos _)]
        exact Real.rpow_le_one h1u_pos.le h1u_le (by norm_num)
      have hle_half : (1 - u) ^ (-(1 / 4 : ℝ)) ≤ (1 - u) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg h1u_pos.le, Real.rpow_neg h1u_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos h1u_pos _)
          (Real.rpow_le_rpow_of_exponent_ge h1u_pos h1u_le (by norm_num))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hge1),
        abs_of_nonneg (sub_nonneg.mpr hge1'), one_mul]
      linarith
    have hexp_bdd : (fun t : ℝ ↦
        Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))))
        =O[atTop] (1 : ℝ → ℝ) := by
      rw [isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop (max 1 (|x| / c + 1))] with t ht
      have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
      have ht_pos : 0 < t := zero_lt_one.trans_le ht1
      have hx_lt : |x| < c * t := by
        have h1' : |x| / c + 1 ≤ t := (le_max_right _ _).trans ht
        rw [div_add_one hc.ne', div_le_iff₀ hc] at h1'
        linarith
      rw [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_neg_add_sqrt_one_sub_le_one hc hlam.le ht_pos hx_lt
    have hsplit : ∀ t : ℝ,
        (1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(1 / 4 : ℝ)) *
          Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) - 1 =
        ((1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(1 / 4 : ℝ)) - 1) *
          Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) +
          (Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) - 1) := by
      intro t; ring
    simp_rw [hsplit]
    have hprod1 : (fun t : ℝ ↦
        ((1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(1 / 4 : ℝ)) - 1) *
          Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))))
        =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) :=
      (h1_quarter.mul hexp_bdd).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)
    exact hprod1.add h2
  have hlead : (fun t : ℝ ↦ (1 / (2 * c)) * Real.sqrt (lam / (2 * Real.pi * t)))
      =O[atTop] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) := by
    rw [isBigO_iff]
    refine ⟨(1 / (2 * c)) * Real.sqrt (lam / (2 * Real.pi)), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity), abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
    have hsq : Real.sqrt (lam / (2 * Real.pi * t)) =
        Real.sqrt (lam / (2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) := by
      have : lam / (2 * Real.pi * t) = (lam / (2 * Real.pi)) * t⁻¹ := by ring
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_eq_rpow t,
        Real.rpow_neg ht_pos.le]
    rw [hsq]
    ring_nf
    exact le_rfl
  have hstruve_t1 : (fun t : ℝ ↦
      (lam * Real.exp (-lam * t) / (2 * c)) *
        Real.modStruveL 0 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) -
      (1 / (2 * c)) * Real.sqrt (lam / (2 * Real.pi * t)))
      =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
    have hprod : (fun t : ℝ ↦
        (1 / (2 * c)) * Real.sqrt (lam / (2 * Real.pi * t)) *
          ((1 - x ^ 2 / (c ^ 2 * t ^ 2)) ^ (-(1 / 4 : ℝ)) *
            Real.exp (-lam * t + lam * t * Real.sqrt (1 - x ^ 2 / (c ^ 2 * t ^ 2))) - 1))
        =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
      refine (hlead.mul h3).trans ?_
      refine (rpow_isBigO_rpow_of_le (by norm_num : -(3 / 2 : ℝ) ≤ -1)).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [← Real.rpow_add ht]
      norm_num
    have hsum :=
      (hstruve.trans (rpow_isBigO_rpow_of_le (by norm_num : -(3 / 2 : ℝ) ≤ -1))).add hprod
    refine hsum.congr' ?_ EventuallyEq.rfl
    refine Eventually.of_forall fun t ↦ ?_
    ring
  have hall := (marginalSingularArc_isBigO hc hlam x).add hstruve_t1
  refine hall.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun t ↦ ?_
  simp only [marginalRemainder_def]
  ring

/-- **Theorem 1** (Section 3, Eqs. 14–15, of `arXiv:2507.07525`): combined asymptotic expansions
for both remainder terms `R(x, t)` and `Q(x, t)` as `t → ∞` at an arbitrary fixed `x ∈ ℝ`. -/
theorem theorem_1 {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) :
    ((fun t : ℝ ↦ telegraphRemainder c lam x t -
      (1 / (2 * c)) * Real.sqrt (lam / (2 * Real.pi * t)))
      =O[atTop] fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ))) ∧
    ((fun t : ℝ ↦ marginalRemainder c lam x t -
      (1 / (2 * c)) * Real.sqrt (lam / (2 * Real.pi * t)))
      =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ)) :=
  ⟨theorem_1_telegraphRemainder hc hlam x, theorem_1_marginalRemainder hc hlam x⟩

/-- **Theorem 2** (Section 3, Eq. 16, of `arXiv:2507.07525`): at any
fixed spatial point `x ∈ ℝ` (`c > 0`, `λ > 0`), the difference between the Goldstein–Kac
telegraph density `f_{ac}(x, t)` and the planar random flight marginal density `g(x, t)` satisfies
`|f_{ac}(x, t) - g(x, t)| = O(t⁻¹)` as `t → ∞`. -/
theorem theorem_2 {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) :
    (fun t : ℝ ↦ |telegraphAcDensity c lam x t - planarMarginalDensity c lam x t|)
      =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
  have hR := (theorem_1_telegraphRemainder hc hlam x).trans
    (rpow_isBigO_rpow_of_le (by norm_num : -(3 / 2 : ℝ) ≤ -1))
  have hQ := theorem_1_marginalRemainder hc hlam x
  have hRQ : (fun t : ℝ ↦ telegraphRemainder c lam x t - marginalRemainder c lam x t)
      =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
    refine (hR.sub hQ).congr' ?_ EventuallyEq.rfl
    refine Eventually.of_forall fun t ↦ ?_
    ring
  rw [isBigO_iff] at hRQ ⊢
  obtain ⟨C, hC⟩ := hRQ
  refine ⟨C, ?_⟩
  have hev : ∀ᶠ t : ℝ in atTop, |x| / c + 1 ≤ t := eventually_ge_atTop _
  filter_upwards [hC, hev] with t ht ht_cone
  have hx : |x| < c * t := by
    rw [div_add_one hc.ne', div_le_iff₀ hc] at ht_cone
    linarith
  rw [telegraphAcDensity_sub_planarMarginalDensity hc hx, Real.norm_eq_abs, abs_abs]
  exact ht

/-- Explicit `C / t` bound on `|f_{ac}(x, t) - g(x, t)|` for sufficiently large `t` (Section 3,
line 387 of `arXiv:2507.07525`). -/
theorem theorem_2_eventually_bound {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) :
    ∃ C > 0, ∃ T₀ > 0, ∀ t : ℝ, T₀ ≤ t →
      |x| < c * t ∧ |telegraphAcDensity c lam x t - planarMarginalDensity c lam x t| ≤ C / t := by
  have h2 := theorem_2 hc hlam x
  rw [isBigO_iff] at h2
  obtain ⟨C₀, hC₀⟩ := h2
  rw [eventually_atTop] at hC₀
  obtain ⟨T₁, hT₁⟩ := hC₀
  refine ⟨max C₀ 1, by positivity, max 1 (max T₁ (|x| / c + 1)), by positivity, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have htT1 : T₁ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have ht_cone : |x| / c + 1 ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have hx : |x| < c * t := by
    rw [div_add_one hc.ne', div_le_iff₀ hc] at ht_cone
    linarith
  refine ⟨hx, ?_⟩
  have hb := hT₁ t htT1
  rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, Real.rpow_neg_one,
    abs_of_pos (inv_pos.mpr ht_pos), ← div_eq_mul_inv] at hb
  exact hb.trans (div_le_div_of_nonneg_right (le_max_left _ _) ht_pos.le)

end Papers.arxiv_2507_07525
