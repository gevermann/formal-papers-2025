module

public import Papers.arxiv_2507_17272.Preliminaries
public import Papers.arxiv_2507_17272.StarConvex

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Concrete Examples and Counterexamples for Star-Convex Functions

This module formalizes all six concrete examples in Section 3 (`Star-Convex Functions`) of
R. Díaz Millán, O. P. Ferreira, and J. Ugon, *"Frank–Wolfe algorithm for star-convex functions"*
(`arXiv:2507.17272v1`), in Lean with standard axioms:

1. **One-dimensional exponential-damped absolute value
(`Papers.arxiv_2507_17272.absMulOneSubExpNeg`)**:
   `f(t) = |t| (1 - exp(-|t|))` on `EuclideanSpace ℝ (Fin 1)` is everywhere differentiable, has
   unique global minimizer `{0}`, is globally star-convex on `Set.univ`, fails global convexity on
   `Set.univ`, and is convex on the symmetric interval `{x | |x.ofLp 0| ≤ 2}` around the origin.
2. **Quartic bivariate polynomial (`Papers.arxiv_2507_17272.quarticStarExample`)**:
   `f(s, t) = s^2 t^2 + s^2 + t^2` on `EuclideanSpace ℝ (Fin 2)` has explicit gradient
   `(2 s (t^2 + 1), 2 t (s^2 + 1))`, unique global minimizer `{0}` on every feasible set containing
   `0`, star-convexity on every convex set containing `0`, failure of convexity whenever `(1, 3)`
   and `(3, 1)` belong to `C`, and an explicit `(12 * R ^ 2 + 4)`-Lipschitz gradient on every set
   bounded in norm by `R ≥ 0`.
3. **Positively homogeneous functions of degree `r ≥ 1`**:
   a nonnegative function continuous at `0` and positively homogeneous of degree `r ≥ 1` vanishes at
   `0` and satisfies the star-convexity secant inequality toward `0`
   (`Papers.arxiv_2507_17272.apply_combo_zero_le_of_posHomog`), satisfies full star-convexity on
   `Set.univ`
   when strictly positive off `0` (`Papers.arxiv_2507_17272.isStarConvexFunOn_univ_of_posHomog`),
   and can fail
   full star-convexity when `globalMinSet` is non-convex, as witnessed by `f(s, t) = s^2 t^2`
   (`Papers.arxiv_2507_17272.exists_counterexample_posHomog_not_starConvex`).
4. **Power sums (`Papers.arxiv_2507_17272.lpQuasiNorm`) and geometric mean
(`Papers.arxiv_2507_17272.geomMeanAbs`)**:
   for `0 < p`, `f_p(x) = (∑ i, |x_i|^p)^(1/p)` has unique global minimizer `{0}` and is
   star-convex on `Set.univ` in every dimension `n` (and convex on `Set.univ` for `1 ≤ p`),
   while `f_{1/2}` on `ℝ^2` is not convex; at `p = 0` (`n = 2`), the geometric mean
   `(|x_0| |x_1|)^(1/2)` fails star-convexity because its global minimizer set is the non-convex
   union of the coordinate axes.
5. **Fractional and superlinear powers of the Euclidean norm
(`Papers.arxiv_2507_17272.normRpow`)**:
   for `0 < r < 1` and `1 ≤ n`, `f_r(x) = ‖x‖^r` is neither star-convex nor concave on `Set.univ`,
   whereas for `1 ≤ r` it is star-convex on `Set.univ` in every dimension `n`.
6. **Weighted squared distance to star-shaped closed sets
(`Papers.arxiv_2507_17272.weightedSqInfDist`)**:
   for closed sets `S_i` star-shaped with respect to `xStar ∈ ⋂ i, S_i` and nonnegative weights
   `w_i`, `f(x) = ∑ i, w_i d_{S_i}^2(x)` vanishes at `xStar` and satisfies the secant inequality
   toward `xStar`; under strictly positive weights summing to `1`, `globalMinSet Set.univ f` equals
   `⋂ i, S_i` and `f` is star-convex on `Set.univ` (with an explicit non-convex witness on `ℝ^2`,
   alongside a zero-weight counterexample when one weight vanishes).

## Main declarations

* **Exponential-damped absolute value**: `Papers.arxiv_2507_17272.absMulOneSubExpNeg`,
  `Papers.arxiv_2507_17272.absMulOneSubExpNeg_def`,
  `Papers.arxiv_2507_17272.absMulOneSubExpNeg_zero`,
  `Papers.arxiv_2507_17272.absMulOneSubExpNeg_neg`,
  `Papers.arxiv_2507_17272.differentiable_absMulOneSubExpNeg`,
  `Papers.arxiv_2507_17272.globalMinSet_absMulOneSubExpNeg`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_absMulOneSubExpNeg`,
  `Papers.arxiv_2507_17272.not_convexOn_univ_absMulOneSubExpNeg`,
  `Papers.arxiv_2507_17272.convexOn_closedBall_two_absMulOneSubExpNeg`.
* **Quartic bivariate polynomial**: `Papers.arxiv_2507_17272.quarticStarExample`,
  `Papers.arxiv_2507_17272.quarticStarExample_def`,
  `Papers.arxiv_2507_17272.quarticStarExample_zero`,
  `Papers.arxiv_2507_17272.hasGradientAt_quarticStarExample`,
  `Papers.arxiv_2507_17272.gradient_quarticStarExample`,
  `Papers.arxiv_2507_17272.differentiable_quarticStarExample`,
  `Papers.arxiv_2507_17272.globalMinSet_quarticStarExample_of_zero_mem`,
  `Papers.arxiv_2507_17272.globalMinSet_univ_quarticStarExample`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_quarticStarExample_of_convex`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_univ_quarticStarExample`,
  `Papers.arxiv_2507_17272.not_convexOn_quarticStarExample_of_pts`,
  `Papers.arxiv_2507_17272.not_convexOn_univ_quarticStarExample`,
  `Papers.arxiv_2507_17272.hasLipschitzGradOn_quarticStarExample_of_norm_le`.
* **Positively homogeneous functions**: `Papers.arxiv_2507_17272.apply_combo_zero_le_of_posHomog`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_univ_of_posHomog`,
  `Papers.arxiv_2507_17272.exists_counterexample_posHomog_not_starConvex`.
* **`ℓ_p` power sums and geometric mean**: `Papers.arxiv_2507_17272.lpQuasiNorm`,
  `Papers.arxiv_2507_17272.lpQuasiNorm_def`, `Papers.arxiv_2507_17272.lpQuasiNorm_zero_of_pos`,
  `Papers.arxiv_2507_17272.globalMinSet_univ_lpQuasiNorm`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_univ_lpQuasiNorm`,
  `Papers.arxiv_2507_17272.convexOn_univ_lpQuasiNorm_of_one_le`,
  `Papers.arxiv_2507_17272.not_convexOn_univ_lpQuasiNorm_half`,
  `Papers.arxiv_2507_17272.geomMeanAbs`,
  `Papers.arxiv_2507_17272.geomMeanAbs_def`, `Papers.arxiv_2507_17272.geomMeanAbs_zero_of_pos`,
  `Papers.arxiv_2507_17272.not_isStarConvexFunOn_univ_geomMeanAbs_fin2`.
* **Powers of the Euclidean norm**: `Papers.arxiv_2507_17272.normRpow`,
  `Papers.arxiv_2507_17272.normRpow_def`,
  `Papers.arxiv_2507_17272.normRpow_zero_of_pos`,
  `Papers.arxiv_2507_17272.globalMinSet_univ_normRpow_of_pos`,
  `Papers.arxiv_2507_17272.not_isStarConvexFunOn_univ_normRpow_of_lt_one`,
  `Papers.arxiv_2507_17272.not_concaveOn_univ_normRpow_of_pos`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_univ_normRpow_of_one_le`.
* **Weighted squared distance to star-shaped sets**: `Papers.arxiv_2507_17272.weightedSqInfDist`,
  `Papers.arxiv_2507_17272.weightedSqInfDist_def`,
  `Papers.arxiv_2507_17272.weightedSqInfDist_eq_zero_of_mem_iInter`,
  `Papers.arxiv_2507_17272.weightedSqInfDist_le_norm_sub_sq`,
  `Papers.arxiv_2507_17272.apply_combo_le_weightedSqInfDist`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_univ_weightedSqInfDist`,
  `Papers.arxiv_2507_17272.exists_nonconvex_starConvex_weightedSqInfDist`,
  `Papers.arxiv_2507_17272.exists_counterexample_zero_weight_weightedSqInfDist`.

## Source correspondence

Read against Section 3 (`\label{sec:StarConvex}`, lines 176–275) of
`0.1StarConvex10July2025.tex` (`arXiv:2507.17272v1`):

* Example 3.2 (lines 176–178): `Papers.arxiv_2507_17272.absMulOneSubExpNeg`,
  `Papers.arxiv_2507_17272.differentiable_absMulOneSubExpNeg`,
  `Papers.arxiv_2507_17272.globalMinSet_absMulOneSubExpNeg`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_absMulOneSubExpNeg`,
  `Papers.arxiv_2507_17272.not_convexOn_univ_absMulOneSubExpNeg`,
  `Papers.arxiv_2507_17272.convexOn_closedBall_two_absMulOneSubExpNeg`.
* Example 3.3 (`\label{ex:qhc}`, lines 180–182): `Papers.arxiv_2507_17272.quarticStarExample`,
  `Papers.arxiv_2507_17272.hasGradientAt_quarticStarExample`,
  `Papers.arxiv_2507_17272.gradient_quarticStarExample`,
  `Papers.arxiv_2507_17272.differentiable_quarticStarExample`,
  `Papers.arxiv_2507_17272.globalMinSet_quarticStarExample_of_zero_mem`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_quarticStarExample_of_convex`,
  `Papers.arxiv_2507_17272.not_convexOn_quarticStarExample_of_pts`,
  `Papers.arxiv_2507_17272.hasLipschitzGradOn_quarticStarExample_of_norm_le`.
* Example 3.4 (`\label{ex:homog_star}`, lines 186–200):
  `Papers.arxiv_2507_17272.apply_combo_zero_le_of_posHomog`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_univ_of_posHomog`,
  `Papers.arxiv_2507_17272.exists_counterexample_posHomog_not_starConvex`.
* Example 3.5 (lines 204–218): `Papers.arxiv_2507_17272.lpQuasiNorm`,
  `Papers.arxiv_2507_17272.geomMeanAbs`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_univ_lpQuasiNorm`,
  `Papers.arxiv_2507_17272.convexOn_univ_lpQuasiNorm_of_one_le`,
  `Papers.arxiv_2507_17272.not_convexOn_univ_lpQuasiNorm_half`,
  `Papers.arxiv_2507_17272.not_isStarConvexFunOn_univ_geomMeanAbs_fin2`.
* Example 3.6 (lines 220–230): `Papers.arxiv_2507_17272.normRpow`,
  `Papers.arxiv_2507_17272.not_isStarConvexFunOn_univ_normRpow_of_lt_one`,
  `Papers.arxiv_2507_17272.not_concaveOn_univ_normRpow_of_pos`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_univ_normRpow_of_one_le`.
* Example 3.7 (`\label{ex:star_convex_sets}`, lines 236–274):
  `Papers.arxiv_2507_17272.weightedSqInfDist`,
  `Papers.arxiv_2507_17272.apply_combo_le_weightedSqInfDist`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_univ_weightedSqInfDist`,
  `Papers.arxiv_2507_17272.exists_nonconvex_starConvex_weightedSqInfDist`,
  `Papers.arxiv_2507_17272.exists_counterexample_zero_weight_weightedSqInfDist`.

## Formalization Notes

Five statement discrepancies in the illustrative examples of Section 3 of
`0.1StarConvex10July2025.tex` (`arXiv:2507.17272v1`) are documented with counterexamples and
repaired statements:

1. **Local convexity near the origin in Example 3.2 (line 177)**: while `f(t) = |t| (1 - e^{-|t|})`
   is globally star-convex and not globally convex, the passing remark that `f` is not convex on any
   interval containing the origin does not hold because `f''(t) = (2 - |t|) e^{-|t|} ≥ 0` for
   `0 < |t| ≤ 2` and `f'(0) = 0`; consequently `f` is convex on `[-2, 2]`
   (`Papers.arxiv_2507_17272.convexOn_closedBall_two_absMulOneSubExpNeg`) and only changes
   curvature sign at
   `|t| = 2`.
2. **Non-zero global minimizers in Example 3.4 (`\label{ex:homog_star}`, lines 186–200)**: the proof
   verifies the secant inequality only with respect to `x* = 0`
   (`Papers.arxiv_2507_17272.apply_combo_zero_le_of_posHomog`), whereas Definition 3.1 requires
   the secant
   inequality for *every* global minimizer `x* ∈ X*`. For `f(s, t) = s^2 t^2` on `ℝ^2` (continuous,
   nonnegative, and positively homogeneous of degree `4 ≥ 1`), `X*` is the union of the two
   coordinate axes, which is not convex, so `f` is not star-convex
   (`Papers.arxiv_2507_17272.exists_counterexample_posHomog_not_starConvex`). Requiring `f(x) > 0`
   for `x ≠ 0`
   ensures `X* = {0}` and restores star-convexity
   (`Papers.arxiv_2507_17272.isStarConvexFunOn_univ_of_posHomog`).
3. **Nonpositive exponents `p ≤ 0` in Example 3.5 (lines 204–218)**: for `p < 0`, `|x_i|^p` is
   singular along the coordinate hyperplanes, and at `p = 0` (`n ≥ 2`), the continuous limit
   `f_0(x) = (∏ i, |x_i|)^(1/n)` from Footnote 1 vanishes on the union of the coordinate
   hyperplanes rather than only at `{0}`, violating star-convexity for `n = 2`
   (`Papers.arxiv_2507_17272.not_isStarConvexFunOn_univ_geomMeanAbs_fin2`). Restricting to `0 < p`
   yields
   `X* = {0}` and full star-convexity
   (`Papers.arxiv_2507_17272.isStarConvexFunOn_univ_lpQuasiNorm`).
4. **Exponent range `0 < r < 1` and global concavity in Example 3.6 (lines 220–230)**: Example 3.4
   requires degree `r ≥ 1`, whereas Example 3.6 applies it to `f_r(x) = ‖x‖^r` with `0 < r < 1` and
   additionally asserts that `f_r` is concave on `ℝ^n`. In dimension `n ≥ 1`, `‖x‖^r` is strictly
   subadditive along rays from `0` for `0 < r < 1` (hence not star-convex,
   `Papers.arxiv_2507_17272.not_isStarConvexFunOn_univ_normRpow_of_lt_one`) and has a strict
   global minimum at
   `0` for all `r > 0` (hence not concave on `ℝ^n`,
   `Papers.arxiv_2507_17272.not_concaveOn_univ_normRpow_of_pos`). Restricting to `1 ≤ r` yields
   star-convexity
   (`Papers.arxiv_2507_17272.isStarConvexFunOn_univ_normRpow_of_one_le`).
5. **Zero weights `ω_i = 0` in Example 3.7 (`\label{ex:star_convex_sets}`, lines 236–270)**: if
   some weight `ω_i` equals `0`, the global minimizer set of `f(x) = ∑ i, ω_i d_{C_i}^2(x)` is the
   intersection over the *support* `{i | ω_i > 0}` rather than `⋂ i, C_i`, which need not be
   star-shaped about all of its points and can fail star-convexity
   (`Papers.arxiv_2507_17272.exists_counterexample_zero_weight_weightedSqInfDist`). Requiring `0 <
   ω_i` for all
   `i` guarantees `globalMinSet Set.univ f = ⋂ i, C_i` and full star-convexity
   (`Papers.arxiv_2507_17272.isStarConvexFunOn_univ_weightedSqInfDist`).
-/

public section

noncomputable section

open Filter Set BigOperators
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2507_17272

/-! ### Exponential-damped absolute value on `EuclideanSpace ℝ (Fin 1)` -/

section AbsMulOneSubExpNeg

/-- Auxiliary scalar profile `g(t) = |t| * (1 - exp(-|t|))` on `ℝ`. -/
private def absExpScalar (t : ℝ) : ℝ :=
  |t| * (1 - Real.exp (-|t|))

/-- Explicit first derivative of `absExpScalar`: `1 + (t - 1) * exp(-t)` for `0 ≤ t` and
`-1 + (1 + t) * exp(t)` for `t < 0`. -/
private def absExpScalarDeriv (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 + (t - 1) * Real.exp (-t) else -1 + (1 + t) * Real.exp t

private lemma absExpScalarDeriv_zero : absExpScalarDeriv 0 = 0 := by
  simp [absExpScalarDeriv]

private lemma absExpScalarDeriv_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    absExpScalarDeriv t = 1 + (t - 1) * Real.exp (-t) := by
  simp [absExpScalarDeriv, ht]

private lemma absExpScalarDeriv_neg (t : ℝ) :
    absExpScalarDeriv (-t) = -absExpScalarDeriv t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpos : 0 ≤ -t := by linarith
    have hnot : ¬ (0 ≤ t) := not_le.mpr ht
    simp only [absExpScalarDeriv, hpos, ↓reduceIte, hnot, neg_neg]
    ring
  · simp [absExpScalarDeriv]
  · have hneg : ¬ (0 ≤ -t) := by linarith
    simp only [absExpScalarDeriv, hneg, ↓reduceIte, ht.le]
    ring

private lemma hasDerivAt_absExpScalar (t : ℝ) :
    HasDerivAt absExpScalar (absExpScalarDeriv t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hneg : ¬ (0 ≤ t) := not_le.mpr ht
    simp only [absExpScalarDeriv, hneg, ↓reduceIte]
    have h1 : HasDerivAt (fun s : ℝ ↦ (-s) * (1 - Real.exp s))
        ((-1) * (1 - Real.exp t) + (-t) * (-Real.exp t)) t :=
      (hasDerivAt_id t).neg.mul ((Real.hasDerivAt_exp t).const_sub 1)
    have hderiv : HasDerivAt (fun s : ℝ ↦ (-s) * (1 - Real.exp s))
        (-1 + (1 + t) * Real.exp t) t := by
      convert h1 using 1
      ring
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp [absExpScalar, abs_of_neg hs]
  · rw [absExpScalarDeriv_zero, hasDerivAt_iff_tendsto_slope_zero]
    have htend : Tendsto (fun s : ℝ ↦ |1 - Real.exp (-|s|)|) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun s : ℝ ↦ |1 - Real.exp (-|s|)|) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_abs : |s| ≠ 0 := abs_ne_zero.mpr hs
    simp only [zero_add, absExpScalar, abs_zero, neg_zero, Real.exp_zero, sub_self, mul_zero,
      sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs]
    rw [← mul_assoc, inv_mul_cancel₀ hs_abs, one_mul]
  · simp only [absExpScalarDeriv, ht.le, ↓reduceIte]
    have hexp_neg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    have h1 : HasDerivAt (fun s : ℝ ↦ s * (1 - Real.exp (-s)))
        (1 * (1 - Real.exp (-t)) + t * (-(Real.exp (-t) * (-1)))) t :=
      (hasDerivAt_id t).mul (hexp_neg.const_sub 1)
    have hderiv : HasDerivAt (fun s : ℝ ↦ s * (1 - Real.exp (-s)))
        (1 + (t - 1) * Real.exp (-t)) t := by
      convert h1 using 1
      ring
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp [absExpScalar, abs_of_pos hs]

private lemma monotoneOn_absExpScalarDeriv_Icc :
    MonotoneOn absExpScalarDeriv (Set.Icc (-2) 2) := by
  have hnonneg_mono : MonotoneOn absExpScalarDeriv (Set.Icc 0 2) := by
    let h : ℝ → ℝ := fun t ↦ 1 + (t - 1) * Real.exp (-t)
    have hh_deriv : ∀ t : ℝ, HasDerivAt h ((2 - t) * Real.exp (-t)) t := by
      intro t
      have hd1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        convert (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg using 1
        · rfl
        · ring
      convert (hd1.mul hd2).const_add 1 using 1
      ring
    have hh_mono : MonotoneOn h (Set.Icc 0 2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
        (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 2 := interior_subset ht
      rw [(hh_deriv t).deriv]
      exact mul_nonneg (by linarith [ht_mem.2]) (Real.exp_pos (-t)).le
    intro x hx y hy hxy
    rw [absExpScalarDeriv_of_nonneg hx.1, absExpScalarDeriv_of_nonneg hy.1]
    exact hh_mono hx hy hxy
  intro x hx y hy hxy
  rcases le_total 0 x with hx0 | hx0
  · exact hnonneg_mono ⟨hx0, hx.2⟩ ⟨hx0.trans hxy, hy.2⟩ hxy
  · rcases le_total y 0 with hy0 | hy0
    · have h1 : -y ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith, by linarith [hy.1]⟩
      have h2 : -x ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith, by linarith [hx.1]⟩
      have hle := hnonneg_mono h1 h2 (by linarith)
      rw [absExpScalarDeriv_neg, absExpScalarDeriv_neg] at hle
      linarith
    · have hleft : absExpScalarDeriv x ≤ 0 := by
        have h2 : -x ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith, by linarith [hx.1]⟩
        have hle := hnonneg_mono ⟨le_rfl, by norm_num⟩ h2 (by linarith)
        rw [absExpScalarDeriv_zero, absExpScalarDeriv_neg] at hle
        linarith
      have hright : 0 ≤ absExpScalarDeriv y := by
        have hle := hnonneg_mono ⟨le_rfl, by norm_num⟩ ⟨hy0, hy.2⟩ hy0
        rwa [absExpScalarDeriv_zero] at hle
      exact hleft.trans hright

/-- The one-dimensional benchmark function `f(x) = |x₀| * (1 - exp(-|x₀|))` on
`EuclideanSpace ℝ (Fin 1)`. -/
def absMulOneSubExpNeg (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  |x.ofLp 0| * (1 - Real.exp (-|x.ofLp 0|))

/-- Definitional expansion of `Papers.arxiv_2507_17272.absMulOneSubExpNeg`. -/
theorem absMulOneSubExpNeg_def (x : EuclideanSpace ℝ (Fin 1)) :
    absMulOneSubExpNeg x = |x.ofLp 0| * (1 - Real.exp (-|x.ofLp 0|)) := by
  rw [absMulOneSubExpNeg]

@[simp, grind =]
theorem absMulOneSubExpNeg_zero : absMulOneSubExpNeg 0 = 0 := by
  simp [absMulOneSubExpNeg_def]

@[simp, grind =]
theorem absMulOneSubExpNeg_neg (x : EuclideanSpace ℝ (Fin 1)) :
    absMulOneSubExpNeg (-x) = absMulOneSubExpNeg x := by
  simp [absMulOneSubExpNeg_def]

/-- `Papers.arxiv_2507_17272.absMulOneSubExpNeg` is differentiable everywhere on `EuclideanSpace ℝ
(Fin 1)`. -/
theorem differentiable_absMulOneSubExpNeg : Differentiable ℝ absMulOneSubExpNeg := by
  have hg : Differentiable ℝ absExpScalar := fun t ↦ (hasDerivAt_absExpScalar t).differentiableAt
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  change Differentiable ℝ (absExpScalar ∘ proj0)
  exact hg.comp proj0.differentiable

/-- The unconstrained global minimizer set of `Papers.arxiv_2507_17272.absMulOneSubExpNeg` is
`{0}`. -/
theorem globalMinSet_absMulOneSubExpNeg :
    globalMinSet Set.univ absMulOneSubExpNeg = {0} := by
  refine globalMinSet_eq_singleton_of_strict_min (mem_univ 0) fun x _ hx ↦ ?_
  rw [absMulOneSubExpNeg_zero, absMulOneSubExpNeg_def]
  have hx0 : x.ofLp 0 ≠ 0 := by
    intro h0
    apply hx
    ext i
    fin_cases i
    simpa using h0
  have habs : 0 < |x.ofLp 0| := abs_pos.mpr hx0
  have hexp : Real.exp (-|x.ofLp 0|) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr habs)
  exact mul_pos habs (sub_pos.mpr hexp)

/-- `Papers.arxiv_2507_17272.absMulOneSubExpNeg` is star-convex on `Set.univ`. -/
theorem isStarConvexFunOn_absMulOneSubExpNeg :
    IsStarConvexFunOn Set.univ absMulOneSubExpNeg := by
  refine isStarConvexFunOn_of_strict_min convex_univ (mem_univ (0 : EuclideanSpace ℝ (Fin 1)))
    (fun x _ hx ↦ ?_) fun x _ lam hlam ↦ ?_
  · rw [absMulOneSubExpNeg_zero, absMulOneSubExpNeg_def]
    have hx0 : x.ofLp 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      simpa using h0
    have habs : 0 < |x.ofLp 0| := abs_pos.mpr hx0
    exact mul_pos habs (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr habs)))
  · have hc0 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
    have hcu_le : (1 - lam) * |x.ofLp 0| ≤ |x.ofLp 0| :=
      mul_le_of_le_one_left (abs_nonneg _) (by linarith [hlam.1])
    have hexp_le : Real.exp (-|x.ofLp 0|) ≤ Real.exp (-((1 - lam) * |x.ofLp 0|)) :=
      Real.exp_le_exp.mpr (neg_le_neg hcu_le)
    rw [smul_zero, zero_add, absMulOneSubExpNeg_zero, mul_zero, zero_add,
      absMulOneSubExpNeg_def, absMulOneSubExpNeg_def]
    have hcoord : |((1 - lam) • x).ofLp 0| = (1 - lam) * |x.ofLp 0| := by
      simp [abs_mul, abs_of_nonneg hc0]
    rw [hcoord, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hexp_le 1) (abs_nonneg _)) hc0

/-- `Papers.arxiv_2507_17272.absMulOneSubExpNeg` is not convex on `Set.univ`. -/
theorem not_convexOn_univ_absMulOneSubExpNeg :
    ¬ ConvexOn ℝ Set.univ absMulOneSubExpNeg := by
  intro hconv
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hmid := hconv.2 (mem_univ ((2 : ℝ) • e)) (mem_univ ((4 : ℝ) • e))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • ((2 : ℝ) • e) + (1 / 2 : ℝ) • ((4 : ℝ) • e) = (3 : ℝ) • e := by
    module
  rw [hcomb] at hmid
  have val2 : absMulOneSubExpNeg ((2 : ℝ) • e) = 2 * (1 - Real.exp (-2)) := by
    simp [absMulOneSubExpNeg_def, e]
  have val3 : absMulOneSubExpNeg ((3 : ℝ) • e) = 3 * (1 - Real.exp (-3)) := by
    simp [absMulOneSubExpNeg_def, e]
  have val4 : absMulOneSubExpNeg ((4 : ℝ) • e) = 4 * (1 - Real.exp (-4)) := by
    simp [absMulOneSubExpNeg_def, e]
  rw [val2, val3, val4] at hmid
  simp only [smul_eq_mul] at hmid
  have he1 : 2 < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hexp2 : Real.exp (-2) = Real.exp (-4) * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  have hexp3 : Real.exp (-3) = Real.exp (-4) * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hpos4 : 0 < Real.exp (-4) := Real.exp_pos (-4)
  have hprod : 0 < Real.exp (-4) * ((Real.exp 1 - 1) * (Real.exp 1 - 2)) :=
    mul_pos hpos4 (mul_pos (by linarith) (by linarith))
  have halg : (1 / 2 : ℝ) * (2 * (1 - Real.exp (-2))) +
      (1 / 2 : ℝ) * (4 * (1 - Real.exp (-4))) - 3 * (1 - Real.exp (-3)) =
      -(Real.exp (-4) * ((Real.exp 1 - 1) * (Real.exp 1 - 2))) := by
    rw [hexp2, hexp3]
    ring
  linarith

/-- `Papers.arxiv_2507_17272.absMulOneSubExpNeg` is convex on `{x | |x.ofLp 0| ≤ 2}` since its
second
derivative `(2 - |t|) * exp(-|t|)` is nonnegative for `|t| ≤ 2` and its first derivative is
continuous across `0`. -/
theorem convexOn_closedBall_two_absMulOneSubExpNeg :
    ConvexOn ℝ {x : EuclideanSpace ℝ (Fin 1) | |x.ofLp 0| ≤ 2} absMulOneSubExpNeg := by
  have hg_diff : Differentiable ℝ absExpScalar :=
    fun t ↦ (hasDerivAt_absExpScalar t).differentiableAt
  have hderiv_eq : deriv absExpScalar = absExpScalarDeriv :=
    funext fun t ↦ (hasDerivAt_absExpScalar t).deriv
  have hg_conv : ConvexOn ℝ (Set.Icc (-2 : ℝ) 2) absExpScalar := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc (-2) 2) hg_diff.continuous.continuousOn
      hg_diff.differentiableOn ?_
    rw [hderiv_eq]
    exact monotoneOn_absExpScalarDeriv_Icc.mono interior_subset
  let projLin : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ := (EuclideanSpace.proj 0).toLinearMap
  have hset : projLin ⁻¹' Set.Icc (-2 : ℝ) 2 =
      {x : EuclideanSpace ℝ (Fin 1) | |x.ofLp 0| ≤ 2} := by
    ext x
    simp [projLin, Set.mem_Icc, abs_le]
  have hcomp : ConvexOn ℝ (projLin ⁻¹' Set.Icc (-2 : ℝ) 2) (absExpScalar ∘ projLin) :=
    hg_conv.comp_linearMap projLin
  rwa [hset] at hcomp

end AbsMulOneSubExpNeg

/-! ### Quartic bivariate star-convex polynomial on `EuclideanSpace ℝ (Fin 2)` -/

section QuarticStarExample

/-- The quartic bivariate polynomial `f(s, t) = s^2 * t^2 + s^2 + t^2` on
`EuclideanSpace ℝ (Fin 2)`. -/
def quarticStarExample (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x.ofLp 0) ^ 2 * (x.ofLp 1) ^ 2 + (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2

/-- Definitional expansion of `Papers.arxiv_2507_17272.quarticStarExample`. -/
theorem quarticStarExample_def (x : EuclideanSpace ℝ (Fin 2)) :
    quarticStarExample x = (x.ofLp 0) ^ 2 * (x.ofLp 1) ^ 2 + (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
  rw [quarticStarExample]

@[simp, grind =]
theorem quarticStarExample_zero : quarticStarExample 0 = 0 := by
  simp [quarticStarExample_def]

/-- Explicit `HasGradientAt` formula for `Papers.arxiv_2507_17272.quarticStarExample` at every
point
`x : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasGradientAt_quarticStarExample (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt quarticStarExample
      ((2 * x.ofLp 0 * ((x.ofLp 1) ^ 2 + 1)) • EuclideanSpace.single 0 1 +
        (2 * x.ofLp 1 * ((x.ofLp 0) ^ 2 + 1)) • EuclideanSpace.single 1 1) x := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₁
  have hL₀ : ∀ y : EuclideanSpace ℝ (Fin 2), L₀ y = y.ofLp 0 := fun y ↦ by
    simp [L₀, e₀, EuclideanSpace.inner_single_left]
  have hL₁ : ∀ y : EuclideanSpace ℝ (Fin 2), L₁ y = y.ofLp 1 := fun y ↦ by
    simp [L₁, e₁, EuclideanSpace.inner_single_left]
  have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0) ^ 2)
      ((2 * x.ofLp 0) • L₀) x := by
    have hmul := (L₀.hasFDerivAt (x := x)).mul (L₀.hasFDerivAt (x := x))
    convert hmul using 1
    · ext y
      simp [hL₀, sq]
    · ext w
      simp [hL₀]
      ring
  have ht : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 1) ^ 2)
      ((2 * x.ofLp 1) • L₁) x := by
    have hmul := (L₁.hasFDerivAt (x := x)).mul (L₁.hasFDerivAt (x := x))
    convert hmul using 1
    · ext y
      simp [hL₁, sq]
    · ext w
      simp [hL₁]
      ring
  have hfd := ((hs.mul ht).add hs).add ht
  have hfn : quarticStarExample =
      (((fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0) ^ 2) * fun y ↦ (y.ofLp 1) ^ 2) +
        fun y ↦ (y.ofLp 0) ^ 2) + fun y ↦ (y.ofLp 1) ^ 2 := by
    ext y
    simp [quarticStarExample]
  have hlin : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      ((2 * x.ofLp 0 * ((x.ofLp 1) ^ 2 + 1)) • e₀ +
        (2 * x.ofLp 1 * ((x.ofLp 0) ^ 2 + 1)) • e₁) =
      x.ofLp 0 ^ 2 • (2 * x.ofLp 1) • L₁ + x.ofLp 1 ^ 2 • (2 * x.ofLp 0) • L₀ +
        (2 * x.ofLp 0) • L₀ + (2 * x.ofLp 1) • L₁ := by
    rw [map_add, map_smul, map_smul]
    change (2 * x.ofLp 0 * ((x.ofLp 1) ^ 2 + 1)) • L₀ +
        (2 * x.ofLp 1 * ((x.ofLp 0) ^ 2 + 1)) • L₁ = _
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [hasGradientAt_iff_hasFDerivAt, hfn]
  change HasFDerivAt _
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      ((2 * x.ofLp 0 * ((x.ofLp 1) ^ 2 + 1)) • e₀ +
        (2 * x.ofLp 1 * ((x.ofLp 0) ^ 2 + 1)) • e₁)) x
  rw [hlin]
  exact hfd

/-- Explicit gradient vector formula for `Papers.arxiv_2507_17272.quarticStarExample`. -/
theorem gradient_quarticStarExample (x : EuclideanSpace ℝ (Fin 2)) :
    gradient quarticStarExample x =
      (2 * x.ofLp 0 * ((x.ofLp 1) ^ 2 + 1)) • EuclideanSpace.single 0 1 +
        (2 * x.ofLp 1 * ((x.ofLp 0) ^ 2 + 1)) • EuclideanSpace.single 1 1 :=
  (hasGradientAt_quarticStarExample x).gradient

/-- `Papers.arxiv_2507_17272.quarticStarExample` is everywhere differentiable over `ℝ`. -/
theorem differentiable_quarticStarExample : Differentiable ℝ quarticStarExample :=
  fun x ↦ (hasGradientAt_quarticStarExample x).differentiableAt

/-- On any feasible set `C` containing `0`, the global minimizer set of
`Papers.arxiv_2507_17272.quarticStarExample` is `{0}`. -/
theorem globalMinSet_quarticStarExample_of_zero_mem {C : Set (EuclideanSpace ℝ (Fin 2))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C) :
    globalMinSet C quarticStarExample = {0} := by
  refine globalMinSet_eq_singleton_of_strict_min h0 fun x _ hx ↦ ?_
  rw [quarticStarExample_zero, quarticStarExample_def]
  have hsq_pos : 0 < (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
    by_contra hle
    apply hx
    have h0_eq : x.ofLp 0 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    have h1_eq : x.ofLp 1 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    ext i
    fin_cases i
    · simpa using h0_eq
    · simpa using h1_eq
  nlinarith [mul_nonneg (sq_nonneg (x.ofLp 0)) (sq_nonneg (x.ofLp 1))]

/-- The unconstrained global minimizer set of `Papers.arxiv_2507_17272.quarticStarExample` is
`{0}`. -/
theorem globalMinSet_univ_quarticStarExample :
    globalMinSet Set.univ quarticStarExample = {0} :=
  globalMinSet_quarticStarExample_of_zero_mem (mem_univ 0)

/-- On every convex set `C` containing `0`, `Papers.arxiv_2507_17272.quarticStarExample` is star-
convex. -/
theorem isStarConvexFunOn_quarticStarExample_of_convex {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : Convex ℝ C) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C) :
    IsStarConvexFunOn C quarticStarExample := by
  refine isStarConvexFunOn_of_strict_min hC h0 (fun x _ hx ↦ ?_) fun x _ lam hlam ↦ ?_
  · rw [quarticStarExample_zero, quarticStarExample_def]
    have hsq_pos : 0 < (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
      by_contra hle
      apply hx
      have h0_eq : x.ofLp 0 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
      have h1_eq : x.ofLp 1 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
      ext i
      fin_cases i
      · simpa using h0_eq
      · simpa using h1_eq
    nlinarith [mul_nonneg (sq_nonneg (x.ofLp 0)) (sq_nonneg (x.ofLp 1))]
  · rw [smul_zero, zero_add, quarticStarExample_zero, mul_zero, zero_add,
      quarticStarExample_def, quarticStarExample_def]
    simp only [PiLp.smul_apply, smul_eq_mul]
    set c : ℝ := 1 - lam
    have hc0 : 0 ≤ c := sub_nonneg.mpr hlam.2
    have hc1 : c ≤ 1 := by linarith [hlam.1]
    have hc2 : c ^ 2 ≤ c := by nlinarith
    have hc4 : c ^ 4 ≤ c := by
      have hc4_le_c2 : c ^ 4 ≤ c ^ 2 := by nlinarith [sq_nonneg c]
      exact hc4_le_c2.trans hc2
    have hterm1 : (c * x.ofLp 0) ^ 2 * (c * x.ofLp 1) ^ 2 ≤
        c * ((x.ofLp 0) ^ 2 * (x.ofLp 1) ^ 2) := by
      have heq : (c * x.ofLp 0) ^ 2 * (c * x.ofLp 1) ^ 2 =
          c ^ 4 * ((x.ofLp 0) ^ 2 * (x.ofLp 1) ^ 2) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hc4 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hterm2 : (c * x.ofLp 0) ^ 2 ≤ c * (x.ofLp 0) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
    have hterm3 : (c * x.ofLp 1) ^ 2 ≤ c * (x.ofLp 1) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
    linarith

/-- `Papers.arxiv_2507_17272.quarticStarExample` is star-convex on `Set.univ`. -/
theorem isStarConvexFunOn_univ_quarticStarExample :
    IsStarConvexFunOn Set.univ quarticStarExample :=
  isStarConvexFunOn_quarticStarExample_of_convex convex_univ (mem_univ 0)

/-- Whenever `(1, 3)` and `(3, 1)` belong to `C`, `Papers.arxiv_2507_17272.quarticStarExample` is
not convex on
`C` because its midpoint value `f(2, 2) = 24` exceeds `(f(1, 3) + f(3, 1)) / 2 = 19`. -/
theorem not_convexOn_quarticStarExample_of_pts {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hp : EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (3 : ℝ) ∈ C)
    (hq : EuclideanSpace.single 0 (3 : ℝ) + EuclideanSpace.single 1 (1 : ℝ) ∈ C) :
    ¬ ConvexOn ℝ C quarticStarExample := by
  intro hconv
  have hmid := hconv.2 hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [quarticStarExample_def, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul] at hmid
  norm_num at hmid

/-- `Papers.arxiv_2507_17272.quarticStarExample` is not convex on `Set.univ`. -/
theorem not_convexOn_univ_quarticStarExample :
    ¬ ConvexOn ℝ Set.univ quarticStarExample :=
  not_convexOn_quarticStarExample_of_pts (mem_univ _) (mem_univ _)

/-- Coordinatewise squared difference bound for the gradient components of
`Papers.arxiv_2507_17272.quarticStarExample` on a norm ball of radius `R ≥ 0`. -/
private lemma quarticGradCoord_sq_le {R a₀ a₁ b₀ b₁ : ℝ} (hR : 0 ≤ R)
    (ha : a₀ ^ 2 + a₁ ^ 2 ≤ R ^ 2) (hb : b₀ ^ 2 + b₁ ^ 2 ≤ R ^ 2) :
    (2 * a₀ * (a₁ ^ 2 + 1) - 2 * b₀ * (b₁ ^ 2 + 1)) ^ 2 ≤
      (8 + 16 * R ^ 2 + 32 * R ^ 4) * ((a₀ - b₀) ^ 2 + (a₁ - b₁) ^ 2) := by
  set d₀ : ℝ := a₀ - b₀
  set d₁ : ℝ := a₁ - b₁
  have hR2 : 0 ≤ R ^ 2 := pow_nonneg hR 2
  have hR4 : 0 ≤ R ^ 4 := pow_nonneg hR 4
  have ha₁_le : a₁ ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg a₀]
  have hb₀_le : b₀ ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg b₁]
  have hb₁_le : b₁ ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg b₀]
  have h1_le : (1 + a₁ ^ 2) ^ 2 ≤ 1 + 2 * R ^ 2 + R ^ 4 := by
    have hstep : (1 + a₁ ^ 2) ^ 2 ≤ (1 + R ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith [show (1 + R ^ 2) ^ 2 = 1 + 2 * R ^ 2 + R ^ 4 by ring]
  have hsum_ab : (a₁ + b₁) ^ 2 ≤ 4 * R ^ 2 := by
    have h2 : (a₁ + b₁) ^ 2 ≤ 2 * a₁ ^ 2 + 2 * b₁ ^ 2 := by
      nlinarith [sq_nonneg (a₁ - b₁)]
    linarith
  have hprod_le : b₀ ^ 2 * (a₁ + b₁) ^ 2 ≤ 4 * R ^ 4 := by
    calc
      b₀ ^ 2 * (a₁ + b₁) ^ 2 ≤ R ^ 2 * (4 * R ^ 2) :=
        mul_le_mul hb₀_le hsum_ab (sq_nonneg _) hR2
      _ = 4 * R ^ 4 := by ring
  have hid : 2 * a₀ * (a₁ ^ 2 + 1) - 2 * b₀ * (b₁ ^ 2 + 1) =
      2 * (1 + a₁ ^ 2) * d₀ + 2 * b₀ * (a₁ + b₁) * d₁ := by
    dsimp [d₀, d₁]; ring
  have hcs : (2 * (1 + a₁ ^ 2) * d₀ + 2 * b₀ * (a₁ + b₁) * d₁) ^ 2 ≤
      8 * (1 + a₁ ^ 2) ^ 2 * d₀ ^ 2 + 8 * (b₀ ^ 2 * (a₁ + b₁) ^ 2) * d₁ ^ 2 := by
    nlinarith [sq_nonneg (2 * (1 + a₁ ^ 2) * d₀ - 2 * b₀ * (a₁ + b₁) * d₁)]
  rw [hid]
  calc
    (2 * (1 + a₁ ^ 2) * d₀ + 2 * b₀ * (a₁ + b₁) * d₁) ^ 2
        ≤ 8 * (1 + a₁ ^ 2) ^ 2 * d₀ ^ 2 + 8 * (b₀ ^ 2 * (a₁ + b₁) ^ 2) * d₁ ^ 2 := hcs
    _ ≤ 8 * (1 + 2 * R ^ 2 + R ^ 4) * d₀ ^ 2 + 8 * (4 * R ^ 4) * d₁ ^ 2 := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1_le (by norm_num)) (sq_nonneg d₀)
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod_le (by norm_num)) (sq_nonneg d₁)
    _ ≤ (8 + 16 * R ^ 2 + 32 * R ^ 4) * (d₀ ^ 2 + d₁ ^ 2) := by
          linarith [mul_nonneg hR4 (sq_nonneg d₀), mul_nonneg hR2 (sq_nonneg d₁), sq_nonneg d₁]

/-- On any subset `C` of the closed ball of radius `R ≥ 0`,
`Papers.arxiv_2507_17272.quarticStarExample` has a
`(12 * R ^ 2 + 4)`-Lipschitz gradient. -/
theorem hasLipschitzGradOn_quarticStarExample_of_norm_le {C : Set (EuclideanSpace ℝ (Fin 2))}
    {R : ℝ} (hR : 0 ≤ R) (hC : ∀ x ∈ C, ‖x‖ ≤ R) :
    HasLipschitzGradOn C (12 * R ^ 2 + 4) quarticStarExample := by
  rw [hasLipschitzGradOn_iff]
  have hL_pos : 0 < 12 * R ^ 2 + 4 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (pow_nonneg hR 2)) (by norm_num)
  refine ⟨hL_pos, differentiable_quarticStarExample, fun x hx y hy ↦ ?_⟩
  have hx_sq : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 ≤ R ^ 2 := by
    have hnorm := mul_self_le_mul_self (norm_nonneg x) (hC x hx)
    have hsum : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    linarith [show ‖x‖ * ‖x‖ = ‖x‖ ^ 2 by ring, show R * R = R ^ 2 by ring]
  have hy_sq : (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2 ≤ R ^ 2 := by
    have hnorm := mul_self_le_mul_self (norm_nonneg y) (hC y hy)
    have hsum : ‖y‖ ^ 2 = (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    linarith [show ‖y‖ * ‖y‖ = ‖y‖ ^ 2 by ring, show R * R = R ^ 2 by ring]
  have hg₀_sq := quarticGradCoord_sq_le hR hx_sq hy_sq
  have hg₁_sq := quarticGradCoord_sq_le hR
    (by linarith : (x.ofLp 1) ^ 2 + (x.ofLp 0) ^ 2 ≤ R ^ 2)
    (by linarith : (y.ofLp 1) ^ 2 + (y.ofLp 0) ^ 2 ≤ R ^ 2)
  have hgrad_norm_sq : ‖gradient quarticStarExample x - gradient quarticStarExample y‖ ^ 2 =
      (2 * x.ofLp 0 * ((x.ofLp 1) ^ 2 + 1) - 2 * y.ofLp 0 * ((y.ofLp 1) ^ 2 + 1)) ^ 2 +
        (2 * x.ofLp 1 * ((x.ofLp 0) ^ 2 + 1) - 2 * y.ofLp 1 * ((y.ofLp 0) ^ 2 + 1)) ^ 2 := by
    rw [gradient_quarticStarExample, gradient_quarticStarExample, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hdiff_norm_sq : ‖x - y‖ ^ 2 =
      (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hsq_le : ‖gradient quarticStarExample x - gradient quarticStarExample y‖ ^ 2 ≤
      ((12 * R ^ 2 + 4) * ‖x - y‖) ^ 2 := by
    rw [hgrad_norm_sq, mul_pow, hdiff_norm_sq]
    have hcoef : 16 + 32 * R ^ 2 + 64 * R ^ 4 ≤ (12 * R ^ 2 + 4) ^ 2 := by
      have hR2 : 0 ≤ R ^ 2 := pow_nonneg hR 2
      have hR4 : 0 ≤ R ^ 4 := pow_nonneg hR 4
      linarith [show (12 * R ^ 2 + 4) ^ 2 = 16 + 96 * R ^ 2 + 144 * R ^ 4 by ring]
    have hsum_d_nn : 0 ≤ (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hstep1 :
        (2 * x.ofLp 0 * ((x.ofLp 1) ^ 2 + 1) - 2 * y.ofLp 0 * ((y.ofLp 1) ^ 2 + 1)) ^ 2 +
          (2 * x.ofLp 1 * ((x.ofLp 0) ^ 2 + 1) - 2 * y.ofLp 1 * ((y.ofLp 0) ^ 2 + 1)) ^ 2 ≤
        (16 + 32 * R ^ 2 + 64 * R ^ 4) *
          ((x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2) := by
      linarith
    exact hstep1.trans (mul_le_mul_of_nonneg_right hcoef hsum_d_nn)
  exact le_of_sq_le_sq hsq_le (mul_nonneg hL_pos.le (norm_nonneg (x - y)))

end QuarticStarExample

/-! ### Positively homogeneous functions of degree `r ≥ 1` -/

section PosHomog

private lemma apply_zero_eq_zero_of_posHomog {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    (hcont : ContinuousAt f 0) (hr : 1 ≤ r)
    (hhom : ∀ lam > 0, ∀ x, f (lam • x) = lam ^ r * f x) :
    f 0 = 0 := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hpath : Tendsto (fun t : ℝ ↦ t • (0 : EuclideanSpace ℝ (Fin n))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ t • (0 : EuclideanSpace ℝ (Fin n))) :=
      continuous_id.smul continuous_const
    have h0 : (0 : ℝ) • (0 : EuclideanSpace ℝ (Fin n)) = 0 := zero_smul ℝ 0
    exact (h0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht1 : Tendsto (fun t : ℝ ↦ f (t • (0 : EuclideanSpace ℝ (Fin n)))) (𝓝[>] 0) (𝓝 (f 0)) :=
    hcont.tendsto.comp hpath
  have ht2 : Tendsto (fun t : ℝ ↦ f (t • (0 : EuclideanSpace ℝ (Fin n)))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ t ^ r * f 0) :=
      (Real.continuous_rpow_const hr_pos.le).mul continuous_const
    have hbase : Tendsto (fun t : ℝ ↦ t ^ r * f 0) (𝓝[>] 0) (𝓝 0) := by
      have h0 : (0 : ℝ) ^ r * f 0 = 0 := by rw [Real.zero_rpow hr_pos.ne', zero_mul]
      exact (h0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hbase.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hhom t ht 0).symm
  exact tendsto_nhds_unique ht1 ht2

/-- If `f : EuclideanSpace ℝ (Fin n) → ℝ` is continuous at `0`, positively homogeneous of degree
`r ≥ 1` for positive scalars, and everywhere nonnegative, then `f 0 = 0`, `0` is a global minimizer
of `f` on `Set.univ`, and `f` satisfies the star-convexity secant inequality with respect to `0`. -/
theorem apply_combo_zero_le_of_posHomog {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    (hcont : ContinuousAt f 0) (hr : 1 ≤ r)
    (hhom : ∀ lam > 0, ∀ x, f (lam • x) = lam ^ r * f x) (hnonneg : ∀ x, 0 ≤ f x) :
    f 0 = 0 ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ globalMinSet Set.univ f ∧
      ∀ x, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        f (lam • (0 : EuclideanSpace ℝ (Fin n)) + (1 - lam) • x) ≤ lam * f 0 + (1 - lam) * f x := by
  have hf0 : f 0 = 0 := apply_zero_eq_zero_of_posHomog hcont hr hhom
  have hmin : (0 : EuclideanSpace ℝ (Fin n)) ∈ globalMinSet Set.univ f :=
    mem_globalMinSet_iff.mpr ⟨mem_univ 0, isMinOn_iff.mpr fun x _ ↦ by rw [hf0]; exact hnonneg x⟩
  refine ⟨hf0, hmin, fun x lam hlam ↦ ?_⟩
  rw [smul_zero, zero_add, hf0, mul_zero, zero_add]
  rcases eq_or_lt_of_le (sub_nonneg.mpr hlam.2) with hc_zero | hc_pos
  · rw [← hc_zero, zero_smul, hf0, zero_mul]
  · rw [hhom (1 - lam) hc_pos x]
    have hc_le_one : 1 - lam ≤ 1 := by linarith [hlam.1]
    have hrpow_le : (1 - lam) ^ r ≤ 1 - lam := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hc_pos hc_le_one hr
    exact mul_le_mul_of_nonneg_right hrpow_le (hnonneg x)

/-- If `f : EuclideanSpace ℝ (Fin n) → ℝ` is continuous at `0`, positively homogeneous of degree
`r ≥ 1` for positive scalars, and strictly positive away from `0`, then `f` is star-convex on
`Set.univ`. -/
theorem isStarConvexFunOn_univ_of_posHomog {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    (hcont : ContinuousAt f 0) (hr : 1 ≤ r)
    (hhom : ∀ lam > 0, ∀ x, f (lam • x) = lam ^ r * f x) (hpos : ∀ x, x ≠ 0 → 0 < f x) :
    IsStarConvexFunOn Set.univ f := by
  have hf0 : f 0 = 0 := apply_zero_eq_zero_of_posHomog hcont hr hhom
  have hnonneg : ∀ x, 0 ≤ f x := fun x ↦ by
    by_cases hx : x = 0
    · rw [hx, hf0]
    · exact (hpos x hx).le
  have hzero := apply_combo_zero_le_of_posHomog hcont hr hhom hnonneg
  refine isStarConvexFunOn_of_strict_min convex_univ (mem_univ 0)
    (fun x _ hx ↦ by rw [hf0]; exact hpos x hx) fun x _ lam hlam ↦ hzero.2.2 x lam hlam

/-- Counterexample showing that a continuous, nonnegative function on `EuclideanSpace ℝ (Fin 2)`
that is positively homogeneous of degree `4 ≥ 1` need not be star-convex on `Set.univ`: the
polynomial `f(s, t) = s^2 * t^2` vanishes on both coordinate axes, so its global minimizer set is
not convex. -/
theorem exists_counterexample_posHomog_not_starConvex :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      Continuous f ∧ (∀ x, 0 ≤ f x) ∧ (∀ lam > 0, ∀ x, f (lam • x) = lam ^ (4 : ℝ) * f x) ∧
        ¬ IsStarConvexFunOn Set.univ f := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x.ofLp 0) ^ 2 * (x.ofLp 1) ^ 2
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) :=
      PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) :=
      PiLp.continuous_apply 2 _ 1
    exact (hc0.pow 2).mul (hc1.pow 2)
  · intro x
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro lam _ x
    have hrpow : lam ^ (4 : ℝ) = lam ^ (4 : ℕ) := by norm_cast
    rw [hrpow]
    simp only [f, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro hstar
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have he₀_min : e₀ ∈ globalMinSet Set.univ f := by
      refine mem_globalMinSet_iff.mpr ⟨mem_univ e₀, isMinOn_iff.mpr fun y _ ↦ ?_⟩
      have h0 : f e₀ = 0 := by simp [f, e₀]
      rw [h0]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsec := hstar.apply_combo_le he₀_min (mem_univ e₁) (lam := 1 / 2)
      ⟨by norm_num, by norm_num⟩
    simp only [f, e₀, e₁, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul] at hsec
    norm_num at hsec

end PosHomog

/-! ### `ℓ_p` power sums and geometric mean -/

section LpAndGeomMean

/-- The `ℓ_p` power-sum functional `f_p(x) = (∑ i, |x_i|^p)^(1 / p)` on
`EuclideanSpace ℝ (Fin n)`. -/
def lpQuasiNorm {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, |x.ofLp i| ^ p) ^ (1 / p)

/-- Definitional expansion of `Papers.arxiv_2507_17272.lpQuasiNorm`. -/
theorem lpQuasiNorm_def {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lpQuasiNorm p x = (∑ i : Fin n, |x.ofLp i| ^ p) ^ (1 / p) := by
  rw [lpQuasiNorm]

@[simp, grind =]
theorem lpQuasiNorm_zero_of_pos {n : ℕ} {p : ℝ} (hp : 0 < p) :
    lpQuasiNorm p (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [lpQuasiNorm_def]
  have hsum : (∑ i : Fin n, |(0 : EuclideanSpace ℝ (Fin n)).ofLp i| ^ p) = 0 := by
    simp [Real.zero_rpow hp.ne']
  rw [hsum, Real.zero_rpow (one_div_ne_zero hp.ne')]

/-- For every `0 < p` and dimension `n`, the global minimizer set of
`Papers.arxiv_2507_17272.lpQuasiNorm p` on
`Set.univ` is `{0}`. -/
theorem globalMinSet_univ_lpQuasiNorm {n : ℕ} {p : ℝ} (hp : 0 < p) :
    globalMinSet Set.univ (lpQuasiNorm p : EuclideanSpace ℝ (Fin n) → ℝ) = {0} := by
  refine globalMinSet_eq_singleton_of_strict_min (mem_univ 0) fun x _ hx ↦ ?_
  rw [lpQuasiNorm_zero_of_pos hp, lpQuasiNorm_def]
  have hex : ∃ i : Fin n, x.ofLp i ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply hx
    ext i
    simpa using h_all i
  rcases hex with ⟨i₀, hi₀⟩
  have hterm_pos : 0 < |x.ofLp i₀| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hi₀) p
  have hsum_pos : 0 < ∑ i : Fin n, |x.ofLp i| ^ p :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i₀))
  exact Real.rpow_pos_of_pos hsum_pos (1 / p)

/-- For every `0 < p` and dimension `n`, `Papers.arxiv_2507_17272.lpQuasiNorm p` is star-convex on
`Set.univ`. -/
theorem isStarConvexFunOn_univ_lpQuasiNorm {n : ℕ} {p : ℝ} (hp : 0 < p) :
    IsStarConvexFunOn Set.univ (lpQuasiNorm p : EuclideanSpace ℝ (Fin n) → ℝ) := by
  refine isStarConvexFunOn_of_strict_min convex_univ (mem_univ (0 : EuclideanSpace ℝ (Fin n)))
    (fun x _ hx ↦ ?_) fun x _ lam hlam ↦ ?_
  · rw [lpQuasiNorm_zero_of_pos hp, lpQuasiNorm_def]
    have hex : ∃ i : Fin n, x.ofLp i ≠ 0 := by
      by_contra h_all
      push Not at h_all
      apply hx
      ext i
      simpa using h_all i
    rcases hex with ⟨i₀, hi₀⟩
    have hsum_pos : 0 < ∑ i : Fin n, |x.ofLp i| ^ p :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hi₀) p)
        (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i₀))
    exact Real.rpow_pos_of_pos hsum_pos (1 / p)
  · rw [smul_zero, zero_add, lpQuasiNorm_zero_of_pos hp, mul_zero, zero_add]
    rcases eq_or_lt_of_le (sub_nonneg.mpr hlam.2) with hc_zero | hc_pos
    · rw [← hc_zero, zero_smul, lpQuasiNorm_zero_of_pos hp, zero_mul]
    · rw [lpQuasiNorm_def, lpQuasiNorm_def]
      have hsum_eq : (∑ i : Fin n, |((1 - lam) • x).ofLp i| ^ p) =
          (1 - lam) ^ p * ∑ i : Fin n, |x.ofLp i| ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc_pos]
        exact Real.mul_rpow hc_pos.le (abs_nonneg _)
      rw [hsum_eq, Real.mul_rpow (Real.rpow_nonneg hc_pos.le p)
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
        ← Real.rpow_mul hc_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- For every `1 ≤ p` and dimension `n`, `Papers.arxiv_2507_17272.lpQuasiNorm p` is convex on
`Set.univ` (coinciding with the `ℓ_p` norm on `ℝ^n`). -/
theorem convexOn_univ_lpQuasiNorm_of_one_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpQuasiNorm p : EuclideanSpace ℝ (Fin n) → ℝ) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) :=
    { toFun := fun x ↦ WithLp.toLp (ENNReal.ofReal p) x.ofLp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hconv : ConvexOn ℝ Set.univ (fun x ↦ ‖L x‖) := by
    have h := (convexOn_univ_norm
      (E := PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ))).comp_linearMap L
    rwa [Set.preimage_univ] at h
  refine hconv.congr fun x _ ↦ ?_
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_le_one.trans hp)
  dsimp only
  rw [PiLp.norm_eq_sum (hpt.symm ▸ zero_lt_one.trans_le hp), hpt, lpQuasiNorm_def]
  simp only [Real.norm_eq_abs]
  rfl

/-- For `p = 1 / 2` on `EuclideanSpace ℝ (Fin 2)`, `Papers.arxiv_2507_17272.lpQuasiNorm (1 / 2)`
is not convex
on `Set.univ`. -/
theorem not_convexOn_univ_lpQuasiNorm_half :
    ¬ ConvexOn ℝ Set.univ (lpQuasiNorm (1 / 2) : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  intro hconv
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  let q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 2
  have hmid := hconv.2 (mem_univ p) (mem_univ q)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hhp : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hp_val : lpQuasiNorm (1 / 2) p = 2 := by
    rw [lpQuasiNorm_def, Fin.sum_univ_two]
    have hp0 : p.ofLp 0 = 2 := by simp [p]
    have hp1 : p.ofLp 1 = 0 := by simp [p]
    rw [hp0, hp1, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_zero, Real.zero_rpow hhp, add_zero,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hq_val : lpQuasiNorm (1 / 2) q = 2 := by
    rw [lpQuasiNorm_def, Fin.sum_univ_two]
    have hq0 : q.ofLp 0 = 0 := by simp [q]
    have hq1 : q.ofLp 1 = 2 := by simp [q]
    rw [hq0, hq1, abs_zero, Real.zero_rpow hhp, abs_of_pos (by norm_num : (0 : ℝ) < 2), zero_add,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hm_val : lpQuasiNorm (1 / 2) ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) = 4 := by
    rw [lpQuasiNorm_def, Fin.sum_univ_two]
    simp only [p, q, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul]
    norm_num
  rw [hp_val, hq_val, hm_val] at hmid
  norm_num at hmid

/-- The coordinatewise geometric mean `f_0(x) = (∏ i, |x_i|)^(1 / n)` on
`EuclideanSpace ℝ (Fin n)`. -/
def geomMeanAbs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∏ i : Fin n, |x.ofLp i|) ^ (1 / (n : ℝ))

/-- Definitional expansion of `Papers.arxiv_2507_17272.geomMeanAbs`. -/
theorem geomMeanAbs_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    geomMeanAbs x = (∏ i : Fin n, |x.ofLp i|) ^ (1 / (n : ℝ)) := by
  rw [geomMeanAbs]

@[simp, grind =]
theorem geomMeanAbs_zero_of_pos {n : ℕ} (hn : 1 ≤ n) :
    geomMeanAbs (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [geomMeanAbs_def]
  have hprod : (∏ i : Fin n, |(0 : EuclideanSpace ℝ (Fin n)).ofLp i|) = 0 := by
    simp only [PiLp.zero_apply, abs_zero, Finset.prod_const, Finset.card_fin]
    exact zero_pow (by omega)
  have hn_ne : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [hprod, Real.zero_rpow hn_ne]

/-- On `EuclideanSpace ℝ (Fin 2)`, the geometric mean `Papers.arxiv_2507_17272.geomMeanAbs` (`p =
0`) is not
star-convex on `Set.univ` because it vanishes on both coordinate axes while being strictly positive
at `(1 / 2, 1 / 2)`. -/
theorem not_isStarConvexFunOn_univ_geomMeanAbs_fin2 :
    ¬ IsStarConvexFunOn Set.univ (geomMeanAbs : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  intro hstar
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_zero : geomMeanAbs e₀ = 0 := by
    rw [geomMeanAbs_def, Fin.prod_univ_two]
    simp [e₀]
  have he₁_zero : geomMeanAbs e₁ = 0 := by
    rw [geomMeanAbs_def, Fin.prod_univ_two]
    simp [e₁]
  have he₀_min : e₀ ∈ globalMinSet Set.univ geomMeanAbs := by
    refine mem_globalMinSet_iff.mpr ⟨mem_univ e₀, isMinOn_iff.mpr fun y _ ↦ ?_⟩
    rw [he₀_zero, geomMeanAbs_def]
    exact Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ abs_nonneg _) _
  have hsec := hstar.apply_combo_le he₀_min (mem_univ e₁) (lam := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  rw [he₀_zero, he₁_zero] at hsec
  have hmid_pos : 0 < geomMeanAbs ((1 / 2 : ℝ) • e₀ + (1 - 1 / 2 : ℝ) • e₁) := by
    rw [geomMeanAbs_def, Fin.prod_univ_two]
    simp only [e₀, e₁, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul]
    exact Real.rpow_pos_of_pos (by norm_num) _
  linarith

end LpAndGeomMean

/-! ### Fractional and superlinear powers of the Euclidean norm -/

section NormRpow

/-- The radial power function `f_r(x) = ‖x‖^r` on `EuclideanSpace ℝ (Fin n)`. -/
def normRpow {n : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ r

/-- Definitional expansion of `Papers.arxiv_2507_17272.normRpow`. -/
theorem normRpow_def {n : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    normRpow r x = ‖x‖ ^ r := by
  rw [normRpow]

@[simp, grind =]
theorem normRpow_zero_of_pos {n : ℕ} {r : ℝ} (hr : 0 < r) :
    normRpow r (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [normRpow_def, norm_zero, Real.zero_rpow hr.ne']

/-- For every `0 < r` and dimension `n`, the global minimizer set of
`Papers.arxiv_2507_17272.normRpow r` on
`Set.univ` is `{0}`. -/
theorem globalMinSet_univ_normRpow_of_pos {n : ℕ} {r : ℝ} (hr : 0 < r) :
    globalMinSet Set.univ (normRpow r : EuclideanSpace ℝ (Fin n) → ℝ) = {0} := by
  refine globalMinSet_eq_singleton_of_strict_min (mem_univ 0) fun x _ hx ↦ ?_
  rw [normRpow_zero_of_pos hr, normRpow_def]
  exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) r

/-- For `1 ≤ n` and `0 < r < 1`, `Papers.arxiv_2507_17272.normRpow r` is not star-convex on
`Set.univ`. -/
theorem not_isStarConvexFunOn_univ_normRpow_of_lt_one {n : ℕ} {r : ℝ}
    (hn : 1 ≤ n) (hr₀ : 0 < r) (hr₁ : r < 1) :
    ¬ IsStarConvexFunOn Set.univ (normRpow r : EuclideanSpace ℝ (Fin n) → ℝ) := by
  intro hstar
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have h0_min : (0 : EuclideanSpace ℝ (Fin n)) ∈ globalMinSet Set.univ (normRpow r) := by
    rw [globalMinSet_univ_normRpow_of_pos hr₀]
    exact mem_singleton 0
  have hsec := hstar.apply_combo_le h0_min (mem_univ e₀) (lam := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  rw [smul_zero, zero_add, normRpow_zero_of_pos hr₀, mul_zero, zero_add,
    normRpow_def, normRpow_def, norm_smul, he₀_norm, Real.one_rpow, mul_one, mul_one] at hsec
  have hnorm_half : ‖(1 - 1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  have hsub : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hnorm_half, hsub] at hsec
  have hlt : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ r := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (x := 1 / 2) (y := 1) (z := r)
      (by norm_num) (by norm_num) hr₁
  linarith

/-- For `1 ≤ n` and `0 < r`, `Papers.arxiv_2507_17272.normRpow r` is not concave on `Set.univ`
because it
attains a strict minimum at the midpoint `0` of `e₀` and `-e₀`. -/
theorem not_concaveOn_univ_normRpow_of_pos {n : ℕ} {r : ℝ} (hn : 1 ≤ n) (hr₀ : 0 < r) :
    ¬ ConcaveOn ℝ Set.univ (normRpow r : EuclideanSpace ℝ (Fin n) → ℝ) := by
  intro hconc
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hmid := hconc.2 (mem_univ e₀) (mem_univ (-e₀))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • -e₀ = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [hcomb, normRpow_zero_of_pos hr₀, normRpow_def, normRpow_def, norm_neg, he₀_norm,
    Real.one_rpow] at hmid
  norm_num at hmid

/-- For every `1 ≤ r` and dimension `n`, `Papers.arxiv_2507_17272.normRpow r` is star-convex on
`Set.univ`. -/
theorem isStarConvexFunOn_univ_normRpow_of_one_le {n : ℕ} {r : ℝ} (hr : 1 ≤ r) :
    IsStarConvexFunOn Set.univ (normRpow r : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have hr_nonneg : 0 ≤ r := zero_le_one.trans hr
  have hcont : Continuous (normRpow r : EuclideanSpace ℝ (Fin n) → ℝ) := by
    have hfun : (normRpow r : EuclideanSpace ℝ (Fin n) → ℝ) =
        (fun t : ℝ ↦ t ^ r) ∘ norm := funext fun x ↦ normRpow_def r x
    rw [hfun]
    exact (Real.continuous_rpow_const hr_nonneg).comp continuous_norm
  refine isStarConvexFunOn_univ_of_posHomog hcont.continuousAt hr
    (fun lam hlam x ↦ ?_) fun x hx ↦ ?_
  · rw [normRpow_def, normRpow_def, norm_smul, Real.norm_of_nonneg hlam.le,
      Real.mul_rpow hlam.le (norm_nonneg x)]
  · rw [normRpow_def]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) r

end NormRpow

/-! ### Weighted squared distance to star-shaped closed sets -/

section WeightedSqInfDist

/-- Weighted sum of squared Euclidean distances to a finite family of sets `S : Fin m → Set ℝ^n`:
`f(x) = ∑ i, w_i * Metric.infDist x (S i) ^ 2`. -/
def weightedSqInfDist {m n : ℕ} (S : Fin m → Set (EuclideanSpace ℝ (Fin n))) (w : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin m, w i * Metric.infDist x (S i) ^ 2

/-- Definitional expansion of `Papers.arxiv_2507_17272.weightedSqInfDist`. -/
theorem weightedSqInfDist_def {m n : ℕ} (S : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weightedSqInfDist S w x = ∑ i : Fin m, w i * Metric.infDist x (S i) ^ 2 := by
  rw [weightedSqInfDist]

/-- `Papers.arxiv_2507_17272.weightedSqInfDist` vanishes at every point `xStar` in the common
intersection
`⋂ i, S i`. -/
theorem weightedSqInfDist_eq_zero_of_mem_iInter {m n : ℕ}
    {S : Fin m → Set (EuclideanSpace ℝ (Fin n))} {w : Fin m → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ ⋂ i, S i) :
    weightedSqInfDist S w xStar = 0 := by
  rw [weightedSqInfDist_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Metric.infDist_zero_of_mem (Set.mem_iInter.mp hxStar i)]
  ring

/-- When nonnegative weights `w` sum to `1` and `xStar ∈ ⋂ i, S i`, the weighted squared distance
`Papers.arxiv_2507_17272.weightedSqInfDist S w x` is bounded above by `‖x - xStar‖ ^ 2`. -/
theorem weightedSqInfDist_le_norm_sub_sq {m n : ℕ}
    {S : Fin m → Set (EuclideanSpace ℝ (Fin n))} {w : Fin m → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hxStar : xStar ∈ ⋂ i, S i) (x : EuclideanSpace ℝ (Fin n)) :
    weightedSqInfDist S w x ≤ ‖x - xStar‖ ^ 2 := by
  rw [weightedSqInfDist_def]
  calc
    ∑ i : Fin m, w i * Metric.infDist x (S i) ^ 2
        ≤ ∑ i : Fin m, w i * ‖x - xStar‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
          have hle : Metric.infDist x (S i) ≤ ‖x - xStar‖ := by
            rw [← dist_eq_norm]
            exact Metric.infDist_le_dist_of_mem (Set.mem_iInter.mp hxStar i)
          exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2
    _ = (∑ i : Fin m, w i) * ‖x - xStar‖ ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = ‖x - xStar‖ ^ 2 := by rw [hsum, one_mul]

/-- If each `S i` is closed and star-shaped (`StarConvex ℝ xStar`) with respect to a point
`xStar ∈ ⋂ i, S i` and `0 ≤ w i` for all `i`, then `Papers.arxiv_2507_17272.weightedSqInfDist S w`
vanishes at
`xStar` and satisfies the star-convexity secant inequality along every segment toward `xStar`. -/
theorem apply_combo_le_weightedSqInfDist {m n : ℕ}
    {S : Fin m → Set (EuclideanSpace ℝ (Fin n))} {w : Fin m → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hclosed : ∀ i, IsClosed (S i)) (hw : ∀ i, 0 ≤ w i)
    (hxStar : xStar ∈ ⋂ i, S i) (hstar : ∀ i, StarConvex ℝ xStar (S i)) :
    weightedSqInfDist S w xStar = 0 ∧
      ∀ x, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        weightedSqInfDist S w (lam • xStar + (1 - lam) • x) ≤
          lam * weightedSqInfDist S w xStar + (1 - lam) * weightedSqInfDist S w x := by
  have hf_zero : weightedSqInfDist S w xStar = 0 :=
    weightedSqInfDist_eq_zero_of_mem_iInter hxStar
  refine ⟨hf_zero, fun x lam hlam ↦ ?_⟩
  rw [hf_zero, mul_zero, zero_add, weightedSqInfDist_def, weightedSqInfDist_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hxStar_i : xStar ∈ S i := Set.mem_iInter.mp hxStar i
  obtain ⟨y, hy_mem, hy_dist⟩ := (hclosed i).exists_infDist_eq_dist ⟨xStar, hxStar_i⟩ x
  have hc0 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have hz_mem : lam • xStar + (1 - lam) • y ∈ S i :=
    hstar i hy_mem hlam.1 hc0 (add_sub_cancel _ _)
  have hdist_le : Metric.infDist (lam • xStar + (1 - lam) • x) (S i) ≤
      (1 - lam) * Metric.infDist x (S i) := by
    calc
      Metric.infDist (lam • xStar + (1 - lam) • x) (S i)
          ≤ dist (lam • xStar + (1 - lam) • x) (lam • xStar + (1 - lam) • y) :=
            Metric.infDist_le_dist_of_mem hz_mem
      _ = ‖(1 - lam) • (x - y)‖ := by
            rw [dist_eq_norm]
            congr 1
            module
      _ = (1 - lam) * Metric.infDist x (S i) := by
            rw [norm_smul, Real.norm_of_nonneg hc0, ← dist_eq_norm, hy_dist]
  have hsq_le : Metric.infDist (lam • xStar + (1 - lam) • x) (S i) ^ 2 ≤
      (1 - lam) * Metric.infDist x (S i) ^ 2 := by
    have hpow := pow_le_pow_left₀ Metric.infDist_nonneg hdist_le 2
    have hc_sq : (1 - lam) ^ 2 ≤ 1 - lam := by nlinarith [hlam.1, hlam.2]
    calc
      Metric.infDist (lam • xStar + (1 - lam) • x) (S i) ^ 2
          ≤ ((1 - lam) * Metric.infDist x (S i)) ^ 2 := hpow
      _ = (1 - lam) ^ 2 * Metric.infDist x (S i) ^ 2 := mul_pow _ _ 2
      _ ≤ (1 - lam) * Metric.infDist x (S i) ^ 2 :=
          mul_le_mul_of_nonneg_right hc_sq (sq_nonneg _)
  calc
    w i * Metric.infDist (lam • xStar + (1 - lam) • x) (S i) ^ 2
        ≤ w i * ((1 - lam) * Metric.infDist x (S i) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le (hw i)
    _ = (1 - lam) * (w i * Metric.infDist x (S i) ^ 2) := by ring

/-- When `(⋂ i, S i)` is nonempty, each `S i` is closed and star-shaped with respect to every point
of `⋂ i, S i`, and the strictly positive weights `w` sum to `1`, the global minimizer set of
`Papers.arxiv_2507_17272.weightedSqInfDist S w` on `Set.univ` is `⋂ i, S i` and
`Papers.arxiv_2507_17272.weightedSqInfDist S w` is star-convex on `Set.univ`. -/
theorem isStarConvexFunOn_univ_weightedSqInfDist {m n : ℕ}
    {S : Fin m → Set (EuclideanSpace ℝ (Fin n))} {w : Fin m → ℝ}
    (hne : (⋂ i, S i).Nonempty) (hclosed : ∀ i, IsClosed (S i))
    (hstar : ∀ xStar ∈ ⋂ i, S i, ∀ i, StarConvex ℝ xStar (S i))
    (hsum : ∑ i, w i = 1) (hw : ∀ i, 0 < w i) :
    globalMinSet Set.univ (weightedSqInfDist S w) = ⋂ i, S i ∧
      IsStarConvexFunOn Set.univ (weightedSqInfDist S w) := by
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hw i).le
  have hf_nn : ∀ x, 0 ≤ weightedSqInfDist S w x := fun x ↦ by
    rw [weightedSqInfDist_def]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (sq_nonneg _)
  have hf_zero_of_mem : ∀ xStar ∈ ⋂ i, S i, weightedSqInfDist S w xStar = 0 :=
    fun xStar hxStar ↦ by
      refine le_antisymm ?_ (hf_nn xStar)
      simpa using weightedSqInfDist_le_norm_sub_sq hw_nn hsum hxStar xStar
  have hmin_eq : globalMinSet Set.univ (weightedSqInfDist S w) = ⋂ i, S i := by
    rcases hne with ⟨x₀, hx₀⟩
    ext x
    simp only [mem_globalMinSet_iff, mem_univ, true_and, isMinOn_iff]
    refine ⟨fun hmin ↦ Set.mem_iInter.mpr fun i ↦ ?_, fun hx y _ ↦ ?_⟩
    · have hle0 : weightedSqInfDist S w x ≤ 0 := by
        simpa [hf_zero_of_mem x₀ hx₀] using hmin x₀ (mem_univ x₀)
      have heq0 : weightedSqInfDist S w x = 0 := le_antisymm hle0 (hf_nn x)
      rw [weightedSqInfDist_def] at heq0
      have hterm0 : w i * Metric.infDist x (S i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (hw_nn j) (sq_nonneg _))).mp
          heq0 i (Finset.mem_univ i)
      have hsq0 : Metric.infDist x (S i) ^ 2 = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left (hw i).ne'
      have hdist0 : Metric.infDist x (S i) = 0 := sq_eq_zero_iff.mp hsq0
      exact ((hclosed i).mem_iff_infDist_zero ⟨x₀, Set.mem_iInter.mp hx₀ i⟩).mpr hdist0
    · rw [hf_zero_of_mem x hx]
      exact hf_nn y
  refine ⟨hmin_eq, ?_⟩
  rw [isStarConvexFunOn_iff]
  refine ⟨convex_univ, hmin_eq.symm ▸ hne, fun xStar hxStar x _ lam hlam ↦ ?_⟩
  rw [hmin_eq] at hxStar
  exact (apply_combo_le_weightedSqInfDist hclosed hw_nn hxStar (hstar xStar hxStar)).2 x lam hlam

/-- Auxiliary coordinate cross `{(s, t) ∈ ℝ^2 | s = 0 ∨ t = 0}` used in planar weighted-distance
witnesses. -/
private def coordCross : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x.ofLp 0 = 0 ∨ x.ofLp 1 = 0}

private lemma isClosed_coordCross : IsClosed coordCross := by
  have h0 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 = 0} :=
    isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 = 0} :=
    isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const
  exact h0.union h1

private lemma zero_mem_coordCross : (0 : EuclideanSpace ℝ (Fin 2)) ∈ coordCross :=
  Or.inl rfl

private lemma starConvex_zero_coordCross : StarConvex ℝ 0 coordCross := by
  intro x hx a b _ _ _
  rw [smul_zero, zero_add]
  rcases hx with hx0 | hx1
  · exact Or.inl (by simp [hx0])
  · exact Or.inr (by simp [hx1])

private lemma half_le_infDist_half_coordCross :
    (1 / 2 : ℝ) ≤ Metric.infDist
      ((1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
        (1 / 2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)) coordCross := by
  refine (Metric.le_infDist ⟨0, zero_mem_coordCross⟩).mpr fun y hy ↦ ?_
  set m : EuclideanSpace ℝ (Fin 2) :=
    (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
      (1 / 2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
  have hm0 : m.ofLp 0 = 1 / 2 := by simp [m]
  have hm1 : m.ofLp 1 = 1 / 2 := by simp [m]
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ dist m y ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hm0, hm1]
    rcases hy with hy0 | hy1
    · rw [hy0]
      nlinarith [sq_nonneg (1 / 2 - y.ofLp 1)]
    · rw [hy1]
      nlinarith [sq_nonneg (1 / 2 - y.ofLp 0)]
  exact le_of_sq_le_sq hsq dist_nonneg

/-- Concrete two-set witness in `EuclideanSpace ℝ (Fin 2)` (coordinate cross and `{0}` with weights
`4 / 5` and `1 / 5`) satisfying all hypotheses of
`Papers.arxiv_2507_17272.isStarConvexFunOn_univ_weightedSqInfDist` such that `weightedSqInfDist S
w` is
star-convex on `Set.univ` yet not convex on `Set.univ`. -/
theorem exists_nonconvex_starConvex_weightedSqInfDist :
    ∃ (S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))) (w : Fin 2 → ℝ),
      (⋂ i, S i).Nonempty ∧
      (∀ i, IsClosed (S i)) ∧
      (∀ xStar ∈ ⋂ i, S i, ∀ i, StarConvex ℝ xStar (S i)) ∧
      ∑ i, w i = 1 ∧
      (∀ i, 0 < w i) ∧
      IsStarConvexFunOn Set.univ (weightedSqInfDist S w) ∧
      ¬ ConvexOn ℝ Set.univ (weightedSqInfDist S w) := by
  let S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := ![coordCross, {0}]
  let w : Fin 2 → ℝ := ![4 / 5, 1 / 5]
  have hInter : (⋂ i, S i) = {0} := by
    ext x
    simp only [Set.mem_iInter, Fin.forall_fin_two, S, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_singleton_iff]
    exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hx ▸ zero_mem_coordCross, hx⟩⟩
  have hne : (⋂ i, S i).Nonempty := by
    rw [hInter]
    exact singleton_nonempty 0
  have hclosed : ∀ i, IsClosed (S i) := by
    rw [Fin.forall_fin_two]
    exact ⟨isClosed_coordCross, isClosed_singleton⟩
  have hstar : ∀ xStar ∈ ⋂ i, S i, ∀ i, StarConvex ℝ xStar (S i) := by
    intro xStar hxStar
    rw [hInter, mem_singleton_iff] at hxStar
    subst hxStar
    rw [Fin.forall_fin_two]
    exact ⟨starConvex_zero_coordCross, (convex_singleton 0).starConvex (mem_singleton 0)⟩
  have hsum : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_two]
    norm_num [w]
  have hw : ∀ i, 0 < w i := by
    rw [Fin.forall_fin_two]
    norm_num [w]
  have hsc := (isStarConvexFunOn_univ_weightedSqInfDist hne hclosed hstar hsum hw).2
  refine ⟨S, w, hne, hclosed, hstar, hsum, hw, hsc, ?_⟩
  intro hconv
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hmid := hconv.2 (mem_univ e₀) (mem_univ e₁)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have he₀_cross : e₀ ∈ coordCross := Or.inr (by simp [e₀])
  have he₁_cross : e₁ ∈ coordCross := Or.inl (by simp [e₁])
  have hfe₀ : weightedSqInfDist S w e₀ = 1 / 5 := by
    rw [weightedSqInfDist_def, Fin.sum_univ_two]
    simp [S, w, Metric.infDist_zero_of_mem he₀_cross, e₀]
  have hfe₁ : weightedSqInfDist S w e₁ = 1 / 5 := by
    rw [weightedSqInfDist_def, Fin.sum_univ_two]
    simp [S, w, Metric.infDist_zero_of_mem he₁_cross, e₁]
  set m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁
  have hm_cross_sq : (1 / 4 : ℝ) ≤ Metric.infDist m coordCross ^ 2 := by
    have hle : (1 / 2 : ℝ) ≤ Metric.infDist m coordCross := half_le_infDist_half_coordCross
    nlinarith [Metric.infDist_nonneg (x := m) (s := coordCross)]
  have hm_zero_sq : Metric.infDist m {0} ^ 2 = 1 / 2 := by
    rw [Metric.infDist_singleton, dist_zero_right, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [m, e₀, e₁, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    norm_num
  have hfm_ge : (3 / 10 : ℝ) ≤ weightedSqInfDist S w m := by
    rw [weightedSqInfDist_def, Fin.sum_univ_two]
    simp only [S, w, Matrix.cons_val_zero, Matrix.cons_val_one, hm_zero_sq]
    linarith
  rw [hfe₀, hfe₁] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

/-- Counterexample showing that if one weight vanishes (`w = ![1, 0]` with `w_i ≥ 0` and
`∑ i, w_i = 1`), `Papers.arxiv_2507_17272.weightedSqInfDist S w` can fail to have `⋂ i, S i` as
its global
minimizer set and can fail to be star-convex on `Set.univ`, even when each `S i` is nonempty,
closed, and star-shaped with respect to every point in `⋂ i, S i`. -/
theorem exists_counterexample_zero_weight_weightedSqInfDist :
    ∃ (S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))) (w : Fin 2 → ℝ),
      (∀ i, (S i).Nonempty) ∧
      (⋂ i, S i).Nonempty ∧
      (∀ i, IsClosed (S i)) ∧
      (∀ xStar ∈ ⋂ i, S i, ∀ i, StarConvex ℝ xStar (S i)) ∧
      ∑ i, w i = 1 ∧
      (∀ i, 0 ≤ w i) ∧
      globalMinSet Set.univ (weightedSqInfDist S w) ≠ ⋂ i, S i ∧
      ¬ IsStarConvexFunOn Set.univ (weightedSqInfDist S w) := by
  let S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := ![coordCross, {0}]
  let w : Fin 2 → ℝ := ![1, 0]
  have hInter : (⋂ i, S i) = {0} := by
    ext x
    simp only [Set.mem_iInter, Fin.forall_fin_two, S, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_singleton_iff]
    exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hx ▸ zero_mem_coordCross, hx⟩⟩
  have hS_ne : ∀ i, (S i).Nonempty := by
    rw [Fin.forall_fin_two]
    exact ⟨⟨0, zero_mem_coordCross⟩, singleton_nonempty 0⟩
  have hne : (⋂ i, S i).Nonempty := by
    rw [hInter]
    exact singleton_nonempty 0
  have hclosed : ∀ i, IsClosed (S i) := by
    rw [Fin.forall_fin_two]
    exact ⟨isClosed_coordCross, isClosed_singleton⟩
  have hstar : ∀ xStar ∈ ⋂ i, S i, ∀ i, StarConvex ℝ xStar (S i) := by
    intro xStar hxStar
    rw [hInter, mem_singleton_iff] at hxStar
    subst hxStar
    rw [Fin.forall_fin_two]
    exact ⟨starConvex_zero_coordCross, (convex_singleton 0).starConvex (mem_singleton 0)⟩
  have hsum : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_two]
    norm_num [w]
  have hw_nn : ∀ i, 0 ≤ w i := by
    rw [Fin.forall_fin_two]
    norm_num [w]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_cross : e₀ ∈ coordCross := Or.inr (by simp [e₀])
  have he₁_cross : e₁ ∈ coordCross := Or.inl (by simp [e₁])
  have hfe₀ : weightedSqInfDist S w e₀ = 0 := by
    rw [weightedSqInfDist_def, Fin.sum_univ_two]
    simp [S, w, Metric.infDist_zero_of_mem he₀_cross]
  have hfe₁ : weightedSqInfDist S w e₁ = 0 := by
    rw [weightedSqInfDist_def, Fin.sum_univ_two]
    simp [S, w, Metric.infDist_zero_of_mem he₁_cross]
  have he₀_min : e₀ ∈ globalMinSet Set.univ (weightedSqInfDist S w) := by
    refine mem_globalMinSet_iff.mpr ⟨mem_univ e₀, isMinOn_iff.mpr fun y _ ↦ ?_⟩
    rw [hfe₀, weightedSqInfDist_def, Fin.sum_univ_two]
    simp only [S, w, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero]
    exact sq_nonneg _
  refine ⟨S, w, hS_ne, hne, hclosed, hstar, hsum, hw_nn, ?_, ?_⟩
  · intro heq
    rw [heq, hInter, mem_singleton_iff] at he₀_min
    have h1 : e₀.ofLp 0 = 0 := by simp [he₀_min]
    have h2 : e₀.ofLp 0 = 1 := by simp [e₀]
    linarith
  · intro hsc
    have hsec := hsc.apply_combo_le he₀_min (mem_univ e₁) (lam := 1 / 2)
      ⟨by norm_num, by norm_num⟩
    rw [hfe₀, hfe₁] at hsec
    have hsub : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [hsub] at hsec
    have hm_le : (1 / 2 : ℝ) ≤ Metric.infDist ((1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁) coordCross :=
      half_le_infDist_half_coordCross
    have hfm_ge : (1 / 4 : ℝ) ≤ weightedSqInfDist S w ((1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁) := by
      rw [weightedSqInfDist_def, Fin.sum_univ_two]
      simp only [S, w, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero]
      nlinarith [Metric.infDist_nonneg (x := (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁)
        (s := coordCross)]
    linarith

end WeightedSqInfDist

end Papers.arxiv_2507_17272

end

end
