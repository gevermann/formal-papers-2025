module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fanchen Meng, "The vanishing viscosity process
   for an eikonal equation in the radially symmetric setting", arXiv:2508.13230 (v1, 2025-08-17),
   https://arxiv.org/abs/2508.13230. Original paper copyright (c) 2025 Fanchen Meng, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2508_13230.ConvergenceAndRate

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Uniqueness and Vanishing-Viscosity Selection for a Nonnegative Eikonal Equation

This module formalizes Example 5.6 (and Figures 5.2, 5.3, and 5.4) of Fanchen Meng, *The vanishing
viscosity process for an eikonal equation in the radially symmetric setting* (`arXiv:2508.13230v1`),
exhibiting two distinct radially symmetric viscosity solutions `u₁ < u₂` on `(-1, 1)` to the
one-dimensional homogeneous-Dirichlet eikonal problem
$$
\begin{cases}
  |u'(x)| = f(x) & \text{in } (-1, 1), \\
  u(-1) = u(1) = 0,
\end{cases}
$$
with continuous, merely nonnegative right-hand side `f(x) = ||x| - 1/2|` vanishing at `x = ±1/2`.
It further identifies `u₂(x) = ∫_{|x|}^1 |s - 1/2| ds` with the vanishing-viscosity radial limit
profile `radialLimitSol`, proves uniform convergence `u^ε → u₂` on `[-1, 1]` as `ε → 0⁺` together
with maximality of `u₂` among viscosity subsolutions and solutions, and instantiates the radial
symmetry, maximal selection principle, and quantitative `ε |log ε|` rate for the non-constant
radial potential `example56RHS` in dimensions `n = 1` and `n = 3`.

## Main declarations

* `Papers.arxiv_2508_13230.example56RHS`,
  `Papers.arxiv_2508_13230.example56RHS_eq_abs_abs_sub_half`,
  `Papers.arxiv_2508_13230.example56RHS_nonneg`, `Papers.arxiv_2508_13230.example56RHS_even`,
  `Papers.arxiv_2508_13230.lipschitzWith_example56RHS`,
  `Papers.arxiv_2508_13230.continuous_example56RHS`,
  `Papers.arxiv_2508_13230.zeroSet_example56RHS`: piecewise-linear nonnegative right-hand side
  `f(x)` on `ℝ`, its closed form `||x| - 1/2|`, Lipschitz continuity, symmetry, and interior zero
  set `{-1/2, 1/2}`.
* `Papers.arxiv_2508_13230.example56Sol1`, `Papers.arxiv_2508_13230.example56Sol1_even`,
  `Papers.arxiv_2508_13230.continuous_example56Sol1`,
  `Papers.arxiv_2508_13230.isDirichletEikonalSolution_example56Sol1`: first piecewise-quadratic
  even viscosity solution `u₁` attaining `-1/8` at `±1/2` and `0` at `0` and `±1`.
* `Papers.arxiv_2508_13230.example56Sol2`, `Papers.arxiv_2508_13230.example56Sol2_even`,
  `Papers.arxiv_2508_13230.continuous_example56Sol2`,
  `Papers.arxiv_2508_13230.hasDerivAt_example56Sol2_neg`,
  `Papers.arxiv_2508_13230.hasDerivAt_example56Sol2_pos`,
  `Papers.arxiv_2508_13230.isDirichletEikonalSolution_example56Sol2`: second piecewise-quadratic
  even viscosity solution `u₂` attaining `1/8` at `±1/2`, `1/4` at `0`, and `0` at `±1`,
  differentiable everywhere on `(-∞, 0) ∪ (0, ∞)`.
* `Papers.arxiv_2508_13230.example56Sol1_lt_example56Sol2`,
  `Papers.arxiv_2508_13230.example56Sol1_ne_example56Sol2`,
  `Papers.arxiv_2508_13230.exists_pair_ne_isDirichletEikonalSolution_example56`: strict pointwise
  dominance `u₁ < u₂` on `(-1, 1)` and failure of viscosity uniqueness when `f ≥ 0` vanishes in
  the interior.
* `Papers.arxiv_2508_13230.example56Sol2_eq_radialLimitSol`,
  `Papers.arxiv_2508_13230.example56Sol2_eq_radialLimitSol_example56RHS`,
  `Papers.arxiv_2508_13230.tendstoUniformlyOn_viscous_example56Sol2`,
  `Papers.arxiv_2508_13230.le_example56Sol2_of_isDirichletEikonalSubsolution`,
  `Papers.arxiv_2508_13230.le_example56Sol2_of_isDirichletEikonalSolution`: identification of `u₂`
  with the limiting radial integral `radialLimitSol`, uniform convergence `u^ε → u₂` on `[-1, 1]`,
  and maximality of `u₂` over all viscosity subsolutions and solutions on `[-1, 1]`.
* `Papers.arxiv_2508_13230.vanishingViscosity_example56RHS_one`,
  `Papers.arxiv_2508_13230.vanishingViscosity_example56RHS_three`, and
  `Papers.arxiv_2508_13230.isRadiallySymmetricProfile_example56RHS_three`: one-dimensional
  (`n = 1`) identification of `limitEikonalSol 1 example56RHS` with `x ↦ example56Sol2 (x 0)`
  alongside radial symmetry and maximal selection, and three-dimensional (`n = 3`) joint
  instantiation of the classical viscous PDE, radial symmetry, vanishing-viscosity maximal
  selection, and `ε |log ε|` convergence rate for `example56RHS`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.13230v1`, Section 5,
Example 5.6, lines 666–726 and `figure_0.tex`, `figure_2.tex`, `figure_3.tex`):
* Piecewise right-hand side `f(x)` (lines 670–683, `figure_0.tex`) and `\label{eikonal5}`
  (lines 685–692): `example56RHS`, `example56RHS_eq_abs_abs_sub_half`, `example56RHS_nonneg`,
  `example56RHS_even`, `lipschitzWith_example56RHS`, `continuous_example56RHS`,
  `zeroSet_example56RHS`.
* First viscosity solution `u₁(x)` (lines 695–705, `figure_2.tex`, line 720): `example56Sol1`,
  `example56Sol1_even`, `continuous_example56Sol1`, `isDirichletEikonalSolution_example56Sol1`.
* Second viscosity solution `u₂(x)` (lines 707–720, `figure_3.tex`): `example56Sol2`,
  `example56Sol2_even`, `continuous_example56Sol2`, `hasDerivAt_example56Sol2_neg`,
  `hasDerivAt_example56Sol2_pos`, `isDirichletEikonalSolution_example56Sol2`.
* Non-uniqueness, vanishing-viscosity limit `u^ε → u = u₂`, and maximality of `u₂` (lines 721–726):
  `example56Sol1_lt_example56Sol2`, `example56Sol1_ne_example56Sol2`,
  `exists_pair_ne_isDirichletEikonalSolution_example56`, `example56Sol2_eq_radialLimitSol`,
  `example56Sol2_eq_radialLimitSol_example56RHS`, `tendstoUniformlyOn_viscous_example56Sol2`,
  `le_example56Sol2_of_isDirichletEikonalSubsolution`,
  `le_example56Sol2_of_isDirichletEikonalSolution`, `vanishingViscosity_example56RHS_one`,
  `vanishingViscosity_example56RHS_three`, `isRadiallySymmetricProfile_example56RHS_three`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13230

open TauCeti.PDE

open Filter MeasureTheory Set
open scoped ContDiff Gradient Interval Topology

/-! ### Section 1: Piecewise Nonnegative Right-Hand Side `example56RHS` -/

/-- Piecewise-linear nonnegative right-hand side `f(x)` of the one-dimensional eikonal problem on
`(-1, 1)`, vanishing at `x = -1/2` and `x = 1/2`. -/
def example56RHS (x : ℝ) : ℝ :=
  if x ≤ -1 / 2 then -x - 1 / 2
  else if x ≤ 0 then x + 1 / 2
  else if x ≤ 1 / 2 then -x + 1 / 2
  else x - 1 / 2

/-- Definitional unfolding of `example56RHS`. -/
theorem example56RHS_def (x : ℝ) :
    example56RHS x =
      if x ≤ -1 / 2 then -x - 1 / 2
      else if x ≤ 0 then x + 1 / 2
      else if x ≤ 1 / 2 then -x + 1 / 2
      else x - 1 / 2 := by
  rw [example56RHS]

/-- Closed-form identity `example56RHS x = |(|x| - 1 / 2)|` on all of `ℝ`. -/
@[simp, grind =]
theorem example56RHS_eq_abs_abs_sub_half (x : ℝ) :
    example56RHS x = |(|x| - 1 / 2)| := by
  rw [example56RHS_def]
  split_ifs with h1 h2 h3
  · have hx_neg : x < 0 := by linarith
    have hge : 0 ≤ -x - 1 / 2 := by linarith
    rw [abs_of_neg hx_neg, abs_of_nonneg hge]
  · have hx_nonpos : x ≤ 0 := h2
    have hlt : -x - 1 / 2 < 0 := by linarith
    rw [abs_of_nonpos hx_nonpos, abs_of_neg hlt]
    ring
  · have hx_pos : 0 < x := not_le.mp h2
    have hle : x - 1 / 2 ≤ 0 := by linarith
    rw [abs_of_pos hx_pos, abs_of_nonpos hle]
    ring
  · have hx_pos : 0 < x := by linarith
    have hgt : 0 < x - 1 / 2 := by linarith
    rw [abs_of_pos hx_pos, abs_of_pos hgt]

/-- On `[0, ∞)`, `example56RHS` coincides with the radial profile `r ↦ |r - 1 / 2|`. -/
theorem example56RHS_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    example56RHS x = |x - 1 / 2| := by
  rw [example56RHS_eq_abs_abs_sub_half, abs_of_nonneg hx]

/-- Nonnegativity of `example56RHS` on all of `ℝ`. -/
theorem example56RHS_nonneg (x : ℝ) : 0 ≤ example56RHS x := by
  rw [example56RHS_eq_abs_abs_sub_half]
  exact abs_nonneg _

/-- Evenness (one-dimensional radial symmetry) of `example56RHS`. -/
theorem example56RHS_even (x : ℝ) : example56RHS (-x) = example56RHS x := by
  simp only [example56RHS_eq_abs_abs_sub_half, abs_neg]

/-- Global `1`-Lipschitz continuity of `example56RHS`. -/
theorem lipschitzWith_example56RHS : LipschitzWith 1 example56RHS := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, example56RHS_eq_abs_abs_sub_half]
  calc
    |(|(|x| - 1 / 2)| - |(|y| - 1 / 2)|)|
        ≤ |(|x| - 1 / 2) - (|y| - 1 / 2)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |(|x| - |y|)| := by ring_nf
    _ ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y

/-- Continuity of `example56RHS` on `ℝ`. -/
theorem continuous_example56RHS : Continuous example56RHS :=
  lipschitzWith_example56RHS.continuous

/-- The interior zero set `{x ∈ (-1, 1) | example56RHS x = 0}` equals `{-1 / 2, 1 / 2}`. -/
theorem zeroSet_example56RHS :
    {x ∈ Set.Ioo (-1 : ℝ) 1 | example56RHS x = 0} = {-1 / 2, 1 / 2} := by
  ext x
  simp only [Set.mem_Ioo, example56RHS_eq_abs_abs_sub_half, abs_eq_zero, sub_eq_zero,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, hx⟩
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx
      exact Or.inr hx
    · rw [abs_of_neg hx0] at hx
      exact Or.inl (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-! ### Section 2: Touching Helpers and First Viscosity Solution `example56Sol1` -/

private lemma deriv_eq_of_touchesFromAboveOn_of_hasDerivAt {U : Set ℝ} (hU : IsOpen U)
    {u φ : ℝ → ℝ} {x₀ d : ℝ} (hd : HasDerivAt u d x₀) (hφ : ContDiffAt ℝ 1 φ x₀)
    (ht : TouchesFromAboveOn U u φ x₀) :
    deriv φ x₀ = d := by
  rw [touchesFromAboveOn_iff] at ht
  rcases ht with ⟨hx₀_U, hx₀_eq, hle_ev⟩
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx₀_U)] at hle_ev
  have hmax : IsLocalMax (u - φ) x₀ := by
    filter_upwards [hle_ev] with y hy
    simp only [Pi.sub_apply]
    linarith
  have hd_sub : HasDerivAt (u - φ) (d - deriv φ x₀) x₀ :=
    hd.sub (hφ.differentiableAt one_ne_zero).hasDerivAt
  linarith [hmax.hasDerivAt_eq_zero hd_sub]

private lemma deriv_eq_of_touchesFromBelowOn_of_hasDerivAt {U : Set ℝ} (hU : IsOpen U)
    {u ψ : ℝ → ℝ} {x₀ d : ℝ} (hd : HasDerivAt u d x₀) (hψ : ContDiffAt ℝ 1 ψ x₀)
    (ht : TouchesFromBelowOn U u ψ x₀) :
    deriv ψ x₀ = d := by
  rw [touchesFromBelowOn_iff] at ht
  rcases ht with ⟨hx₀_U, hx₀_eq, hge_ev⟩
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx₀_U)] at hge_ev
  have hmin : IsLocalMin (u - ψ) x₀ := by
    filter_upwards [hge_ev] with y hy
    simp only [Pi.sub_apply]
    linarith
  have hd_sub : HasDerivAt (u - ψ) (d - deriv ψ x₀) x₀ :=
    hd.sub (hψ.differentiableAt one_ne_zero).hasDerivAt
  linarith [hmin.hasDerivAt_eq_zero hd_sub]

private lemma abs_deriv_le_half_of_touchesFromAboveOn_zero {u φ : ℝ → ℝ}
    (hu_nhds : ∀ᶠ y in 𝓝 (0 : ℝ), u y - u 0 = (1 / 2 : ℝ) * y ^ 2 - (1 / 2 : ℝ) * |y|)
    (hφ : ContDiffAt ℝ 1 φ 0) (ht : TouchesFromAboveOn (Set.Ioo (-1 : ℝ) 1) u φ 0) :
    |deriv φ 0| ≤ 1 / 2 := by
  rw [touchesFromAboveOn_iff] at ht
  rcases ht with ⟨hx₀_U, hx₀_eq, hle_ev⟩
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hx₀_U)] at hle_ev
  have hd : HasDerivAt φ (deriv φ 0) 0 := (hφ.differentiableAt one_ne_zero).hasDerivAt
  have hcomb : ∀ᶠ t in 𝓝 (0 : ℝ),
      (1 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * |t| ≤ φ (0 + t) - φ 0 := by
    filter_upwards [hle_ev, hu_nhds] with t ht_le ht_u
    rw [zero_add]
    linarith
  have hge : -(1 / 2 : ℝ) ≤ deriv φ 0 := by
    have hlim_lhs :
        Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t - 1 / 2) (𝓝[>] 0) (𝓝 (-(1 / 2 : ℝ))) := by
      have hc : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * t - 1 / 2) := by fun_prop
      have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h0
    refine le_of_tendsto_of_tendsto hlim_lhs hd.tendsto_slope_zero_right ?_
    filter_upwards [hcomb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht_le ht_pos
    have ht0 : (0 : ℝ) < t := ht_pos
    rw [abs_of_pos ht0] at ht_le
    have hmul := mul_le_mul_of_nonneg_left ht_le (inv_pos.mpr ht0).le
    have hcancel : t⁻¹ * ((1 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * t) = (1 / 2 : ℝ) * t - 1 / 2 := by
      field_simp [ht0.ne']
    simp only [smul_eq_mul]
    linarith
  have hle : deriv φ 0 ≤ 1 / 2 := by
    have hlim_rhs : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t + 1 / 2) (𝓝[<] 0) (𝓝 (1 / 2 : ℝ)) := by
      have hc : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * t + 1 / 2) := by fun_prop
      have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
      simpa using h0
    refine le_of_tendsto_of_tendsto hd.tendsto_slope_zero_left hlim_rhs ?_
    filter_upwards [hcomb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht_le ht_neg
    have ht0 : t < (0 : ℝ) := ht_neg
    rw [abs_of_neg ht0] at ht_le
    have hmul := mul_le_mul_of_nonpos_left ht_le (inv_lt_zero.mpr ht0).le
    have hcancel : t⁻¹ * ((1 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * (-t)) =
        (1 / 2 : ℝ) * t + 1 / 2 := by
      field_simp [ht0.ne]
      ring
    simp only [smul_eq_mul]
    linarith
  exact abs_le.mpr ⟨hge, hle⟩

private lemma not_touchesFromBelowOn_zero {u ψ : ℝ → ℝ}
    (hu_nhds : ∀ᶠ y in 𝓝 (0 : ℝ), u y - u 0 = (1 / 2 : ℝ) * y ^ 2 - (1 / 2 : ℝ) * |y|)
    (hψ : ContDiffAt ℝ 1 ψ 0) (ht : TouchesFromBelowOn (Set.Ioo (-1 : ℝ) 1) u ψ 0) :
    False := by
  rw [touchesFromBelowOn_iff] at ht
  rcases ht with ⟨hx₀_U, hx₀_eq, hge_ev⟩
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hx₀_U)] at hge_ev
  have hd : HasDerivAt ψ (deriv ψ 0) 0 := (hψ.differentiableAt one_ne_zero).hasDerivAt
  have hcomb : ∀ᶠ t in 𝓝 (0 : ℝ),
      ψ (0 + t) - ψ 0 ≤ (1 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * |t| := by
    filter_upwards [hge_ev, hu_nhds] with t ht_ge ht_u
    rw [zero_add]
    linarith
  have hle : deriv ψ 0 ≤ -(1 / 2 : ℝ) := by
    have hlim_rhs :
        Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t - 1 / 2) (𝓝[>] 0) (𝓝 (-(1 / 2 : ℝ))) := by
      have hc : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * t - 1 / 2) := by fun_prop
      have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h0
    refine le_of_tendsto_of_tendsto hd.tendsto_slope_zero_right hlim_rhs ?_
    filter_upwards [hcomb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht_ge ht_pos
    have ht0 : (0 : ℝ) < t := ht_pos
    rw [abs_of_pos ht0] at ht_ge
    have hmul := mul_le_mul_of_nonneg_left ht_ge (inv_pos.mpr ht0).le
    have hcancel : t⁻¹ * ((1 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * t) = (1 / 2 : ℝ) * t - 1 / 2 := by
      field_simp [ht0.ne']
    simp only [smul_eq_mul]
    linarith
  have hge : (1 / 2 : ℝ) ≤ deriv ψ 0 := by
    have hlim_lhs : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t + 1 / 2) (𝓝[<] 0) (𝓝 (1 / 2 : ℝ)) := by
      have hc : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * t + 1 / 2) := by fun_prop
      have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
      simpa using h0
    refine le_of_tendsto_of_tendsto hlim_lhs hd.tendsto_slope_zero_left ?_
    filter_upwards [hcomb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht_ge ht_neg
    have ht0 : t < (0 : ℝ) := ht_neg
    rw [abs_of_neg ht0] at ht_ge
    have hmul := mul_le_mul_of_nonpos_left ht_ge (inv_lt_zero.mpr ht0).le
    have hcancel : t⁻¹ * ((1 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * (-t)) =
        (1 / 2 : ℝ) * t + 1 / 2 := by
      field_simp [ht0.ne]
      ring
    simp only [smul_eq_mul]
    linarith
  linarith

/-- First explicit viscosity solution `u₁(x)` of `|u'| = example56RHS` on `(-1, 1)` with
`u₁(-1) = u₁(1) = 0`, given by `(1/2)(x + 1/2)² - 1/8` for `x ≤ 0` and `(1/2)(x - 1/2)² - 1/8`
for `0 < x`. -/
def example56Sol1 (x : ℝ) : ℝ :=
  if x ≤ 0 then (1 / 2 : ℝ) * (x + 1 / 2) ^ 2 - 1 / 8
  else (1 / 2 : ℝ) * (x - 1 / 2) ^ 2 - 1 / 8

/-- Definitional unfolding of `example56Sol1`. -/
theorem example56Sol1_def (x : ℝ) :
    example56Sol1 x =
      if x ≤ 0 then (1 / 2 : ℝ) * (x + 1 / 2) ^ 2 - 1 / 8
      else (1 / 2 : ℝ) * (x - 1 / 2) ^ 2 - 1 / 8 := by
  rw [example56Sol1]

private lemma example56Sol1_eq_sq_abs (x : ℝ) :
    example56Sol1 x = (1 / 2 : ℝ) * (|x| - 1 / 2) ^ 2 - 1 / 8 := by
  rw [example56Sol1_def]
  split_ifs with hx
  · rw [abs_of_nonpos hx]
    ring
  · rw [abs_of_pos (not_le.mp hx)]

private lemma example56Sol1_eq_quad_sub_abs (x : ℝ) :
    example56Sol1 x = (1 / 2 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * |x| := by
  rw [example56Sol1_eq_sq_abs]
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  calc
    (1 / 2 : ℝ) * (|x| - 1 / 2) ^ 2 - 1 / 8
        = (1 / 2 : ℝ) * |x| ^ 2 - (1 / 2 : ℝ) * |x| := by ring
    _ = (1 / 2 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * |x| := by rw [hsq]

/-- Evenness (one-dimensional radial symmetry) of `example56Sol1`. -/
theorem example56Sol1_even (x : ℝ) : example56Sol1 (-x) = example56Sol1 x := by
  simp only [example56Sol1_eq_sq_abs, abs_neg]

@[simp]
theorem example56Sol1_zero : example56Sol1 0 = 0 := by
  rw [example56Sol1_def]
  norm_num

@[simp]
theorem example56Sol1_neg_one : example56Sol1 (-1) = 0 := by
  rw [example56Sol1_def]
  norm_num

@[simp]
theorem example56Sol1_one : example56Sol1 1 = 0 := by
  rw [example56Sol1_def]
  norm_num

/-- Value of `example56Sol1` at `1 / 2`. -/
theorem example56Sol1_half : example56Sol1 (1 / 2) = -1 / 8 := by
  rw [example56Sol1_def]
  norm_num

/-- Value of `example56Sol1` at `-1 / 2`. -/
theorem example56Sol1_neg_half : example56Sol1 (-1 / 2) = -1 / 8 := by
  rw [example56Sol1_def]
  norm_num

/-- Continuity of `example56Sol1` on `ℝ`. -/
theorem continuous_example56Sol1 : Continuous example56Sol1 := by
  rw [show example56Sol1 = fun x : ℝ ↦ (1 / 2 : ℝ) * (|x| - 1 / 2) ^ 2 - 1 / 8 from
    funext example56Sol1_eq_sq_abs]
  fun_prop

private lemma hasDerivAt_example56Sol1_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt example56Sol1 (x + 1 / 2) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y + 1 / 2) ^ 2 - 1 / 8) (x + 1 / 2) x := by
    refine ((((hasDerivAt_id' x).add_const (1 / 2)).pow 2).const_mul (1 / 2) |>.sub_const
      (1 / 8)).congr_deriv ?_
    ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y (hy : y < 0)
  simp only [example56Sol1_def, hy.le, ↓reduceIte]

private lemma hasDerivAt_example56Sol1_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt example56Sol1 (x - 1 / 2) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - 1 / 2) ^ 2 - 1 / 8) (x - 1 / 2) x := by
    refine ((((hasDerivAt_id' x).sub_const (1 / 2)).pow 2).const_mul (1 / 2) |>.sub_const
      (1 / 8)).congr_deriv ?_
    ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
  simp only [example56Sol1_def, not_le.mpr hy, ↓reduceIte]

private lemma example56Sol1_eq_zero_of_mem_frontier {x : ℝ}
    (hx : x ∈ frontier (Set.Ioo (-1 : ℝ) 1)) : example56Sol1 x = 0 := by
  rw [frontier_Ioo (by norm_num : (-1 : ℝ) < 1)] at hx
  rcases hx with rfl | rfl <;> simp

/-- `example56Sol1` is a viscosity solution of the homogeneous-Dirichlet eikonal problem
`|u'| = example56RHS` on `(-1, 1)` with `u(-1) = u(1) = 0`. -/
theorem isDirichletEikonalSolution_example56Sol1 :
    IsDirichletEikonalSolution (Set.Ioo (-1 : ℝ) 1) example56RHS example56Sol1 := by
  rw [isDirichletEikonalSolution_iff,
    isDirichletEikonalSubsolution_iff_touchesFromAboveOn isOpen_Ioo (Metric.isBounded_Ioo (-1) 1),
    isDirichletEikonalSupersolution_iff_touchesFromBelowOn isOpen_Ioo (Metric.isBounded_Ioo (-1) 1)]
  have hu_zero : ∀ᶠ y in 𝓝 (0 : ℝ),
      example56Sol1 y - example56Sol1 0 = (1 / 2 : ℝ) * y ^ 2 - (1 / 2 : ℝ) * |y| := by
    refine .of_forall fun y ↦ ?_
    rw [example56Sol1_zero, sub_zero, example56Sol1_eq_quad_sub_abs]
  refine ⟨⟨continuous_example56Sol1.continuousOn, ?_, fun x hx ↦
      (example56Sol1_eq_zero_of_mem_frontier hx).le⟩,
    ⟨continuous_example56Sol1.continuousOn, ?_, fun x hx ↦
      (example56Sol1_eq_zero_of_mem_frontier hx).ge⟩⟩
  · intro x₀ _ φ hφ ht
    rw [norm_gradient_real_eq_abs_deriv]
    rcases lt_trichotomy x₀ 0 with hx₀_neg | rfl | hx₀_pos
    · rw [deriv_eq_of_touchesFromAboveOn_of_hasDerivAt isOpen_Ioo
        (hasDerivAt_example56Sol1_neg hx₀_neg) hφ ht,
        example56RHS_eq_abs_abs_sub_half, abs_of_neg hx₀_neg]
      have habs : |x₀ + 1 / 2| = |-x₀ - 1 / 2| := by
        rw [← abs_neg]
        ring_nf
      linarith
    · have hle := abs_deriv_le_half_of_touchesFromAboveOn_zero hu_zero hφ ht
      have hrhs : example56RHS 0 = 1 / 2 := by norm_num [example56RHS_eq_abs_abs_sub_half]
      linarith
    · rw [deriv_eq_of_touchesFromAboveOn_of_hasDerivAt isOpen_Ioo
        (hasDerivAt_example56Sol1_pos hx₀_pos) hφ ht,
        example56RHS_eq_abs_abs_sub_half, abs_of_pos hx₀_pos]
      linarith
  · intro x₀ _ ψ hψ ht
    rw [norm_gradient_real_eq_abs_deriv]
    rcases lt_trichotomy x₀ 0 with hx₀_neg | rfl | hx₀_pos
    · rw [deriv_eq_of_touchesFromBelowOn_of_hasDerivAt isOpen_Ioo
        (hasDerivAt_example56Sol1_neg hx₀_neg) hψ ht,
        example56RHS_eq_abs_abs_sub_half, abs_of_neg hx₀_neg]
      have habs : |x₀ + 1 / 2| = |-x₀ - 1 / 2| := by
        rw [← abs_neg]
        ring_nf
      linarith
    · exact (not_touchesFromBelowOn_zero hu_zero hψ ht).elim
    · rw [deriv_eq_of_touchesFromBelowOn_of_hasDerivAt isOpen_Ioo
        (hasDerivAt_example56Sol1_pos hx₀_pos) hψ ht,
        example56RHS_eq_abs_abs_sub_half, abs_of_pos hx₀_pos]
      linarith

/-! ### Section 3: Second Viscosity Solution `example56Sol2` -/

/-- Second explicit viscosity solution `u₂(x)` of `|u'| = example56RHS` on `(-1, 1)` with
`u₂(-1) = u₂(1) = 0`, given piecewise on the four intervals `(-∞, -1/2]`, `(-1/2, 0]`,
`(0, 1/2]`, and `(1/2, ∞)`. -/
def example56Sol2 (x : ℝ) : ℝ :=
  if x ≤ -1 / 2 then -(1 / 2 : ℝ) * (x + 1 / 2) ^ 2 + 1 / 8
  else if x ≤ 0 then (1 / 2 : ℝ) * (x + 1 / 2) ^ 2 + 1 / 8
  else if x ≤ 1 / 2 then (1 / 2 : ℝ) * (x - 1 / 2) ^ 2 + 1 / 8
  else -(1 / 2 : ℝ) * (x - 1 / 2) ^ 2 + 1 / 8

/-- Definitional unfolding of `example56Sol2`. -/
theorem example56Sol2_def (x : ℝ) :
    example56Sol2 x =
      if x ≤ -1 / 2 then -(1 / 2 : ℝ) * (x + 1 / 2) ^ 2 + 1 / 8
      else if x ≤ 0 then (1 / 2 : ℝ) * (x + 1 / 2) ^ 2 + 1 / 8
      else if x ≤ 1 / 2 then (1 / 2 : ℝ) * (x - 1 / 2) ^ 2 + 1 / 8
      else -(1 / 2 : ℝ) * (x - 1 / 2) ^ 2 + 1 / 8 := by
  rw [example56Sol2]

private lemma example56Sol2_eq_sub_mul_abs (x : ℝ) :
    example56Sol2 x = 1 / 8 - (1 / 2 : ℝ) * (|x| - 1 / 2) * |(|x| - 1 / 2)| := by
  rw [example56Sol2_def]
  split_ifs with h1 h2 h3
  · have hx_neg : x < 0 := by linarith
    have hge : 0 ≤ -x - 1 / 2 := by linarith
    rw [abs_of_neg hx_neg, abs_of_nonneg hge]
    ring
  · have hlt : -x - 1 / 2 < 0 := by linarith
    rw [abs_of_nonpos h2, abs_of_neg hlt]
    ring
  · have hx_pos : 0 < x := not_le.mp h2
    have hle : x - 1 / 2 ≤ 0 := by linarith
    rw [abs_of_pos hx_pos, abs_of_nonpos hle]
    ring
  · have hx_pos : 0 < x := by linarith
    have hgt : 0 < x - 1 / 2 := by linarith
    rw [abs_of_pos hx_pos, abs_of_pos hgt]
    ring

/-- Evenness (one-dimensional radial symmetry) of `example56Sol2`. -/
theorem example56Sol2_even (x : ℝ) : example56Sol2 (-x) = example56Sol2 x := by
  simp only [example56Sol2_eq_sub_mul_abs, abs_neg]

@[simp]
theorem example56Sol2_zero : example56Sol2 0 = 1 / 4 := by
  rw [example56Sol2_def]
  norm_num

@[simp]
theorem example56Sol2_neg_one : example56Sol2 (-1) = 0 := by
  rw [example56Sol2_def]
  norm_num

@[simp]
theorem example56Sol2_one : example56Sol2 1 = 0 := by
  rw [example56Sol2_def]
  norm_num

/-- Value of `example56Sol2` at `1 / 2`. -/
theorem example56Sol2_half : example56Sol2 (1 / 2) = 1 / 8 := by
  rw [example56Sol2_def]
  norm_num

/-- Value of `example56Sol2` at `-1 / 2`. -/
theorem example56Sol2_neg_half : example56Sol2 (-1 / 2) = 1 / 8 := by
  rw [example56Sol2_def]
  norm_num

/-- Continuity of `example56Sol2` on `ℝ`. -/
theorem continuous_example56Sol2 : Continuous example56Sol2 := by
  rw [show example56Sol2 = fun x : ℝ ↦ 1 / 8 - (1 / 2 : ℝ) * (|x| - 1 / 2) * |(|x| - 1 / 2)| from
    funext example56Sol2_eq_sub_mul_abs]
  fun_prop

private lemma hasDerivAt_half_mul_abs (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s * |s|) |t| t := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hd : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * s ^ 2) (-t) t := by
      refine ((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
      ring
    rw [abs_of_neg ht_neg]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht_neg] with s (hs : s < 0)
    rw [abs_of_neg hs]
    ring
  · rw [abs_zero, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    have hL : HasDerivWithinAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s * |s|) 0 (Set.Iic 0) 0 := by
      have hd : HasDerivWithinAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * s ^ 2) 0 (Set.Iic 0) 0 := by
        refine (((hasDerivAt_pow 2 (0 : ℝ)).const_mul
          (-(1 / 2 : ℝ))).congr_deriv ?_).hasDerivWithinAt
        ring
      refine hd.congr (fun s hs ↦ ?_) (by norm_num)
      rw [abs_of_nonpos hs]
      ring
    have hR : HasDerivWithinAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s * |s|) 0 (Set.Ici 0) 0 := by
      have hd : HasDerivWithinAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) 0 (Set.Ici 0) 0 := by
        refine (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).congr_deriv ?_).hasDerivWithinAt
        ring
      refine hd.congr (fun s hs ↦ ?_) (by norm_num)
      rw [abs_of_nonneg hs]
      ring
    exact hL.union hR
  · have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
      refine ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      ring
    rw [abs_of_pos ht_pos]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht_pos] with s (hs : 0 < s)
    rw [abs_of_pos hs]
    ring

/-- Differentiability of `example56Sol2` for `x < 0` (including across the inflection point
`x = -1/2`), with derivative `example56RHS x`. -/
theorem hasDerivAt_example56Sol2_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt example56Sol2 (example56RHS x) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -y - 1 / 2) (-1) x :=
    (hasDerivAt_id x).neg.sub_const (1 / 2)
  have hcomp : HasDerivAt
      (fun y : ℝ ↦ 1 / 8 - (1 / 2 : ℝ) * (-y - 1 / 2) * |-y - 1 / 2|)
      (example56RHS x) x := by
    have hg := (hasDerivAt_half_mul_abs (-x - 1 / 2)).comp x hlin
    refine ((hasDerivAt_const x (1 / 8 : ℝ)).sub hg).congr_deriv ?_
    rw [example56RHS_eq_abs_abs_sub_half, abs_of_neg hx]
    ring
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y (hy : y < 0)
  rw [example56Sol2_eq_sub_mul_abs, abs_of_neg hy]

/-- Differentiability of `example56Sol2` for `0 < x` (including across the inflection point
`x = 1/2`), with derivative `-example56RHS x`. -/
theorem hasDerivAt_example56Sol2_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt example56Sol2 (-example56RHS x) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 x :=
    (hasDerivAt_id x).sub_const (1 / 2)
  have hcomp : HasDerivAt
      (fun y : ℝ ↦ 1 / 8 - (1 / 2 : ℝ) * (y - 1 / 2) * |y - 1 / 2|)
      (-example56RHS x) x := by
    have hg := (hasDerivAt_half_mul_abs (x - 1 / 2)).comp x hlin
    refine ((hasDerivAt_const x (1 / 8 : ℝ)).sub hg).congr_deriv ?_
    rw [example56RHS_eq_abs_abs_sub_half, abs_of_pos hx]
    ring
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
  rw [example56Sol2_eq_sub_mul_abs, abs_of_pos hy]

private lemma example56Sol2_eq_zero_of_mem_frontier {x : ℝ}
    (hx : x ∈ frontier (Set.Ioo (-1 : ℝ) 1)) : example56Sol2 x = 0 := by
  rw [frontier_Ioo (by norm_num : (-1 : ℝ) < 1)] at hx
  rcases hx with rfl | rfl <;> simp

/-- `example56Sol2` is a viscosity solution of the homogeneous-Dirichlet eikonal problem
`|u'| = example56RHS` on `(-1, 1)` with `u(-1) = u(1) = 0`. -/
theorem isDirichletEikonalSolution_example56Sol2 :
    IsDirichletEikonalSolution (Set.Ioo (-1 : ℝ) 1) example56RHS example56Sol2 := by
  rw [isDirichletEikonalSolution_iff,
    isDirichletEikonalSubsolution_iff_touchesFromAboveOn isOpen_Ioo (Metric.isBounded_Ioo (-1) 1),
    isDirichletEikonalSupersolution_iff_touchesFromBelowOn isOpen_Ioo (Metric.isBounded_Ioo (-1) 1)]
  have hu_zero : ∀ᶠ y in 𝓝 (0 : ℝ),
      example56Sol2 y - example56Sol2 0 = (1 / 2 : ℝ) * y ^ 2 - (1 / 2 : ℝ) * |y| := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    have habs_lt : |y| < 1 / 2 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
    have hsub_neg : |y| - 1 / 2 < 0 := by linarith
    have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
    rw [example56Sol2_zero, example56Sol2_eq_sub_mul_abs, abs_of_neg hsub_neg]
    linear_combination (1 / 2 : ℝ) * hsq
  refine ⟨⟨continuous_example56Sol2.continuousOn, ?_, fun x hx ↦
      (example56Sol2_eq_zero_of_mem_frontier hx).le⟩,
    ⟨continuous_example56Sol2.continuousOn, ?_, fun x hx ↦
      (example56Sol2_eq_zero_of_mem_frontier hx).ge⟩⟩
  · intro x₀ _ φ hφ ht
    rw [norm_gradient_real_eq_abs_deriv]
    rcases lt_trichotomy x₀ 0 with hx₀_neg | rfl | hx₀_pos
    · rw [deriv_eq_of_touchesFromAboveOn_of_hasDerivAt isOpen_Ioo
        (hasDerivAt_example56Sol2_neg hx₀_neg) hφ ht,
        abs_of_nonneg (example56RHS_nonneg x₀)]
      linarith
    · have hle := abs_deriv_le_half_of_touchesFromAboveOn_zero hu_zero hφ ht
      have hrhs : example56RHS 0 = 1 / 2 := by norm_num [example56RHS_eq_abs_abs_sub_half]
      linarith
    · rw [deriv_eq_of_touchesFromAboveOn_of_hasDerivAt isOpen_Ioo
        (hasDerivAt_example56Sol2_pos hx₀_pos) hφ ht,
        abs_neg, abs_of_nonneg (example56RHS_nonneg x₀)]
      linarith
  · intro x₀ _ ψ hψ ht
    rw [norm_gradient_real_eq_abs_deriv]
    rcases lt_trichotomy x₀ 0 with hx₀_neg | rfl | hx₀_pos
    · rw [deriv_eq_of_touchesFromBelowOn_of_hasDerivAt isOpen_Ioo
        (hasDerivAt_example56Sol2_neg hx₀_neg) hψ ht,
        abs_of_nonneg (example56RHS_nonneg x₀)]
      linarith
    · exact (not_touchesFromBelowOn_zero hu_zero hψ ht).elim
    · rw [deriv_eq_of_touchesFromBelowOn_of_hasDerivAt isOpen_Ioo
        (hasDerivAt_example56Sol2_pos hx₀_pos) hψ ht,
        abs_neg, abs_of_nonneg (example56RHS_nonneg x₀)]
      linarith

/-! ### Section 4: Non-Uniqueness, Radial Integral Representation, and Maximality -/

/-- Strict pointwise inequality `example56Sol1 x < example56Sol2 x` at every point of `(-1, 1)`. -/
theorem example56Sol1_lt_example56Sol2 {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    example56Sol1 x < example56Sol2 x := by
  rw [example56Sol1_eq_sq_abs, example56Sol2_eq_sub_mul_abs]
  rcases le_or_gt (|x|) (1 / 2 : ℝ) with hle | hgt
  · have hnonpos : |x| - 1 / 2 ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos]
    linarith
  · have hpos : 0 < |x| - 1 / 2 := by linarith
    have habs_lt : |x| < 1 := abs_lt.mpr hx
    have hlt_half : |x| - 1 / 2 < 1 / 2 := by linarith
    rw [abs_of_pos hpos]
    have hsq_lt : (|x| - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      refine sq_lt_sq.mpr ?_
      rw [abs_of_pos hpos, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact hlt_half
    nlinarith

/-- The two viscosity solutions `example56Sol1` and `example56Sol2` disagree in `(-1, 1)`. -/
theorem example56Sol1_ne_example56Sol2 :
    ∃ x ∈ Set.Ioo (-1 : ℝ) 1, example56Sol1 x ≠ example56Sol2 x :=
  ⟨0, ⟨by norm_num, by norm_num⟩,
    (example56Sol1_lt_example56Sol2 ⟨by norm_num, by norm_num⟩).ne⟩

/-- Failure of uniqueness for homogeneous-Dirichlet eikonal viscosity solutions when the continuous
right-hand side is merely nonnegative: `|u'| = example56RHS` on `(-1, 1)` with `u(-1) = u(1) = 0`
admits two viscosity solutions that disagree in `(-1, 1)`. -/
theorem exists_pair_ne_isDirichletEikonalSolution_example56 :
    ∃ u₁ u₂ : ℝ → ℝ,
      IsDirichletEikonalSolution (Set.Ioo (-1 : ℝ) 1) example56RHS u₁ ∧
      IsDirichletEikonalSolution (Set.Ioo (-1 : ℝ) 1) example56RHS u₂ ∧
      ∃ x ∈ Set.Ioo (-1 : ℝ) 1, u₁ x ≠ u₂ x :=
  ⟨example56Sol1, example56Sol2, isDirichletEikonalSolution_example56Sol1,
    isDirichletEikonalSolution_example56Sol2, example56Sol1_ne_example56Sol2⟩

/-- Radial integral representation `example56Sol2 x = ∫_{|x|}^1 |r - 1/2| dr = radialLimitSol V |x|`
identifying `example56Sol2` with the candidate vanishing-viscosity limit `u`. -/
theorem example56Sol2_eq_radialLimitSol (x : ℝ) :
    example56Sol2 x = radialLimitSol (fun r ↦ |r - 1 / 2|) |x| := by
  rw [radialLimitSol_def, example56Sol2_eq_sub_mul_abs]
  have hd : ∀ s ∈ uIcc |x| (1 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - 1 / 2) * |t - 1 / 2|) |s - 1 / 2| s := by
    intro s _
    have hcomp :=
      (hasDerivAt_half_mul_abs (s - 1 / 2)).comp s ((hasDerivAt_id' s).sub_const (1 / 2))
    exact (hcomp.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (mul_one _)
  have hi : IntervalIntegrable (fun s : ℝ ↦ |s - 1 / 2|) volume |x| 1 :=
    (continuous_id.sub continuous_const).abs.intervalIntegrable |x| 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  norm_num

/-- Equivalent radial integral representation using `example56RHS` directly:
`example56Sol2 x = radialLimitSol example56RHS |x|`. -/
theorem example56Sol2_eq_radialLimitSol_example56RHS (x : ℝ) :
    example56Sol2 x = radialLimitSol example56RHS |x| := by
  rw [example56Sol2_eq_radialLimitSol, radialLimitSol_def, radialLimitSol_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_nonneg : 0 ≤ s := by
    rcases le_total |x| (1 : ℝ) with hle | hge
    · rw [uIcc_of_le hle] at hs
      exact (abs_nonneg x).trans hs.1
    · rw [uIcc_of_ge hge] at hs
      linarith [hs.1]
  exact (example56RHS_of_nonneg hs_nonneg).symm

private lemma example56Sol2_nonneg_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ example56Sol2 x := by
  have habs_le : |x| ≤ 1 := abs_le.mpr hx
  rw [example56Sol2_eq_radialLimitSol, radialLimitSol_def, intervalIntegral.integral_of_le habs_le]
  exact integral_nonneg fun s ↦ abs_nonneg _

private lemma contDiffOn_one_example56Sol2_Ioi :
    ContDiffOn ℝ 1 example56Sol2 (Set.Ioi 0) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx ↦ (hasDerivAt_example56Sol2_pos hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  exact continuous_example56RHS.neg.continuousOn.congr fun x hx ↦
    (hasDerivAt_example56Sol2_pos hx).deriv

private lemma isDirichletEikonalSubsolution_comp_neg {w : ℝ → ℝ}
    (hw : IsDirichletEikonalSubsolution (Set.Ioo (-1 : ℝ) 1) example56RHS w) :
    IsDirichletEikonalSubsolution (Set.Ioo (-1 : ℝ) 1) example56RHS (fun x ↦ w (-x)) := by
  rw [isDirichletEikonalSubsolution_iff_touchesFromAboveOn isOpen_Ioo (Metric.isBounded_Ioo (-1) 1)]
    at hw ⊢
  rcases hw with ⟨hw_cont, hw_touch, hw_bdry⟩
  refine ⟨?_, ?_, ?_⟩
  · refine hw_cont.comp continuousOn_neg fun x hx ↦ ?_
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hx ⊢
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · intro x₀ hx₀ φ hφ ht
    rw [touchesFromAboveOn_iff] at ht
    rcases ht with ⟨-, hx₀_eq, hle_ev⟩
    rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hx₀)] at hle_ev
    have hx₀_neg_mem : -x₀ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
    let φ' : ℝ → ℝ := fun y ↦ φ (-y)
    have hφ'_cd : ContDiffAt ℝ 1 φ' (-x₀) := by
      change ContDiffAt ℝ 1 (φ ∘ fun y : ℝ ↦ -y) (-x₀)
      refine ContDiffAt.comp (-x₀) ?_ contDiffAt_id.neg
      rwa [neg_neg]
    have ht' : TouchesFromAboveOn (Set.Ioo (-1 : ℝ) 1) w φ' (-x₀) := by
      rw [touchesFromAboveOn_iff, nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hx₀_neg_mem)]
      refine ⟨hx₀_neg_mem, by simpa [φ'] using hx₀_eq, ?_⟩
      have hneg_lim : Tendsto (fun y : ℝ ↦ -y) (𝓝 (-x₀)) (𝓝 x₀) := by
        simpa only [neg_neg] using continuous_neg.tendsto (-x₀)
      filter_upwards [hneg_lim.eventually hle_ev] with y hy
      simpa [φ'] using hy
    have hineq := hw_touch (-x₀) hx₀_neg_mem φ' hφ'_cd ht'
    rw [norm_gradient_real_eq_abs_deriv, example56RHS_even] at hineq
    rw [norm_gradient_real_eq_abs_deriv]
    have hdφ : HasDerivAt φ (deriv φ x₀) x₀ := (hφ.differentiableAt one_ne_zero).hasDerivAt
    have hdφ' : HasDerivAt φ' (-deriv φ x₀) (-x₀) := by
      have hc := (by rwa [neg_neg] : HasDerivAt φ (deriv φ x₀) (- -x₀)).comp (-x₀)
        (hasDerivAt_id (-x₀)).neg
      exact hc.congr_deriv (by ring)
    rw [hdφ'.deriv, abs_neg] at hineq
    exact hineq
  · intro x hx
    rw [frontier_Ioo (by norm_num : (-1 : ℝ) < 1)] at hx
    rcases hx with rfl | rfl
    · have h1 : (1 : ℝ) ∈ frontier (Set.Ioo (-1 : ℝ) 1) := by
        rw [frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]
        exact Or.inr rfl
      simpa using hw_bdry 1 h1
    · have hm1 : (-1 : ℝ) ∈ frontier (Set.Ioo (-1 : ℝ) 1) := by
        rw [frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]
        exact Or.inl rfl
      simpa using hw_bdry (-1) hm1

private lemma le_example56Sol2_of_subsolution_Ioo_pos {w : ℝ → ℝ}
    (hw : IsDirichletEikonalSubsolution (Set.Ioo (-1 : ℝ) 1) example56RHS w)
    {x_star : ℝ} (hx_star : x_star ∈ Set.Ioo (0 : ℝ) 1) :
    w x_star ≤ example56Sol2 x_star := by
  rw [isDirichletEikonalSubsolution_iff_touchesFromAboveOn isOpen_Ioo (Metric.isBounded_Ioo (-1) 1)]
    at hw
  rcases hw with ⟨hw_cont, hw_touch, hw_bdry⟩
  have hcl : closure (Set.Ioo (-1 : ℝ) 1) = Set.Icc (-1 : ℝ) 1 :=
    closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)
  rw [hcl] at hw_cont
  by_contra hlt
  push Not at hlt
  set d : ℝ := w x_star - example56Sol2 x_star
  have hd_pos : 0 < d := sub_pos.mpr hlt
  have hlog_neg : Real.log x_star < 0 := Real.log_neg hx_star.1 hx_star.2
  have hnlog_pos : 0 < -Real.log x_star := neg_pos.mpr hlog_neg
  set ε : ℝ := d / (2 * (-Real.log x_star))
  have hε_pos : 0 < ε := by positivity
  have hε_val : -ε * Real.log x_star = d / 2 := by
    dsimp [ε]
    have hne : Real.log x_star ≠ 0 := hlog_neg.ne
    field_simp
  obtain ⟨xM, hxM_mem, hxM_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, by norm_num, by norm_num⟩ hw_cont
  set M : ℝ := w xM
  have hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, w x ≤ M := fun x hx ↦ hxM_max hx
  set K : ℝ := max 0 ((M + 1) / ε)
  set r : ℝ := min (x_star / 2) (Real.exp (-K))
  have hr_pos : 0 < r := lt_min (half_pos hx_star.1) (Real.exp_pos _)
  have hr_lt_x : r < x_star := (min_le_left _ _).trans_lt (half_lt_self hx_star.1)
  have hr_lt_one : r < 1 := hr_lt_x.trans hx_star.2
  have hr_Icc : r ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hr_lt_one.le⟩
  let Φ : ℝ → ℝ := fun x ↦ example56Sol2 x - ε * Real.log x
  have hΦ_x_star : d / 2 ≤ w x_star - Φ x_star := by
    dsimp [Φ, d]
    linarith [hε_val]
  have hΦ_r : w r - Φ r < 0 := by
    have hlog_r : Real.log r ≤ -K := by
      calc
        Real.log r ≤ Real.log (Real.exp (-K)) := Real.log_le_log hr_pos (min_le_right _ _)
        _ = -K := Real.log_exp (-K)
    have hmul_r : M + 1 ≤ -ε * Real.log r := by
      have h1 : ε * K ≤ -ε * Real.log r := by
        have := mul_le_mul_of_nonneg_left (neg_le_neg hlog_r) hε_pos.le
        linarith
      have h2 : M + 1 ≤ ε * K := by
        have hK_ge : (M + 1) / ε ≤ K := le_max_right _ _
        calc
          M + 1 = ε * ((M + 1) / ε) := by field_simp [hε_pos.ne']
          _ ≤ ε * K := mul_le_mul_of_nonneg_left hK_ge hε_pos.le
      linarith
    have hsol2_r : 0 ≤ example56Sol2 r := example56Sol2_nonneg_of_mem_Icc hr_Icc
    have hw_r : w r ≤ M := hM r hr_Icc
    dsimp [Φ]
    linarith
  have hΦ_one : w 1 - Φ 1 ≤ 0 := by
    have h1_fr : (1 : ℝ) ∈ frontier (Set.Ioo (-1 : ℝ) 1) := by
      rw [frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]
      exact Or.inr rfl
    have hw1 : w 1 ≤ 0 := hw_bdry 1 h1_fr
    have hΦ1 : Φ 1 = 0 := by simp [Φ]
    linarith
  have hsub_Icc : Set.Icc r 1 ⊆ Set.Icc (-1 : ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hcont_diff : ContinuousOn (fun x ↦ w x - Φ x) (Set.Icc r 1) := by
    refine (hw_cont.mono hsub_Icc).sub (continuous_example56Sol2.continuousOn.sub ?_)
    refine continuousOn_const.mul (Real.continuousOn_log.mono fun x hx ↦ ?_)
    exact (hr_pos.trans_le hx.1).ne'
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨x_star, hr_lt_x.le, hx_star.2.le⟩ hcont_diff
  have hx₀_pos_val : 0 < w x₀ - Φ x₀ := by
    have hm : w x_star - Φ x_star ≤ w x₀ - Φ x₀ := hx₀_max ⟨hr_lt_x.le, hx_star.2.le⟩
    linarith
  have hx₀_ne_r : x₀ ≠ r := fun h ↦ by
    rw [h] at hx₀_pos_val
    linarith
  have hx₀_ne_one : x₀ ≠ 1 := fun h ↦ by
    rw [h] at hx₀_pos_val
    linarith
  have hx₀_Ioo_r : x₀ ∈ Set.Ioo r 1 :=
    ⟨lt_of_le_of_ne hx₀_mem.1 hx₀_ne_r.symm, lt_of_le_of_ne hx₀_mem.2 hx₀_ne_one⟩
  have hx₀_pos : 0 < x₀ := hr_pos.trans hx₀_Ioo_r.1
  have hx₀_U : x₀ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hx₀_Ioo_r.2⟩
  let φ : ℝ → ℝ := fun x ↦ Φ x + (w x₀ - Φ x₀)
  have hφ_cd : ContDiffAt ℝ 1 φ x₀ := by
    have hsol2_cd : ContDiffAt ℝ 1 example56Sol2 x₀ :=
      (contDiffOn_one_example56Sol2_Ioi x₀ hx₀_pos).contDiffAt (isOpen_Ioi.mem_nhds hx₀_pos)
    have hlog_cd : ContDiffAt ℝ 1 Real.log x₀ := Real.contDiffAt_log.mpr hx₀_pos.ne'
    exact (hsol2_cd.sub (contDiffAt_const.mul hlog_cd)).add contDiffAt_const
  have ht : TouchesFromAboveOn (Set.Ioo (-1 : ℝ) 1) w φ x₀ := by
    rw [touchesFromAboveOn_iff, nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hx₀_U)]
    refine ⟨hx₀_U, by dsimp [φ]; ring, ?_⟩
    filter_upwards [Ioo_mem_nhds hx₀_Ioo_r.1 hx₀_Ioo_r.2] with y hy
    have hm : w y - Φ y ≤ w x₀ - Φ x₀ := hx₀_max ⟨hy.1.le, hy.2.le⟩
    dsimp [φ]
    linarith
  have hdφ : HasDerivAt φ (-example56RHS x₀ - ε * x₀⁻¹) x₀ := by
    have hd1 := hasDerivAt_example56Sol2_pos hx₀_pos
    have hd2 := (Real.hasDerivAt_log hx₀_pos.ne').const_mul ε
    refine ((hd1.sub hd2).add_const (w x₀ - Φ x₀)).congr_of_eventuallyEq
      (.of_forall fun x ↦ ?_)
    simp [φ, Φ]
  have hvisc := hw_touch x₀ hx₀_U φ hφ_cd ht
  rw [norm_gradient_real_eq_abs_deriv, hdφ.deriv] at hvisc
  have hneg_deriv : -example56RHS x₀ - ε * x₀⁻¹ < 0 := by
    have h1 : 0 ≤ example56RHS x₀ := example56RHS_nonneg x₀
    have h2 : 0 < ε * x₀⁻¹ := mul_pos hε_pos (inv_pos.mpr hx₀_pos)
    linarith
  rw [abs_of_neg hneg_deriv] at hvisc
  have hpos_gap : 0 < ε * x₀⁻¹ := mul_pos hε_pos (inv_pos.mpr hx₀_pos)
  linarith

/-- **Maximality of `example56Sol2` among subsolutions**: every viscosity subsolution `w` of the
homogeneous-Dirichlet eikonal problem `|w'| = example56RHS` on `(-1, 1)` satisfies
`w x ≤ example56Sol2 x` for all `x ∈ [-1, 1]`. -/
theorem le_example56Sol2_of_isDirichletEikonalSubsolution {w : ℝ → ℝ}
    (hw : IsDirichletEikonalSubsolution (Set.Ioo (-1 : ℝ) 1) example56RHS w) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, w x ≤ example56Sol2 x := by
  have hw_iff :=
    (isDirichletEikonalSubsolution_iff_touchesFromAboveOn isOpen_Ioo
      (Metric.isBounded_Ioo (-1) 1)).mp hw
  rcases hw_iff with ⟨hw_cont, -, hw_bdry⟩
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hw_cont
  intro x hx
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
    · have hm1 : (-1 : ℝ) ∈ frontier (Set.Ioo (-1 : ℝ) 1) := by
        rw [frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]
        exact Or.inl rfl
      simpa using hw_bdry (-1) hm1
    · have hneg_sub := isDirichletEikonalSubsolution_comp_neg hw
      have hle := le_example56Sol2_of_subsolution_Ioo_pos hneg_sub
        (x_star := -x) ⟨by linarith, by linarith⟩
      simpa [example56Sol2_even] using hle
  · let seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    have hseq_Ioo : ∀ k : ℕ, seq k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
      dsimp [seq]
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one (by positivity)]
      linarith
    have hseq_Icc : ∀ k : ℕ, seq k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦
      ⟨by linarith [(hseq_Ioo k).1], (hseq_Ioo k).2.le⟩
    have hseq_lim : Tendsto seq atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun k ↦ ?_
      dsimp [seq]
      push_cast
      ring_nf
    have hw_lim : Tendsto (fun k ↦ w (seq k)) atTop (𝓝 (w 0)) :=
      (hw_cont 0 ⟨by norm_num, by norm_num⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim (.of_forall hseq_Icc))
    have hsol2_lim : Tendsto (fun k ↦ example56Sol2 (seq k)) atTop (𝓝 (example56Sol2 0)) :=
      (continuous_example56Sol2.tendsto 0).comp hseq_lim
    exact le_of_tendsto_of_tendsto hw_lim hsol2_lim
      (.of_forall fun k ↦ le_example56Sol2_of_subsolution_Ioo_pos hw (hseq_Ioo k))
  · rcases lt_or_eq_of_le hx.2 with hx_lt | rfl
    · exact le_example56Sol2_of_subsolution_Ioo_pos hw ⟨hx_pos, hx_lt⟩
    · have h1 : (1 : ℝ) ∈ frontier (Set.Ioo (-1 : ℝ) 1) := by
        rw [frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]
        exact Or.inr rfl
      simpa using hw_bdry 1 h1

/-- **Maximality of `example56Sol2` among viscosity solutions**: every viscosity solution `w` of
the homogeneous-Dirichlet eikonal problem `|w'| = example56RHS` on `(-1, 1)` with zero boundary
values satisfies `w x ≤ example56Sol2 x` for all `x ∈ [-1, 1]`. -/
theorem le_example56Sol2_of_isDirichletEikonalSolution {w : ℝ → ℝ}
    (hw : IsDirichletEikonalSolution (Set.Ioo (-1 : ℝ) 1) example56RHS w) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, w x ≤ example56Sol2 x :=
  le_example56Sol2_of_isDirichletEikonalSubsolution (isDirichletEikonalSolution_iff.mp hw).1

/-- **Uniform vanishing-viscosity convergence to `example56Sol2` on `[-1, 1]`**: as `ε → 0⁺`, the
radial vanishing-viscosity profiles `x ↦ radialViscousSol 1 ε example56RHS |x|` converge uniformly
on `[-1, 1]` to `example56Sol2`. -/
theorem tendstoUniformlyOn_viscous_example56Sol2 :
    TendstoUniformlyOn (fun ε x ↦ radialViscousSol 1 ε example56RHS |x|) example56Sol2
      (𝓝[>] 0) (Set.Icc (-1 : ℝ) 1) := by
  have hlip : LipschitzOnWith 1 example56RHS (Set.Ico 0 1) :=
    lipschitzWith_example56RHS.lipschitzOnWith
  have hrad := tendstoUniformlyOn_radialViscousSol_of_lipschitzOnWith (n := 1) hlip
  have hmono :
      TendstoUniformlyOn (fun ε x ↦ radialViscousSol 1 ε example56RHS |x|)
        (fun x ↦ radialLimitSol example56RHS |x|) (𝓝[>] 0) (Set.Icc (-1 : ℝ) 1) :=
    (hrad.comp (fun x : ℝ ↦ |x|)).mono fun x hx ↦ ⟨abs_nonneg x, abs_le.mpr hx⟩
  rwa [← funext example56Sol2_eq_radialLimitSol_example56RHS] at hmono

/-- **Three-dimensional joint instantiation for the non-constant potential `example56RHS`**: on the
unit ball `B(0, 1) ⊆ ℝ³`, the viscous approximations `viscousEikonalSol 3 ε example56RHS` solve the
classical vanishing-viscosity PDE for every `ε > 0`, `limitEikonalSol 3 example56RHS` (attaining
`1 / 4` at `0`) is the maximal homogeneous-Dirichlet eikonal viscosity solution and uniform
vanishing-viscosity limit on `closedBall 0 1`, and the `ε |log ε|` convergence rate holds on
`B(0, 1) \ {0}` for every `ε₀ ∈ (0, 1)`. -/
theorem vanishingViscosity_example56RHS_three :
    limitEikonalSol 3 example56RHS 0 = 1 / 4 ∧
      (∀ ε > 0,
        ContDiffOn ℝ 2 (viscousEikonalSol 3 ε example56RHS) (Metric.ball 0 1) ∧
          ContinuousOn (viscousEikonalSol 3 ε example56RHS) (Metric.closedBall 0 1) ∧
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖∇ (viscousEikonalSol 3 ε example56RHS) x‖ - example56RHS ‖x‖ =
              ε * Laplacian.laplacian (viscousEikonalSol 3 ε example56RHS) x) ∧
          (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            viscousEikonalSol 3 ε example56RHS x = 0)) ∧
      IsDirichletEikonalSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (fun x ↦ example56RHS ‖x‖) (limitEikonalSol 3 example56RHS) ∧
      (∀ w, IsDirichletEikonalSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (fun x ↦ example56RHS ‖x‖) w →
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
          w x ≤ limitEikonalSol 3 example56RHS x) ∧
      TendstoUniformlyOn (fun ε x ↦ viscousEikonalSol 3 ε example56RHS x)
        (limitEikonalSol 3 example56RHS) (𝓝[>] 0)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (∀ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0},
          |viscousEikonalSol 3 ε example56RHS x - limitEikonalSol 3 example56RHS x| ≤
            C * ε * |Real.log ε| * (1 - ‖x‖ - Real.log ‖x‖)) := by
  have hlip : LipschitzOnWith 1 example56RHS (Set.Ico 0 1) :=
    lipschitzWith_example56RHS.lipschitzOnWith
  have hnonneg : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ example56RHS r :=
    fun r _ ↦ example56RHS_nonneg r
  have h0 : limitEikonalSol 3 example56RHS 0 = 1 / 4 := by
    rw [limitEikonalSol_apply, norm_zero, ← abs_zero,
      ← example56Sol2_eq_radialLimitSol_example56RHS, example56Sol2_zero]
  obtain ⟨hsol, hmax, hunif⟩ :=
    vanishingViscosity_selects_maximal_solution (by decide : 0 < 3) hlip hnonneg
  exact ⟨h0, fun ε hε ↦ viscousEikonalSol_solves_vanishingViscosity_of_lipschitzOnWith
      (by decide : 0 < 3) hε hlip hnonneg,
    hsol, hmax, hunif,
    fun ε₀ hε₀ ↦ exists_viscousEikonalSol_sub_limitEikonalSol_rate hlip hε₀⟩

/-- **One-dimensional joint instantiation for `example56RHS`**: on `EuclideanSpace ℝ (Fin 1)`,
`limitEikonalSol 1 example56RHS` coincides pointwise with `x ↦ example56Sol2 (x 0)`, attains
`1 / 4` at `0`, is radially symmetric, is the maximal homogeneous-Dirichlet eikonal viscosity
solution on `B(0, 1)`, and is the uniform vanishing-viscosity limit of
`viscousEikonalSol 1 ε example56RHS` on `closedBall 0 1`. -/
theorem vanishingViscosity_example56RHS_one :
    (∀ x : EuclideanSpace ℝ (Fin 1),
        limitEikonalSol 1 example56RHS x = example56Sol2 (x 0)) ∧
      limitEikonalSol 1 example56RHS 0 = 1 / 4 ∧
      TauCeti.PDE.IsRadiallySymmetricProfile (limitEikonalSol 1 example56RHS) ∧
      IsDirichletEikonalSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (fun x ↦ example56RHS ‖x‖) (limitEikonalSol 1 example56RHS) ∧
      (∀ w, IsDirichletEikonalSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (fun x ↦ example56RHS ‖x‖) w →
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
          w x ≤ limitEikonalSol 1 example56RHS x) ∧
      TendstoUniformlyOn (fun ε x ↦ viscousEikonalSol 1 ε example56RHS x)
        (limitEikonalSol 1 example56RHS) (𝓝[>] 0)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  have hlip : LipschitzOnWith 1 example56RHS (Set.Ico 0 1) :=
    lipschitzWith_example56RHS.lipschitzOnWith
  have hnonneg : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ example56RHS r :=
    fun r _ ↦ example56RHS_nonneg r
  have heq : ∀ x : EuclideanSpace ℝ (Fin 1),
      limitEikonalSol 1 example56RHS x = example56Sol2 (x 0) := by
    intro x
    have hnorm : ‖x‖ = |x 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs]
    rw [limitEikonalSol_apply, hnorm, ← example56Sol2_eq_radialLimitSol_example56RHS]
  have h0 : limitEikonalSol 1 example56RHS 0 = 1 / 4 := by
    rw [limitEikonalSol_apply, norm_zero, ← abs_zero,
      ← example56Sol2_eq_radialLimitSol_example56RHS, example56Sol2_zero]
  obtain ⟨hrad, hsol, hmax, hunif⟩ :=
    vanishingViscosity_selects_maximal_radial_solution (by decide : 0 < 1) hlip hnonneg
  exact ⟨heq, h0, hrad, hsol, hmax, hunif⟩

/-- Radial symmetry (`IsRadiallySymmetricProfile`) of the three-dimensional limiting profile
`limitEikonalSol 3 example56RHS`. -/
theorem isRadiallySymmetricProfile_example56RHS_three :
    TauCeti.PDE.IsRadiallySymmetricProfile (limitEikonalSol 3 example56RHS) :=
  isRadiallySymmetricProfile_limitEikonalSol 3 example56RHS

end Papers.arxiv_2508_13230
