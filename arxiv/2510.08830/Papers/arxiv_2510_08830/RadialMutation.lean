module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhi Xu, Yifan Guo, Hiroki Kawabe,
   Kentaro Yaji, "Data-driven multifidelity and multiscale topology optimization based on
   phasor-based evolutionary de-homogenization", arXiv:2510.08830 (v1),
   https://arxiv.org/abs/2510.08830. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.CubicConvolution
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Radial Sampling Perturbation and Bicubic Deformation Mutation (`arXiv:2510.08830v1`)

This module formalizes Section 3.5 (Mutation: deformation-based mutation via radial sampling
perturbation) and the L-bracket mutation parameters of Section 4.2.1 from Shuzhi Xu, Yifan Guo,
Hiroki Kawabe, and Kentaro Yaji, *Data-driven multifidelity and multiscale topology optimization
based on phasor-based evolutionary de-homogenization* (`arXiv:2510.08830v1`):

1. **Integer grid coordinates and radial attenuation (`radialAttenuation`)**:
   the spatially decaying influence factor
   $$\alpha_{\mathrm{m}}(i, j) = \max\!\left(0,\; 1 - \frac{\|(i, j) - c_0\|}{r_m}\right)^{p_0}$$
   with unit-interval bounds $0 \le \alpha_{\mathrm{m}} \le 1$, attainment $\alpha_{\mathrm{m}} = 1$
   at the perturbation center $c_0$, exact compact support characterization
   $\alpha_{\mathrm{m}}(x) = 0 \iff r_m \le \|x - c_0\|$ for $r_m > 0, p_0 > 0$, radial decay
   antitonicity, and monotonicity in $r_m$ and $p_0$.
2. **Deformed sampling coordinates and Keys bicubic mutation (`deformedSampleCoord`,
   `bicubicDeformMutate`)**:
   the deformed grid sampling map $\boldsymbol{\phi}'_{\mathrm{m}}(i, j) =
   (i - \alpha_{\mathrm{m}} u_x(i, j),\, j + \alpha_{\mathrm{m}} u_y(i, j))$ coupled to the
   separable Keys cubic convolution interpolant `CubicConvolution.bicubicConv2D`, proving exact
   exterior preservation outside radius $r_m$, preservation under zero displacement, constant
   reproduction, biquadratic polynomial evaluation at $a = -1/2$, uniform $25/16$ Lebesgue
   stability, and global $C^1(\mathbb{R}^2)$ regularity of the interpolated image field.
3. **Literal-text discrepancy witnesses (`paperLiteralBicubicStencil`,
   `not_contDiff_two_bicubicConv2D_unitImpulse`)**:
   - Stencil-center discrepancy (Section 3.5, `main2.tex:593–596`): centering the $4 \times 4$ Keys
     stencil at the output pixel $(i, j)$ rather than $(\lfloor x' \rfloor, \lfloor y' \rfloor)$
     violates partition of unity and constant reproduction on $I \equiv 1$ at sub-pixel negative
     shifts $(i - 1/2, j)$ (yielding $17/16 \ne 1$) and shifts $\ge 3$ (yielding $0 \ne 1$).
   - Second-order continuity discrepancy (Section 3.5, `main2.tex:608–609`): at $a = -1/2$, Keys
     bicubic interpolation is globally $C^1(\mathbb{R}^2)$ but fails $C^2(\mathbb{R}^2)$ on the
     unit impulse grid.
4. **L-bracket mutation parameter witness (Section 4.2.1)**:
   instantiation at $r_m = 20$ and $p_0 = 2$ verifying radial decay, exterior invariance, and
   non-trivial deformed resampling at $a = -1/2$.

## Main declarations

- `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.gridPoint`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.radialAttenuation`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.radialAttenuation_nonneg`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.radialAttenuation_le_one`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.radialAttenuation_at_center`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.radialAttenuation_eq_zero_iff`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.radialAttenuation_anti_dist`.
- `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.deformedSampleCoord`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.deformedSampleCoord_eq_grid_of_le_dist`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.sq_norm_deformedSampleCoord_sub_grid_le`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.bicubicDeformMutate`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.bicubicDeformMutate_eq_of_le_dist`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.bicubicDeformMutate_const`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.bicubicDeformMutate_biquadratic_neg_half`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.abs_bicubicDeformMutate_neg_half_le`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.contDiff_one_bicubicDeformField`.
- `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.paperLiteralBicubicStencil`,
  `EvolutionaryDehomogenization.paperLiteralBicubicStencil_const_neg_half_shift`,
  `EvolutionaryDehomogenization.paperLiteralBicubicStencil_const_three_shift`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.unitImpulseGrid`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.not_contDiff_two_bicubicConv2D_unitImpulse`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.lBracketMutation_witness`.

## Source correspondence

- Compiled source `main2.tex` (`arXiv:2510.08830v1`),
  Section 3.5 (Mutation: deformation-based mutation via radial sampling perturbation; Eqs. 26–30)
  and Section 4.2.1 ($r_m = 20, p_0 = 2$). See `README.md#formalization-notes` for discussion of
  the stencil-centering repair and $C^1$ vs. $C^2$ regularity analysis.
-/

@[expose] public section

namespace Papers.arxiv_2510_08830.EvolutionaryDehomogenization

/-! ### 1. Regular Integer Grid Coordinates and Radial Attenuation -/

section RadialAttenuation

/-- Embeds a discrete integer pixel index `(i, j) ∈ ℤ × ℤ` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gridPoint (i j : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(i : ℝ), (j : ℝ)]

/-- Definitional unfolding of `gridPoint`. -/
theorem gridPoint_def (i j : ℤ) :
    gridPoint i j = WithLp.toLp 2 ![(i : ℝ), (j : ℝ)] := rfl

@[simp, grind =]
theorem gridPoint_apply_zero (i j : ℤ) : gridPoint i j 0 = (i : ℝ) := rfl

@[simp, grind =]
theorem gridPoint_apply_one (i j : ℤ) : gridPoint i j 1 = (j : ℝ) := rfl

/-- Exact Euclidean norm formula between two integer grid points. -/
theorem norm_gridPoint_sub (i₁ j₁ i₂ j₂ : ℤ) :
    ‖gridPoint i₁ j₁ - gridPoint i₂ j₂‖ =
      Real.sqrt (((i₁ : ℝ) - i₂) ^ 2 + ((j₁ : ℝ) - j₂) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, gridPoint_apply_zero, gridPoint_apply_one,
    Real.norm_eq_abs, sq_abs]

/-- Spatially decaying radial attenuation factor
`α_m(x) = max(0, 1 - ‖x - c₀‖ / r_m) ^ p₀` around perturbation center `c₀` with radius `r_m`
and smoothness exponent `p₀`. -/
noncomputable def radialAttenuation (c₀ : EuclideanSpace ℝ (Fin 2)) (r_m p₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (max 0 (1 - ‖x - c₀‖ / r_m)) ^ p₀

/-- Definitional unfolding of `radialAttenuation`. -/
theorem radialAttenuation_def (c₀ : EuclideanSpace ℝ (Fin 2)) (r_m p₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    radialAttenuation c₀ r_m p₀ x = (max 0 (1 - ‖x - c₀‖ / r_m)) ^ p₀ := rfl

/-- `radialAttenuation` is everywhere nonnegative. -/
theorem radialAttenuation_nonneg (c₀ : EuclideanSpace ℝ (Fin 2)) (r_m p₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ radialAttenuation c₀ r_m p₀ x :=
  Real.rpow_nonneg (le_max_left 0 _) p₀

/-- For positive radius `r_m > 0` and exponent `p₀ ≥ 0`, `radialAttenuation` is at most `1`. -/
theorem radialAttenuation_le_one {r_m p₀ : ℝ} (hr : 0 < r_m) (hp : 0 ≤ p₀)
    (c₀ x : EuclideanSpace ℝ (Fin 2)) :
    radialAttenuation c₀ r_m p₀ x ≤ 1 := by
  rw [radialAttenuation_def]
  have hle1 : 1 - ‖x - c₀‖ / r_m ≤ 1 := by
    have hdiv : 0 ≤ ‖x - c₀‖ / r_m := div_nonneg (norm_nonneg _) hr.le
    linarith
  exact Real.rpow_le_one (le_max_left 0 _) (max_le zero_le_one hle1) hp

/-- At the perturbation center `x = c₀`, the radial attenuation factor attains `1`. -/
@[simp, grind =]
theorem radialAttenuation_at_center (c₀ : EuclideanSpace ℝ (Fin 2)) (r_m p₀ : ℝ) :
    radialAttenuation c₀ r_m p₀ c₀ = 1 := by
  rw [radialAttenuation_def, sub_self, norm_zero, zero_div, sub_zero, max_eq_right zero_le_one,
    Real.one_rpow]

/-- Outside the closed perturbation ball `r_m ≤ ‖x - c₀‖`, `radialAttenuation` vanishes when
`r_m > 0` and `p₀ > 0`. -/
theorem radialAttenuation_eq_zero_of_le_dist {r_m p₀ : ℝ} (hr : 0 < r_m) (hp : 0 < p₀)
    {c₀ x : EuclideanSpace ℝ (Fin 2)} (hdist : r_m ≤ ‖x - c₀‖) :
    radialAttenuation c₀ r_m p₀ x = 0 := by
  rw [radialAttenuation_def]
  have hle : 1 - ‖x - c₀‖ / r_m ≤ 0 := by
    have h1 : 1 ≤ ‖x - c₀‖ / r_m := (one_le_div hr).mpr hdist
    linarith
  rw [max_eq_left hle, Real.zero_rpow hp.ne']

/-- Strictly inside the perturbation ball `‖x - c₀‖ < r_m`, `radialAttenuation` is strictly
positive when `r_m > 0`. -/
theorem radialAttenuation_pos_of_dist_lt {r_m p₀ : ℝ} (hr : 0 < r_m)
    {c₀ x : EuclideanSpace ℝ (Fin 2)} (hdist : ‖x - c₀‖ < r_m) :
    0 < radialAttenuation c₀ r_m p₀ x := by
  rw [radialAttenuation_def]
  have hpos : 0 < 1 - ‖x - c₀‖ / r_m := by
    have hlt : ‖x - c₀‖ / r_m < 1 := (div_lt_one hr).mpr hdist
    linarith
  exact Real.rpow_pos_of_pos (lt_max_of_lt_right hpos) p₀

/-- Exact support characterization of `radialAttenuation`: for `r_m > 0` and `p₀ > 0`,
`radialAttenuation c₀ r_m p₀ x = 0 ↔ r_m ≤ ‖x - c₀‖`. -/
theorem radialAttenuation_eq_zero_iff {r_m p₀ : ℝ} (hr : 0 < r_m) (hp : 0 < p₀)
    (c₀ x : EuclideanSpace ℝ (Fin 2)) :
    radialAttenuation c₀ r_m p₀ x = 0 ↔ r_m ≤ ‖x - c₀‖ := by
  constructor
  · intro h0
    by_contra hlt
    push Not at hlt
    exact (radialAttenuation_pos_of_dist_lt hr hlt).ne' h0
  · exact radialAttenuation_eq_zero_of_le_dist hr hp

/-- Radial decay antitonicity: points farther from `c₀` receive smaller or equal attenuation. -/
theorem radialAttenuation_anti_dist {r_m p₀ : ℝ} (hr : 0 < r_m) (hp : 0 ≤ p₀)
    {c₀ x y : EuclideanSpace ℝ (Fin 2)} (hxy : ‖x - c₀‖ ≤ ‖y - c₀‖) :
    radialAttenuation c₀ r_m p₀ y ≤ radialAttenuation c₀ r_m p₀ x := by
  rw [radialAttenuation_def, radialAttenuation_def]
  refine Real.rpow_le_rpow (le_max_left 0 _) ?_ hp
  refine max_le_max_left 0 ?_
  have hdiv : ‖x - c₀‖ / r_m ≤ ‖y - c₀‖ / r_m := div_le_div_of_nonneg_right hxy hr.le
  linarith

/-- Increasing the perturbation radius `r_m` increases or preserves `radialAttenuation`. -/
theorem radialAttenuation_mono_radius {r₁ r₂ p₀ : ℝ} (hr₁ : 0 < r₁) (hrr : r₁ ≤ r₂) (hp : 0 ≤ p₀)
    (c₀ x : EuclideanSpace ℝ (Fin 2)) :
    radialAttenuation c₀ r₁ p₀ x ≤ radialAttenuation c₀ r₂ p₀ x := by
  rw [radialAttenuation_def, radialAttenuation_def]
  refine Real.rpow_le_rpow (le_max_left 0 _) ?_ hp
  refine max_le_max_left 0 ?_
  have hdiv : ‖x - c₀‖ / r₂ ≤ ‖x - c₀‖ / r₁ :=
    div_le_div_of_nonneg_left (norm_nonneg _) hr₁ hrr
  linarith

/-- Increasing a nonnegative decay exponent `p₀` decreases or preserves `radialAttenuation` when
`r_m > 0`. -/
theorem radialAttenuation_anti_power {r_m p₁ p₂ : ℝ} (hr : 0 < r_m) (hp₁ : 0 ≤ p₁)
    (hp : p₁ ≤ p₂) (c₀ x : EuclideanSpace ℝ (Fin 2)) :
    radialAttenuation c₀ r_m p₂ x ≤ radialAttenuation c₀ r_m p₁ x := by
  rw [radialAttenuation_def, radialAttenuation_def]
  have hle1 : max 0 (1 - ‖x - c₀‖ / r_m) ≤ 1 := by
    refine max_le zero_le_one ?_
    have hdiv : 0 ≤ ‖x - c₀‖ / r_m := div_nonneg (norm_nonneg _) hr.le
    linarith
  exact Real.rpow_le_rpow_of_exponent_ge' (le_max_left 0 _) hle1 hp₁ hp

end RadialAttenuation

/-! ### 2. Deformed Sampling Coordinates and Keys Bicubic Mutation -/

section BicubicMutation

/-- Deformed sampling coordinate `φ'_m(i, j) = (i - α_m u_x(i, j), j + α_m u_y(i, j))` from
radial sampling perturbation. -/
noncomputable def deformedSampleCoord (c₀ : EuclideanSpace ℝ (Fin 2)) (r_m p₀ : ℝ)
    (ux uy : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ × ℝ :=
  let α := radialAttenuation c₀ r_m p₀ (gridPoint i j)
  ((i : ℝ) - α * ux i j, (j : ℝ) + α * uy i j)

/-- Definitional unfolding of `deformedSampleCoord`. -/
theorem deformedSampleCoord_def (c₀ : EuclideanSpace ℝ (Fin 2)) (r_m p₀ : ℝ)
    (ux uy : ℤ → ℤ → ℝ) (i j : ℤ) :
    deformedSampleCoord c₀ r_m p₀ ux uy i j =
      ((i : ℝ) - radialAttenuation c₀ r_m p₀ (gridPoint i j) * ux i j,
        (j : ℝ) + radialAttenuation c₀ r_m p₀ (gridPoint i j) * uy i j) := rfl

@[simp, grind =]
theorem deformedSampleCoord_fst (c₀ : EuclideanSpace ℝ (Fin 2)) (r_m p₀ : ℝ)
    (ux uy : ℤ → ℤ → ℝ) (i j : ℤ) :
    (deformedSampleCoord c₀ r_m p₀ ux uy i j).1 =
      (i : ℝ) - radialAttenuation c₀ r_m p₀ (gridPoint i j) * ux i j := rfl

@[simp, grind =]
theorem deformedSampleCoord_snd (c₀ : EuclideanSpace ℝ (Fin 2)) (r_m p₀ : ℝ)
    (ux uy : ℤ → ℤ → ℝ) (i j : ℤ) :
    (deformedSampleCoord c₀ r_m p₀ ux uy i j).2 =
      (j : ℝ) + radialAttenuation c₀ r_m p₀ (gridPoint i j) * uy i j := rfl

/-- Outside the perturbation radius `r_m ≤ ‖gridPoint i j - c₀‖`, `deformedSampleCoord` coincides
with the undeformed grid coordinate `(i, j)`. -/
theorem deformedSampleCoord_eq_grid_of_le_dist {r_m p₀ : ℝ} (hr : 0 < r_m) (hp : 0 < p₀)
    {c₀ : EuclideanSpace ℝ (Fin 2)} (ux uy : ℤ → ℤ → ℝ) {i j : ℤ}
    (hdist : r_m ≤ ‖gridPoint i j - c₀‖) :
    deformedSampleCoord c₀ r_m p₀ ux uy i j = ((i : ℝ), (j : ℝ)) := by
  rw [deformedSampleCoord_def, radialAttenuation_eq_zero_of_le_dist hr hp hdist, zero_mul,
    zero_mul, sub_zero, add_zero]

/-- At an integer perturbation center `c₀ = gridPoint i₀ j₀`, the full displacement
`(-ux i₀ j₀, +uy i₀ j₀)` is applied. -/
theorem deformedSampleCoord_at_center (r_m p₀ : ℝ) (ux uy : ℤ → ℤ → ℝ) (i₀ j₀ : ℤ) :
    deformedSampleCoord (gridPoint i₀ j₀) r_m p₀ ux uy i₀ j₀ =
      ((i₀ : ℝ) - ux i₀ j₀, (j₀ : ℝ) + uy i₀ j₀) := by
  rw [deformedSampleCoord_def, radialAttenuation_at_center, one_mul, one_mul]

/-- Euclidean displacement bound between `deformedSampleCoord` and the original grid coordinate
`(i, j)`: the squared Euclidean shift equals `α² (u_x² + u_y²) ≤ u_x² + u_y²` when `r_m > 0`,
`p₀ ≥ 0`. -/
theorem sq_norm_deformedSampleCoord_sub_grid_le {r_m p₀ : ℝ} (hr : 0 < r_m) (hp : 0 ≤ p₀)
    (c₀ : EuclideanSpace ℝ (Fin 2)) (ux uy : ℤ → ℤ → ℝ) (i j : ℤ) :
    ((deformedSampleCoord c₀ r_m p₀ ux uy i j).1 - (i : ℝ)) ^ 2 +
        ((deformedSampleCoord c₀ r_m p₀ ux uy i j).2 - (j : ℝ)) ^ 2 ≤
      (ux i j) ^ 2 + (uy i j) ^ 2 := by
  set α := radialAttenuation c₀ r_m p₀ (gridPoint i j)
  have h0 : 0 ≤ α := radialAttenuation_nonneg c₀ r_m p₀ (gridPoint i j)
  have h1 : α ≤ 1 := radialAttenuation_le_one hr hp c₀ (gridPoint i j)
  have hsq : α ^ 2 ≤ 1 := by nlinarith
  have hsum :
      ((deformedSampleCoord c₀ r_m p₀ ux uy i j).1 - (i : ℝ)) ^ 2 +
          ((deformedSampleCoord c₀ r_m p₀ ux uy i j).2 - (j : ℝ)) ^ 2 =
        α ^ 2 * ((ux i j) ^ 2 + (uy i j) ^ 2) := by
    simp only [deformedSampleCoord_fst, deformedSampleCoord_snd, α]
    ring
  rw [hsum]
  exact mul_le_of_le_one_left (by positivity) hsq

/-- Keys bicubic deformation-based mutation operator evaluating the 2D tensor-product Keys bicubic
interpolant `CubicConvolution.bicubicConv2D a I` at the radially deformed sampling coordinate
`deformedSampleCoord c₀ r_m p₀ ux uy i j`. -/
noncomputable def bicubicDeformMutate (a : ℝ) (I : ℤ → ℤ → ℝ)
    (c₀ : EuclideanSpace ℝ (Fin 2)) (r_m p₀ : ℝ) (ux uy : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  let φ' := deformedSampleCoord c₀ r_m p₀ ux uy i j
  CubicConvolution.bicubicConv2D a I φ'.1 φ'.2

/-- Definitional unfolding of `bicubicDeformMutate`. -/
theorem bicubicDeformMutate_def (a : ℝ) (I : ℤ → ℤ → ℝ)
    (c₀ : EuclideanSpace ℝ (Fin 2)) (r_m p₀ : ℝ) (ux uy : ℤ → ℤ → ℝ) (i j : ℤ) :
    bicubicDeformMutate a I c₀ r_m p₀ ux uy i j =
      CubicConvolution.bicubicConv2D a I
        (deformedSampleCoord c₀ r_m p₀ ux uy i j).1
        (deformedSampleCoord c₀ r_m p₀ ux uy i j).2 := rfl

/-- Exact exterior invariance: at every grid pixel `(i, j)` outside the perturbation radius
`r_m ≤ ‖gridPoint i j - c₀‖`, `bicubicDeformMutate` preserves `I i j` identically. -/
theorem bicubicDeformMutate_eq_of_le_dist (a : ℝ) (I : ℤ → ℤ → ℝ)
    {r_m p₀ : ℝ} (hr : 0 < r_m) (hp : 0 < p₀) {c₀ : EuclideanSpace ℝ (Fin 2)}
    (ux uy : ℤ → ℤ → ℝ) {i j : ℤ} (hdist : r_m ≤ ‖gridPoint i j - c₀‖) :
    bicubicDeformMutate a I c₀ r_m p₀ ux uy i j = I i j := by
  rw [bicubicDeformMutate_def, deformedSampleCoord_eq_grid_of_le_dist hr hp ux uy hdist,
    CubicConvolution.bicubicConv2D_intCast]

/-- Where the local displacement field vanishes (`ux i j = 0` and `uy i j = 0`),
`bicubicDeformMutate` preserves `I i j` identically. -/
theorem bicubicDeformMutate_eq_of_zero_disp (a : ℝ) (I : ℤ → ℤ → ℝ)
    (c₀ : EuclideanSpace ℝ (Fin 2)) (r_m p₀ : ℝ) (ux uy : ℤ → ℤ → ℝ) (i j : ℤ)
    (hx : ux i j = 0) (hy : uy i j = 0) :
    bicubicDeformMutate a I c₀ r_m p₀ ux uy i j = I i j := by
  rw [bicubicDeformMutate_def, deformedSampleCoord_fst, deformedSampleCoord_snd, hx, hy, mul_zero,
    sub_zero, add_zero, CubicConvolution.bicubicConv2D_intCast]

/-- Constant-image invariance: `bicubicDeformMutate` preserves any constant image `fun _ _ ↦ c`
identically for every smoothness parameter `a`. -/
@[simp]
theorem bicubicDeformMutate_const (a c : ℝ) (c₀ : EuclideanSpace ℝ (Fin 2)) (r_m p₀ : ℝ)
    (ux uy : ℤ → ℤ → ℝ) (i j : ℤ) :
    bicubicDeformMutate a (fun _ _ ↦ c) c₀ r_m p₀ ux uy i j = c := by
  rw [bicubicDeformMutate_def, CubicConvolution.bicubicConv2D_const]

/-- Biquadratic image covariance at Keys's parameter `a = -1/2`: mutating samples of a biquadratic
polynomial yields the exact polynomial value at `deformedSampleCoord`. -/
theorem bicubicDeformMutate_biquadratic_neg_half (coeff : ℕ → ℕ → ℝ)
    (c₀ : EuclideanSpace ℝ (Fin 2)) (r_m p₀ : ℝ) (ux uy : ℤ → ℤ → ℝ) (i j : ℤ) :
    bicubicDeformMutate (-1 / 2)
        (fun u v ↦ ∑ p ∈ Finset.range 3, ∑ q ∈ Finset.range 3,
          coeff p q * (u : ℝ) ^ p * (v : ℝ) ^ q)
        c₀ r_m p₀ ux uy i j =
      ∑ p ∈ Finset.range 3, ∑ q ∈ Finset.range 3,
        coeff p q *
          (deformedSampleCoord c₀ r_m p₀ ux uy i j).1 ^ p *
          (deformedSampleCoord c₀ r_m p₀ ux uy i j).2 ^ q := by
  rw [bicubicDeformMutate_def, CubicConvolution.bicubicConv2D_biquadratic_neg_half]

/-- Uniform `25/16` stability bound for Keys bicubic deformation mutation at `a = -1/2`: if
`|I u v| ≤ M` everywhere on the grid, then `|bicubicDeformMutate (-1/2) I ... i j| ≤ (25/16) * M`.
-/
theorem abs_bicubicDeformMutate_neg_half_le {I : ℤ → ℤ → ℝ} {M : ℝ}
    (hM : ∀ u v : ℤ, |I u v| ≤ M)
    (c₀ : EuclideanSpace ℝ (Fin 2)) (r_m p₀ : ℝ) (ux uy : ℤ → ℤ → ℝ) (i j : ℤ) :
    |bicubicDeformMutate (-1 / 2) I c₀ r_m p₀ ux uy i j| ≤ (25 / 16) * M := by
  rw [bicubicDeformMutate_def]
  exact CubicConvolution.abs_bicubicConv2D_neg_half_le _ _ fun _ _ _ _ ↦ hM _ _

/-- Global `C^1(ℝ × ℝ)` regularity of the underlying bicubic resampling field used in
deformation-based mutation. -/
theorem contDiff_one_bicubicDeformField (a : ℝ) (I : ℤ → ℤ → ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ CubicConvolution.bicubicConv2D a I p.1 p.2) :=
  CubicConvolution.contDiff_one_bicubicConv2D a I

end BicubicMutation

/-! ### 3. Discrepancy Witnesses (Stencil Centering and `C^1` vs `C^2` Regularity) -/

section DiscrepancyWitnesses

/-- Literal `4 × 4` stencil sum centered at the output pixel `(i, j)` rather than
`(⌊x'⌋, ⌊y'⌋)`:
`∑ m ∈ [-1, 2], ∑ n ∈ [-1, 2], I (i + m) (j + n) * keysKernel2D a (x' - (i + m)) (y' - (j + n))`.
-/
noncomputable def paperLiteralBicubicStencil (a : ℝ) (I : ℤ → ℤ → ℝ) (i j : ℤ)
    (x' y' : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (-1 : ℤ) 2, ∑ n ∈ Finset.Icc (-1 : ℤ) 2,
    I (i + m) (j + n) * CubicConvolution.keysKernel2D a (x' - (i + m : ℤ)) (y' - (j + n : ℤ))

/-- Definitional unfolding of `paperLiteralBicubicStencil`. -/
theorem paperLiteralBicubicStencil_def (a : ℝ) (I : ℤ → ℤ → ℝ) (i j : ℤ) (x' y' : ℝ) :
    paperLiteralBicubicStencil a I i j x' y' =
      ∑ m ∈ Finset.Icc (-1 : ℤ) 2, ∑ n ∈ Finset.Icc (-1 : ℤ) 2,
        I (i + m) (j + n) *
          CubicConvolution.keysKernel2D a (x' - (i + m : ℤ)) (y' - (j + n : ℤ)) := rfl

private lemma sum_Icc_neg_one_two (f : ℤ → ℝ) :
    ∑ m ∈ Finset.Icc (-1 : ℤ) 2, f m = f (-1) + f 0 + f 1 + f 2 := by
  have hset : Finset.Icc (-1 : ℤ) 2 = {-1, 0, 1, 2} := by decide
  rw [hset]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert, Finset.sum_singleton,
    Int.reduceNeg, Int.reduceEq, or_self, not_false_eq_true]
  ring

private lemma paperLiteralBicubicStencil_const_factor (a : ℝ) (i j : ℤ) (x' y' : ℝ) :
    paperLiteralBicubicStencil a (fun _ _ ↦ 1) i j x' y' =
      (∑ m ∈ Finset.Icc (-1 : ℤ) 2, CubicConvolution.keysKernel a (x' - (i + m : ℤ))) *
        (∑ n ∈ Finset.Icc (-1 : ℤ) 2, CubicConvolution.keysKernel a (y' - (j + n : ℤ))) := by
  rw [paperLiteralBicubicStencil_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [one_mul, CubicConvolution.keysKernel2D_def]

private lemma sum_keysKernel_integer_shift (a : ℝ) (j : ℤ) :
    ∑ n ∈ Finset.Icc (-1 : ℤ) 2,
      CubicConvolution.keysKernel a ((j : ℝ) - (j + n : ℤ)) = 1 := by
  rw [sum_Icc_neg_one_two]
  have h : ∀ n : ℤ, (j : ℝ) - (j + n : ℤ) = ((-n : ℤ) : ℝ) := fun n ↦ by push_cast; ring
  simp only [h, CubicConvolution.keysKernel_intCast]
  norm_num

/-- **Discrepancy witness (sub-pixel negative shift)**: on the constant image `I ≡ 1` with
`a = -1/2` and a half-pixel left shift `x' = i - 1/2, y' = j`, the literal output-centered
stencil `paperLiteralBicubicStencil` evaluates to `17/16 ≠ 1`, violating constant reproduction,
whereas the floor-centered `bicubicDeformMutate` evaluates to `1`. -/
theorem paperLiteralBicubicStencil_const_neg_half_shift (i j : ℤ) :
    paperLiteralBicubicStencil (-1 / 2) (fun _ _ ↦ 1) i j ((i : ℝ) - 1 / 2) (j : ℝ) =
        17 / 16 ∧
      paperLiteralBicubicStencil (-1 / 2) (fun _ _ ↦ 1) i j ((i : ℝ) - 1 / 2) (j : ℝ) ≠ 1 ∧
      bicubicDeformMutate (-1 / 2) (fun _ _ ↦ 1) (gridPoint i j) 20 2
        (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 0) i j = 1 := by
  have hy :
      ∑ n ∈ Finset.Icc (-1 : ℤ) 2, CubicConvolution.keysKernel (-1 / 2) ((j : ℝ) - (j + n : ℤ)) =
        1 := sum_keysKernel_integer_shift (-1 / 2) j
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hm1 : CubicConvolution.keysKernel (-1 / 2) (((i : ℝ) - 1 / 2) - (i + (-1 : ℤ) : ℤ)) =
      9 / 16 := by
    have heq : ((i : ℝ) - 1 / 2) - (i + (-1 : ℤ) : ℤ) = (1 / 2 : ℝ) - (0 : ℤ) := by
      push_cast; ring
    rw [heq, CubicConvolution.keysKernel_sub_zero_of_mem_Icc (-1 / 2) ht]
    norm_num
  have h0 : CubicConvolution.keysKernel (-1 / 2) (((i : ℝ) - 1 / 2) - (i + (0 : ℤ) : ℤ)) =
      9 / 16 := by
    have heq : ((i : ℝ) - 1 / 2) - (i + (0 : ℤ) : ℤ) = -((1 / 2 : ℝ) - (0 : ℤ)) := by
      push_cast; ring
    rw [heq, CubicConvolution.keysKernel_neg,
      CubicConvolution.keysKernel_sub_zero_of_mem_Icc (-1 / 2) ht]
    norm_num
  have h1 : CubicConvolution.keysKernel (-1 / 2) (((i : ℝ) - 1 / 2) - (i + (1 : ℤ) : ℤ)) =
      -1 / 16 := by
    have heq : ((i : ℝ) - 1 / 2) - (i + (1 : ℤ) : ℤ) = -((1 / 2 : ℝ) - (-1 : ℤ)) := by
      push_cast; ring
    rw [heq, CubicConvolution.keysKernel_neg,
      CubicConvolution.keysKernel_sub_neg_one_of_mem_Icc (-1 / 2) ht]
    norm_num
  have h2 : CubicConvolution.keysKernel (-1 / 2) (((i : ℝ) - 1 / 2) - (i + (2 : ℤ) : ℤ)) = 0 := by
    refine CubicConvolution.keysKernel_eq_zero_of_two_le (-1 / 2) ?_
    have heq : ((i : ℝ) - 1 / 2) - (i + (2 : ℤ) : ℤ) = -5 / 2 := by push_cast; ring
    rw [heq]
    norm_num
  have hval :
      paperLiteralBicubicStencil (-1 / 2) (fun _ _ ↦ 1) i j ((i : ℝ) - 1 / 2) (j : ℝ) =
        17 / 16 := by
    rw [paperLiteralBicubicStencil_const_factor, hy, mul_one, sum_Icc_neg_one_two, hm1, h0, h1, h2]
    norm_num
  refine ⟨hval, by rw [hval]; norm_num, bicubicDeformMutate_const (-1 / 2) 1 _ _ _ _ _ i j⟩

/-- **Discrepancy witness (large shift within perturbation radius)**: on the constant image `I ≡ 1`
with a shift `x' = i + 3, y' = j`, all 16 terms of `paperLiteralBicubicStencil` vanish, giving
`0 ≠ 1`, whereas `bicubicDeformMutate` evaluates to `1`. -/
theorem paperLiteralBicubicStencil_const_three_shift (a : ℝ) (i j : ℤ) :
    paperLiteralBicubicStencil a (fun _ _ ↦ 1) i j ((i : ℝ) + 3) (j : ℝ) = 0 ∧
      paperLiteralBicubicStencil a (fun _ _ ↦ 1) i j ((i : ℝ) + 3) (j : ℝ) ≠ 1 ∧
      bicubicDeformMutate a (fun _ _ ↦ 1) (gridPoint i j) 20 2
        (fun _ _ ↦ -3) (fun _ _ ↦ 0) i j = 1 := by
  have hy :
      ∑ n ∈ Finset.Icc (-1 : ℤ) 2, CubicConvolution.keysKernel a ((j : ℝ) - (j + n : ℤ)) = 1 :=
    sum_keysKernel_integer_shift a j
  have hx :
      ∑ m ∈ Finset.Icc (-1 : ℤ) 2,
          CubicConvolution.keysKernel a (((i : ℝ) + 3) - (i + m : ℤ)) = 0 := by
    rw [sum_Icc_neg_one_two]
    have h : ∀ m : ℤ, ((i : ℝ) + 3) - (i + m : ℤ) = ((3 - m : ℤ) : ℝ) := fun m ↦ by
      push_cast; ring
    simp only [h, CubicConvolution.keysKernel_intCast]
    norm_num
  have hval : paperLiteralBicubicStencil a (fun _ _ ↦ 1) i j ((i : ℝ) + 3) (j : ℝ) = 0 := by
    rw [paperLiteralBicubicStencil_const_factor, hx, hy, zero_mul]
  exact ⟨hval, by norm_num [hval], bicubicDeformMutate_const a 1 _ _ _ _ _ i j⟩

/-- Unit discrete impulse grid `δ_{(0,0)} : ℤ → ℤ → ℝ`. -/
def unitImpulseGrid (i j : ℤ) : ℝ :=
  if i = 0 ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `unitImpulseGrid`. -/
theorem unitImpulseGrid_def (i j : ℤ) :
    unitImpulseGrid i j = if i = 0 ∧ j = 0 then 1 else 0 := rfl

private lemma unitImpulseGrid_mul (i j : ℤ) :
    unitImpulseGrid i j = (if i = 0 then (1 : ℝ) else 0) * (if j = 0 then (1 : ℝ) else 0) := by
  rw [unitImpulseGrid_def]
  split_ifs <;> simp_all

private lemma bicubicConv2D_unitImpulseGrid_zero (a x : ℝ) :
    CubicConvolution.bicubicConv2D a unitImpulseGrid x 0 = CubicConvolution.keysKernel a x := by
  have hfn : unitImpulseGrid =
      fun i j ↦ (if i = 0 then (1 : ℝ) else 0) * (if j = 0 then (1 : ℝ) else 0) :=
    funext fun i ↦ funext fun j ↦ unitImpulseGrid_mul i j
  rw [hfn, CubicConvolution.bicubicConv2D_mul]
  have hy : CubicConvolution.cubicConv1D a (fun j : ℤ ↦ if j = 0 then (1 : ℝ) else 0) 0 = 1 := by
    simpa using CubicConvolution.cubicConv1D_intCast a (fun j : ℤ ↦ if j = 0 then (1 : ℝ) else 0) 0
  rw [hy, mul_one]
  let S : Finset ℤ := insert 0 (Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 2))
  have hsub : Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 2) ⊆ S := Finset.subset_insert 0 _
  rw [CubicConvolution.cubicConv1D_eq_sum_of_subset a _ hsub,
    Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro b _ hb0
    simp [hb0]
  · intro h0
    exact absurd (Finset.mem_insert_self 0 _) h0

/-- **Discrepancy witness (`C^1` vs `C^2` regularity)**: at Keys's parameter `a = -1/2`, the
2D bicubic interpolant of `unitImpulseGrid` is globally `C^1(ℝ × ℝ)` yet fails `C^2(ℝ × ℝ)`. -/
theorem not_contDiff_two_bicubicConv2D_unitImpulse :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ CubicConvolution.bicubicConv2D (-1 / 2) unitImpulseGrid p.1 p.2) ∧
      ¬ ContDiff ℝ 2
        (fun p : ℝ × ℝ ↦ CubicConvolution.bicubicConv2D (-1 / 2) unitImpulseGrid p.1 p.2) := by
  refine ⟨contDiff_one_bicubicDeformField (-1 / 2) unitImpulseGrid, fun hC2 ↦ ?_⟩
  have hline : ContDiff ℝ 2 (fun x : ℝ ↦ (x, (0 : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  have hcomp : ContDiff ℝ 2
      ((fun p : ℝ × ℝ ↦ CubicConvolution.bicubicConv2D (-1 / 2) unitImpulseGrid p.1 p.2) ∘
        fun x : ℝ ↦ (x, (0 : ℝ))) :=
    hC2.comp hline
  have heq :
      ((fun p : ℝ × ℝ ↦ CubicConvolution.bicubicConv2D (-1 / 2) unitImpulseGrid p.1 p.2) ∘
        fun x : ℝ ↦ (x, (0 : ℝ))) = CubicConvolution.keysKernel (-1 / 2) :=
    funext fun x ↦ bicubicConv2D_unitImpulseGrid_zero (-1 / 2) x
  rw [heq] at hcomp
  exact CubicConvolution.not_contDiff_two_keysKernel (-1 / 2) hcomp

end DiscrepancyWitnesses

/-! ### 4. Concrete L-Bracket Mutation Witness (`r_m = 20`, `p_0 = 2`) -/

section LBracketWitness

/-- Concrete witness instantiating the L-bracket mutation parameters (`r_m = 20`, `p_0 = 2`,
`a = -1/2`) centered at the origin `(0, 0)`: verifies unit attenuation at the center, exact decay
`9/16` at `(5, 0)`, exact compact support boundary at `(20, 0)` and `(25, 0)`, exterior
preservation of `I_in(25, 0)`, and non-trivial `a = -1/2` bicubic resampling at `(0, 0)`. -/
theorem lBracketMutation_witness :
    let c₀ := gridPoint 0 0
    let ux : ℤ → ℤ → ℝ := fun i j ↦ if i = 0 ∧ j = 0 then 1 / 2 else 0
    let uy : ℤ → ℤ → ℝ := fun _ _ ↦ 0
    let I : ℤ → ℤ → ℝ := fun i j ↦ (i : ℝ) ^ 2 + (j : ℝ)
    radialAttenuation c₀ 20 2 (gridPoint 0 0) = 1 ∧
      radialAttenuation c₀ 20 2 (gridPoint 5 0) = 9 / 16 ∧
      radialAttenuation c₀ 20 2 (gridPoint 20 0) = 0 ∧
      bicubicDeformMutate (-1 / 2) I c₀ 20 2 ux uy 25 0 = I 25 0 ∧
      bicubicDeformMutate (-1 / 2) I c₀ 20 2 ux uy 0 0 = 1 / 4 := by
  intro c₀ ux uy I
  have hc₀ : c₀ = gridPoint 0 0 := rfl
  refine ⟨radialAttenuation_at_center c₀ 20 2, ?_, ?_, ?_, ?_⟩
  · rw [radialAttenuation_def, hc₀, norm_gridPoint_sub]
    have hnorm : Real.sqrt (((5 : ℤ) - (0 : ℤ) : ℝ) ^ 2 + ((0 : ℤ) - (0 : ℤ) : ℝ) ^ 2) = 5 := by
      rw [show (((5 : ℤ) - (0 : ℤ) : ℝ) ^ 2 + ((0 : ℤ) - (0 : ℤ) : ℝ) ^ 2) = (5 : ℝ) ^ 2 by
        norm_num, Real.sqrt_sq (by norm_num)]
    rw [hnorm]
    norm_num
  · refine radialAttenuation_eq_zero_of_le_dist (by norm_num) (by norm_num) ?_
    rw [hc₀, norm_gridPoint_sub]
    rw [show (((20 : ℤ) - (0 : ℤ) : ℝ) ^ 2 + ((0 : ℤ) - (0 : ℤ) : ℝ) ^ 2) = (20 : ℝ) ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num)]
  · refine bicubicDeformMutate_eq_of_le_dist (-1 / 2) I (by norm_num) (by norm_num) ux uy ?_
    rw [hc₀, norm_gridPoint_sub]
    rw [show (((25 : ℤ) - (0 : ℤ) : ℝ) ^ 2 + ((0 : ℤ) - (0 : ℤ) : ℝ) ^ 2) = (25 : ℝ) ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · have hquad := bicubicDeformMutate_biquadratic_neg_half
      (fun p q ↦ if p = 2 ∧ q = 0 then (1 : ℝ) else if p = 0 ∧ q = 1 then 1 else 0)
      c₀ 20 2 ux uy 0 0
    have hI :
        (fun u v : ℤ ↦ ∑ p ∈ Finset.range 3, ∑ q ∈ Finset.range 3,
          (if p = 2 ∧ q = 0 then (1 : ℝ) else if p = 0 ∧ q = 1 then 1 else 0) *
            (u : ℝ) ^ p * (v : ℝ) ^ q) = I := by
      ext u v
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, I]
      norm_num
      ring
    rw [hI] at hquad
    rw [hquad]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      deformedSampleCoord_fst, deformedSampleCoord_snd, hc₀, radialAttenuation_at_center,
      ux, uy]
    norm_num

end LBracketWitness

end Papers.arxiv_2510_08830.EvolutionaryDehomogenization

end
