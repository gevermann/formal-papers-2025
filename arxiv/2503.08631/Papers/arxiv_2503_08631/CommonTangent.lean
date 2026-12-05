module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wolfdieter Lang, "On Positive Integer Descartes-Steiner Curvature Quintuplets",
   arXiv:2503.08631 (v1), https://arxiv.org/abs/2503.08631. Original paper copyright (c) 2025
   Wolfdieter Lang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2503_08631.CircleGeometry
import Mathlib.Tactic.LinearCombination

/-!
# Straight-Line Common Tangent Geometry in the Degenerate Descartes–Steiner Case

This module formalizes the Euclidean common-tangent construction for three mutually externally
tangent circles in the straight-line degenerate case $c_{4,-} = 0$ under standard Lean axioms,
following Wolfdieter Lang, *On Positive Integer Descartes-Steiner Curvature Quintuplets*
(`arXiv:2503.08631v1`).

Given positive curvatures $0 < c_1 \le c_2$ (radii $r_j = 1 / c_j$) and degenerate third curvature
$c_3 = c_1 + c_2 + 2 \sqrt{c_1 c_2}$, a straight line is externally tangent to all three circles
centered at $M_1 = (0, 0)$, $M_2 = (r_1 + r_2, 0)$, and $M_3 = (x_3, y_3)$:
1. Auxiliary intersection point $C = (x_C, y_C)$ of the circle around $M_1$ of radius $r_1 - r_2$
   with the Thales circle around $M_T = ((r_1 + r_2) / 2, 0)$ of radius $(r_1 + r_2) / 2$, in both
   curvature and radius coordinates, together with the Thales right-angle property
   $(C - M_1) \cdot (C - M_2) = 0$.
2. First-circle tangent point $P = (x_P, y_P)$ in curvature and radius coordinates, radial
   intercept-theorem proportionality with $C$, slope parameter $\tan \alpha$, vertical intercept
   $c$, common tangent line $y = -\tan\alpha \, x + c$ in curvature and radius forms, and angle
   ratio $\sin \beta = y_P / r_1 = y_Q / r_2$.
3. Second- and third-circle tangent points $Q = (x_Q, y_Q)$ and $R = (x_R, y_R)$ in curvature and
   radius coordinates, the parallelogram relation $Q - P = M_2 - C$, and coordinate shifts from
   $M_3$ to $R$.
4. Genuine Euclidean common tangency of $y = -\tan\alpha \, x + c$ to all three circles (incidence,
   normal-to-tangent orthogonality, and unique single-point contact with each closed disk), plus
   the complete $[1, 4, 9]$ benchmark.

## Main declarations

* `tangentAuxPointC`, `tangentAuxPointC_radius`, `tangentAuxPointC_thales`,
  `tangentAuxPointC_snd_pos`:
  auxiliary point $C$, radius formula, Thales circle intersection, and right-angle property.
* `tangentPointP`, `tangentPointP_radius`, `tangentAuxPointC_eq_smul_tangentPointP`,
  `tangentTanAlpha`, `tangentTanAlpha_radius`, `tangentTanAlpha_eq_slope_aux`,
  `tangentIntercept`, `tangentIntercept_radius`, `tangentIntercept_eq_pointP`,
  `tangentLineY`, `tangentLineY_curv`, `tangentLineY_radius`, `tangentSinBeta`:
  first tangent point $P$, intercept-theorem relations, slope, intercept, and tangent line.
* `tangentPointQ`, `tangentPointQ_radius`, `tangentSinBeta_eq_ratios`,
  `tangentPointQ_sub_tangentPointP`, `tangentPointQ_fst_eq_add_sqrt`:
  second tangent point $Q$, parallel-segment relation $Q - P = M_2 - C$, and chord formula.
* `tangentPointR`, `degenerate_third_radius`, `tangentPointR_radius`,
  `tangentPointR_rel_center3`, `tangentPointR_snd_of_degenerate`:
  third tangent point $R$, degenerate third radius, radius coordinates, and shifts from $M_3$.
* `tangentLineY_common_tangent`, `tangentLineY_unique_inter`,
  `tangentLineY_common_tangent_of_zero_curv`, `tangentConstruction_1_4_9`:
  Euclidean common tangency and unique disk contact for all three circles, equivalence with
  $c_{4,-} = 0$ under $0 < c_1 \le c_2 \le c_3$, and the $[1, 4, 9]$ benchmark.

## Source correspondence

`arXiv:2503.08631v1` (`DescartesSteiner.tex`):

* Section 2, Exercise 4ii, Equations (19)–(28) and $[1, 4, 9]$ example (lines 233–280):
  `tangentAuxPointC`, `tangentAuxPointC_radius`, `tangentAuxPointC_thales`,
  `tangentAuxPointC_snd_pos`, `tangentPointP`, `tangentPointP_radius`,
  `tangentAuxPointC_eq_smul_tangentPointP`, `tangentTanAlpha`, `tangentTanAlpha_radius`,
  `tangentTanAlpha_eq_slope_aux`, `tangentIntercept`, `tangentIntercept_radius`,
  `tangentIntercept_eq_pointP`, `tangentLineY`, `tangentLineY_curv`, `tangentLineY_radius`,
  `tangentSinBeta`, `tangentSinBeta_eq_ratios`, `tangentPointQ`, `tangentPointQ_radius`,
  `tangentPointQ_sub_tangentPointP`, `tangentPointQ_fst_eq_add_sqrt`, `tangentPointR`,
  `degenerate_third_radius`, `tangentPointR_radius`, `tangentPointR_rel_center3`,
  `tangentPointR_snd_of_degenerate`, `tangentLineY_common_tangent`, `tangentLineY_unique_inter`,
  `tangentLineY_common_tangent_of_zero_curv`, `tangentConstruction_1_4_9`.
-/

public section

namespace Papers.arxiv_2503_08631

private theorem sqrt_inv_mul_inv {c₁ c₂ : ℝ} :
    Real.sqrt (1 / c₁ * (1 / c₂)) = 1 / Real.sqrt (c₁ * c₂) := by
  rw [show 1 / c₁ * (1 / c₂) = (c₁ * c₂)⁻¹ by ring, Real.sqrt_inv, one_div]

/-! ### Auxiliary point C and Thales right-angle construction -/

/-- Auxiliary intersection point $C = (x_C, y_C)$ of the circle of radius $r_1 - r_2$ around the
origin with the Thales circle over the segment $\overline{M_1 M_2}$. -/
noncomputable def tangentAuxPointC (c₁ c₂ : ℝ) : ℝ × ℝ :=
  ((c₁ - c₂) ^ 2 / (c₁ * c₂ * (c₁ + c₂)),
    2 / Real.sqrt (c₁ * c₂) * ((c₂ - c₁) / (c₂ + c₁)))

/-- Defining formula for `tangentAuxPointC`. -/
theorem tangentAuxPointC_def (c₁ c₂ : ℝ) :
    tangentAuxPointC c₁ c₂ =
      ((c₁ - c₂) ^ 2 / (c₁ * c₂ * (c₁ + c₂)),
        2 / Real.sqrt (c₁ * c₂) * ((c₂ - c₁) / (c₂ + c₁))) := by rfl

@[simp, grind =]
theorem tangentAuxPointC_fst (c₁ c₂ : ℝ) :
    (tangentAuxPointC c₁ c₂).1 = (c₁ - c₂) ^ 2 / (c₁ * c₂ * (c₁ + c₂)) := by rfl

@[simp, grind =]
theorem tangentAuxPointC_snd (c₁ c₂ : ℝ) :
    (tangentAuxPointC c₁ c₂).2 = 2 / Real.sqrt (c₁ * c₂) * ((c₂ - c₁) / (c₂ + c₁)) := by rfl

/-- Radius-coordinate formulas $x_C = (r_1 - r_2)^2 / (r_1 + r_2)$ and
$y_C = 2 \sqrt{r_1 r_2} (r_1 - r_2) / (r_1 + r_2)$ for `tangentAuxPointC` with $r_j = 1 / c_j$. -/
theorem tangentAuxPointC_radius {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let r₁ := 1 / c₁; let r₂ := 1 / c₂
    (tangentAuxPointC c₁ c₂).1 = (r₁ - r₂) ^ 2 / (r₁ + r₂) ∧
      (tangentAuxPointC c₁ c₂).2 = 2 * Real.sqrt (r₁ * r₂) * ((r₁ - r₂) / (r₁ + r₂)) := by
  dsimp only
  have h₁₂ : c₁ + c₂ ≠ 0 := by positivity
  have h₂₁ : c₂ + c₁ ≠ 0 := by positivity
  have hs : Real.sqrt (c₁ * c₂) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨?_, ?_⟩
  · rw [tangentAuxPointC_fst]; field_simp; ring
  · rw [tangentAuxPointC_snd, sqrt_inv_mul_inv]; field_simp

/-- Strict positivity $y_C > 0$ of the vertical coordinate of `tangentAuxPointC` when
$0 < c_1 < c_2$. -/
theorem tangentAuxPointC_snd_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (h₁₂ : c₁ < c₂) :
    0 < (tangentAuxPointC c₁ c₂).2 := by
  have hc₂ : 0 < c₂ := hc₁.trans h₁₂
  have hsub : 0 < c₂ - c₁ := sub_pos.mpr h₁₂
  rw [tangentAuxPointC_snd]; positivity

/-- Thales circle and auxiliary-circle properties of `tangentAuxPointC` for $0 < c_1 \le c_2$:
$C$ lies in the closed upper half-plane, on the circle around $M_1$ of radius $r_1 - r_2$, and on
the Thales circle around $M_T = ((r_1 + r_2) / 2, 0)$ of radius $(r_1 + r_2) / 2$, with orthogonal
chords $(C - M_1) \cdot (C - M_2) = 0$. -/
theorem tangentAuxPointC_thales {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (h₁₂ : c₁ ≤ c₂) :
    let r₁ := 1 / c₁; let r₂ := 1 / c₂
    let c := tangentAuxPointC c₁ c₂
    0 ≤ c.2 ∧
      (c.1 - circleCenter1.1) ^ 2 + (c.2 - circleCenter1.2) ^ 2 = (r₁ - r₂) ^ 2 ∧
      (c.1 - (r₁ + r₂) / 2) ^ 2 + (c.2 - 0) ^ 2 = ((r₁ + r₂) / 2) ^ 2 ∧
      (c.1 - circleCenter1.1) * (c.1 - (circleCenter2 c₁ c₂).1) +
        (c.2 - circleCenter1.2) * (c.2 - (circleCenter2 c₁ c₂).2) = 0 := by
  dsimp only
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ h₁₂
  have hsub_nn : 0 ≤ c₂ - c₁ := sub_nonneg.mpr h₁₂
  have hy_nn : 0 ≤ (tangentAuxPointC c₁ c₂).2 := by rw [tangentAuxPointC_snd]; positivity
  have hrad := tangentAuxPointC_radius hc₁ hc₂
  dsimp only at hrad
  set r₁ := 1 / c₁
  set r₂ := 1 / c₂
  have hr_pos : 0 < r₁ + r₂ := by positivity
  have hsq : Real.sqrt (r₁ * r₂) ^ 2 = r₁ * r₂ := Real.sq_sqrt (by positivity)
  have hc_circle1 :
      (tangentAuxPointC c₁ c₂).1 ^ 2 + (tangentAuxPointC c₁ c₂).2 ^ 2 = (r₁ - r₂) ^ 2 := by
    rw [hrad.1, hrad.2]
    field_simp
    linear_combination 4 * (r₁ - r₂) ^ 2 * hsq
  have hprod : (r₁ + r₂) * (tangentAuxPointC c₁ c₂).1 = (r₁ - r₂) ^ 2 := by
    rw [hrad.1, mul_div_cancel₀ _ hr_pos.ne']
  refine ⟨hy_nn, ?_, ?_, ?_⟩
  · simpa using hc_circle1
  · rw [sub_zero]
    linear_combination hc_circle1 - hprod
  · rw [circleCenter1_fst, circleCenter1_snd, circleCenter2_fst, circleCenter2_snd]
    change ((tangentAuxPointC c₁ c₂).1 - 0) * ((tangentAuxPointC c₁ c₂).1 - (r₁ + r₂)) +
        ((tangentAuxPointC c₁ c₂).2 - 0) * ((tangentAuxPointC c₁ c₂).2 - 0) = 0
    linear_combination hc_circle1 - hprod

/-! ### First tangent point P, slope, intercept, and common tangent line -/

/-- Tangent point $P = (x_P, y_P)$ on the first circle $(M_1; r_1)$ obtained by extending the
ray $\overline{M_1 C}$. -/
noncomputable def tangentPointP (c₁ c₂ : ℝ) : ℝ × ℝ :=
  ((c₂ - c₁) / (c₁ * (c₂ + c₁)),
    2 / Real.sqrt (c₁ * c₂) * (c₂ / (c₂ + c₁)))

/-- Defining formula for `tangentPointP`. -/
theorem tangentPointP_def (c₁ c₂ : ℝ) :
    tangentPointP c₁ c₂ =
      ((c₂ - c₁) / (c₁ * (c₂ + c₁)),
        2 / Real.sqrt (c₁ * c₂) * (c₂ / (c₂ + c₁))) := by rfl

@[simp, grind =]
theorem tangentPointP_fst (c₁ c₂ : ℝ) :
    (tangentPointP c₁ c₂).1 = (c₂ - c₁) / (c₁ * (c₂ + c₁)) := by rfl

@[simp, grind =]
theorem tangentPointP_snd (c₁ c₂ : ℝ) :
    (tangentPointP c₁ c₂).2 = 2 / Real.sqrt (c₁ * c₂) * (c₂ / (c₂ + c₁)) := by rfl

/-- Radius-coordinate formulas $x_P = r_1 (r_1 - r_2) / (r_1 + r_2)$ and
$y_P = 2 \sqrt{r_1 r_2} \, r_1 / (r_1 + r_2)$ for `tangentPointP` with $r_j = 1 / c_j$. -/
theorem tangentPointP_radius {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let r₁ := 1 / c₁; let r₂ := 1 / c₂
    (tangentPointP c₁ c₂).1 = r₁ * ((r₁ - r₂) / (r₁ + r₂)) ∧
      (tangentPointP c₁ c₂).2 = 2 * Real.sqrt (r₁ * r₂) * (r₁ / (r₁ + r₂)) := by
  dsimp only
  have h₂₁ : c₂ + c₁ ≠ 0 := by positivity
  have hs : Real.sqrt (c₁ * c₂) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨?_, ?_⟩
  · rw [tangentPointP_fst]; field_simp
  · rw [tangentPointP_snd, sqrt_inv_mul_inv]; field_simp

/-- Intercept-theorem radial proportionality $C = \frac{r_1 - r_2}{r_1} P$ and ratio expressions
$x_P = d r_1 / \sqrt{1 + d^2}$, $y_P = \sqrt{r_1^2 - x_P^2}$ with $d = x_C / y_C$ when
$0 < c_1 < c_2$. -/
theorem tangentAuxPointC_eq_smul_tangentPointP {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (h₁₂ : c₁ < c₂) :
    let r₁ := 1 / c₁; let r₂ := 1 / c₂
    let c := tangentAuxPointC c₁ c₂
    let p := tangentPointP c₁ c₂
    let d := c.1 / c.2
    c = ((r₁ - r₂) / r₁ * p.1, (r₁ - r₂) / r₁ * p.2) ∧
      p.1 = d * r₁ / Real.sqrt (1 + d ^ 2) ∧
      p.2 = Real.sqrt (r₁ ^ 2 - p.1 ^ 2) := by
  dsimp only
  have hc₂ : 0 < c₂ := hc₁.trans h₁₂
  have h₂₁ : c₂ + c₁ ≠ 0 := by positivity
  have h₁₂_sum : c₁ + c₂ ≠ 0 := by positivity
  set s := Real.sqrt (c₁ * c₂)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = c₁ * c₂ := Real.sq_sqrt (by positivity)
  have hsmul :
      tangentAuxPointC c₁ c₂ =
        ((1 / c₁ - 1 / c₂) / (1 / c₁) * (tangentPointP c₁ c₂).1,
          (1 / c₁ - 1 / c₂) / (1 / c₁) * (tangentPointP c₁ c₂).2) := by
    ext
    · rw [tangentAuxPointC_fst, tangentPointP_fst]; field_simp; ring
    · rw [tangentAuxPointC_snd, tangentPointP_snd]; change 2 / s * ((c₂ - c₁) / (c₂ + c₁)) =
        (1 / c₁ - 1 / c₂) / (1 / c₁) * (2 / s * (c₂ / (c₂ + c₁)))
      field_simp
  have hd : (tangentAuxPointC c₁ c₂).1 / (tangentAuxPointC c₁ c₂).2 = (c₂ - c₁) / (2 * s) := by
    rw [tangentAuxPointC_fst, tangentAuxPointC_snd]
    change (c₁ - c₂) ^ 2 / (c₁ * c₂ * (c₁ + c₂)) / (2 / s * ((c₂ - c₁) / (c₂ + c₁))) =
      (c₂ - c₁) / (2 * s)
    have hsub : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr h₁₂.ne'
    field_simp
    ring_nf; rw [hs_sq]; ring
  have h1d : Real.sqrt (1 + ((c₂ - c₁) / (2 * s)) ^ 2) = (c₁ + c₂) / (2 * s) := by
    have hid : 1 + ((c₂ - c₁) / (2 * s)) ^ 2 = ((c₁ + c₂) / (2 * s)) ^ 2 := by
      field_simp; linear_combination 4 * hs_sq
    rw [hid, Real.sqrt_sq (by positivity)]
  have hp_sq : (tangentPointP c₁ c₂).1 ^ 2 + (tangentPointP c₁ c₂).2 ^ 2 = (1 / c₁) ^ 2 := by
    rw [tangentPointP_fst, tangentPointP_snd]
    change ((c₂ - c₁) / (c₁ * (c₂ + c₁))) ^ 2 + (2 / s * (c₂ / (c₂ + c₁))) ^ 2 = (1 / c₁) ^ 2
    field_simp
    ring_nf; rw [hs_sq]; ring
  have hp2_nn : 0 ≤ (tangentPointP c₁ c₂).2 := by rw [tangentPointP_snd]; positivity
  refine ⟨hsmul, ?_, ?_⟩
  · rw [hd, h1d, tangentPointP_fst]; field_simp; ring
  · rw [show (1 / c₁) ^ 2 - (tangentPointP c₁ c₂).1 ^ 2 = (tangentPointP c₁ c₂).2 ^ 2 by linarith,
      Real.sqrt_sq hp2_nn]

/-- Slope magnitude $\tan \alpha = (c_2 - c_1) / (2 \sqrt{c_1 c_2})$ of the common tangent line
$y = -\tan\alpha \, x + c$. -/
noncomputable def tangentTanAlpha (c₁ c₂ : ℝ) : ℝ :=
  (c₂ - c₁) / (2 * Real.sqrt (c₁ * c₂))

/-- Defining formula for `tangentTanAlpha`. -/
theorem tangentTanAlpha_def (c₁ c₂ : ℝ) :
    tangentTanAlpha c₁ c₂ = (c₂ - c₁) / (2 * Real.sqrt (c₁ * c₂)) := by rfl

/-- Radius-coordinate formula $\tan \alpha = (r_1 - r_2) / (2 \sqrt{r_1 r_2})$ for
`tangentTanAlpha` with $r_j = 1 / c_j$. -/
theorem tangentTanAlpha_radius {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let r₁ := 1 / c₁; let r₂ := 1 / c₂
    tangentTanAlpha c₁ c₂ = (r₁ - r₂) / (2 * Real.sqrt (r₁ * r₂)) := by
  dsimp only
  set s := Real.sqrt (c₁ * c₂)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs_sq : s ^ 2 = c₁ * c₂ := Real.sq_sqrt (by positivity)
  rw [tangentTanAlpha_def, sqrt_inv_mul_inv]
  change (c₂ - c₁) / (2 * s) = (1 / c₁ - 1 / c₂) / (2 * (1 / s))
  field_simp
  ring_nf; rw [hs_sq]; ring

/-- Slope relation $y_C / (r_1 + r_2 - x_C) = \tan \alpha$ from the right triangle
$\triangle M_1 C M_2$. -/
theorem tangentTanAlpha_eq_slope_aux {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let r₁ := 1 / c₁; let r₂ := 1 / c₂
    (tangentAuxPointC c₁ c₂).2 / (r₁ + r₂ - (tangentAuxPointC c₁ c₂).1) =
      tangentTanAlpha c₁ c₂ := by
  dsimp only
  have h₁₂ : c₁ + c₂ ≠ 0 := by positivity
  have h₂₁ : c₂ + c₁ ≠ 0 := by positivity
  set s := Real.sqrt (c₁ * c₂)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs_sq : s ^ 2 = c₁ * c₂ := Real.sq_sqrt (by positivity)
  have hden : 1 / c₁ + 1 / c₂ - (tangentAuxPointC c₁ c₂).1 = 4 / (c₁ + c₂) := by
    rw [tangentAuxPointC_fst]; field_simp; ring
  rw [hden, tangentAuxPointC_snd, tangentTanAlpha_def]
  change 2 / s * ((c₂ - c₁) / (c₂ + c₁)) / (4 / (c₁ + c₂)) = (c₂ - c₁) / (2 * s)
  field_simp; ring

/-- Vertical-axis intercept $c = (c_1 + c_2) / (2 \sqrt{c_1 c_2} \, c_1)$ of the common tangent
line $y = -\tan\alpha \, x + c$. -/
noncomputable def tangentIntercept (c₁ c₂ : ℝ) : ℝ :=
  (c₁ + c₂) / (2 * Real.sqrt (c₁ * c₂) * c₁)

/-- Defining formula for `tangentIntercept`. -/
theorem tangentIntercept_def (c₁ c₂ : ℝ) :
    tangentIntercept c₁ c₂ = (c₁ + c₂) / (2 * Real.sqrt (c₁ * c₂) * c₁) := by rfl

/-- Radius-coordinate formula $c = r_1 (r_1 + r_2) / (2 \sqrt{r_1 r_2})$ for `tangentIntercept`
with $r_j = 1 / c_j$. -/
theorem tangentIntercept_radius {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let r₁ := 1 / c₁; let r₂ := 1 / c₂
    tangentIntercept c₁ c₂ = r₁ * (r₁ + r₂) / (2 * Real.sqrt (r₁ * r₂)) := by
  dsimp only
  set s := Real.sqrt (c₁ * c₂)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs_sq : s ^ 2 = c₁ * c₂ := Real.sq_sqrt (by positivity)
  rw [tangentIntercept_def, sqrt_inv_mul_inv]
  change (c₁ + c₂) / (2 * s * c₁) = 1 / c₁ * (1 / c₁ + 1 / c₂) / (2 * (1 / s))
  field_simp
  ring_nf; rw [hs_sq]; ring

/-- Point-slope intercept identity $y_P + \tan\alpha \, x_P = c$ at the first tangent point $P$. -/
theorem tangentIntercept_eq_pointP {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (tangentPointP c₁ c₂).2 + tangentTanAlpha c₁ c₂ * (tangentPointP c₁ c₂).1 =
      tangentIntercept c₁ c₂ := by
  have h₂₁ : c₂ + c₁ ≠ 0 := by positivity
  set s := Real.sqrt (c₁ * c₂)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs_sq : s ^ 2 = c₁ * c₂ := Real.sq_sqrt (by positivity)
  rw [tangentPointP_fst, tangentPointP_snd, tangentTanAlpha_def, tangentIntercept_def]
  change 2 / s * (c₂ / (c₂ + c₁)) + (c₂ - c₁) / (2 * s) * ((c₂ - c₁) / (c₁ * (c₂ + c₁))) =
    (c₁ + c₂) / (2 * s * c₁)
  field_simp
  ring

/-- Common tangent line $y(x) = -\tan\alpha \, x + c$ of the three circles in the degenerate case
$c_{4,-} = 0$. -/
noncomputable def tangentLineY (c₁ c₂ x : ℝ) : ℝ :=
  -tangentTanAlpha c₁ c₂ * x + tangentIntercept c₁ c₂

/-- Defining formula for `tangentLineY`. -/
theorem tangentLineY_def (c₁ c₂ x : ℝ) :
    tangentLineY c₁ c₂ x = -tangentTanAlpha c₁ c₂ * x + tangentIntercept c₁ c₂ := by rfl

/-- Curvature-coordinate equation
$y = \frac{1}{2 \sqrt{c_1 c_2}} (-(c_2 - c_1) x + (c_1 + c_2) / c_1)$ for `tangentLineY`. -/
theorem tangentLineY_curv (c₁ c₂ x : ℝ) :
    tangentLineY c₁ c₂ x =
      1 / (2 * Real.sqrt (c₁ * c₂)) * (-(c₂ - c₁) * x + (c₁ + c₂) / c₁) := by
  rw [tangentLineY_def, tangentTanAlpha_def, tangentIntercept_def]; ring

/-- Radius-coordinate equation
$y = \frac{\sqrt{r_1 r_2}}{2 r_2} (-\frac{r_1 - r_2}{r_1} x + r_1 + r_2)$ for `tangentLineY` with
$r_j = 1 / c_j$. -/
theorem tangentLineY_radius {c₁ c₂ : ℝ} (x : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let r₁ := 1 / c₁; let r₂ := 1 / c₂
    tangentLineY c₁ c₂ x =
      Real.sqrt (r₁ * r₂) / (2 * r₂) * (-(r₁ - r₂) / r₁ * x + r₁ + r₂) := by
  dsimp only
  set s := Real.sqrt (c₁ * c₂)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [tangentLineY_curv, sqrt_inv_mul_inv]
  change 1 / (2 * s) * (-(c₂ - c₁) * x + (c₁ + c₂) / c₁) =
    1 / s / (2 * (1 / c₂)) * (-(1 / c₁ - 1 / c₂) / (1 / c₁) * x + 1 / c₁ + 1 / c₂)
  field_simp; ring

/-- Sine $\sin \beta = 2 \sqrt{c_1 c_2} / (c_1 + c_2)$ of the polar elevation angle $\beta$ of the
parallel radial segments $\overline{M_1 P}$ and $\overline{M_2 Q}$. -/
noncomputable def tangentSinBeta (c₁ c₂ : ℝ) : ℝ :=
  2 * Real.sqrt (c₁ * c₂) / (c₁ + c₂)

/-- Defining formula for `tangentSinBeta`. -/
theorem tangentSinBeta_def (c₁ c₂ : ℝ) :
    tangentSinBeta c₁ c₂ = 2 * Real.sqrt (c₁ * c₂) / (c₁ + c₂) := by rfl

/-! ### Second and third tangent points Q and R -/

/-- Tangent point $Q = (x_Q, y_Q)$ on the second circle $(M_2; r_2)$. -/
noncomputable def tangentPointQ (c₁ c₂ : ℝ) : ℝ × ℝ :=
  ((c₂ + 3 * c₁) / (c₁ * (c₂ + c₁)),
    2 / Real.sqrt (c₁ * c₂) * (c₁ / (c₂ + c₁)))

/-- Defining formula for `tangentPointQ`. -/
theorem tangentPointQ_def (c₁ c₂ : ℝ) :
    tangentPointQ c₁ c₂ =
      ((c₂ + 3 * c₁) / (c₁ * (c₂ + c₁)),
        2 / Real.sqrt (c₁ * c₂) * (c₁ / (c₂ + c₁))) := by rfl

@[simp, grind =]
theorem tangentPointQ_fst (c₁ c₂ : ℝ) :
    (tangentPointQ c₁ c₂).1 = (c₂ + 3 * c₁) / (c₁ * (c₂ + c₁)) := by rfl

@[simp, grind =]
theorem tangentPointQ_snd (c₁ c₂ : ℝ) :
    (tangentPointQ c₁ c₂).2 = 2 / Real.sqrt (c₁ * c₂) * (c₁ / (c₂ + c₁)) := by rfl

/-- Radius-coordinate formulas $x_Q = r_1 (r_1 + 3 r_2) / (r_1 + r_2)$ and
$y_Q = 2 \sqrt{r_1 r_2} \, r_2 / (r_1 + r_2)$ for `tangentPointQ` with $r_j = 1 / c_j$. -/
theorem tangentPointQ_radius {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let r₁ := 1 / c₁; let r₂ := 1 / c₂
    (tangentPointQ c₁ c₂).1 = r₁ * ((r₁ + 3 * r₂) / (r₁ + r₂)) ∧
      (tangentPointQ c₁ c₂).2 = 2 * Real.sqrt (r₁ * r₂) * (r₂ / (r₁ + r₂)) := by
  dsimp only
  have h₂₁ : c₂ + c₁ ≠ 0 := by positivity
  have hs : Real.sqrt (c₁ * c₂) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨?_, ?_⟩
  · rw [tangentPointQ_fst]; field_simp
  · rw [tangentPointQ_snd, sqrt_inv_mul_inv]; field_simp

/-- Common radial elevation ratio $\sin \beta = y_P / r_1 = y_Q / r_2$ for `tangentPointP` and
`tangentPointQ`. -/
theorem tangentSinBeta_eq_ratios {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let r₁ := 1 / c₁; let r₂ := 1 / c₂
    (tangentPointP c₁ c₂).2 / r₁ = tangentSinBeta c₁ c₂ ∧
      (tangentPointQ c₁ c₂).2 / r₂ = tangentSinBeta c₁ c₂ := by
  dsimp only
  have h₁₂ : c₁ + c₂ ≠ 0 := by positivity
  have h₂₁ : c₂ + c₁ ≠ 0 := by positivity
  set s := Real.sqrt (c₁ * c₂)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs_sq : s ^ 2 = c₁ * c₂ := Real.sq_sqrt (by positivity)
  rw [tangentPointP_snd, tangentPointQ_snd, tangentSinBeta_def]
  change 2 / s * (c₂ / (c₂ + c₁)) / (1 / c₁) = 2 * s / (c₁ + c₂) ∧
    2 / s * (c₁ / (c₂ + c₁)) / (1 / c₂) = 2 * s / (c₁ + c₂)
  constructor <;> { field_simp; ring_nf; rw [hs_sq]; ring }

/-- Parallelogram relation $Q - P = M_2 - C$ expressing that the tangent segment $\overline{P Q}$
is parallel and congruent to $\overline{C M_2}$. -/
theorem tangentPointQ_sub_tangentPointP {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (tangentPointQ c₁ c₂).1 - (tangentPointP c₁ c₂).1 =
        (circleCenter2 c₁ c₂).1 - (tangentAuxPointC c₁ c₂).1 ∧
      (tangentPointQ c₁ c₂).2 - (tangentPointP c₁ c₂).2 =
        (circleCenter2 c₁ c₂).2 - (tangentAuxPointC c₁ c₂).2 := by
  have h₁₂ : c₁ + c₂ ≠ 0 := by positivity
  have h₂₁ : c₂ + c₁ ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [tangentPointQ_fst, tangentPointP_fst, circleCenter2_fst, tangentAuxPointC_fst]
    field_simp; ring
  · rw [tangentPointQ_snd, tangentPointP_snd, circleCenter2_snd, tangentAuxPointC_snd]
    ring

/-- Horizontal coordinate relation $x_Q = r_1 + r_2 + \sqrt{r_2^2 - y_Q^2}$ when
$0 < c_1 \le c_2$. -/
theorem tangentPointQ_fst_eq_add_sqrt {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (h₁₂ : c₁ ≤ c₂) :
    let r₁ := 1 / c₁; let r₂ := 1 / c₂
    (tangentPointQ c₁ c₂).1 =
      r₁ + r₂ + Real.sqrt (r₂ ^ 2 - (tangentPointQ c₁ c₂).2 ^ 2) := by
  dsimp only
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ h₁₂
  have h₂₁ : c₂ + c₁ ≠ 0 := by positivity
  set s := Real.sqrt (c₁ * c₂)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs_sq : s ^ 2 = c₁ * c₂ := Real.sq_sqrt (by positivity)
  have hrad :
      (1 / c₂) ^ 2 - (tangentPointQ c₁ c₂).2 ^ 2 = ((c₂ - c₁) / (c₂ * (c₂ + c₁))) ^ 2 := by
    rw [tangentPointQ_snd]
    change (1 / c₂) ^ 2 - (2 / s * (c₁ / (c₂ + c₁))) ^ 2 = ((c₂ - c₁) / (c₂ * (c₂ + c₁))) ^ 2
    field_simp
    ring_nf; rw [hs_sq]; ring
  have hsub_nn : 0 ≤ (c₂ - c₁) / (c₂ * (c₂ + c₁)) :=
    div_nonneg (sub_nonneg.mpr h₁₂) (by positivity)
  rw [hrad, Real.sqrt_sq hsub_nn, tangentPointQ_fst]
  field_simp; ring

/-- Tangent point $R = (x_R, y_R)$ on the third circle $(M_3; r_3)$. -/
noncomputable def tangentPointR (c₁ c₂ c₃ : ℝ) : ℝ × ℝ :=
  (1 / c₁ + 2 * ((c₂ - c₁) / (c₂ + c₁)) * (1 / c₃),
    2 / (c₃ * (c₁ + c₂)) * (Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) + Real.sqrt (c₁ * c₂)))

/-- Defining formula for `tangentPointR`. -/
theorem tangentPointR_def (c₁ c₂ c₃ : ℝ) :
    tangentPointR c₁ c₂ c₃ =
      (1 / c₁ + 2 * ((c₂ - c₁) / (c₂ + c₁)) * (1 / c₃),
        2 / (c₃ * (c₁ + c₂)) *
          (Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) + Real.sqrt (c₁ * c₂))) := by rfl

@[simp, grind =]
theorem tangentPointR_fst (c₁ c₂ c₃ : ℝ) :
    (tangentPointR c₁ c₂ c₃).1 = 1 / c₁ + 2 * ((c₂ - c₁) / (c₂ + c₁)) * (1 / c₃) := by rfl

@[simp, grind =]
theorem tangentPointR_snd (c₁ c₂ c₃ : ℝ) :
    (tangentPointR c₁ c₂ c₃).2 =
      2 / (c₃ * (c₁ + c₂)) *
        (Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) + Real.sqrt (c₁ * c₂)) := by rfl

/-- Degenerate third-radius formula $r_3 = r_1 r_2 / (r_1 + r_2 + 2 \sqrt{r_1 r_2})$ when
$c_3 = c_1 + c_2 + 2 \sqrt{c_1 c_2}$ and $0 < c_1, c_2$. -/
theorem degenerate_third_radius {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : c₃ = c₁ + c₂ + 2 * Real.sqrt (c₁ * c₂)) :
    let r₁ := 1 / c₁; let r₂ := 1 / c₂; let r₃ := 1 / c₃
    r₃ = r₁ * r₂ / (r₁ + r₂ + 2 * Real.sqrt (r₁ * r₂)) := by
  dsimp only
  set s := Real.sqrt (c₁ * c₂)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = c₁ * c₂ := Real.sq_sqrt (by positivity)
  have hc₃_pos : 0 < c₃ := by rw [hc₃]; positivity
  rw [sqrt_inv_mul_inv, hc₃]
  change 1 / (c₁ + c₂ + 2 * s) = 1 / c₁ * (1 / c₂) / (1 / c₁ + 1 / c₂ + 2 * (1 / s))
  have hden : c₂ * s + c₁ * s + 2 * (c₁ * c₂) ≠ 0 := by positivity
  field_simp
  ring_nf; rw [hs_sq]; ring

/-- Radius-coordinate formulas $x_R = r_1 + 2 \frac{r_1 - r_2}{r_1 + r_2} r_3$ and
$y_R = \frac{2 \sqrt{r_1 r_2 r_3}}{r_1 + r_2} (\sqrt{r_1 + r_2 + r_3} + \sqrt{r_3})$ for
`tangentPointR` with $r_j = 1 / c_j$. -/
theorem tangentPointR_radius {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    let r₁ := 1 / c₁; let r₂ := 1 / c₂; let r₃ := 1 / c₃
    (tangentPointR c₁ c₂ c₃).1 = r₁ + 2 * ((r₁ - r₂) / (r₁ + r₂)) * r₃ ∧
      (tangentPointR c₁ c₂ c₃).2 =
        2 * (Real.sqrt (r₁ * r₂ * r₃) / (r₁ + r₂)) *
          (Real.sqrt (r₁ + r₂ + r₃) + Real.sqrt r₃) := by
  dsimp only
  have h₁₂ : c₁ + c₂ ≠ 0 := by positivity
  have h₂₁ : c₂ + c₁ ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [tangentPointR_fst]; field_simp
  · set r₁ := 1 / c₁
    set r₂ := 1 / c₂
    set r₃ := 1 / c₃
    have hprod1 :
        Real.sqrt (r₁ * r₂ * r₃) * Real.sqrt (r₁ + r₂ + r₃) =
          Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / (c₁ * c₂ * c₃) := by
      rw [← Real.sqrt_mul (by positivity),
        show r₁ * r₂ * r₃ * (r₁ + r₂ + r₃) =
            (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / (c₁ * c₂ * c₃) ^ 2 by
          dsimp [r₁, r₂, r₃]; field_simp; ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    have hprod2 :
        Real.sqrt (r₁ * r₂ * r₃) * Real.sqrt r₃ = Real.sqrt (c₁ * c₂) / (c₁ * c₂ * c₃) := by
      rw [← Real.sqrt_mul (by positivity),
        show r₁ * r₂ * r₃ * r₃ = (c₁ * c₂) / (c₁ * c₂ * c₃) ^ 2 by
          dsimp [r₁, r₂, r₃]; field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    have hsum :
        2 * (Real.sqrt (r₁ * r₂ * r₃) / (r₁ + r₂)) *
            (Real.sqrt (r₁ + r₂ + r₃) + Real.sqrt r₃) =
          2 / (r₁ + r₂) *
            (Real.sqrt (r₁ * r₂ * r₃) * Real.sqrt (r₁ + r₂ + r₃) +
              Real.sqrt (r₁ * r₂ * r₃) * Real.sqrt r₃) := by ring
    rw [hsum, hprod1, hprod2, tangentPointR_snd]
    dsimp [r₁, r₂]
    field_simp; ring

/-- Coordinate shifts from `circleCenter3` to `tangentPointR`:
$y_R = y_3 + \frac{r_3}{r_1} y_P$, $x_R = x_3 + r_3 \frac{r_1 - r_2}{r_1 + r_2}$, and
$x_R = x_3 + \sqrt{r_3^2 - (y_R - y_3)^2}$ for $0 < c_1 \le c_2$ and $0 < c_3$. -/
theorem tangentPointR_rel_center3 {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (h₁₂ : c₁ ≤ c₂)
    (hc₃ : 0 < c₃) :
    let r₁ := 1 / c₁; let r₂ := 1 / c₂; let r₃ := 1 / c₃
    (tangentPointR c₁ c₂ c₃).2 =
        (circleCenter3 c₁ c₂ c₃).2 + r₃ / r₁ * (tangentPointP c₁ c₂).2 ∧
      (tangentPointR c₁ c₂ c₃).1 =
        (circleCenter3 c₁ c₂ c₃).1 + r₃ * ((r₁ - r₂) / (r₁ + r₂)) ∧
      (tangentPointR c₁ c₂ c₃).1 =
        (circleCenter3 c₁ c₂ c₃).1 +
          Real.sqrt (r₃ ^ 2 - ((tangentPointR c₁ c₂ c₃).2 - (circleCenter3 c₁ c₂ c₃).2) ^ 2) := by
  dsimp only
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ h₁₂
  have h₁₂_ne : c₁ + c₂ ≠ 0 := by positivity
  have h₂₁_ne : c₂ + c₁ ≠ 0 := by positivity
  set s := Real.sqrt (c₁ * c₂)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs_sq : s ^ 2 = c₁ * c₂ := Real.sq_sqrt (by positivity)
  have hy_diff : (tangentPointR c₁ c₂ c₃).2 - (circleCenter3 c₁ c₂ c₃).2 =
      2 * s / (c₃ * (c₁ + c₂)) := by
    rw [tangentPointR_snd, circleCenter3_snd]
    change 2 / (c₃ * (c₁ + c₂)) * (Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) + s) -
      2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / ((c₁ + c₂) * c₃) = 2 * s / (c₃ * (c₁ + c₂))
    field_simp; ring
  have hy : (tangentPointR c₁ c₂ c₃).2 =
      (circleCenter3 c₁ c₂ c₃).2 + (1 / c₃) / (1 / c₁) * (tangentPointP c₁ c₂).2 := by
    have hrhs : (1 / c₃) / (1 / c₁) * (tangentPointP c₁ c₂).2 = 2 * s / (c₃ * (c₁ + c₂)) := by
      rw [tangentPointP_snd]
      change (1 / c₃) / (1 / c₁) * (2 / s * (c₂ / (c₂ + c₁))) = 2 * s / (c₃ * (c₁ + c₂))
      field_simp
      ring_nf; rw [hs_sq]; ring
    linarith
  have hx : (tangentPointR c₁ c₂ c₃).1 =
      (circleCenter3 c₁ c₂ c₃).1 + 1 / c₃ * ((1 / c₁ - 1 / c₂) / (1 / c₁ + 1 / c₂)) := by
    rw [tangentPointR_fst, circleCenter3_fst_eq_add hc₁.ne' hc₃.ne' h₁₂_ne]
    field_simp; ring
  have hrad :
      (1 / c₃) ^ 2 - ((tangentPointR c₁ c₂ c₃).2 - (circleCenter3 c₁ c₂ c₃).2) ^ 2 =
        ((c₂ - c₁) / (c₃ * (c₁ + c₂))) ^ 2 := by
    rw [hy_diff]
    field_simp
    linear_combination -4 * hs_sq
  have hsub_nn : 0 ≤ (c₂ - c₁) / (c₃ * (c₁ + c₂)) :=
    div_nonneg (sub_nonneg.mpr h₁₂) (by positivity)
  refine ⟨hy, hx, ?_⟩
  rw [hrad, Real.sqrt_sq hsub_nn, tangentPointR_fst,
    circleCenter3_fst_eq_add hc₁.ne' hc₃.ne' h₁₂_ne]
  field_simp; ring

/-- Simplified vertical coordinate $y_R = 2 / (c_1 + c_2)$ in the degenerate case
$c_3 = c_1 + c_2 + 2 \sqrt{c_1 c_2}$. -/
theorem tangentPointR_snd_of_degenerate {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : c₃ = c₁ + c₂ + 2 * Real.sqrt (c₁ * c₂)) :
    (tangentPointR c₁ c₂ c₃).2 = 2 / (c₁ + c₂) := by
  have hc₃_pos : 0 < c₃ := by rw [hc₃]; positivity
  have h₁₂ : c₁ + c₂ ≠ 0 := by positivity
  rw [tangentPointR_snd, sqrt_quad_sum_of_degenerate hc₁.le hc₂.le hc₃]
  have hsum : c₁ + c₂ + Real.sqrt (c₁ * c₂) + Real.sqrt (c₁ * c₂) = c₃ := by rw [hc₃]; ring
  rw [hsum]
  field_simp

/-! ### Genuine Euclidean common tangency and [1, 4, 9] benchmark -/

private theorem tangent_line_dist_sq_iff {m b cx cy r x₀ y₀ x : ℝ}
    (hon_circle : (x₀ - cx) ^ 2 + (y₀ - cy) ^ 2 = r ^ 2)
    (hon_line : y₀ = -m * x₀ + b)
    (horth : (x₀ - cx) * 1 + (y₀ - cy) * (-m) = 0) :
    (x - cx) ^ 2 + ((-m * x + b) - cy) ^ 2 ≤ r ^ 2 ↔ (x, -m * x + b) = (x₀, y₀) := by
  have hdecomp :
      (x - cx) ^ 2 + ((-m * x + b) - cy) ^ 2 = r ^ 2 + (1 + m ^ 2) * (x - x₀) ^ 2 := by
    have hb : b = y₀ + m * x₀ := by linarith
    rw [hb]
    linear_combination hon_circle + 2 * (x - x₀) * horth
  rw [hdecomp]
  constructor
  · intro hle
    have h1m : 0 < 1 + m ^ 2 := by positivity
    have hx0 : (x - x₀) ^ 2 ≤ 0 := by nlinarith
    have hx : x = x₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx0 (sq_nonneg _)))
    subst hx
    exact Prod.ext rfl hon_line.symm
  · intro hpt
    have hx : x = x₀ := (Prod.ext_iff.mp hpt).1
    subst hx
    linarith

/-- Euclidean common tangency of `tangentLineY c₁ c₂` to all three circles when
$0 < c_1, c_2$ and $c_3 = c_1 + c_2 + 2 \sqrt{c_1 c_2}$:
(1) $P, Q, R$ lie on circles $1, 2, 3$ respectively;
(2) $P, Q, R$ all lie on the line $y = \mathrm{tangentLineY}(c_1, c_2, x)$; and
(3) the radius vectors $P - M_1$, $Q - M_2$, $R - M_3$ are orthogonal to the tangent direction
$(1, -\tan \alpha)$. -/
theorem tangentLineY_common_tangent {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : c₃ = c₁ + c₂ + 2 * Real.sqrt (c₁ * c₂)) :
    let p := tangentPointP c₁ c₂
    let q := tangentPointQ c₁ c₂
    let r := tangentPointR c₁ c₂ c₃
    let m₃ := circleCenter3 c₁ c₂ c₃
    let m := tangentTanAlpha c₁ c₂
    ((p.1 - circleCenter1.1) ^ 2 + (p.2 - circleCenter1.2) ^ 2 = (1 / c₁) ^ 2 ∧
      (q.1 - (circleCenter2 c₁ c₂).1) ^ 2 + (q.2 - (circleCenter2 c₁ c₂).2) ^ 2 = (1 / c₂) ^ 2 ∧
      (r.1 - m₃.1) ^ 2 + (r.2 - m₃.2) ^ 2 = (1 / c₃) ^ 2) ∧
    (p.2 = tangentLineY c₁ c₂ p.1 ∧
      q.2 = tangentLineY c₁ c₂ q.1 ∧
      r.2 = tangentLineY c₁ c₂ r.1) ∧
    ((p.1 - circleCenter1.1) * 1 + (p.2 - circleCenter1.2) * (-m) = 0 ∧
      (q.1 - (circleCenter2 c₁ c₂).1) * 1 + (q.2 - (circleCenter2 c₁ c₂).2) * (-m) = 0 ∧
      (r.1 - m₃.1) * 1 + (r.2 - m₃.2) * (-m) = 0) := by
  dsimp only
  have h₁₂ : c₁ + c₂ ≠ 0 := by positivity
  have h₂₁ : c₂ + c₁ ≠ 0 := by positivity
  set s := Real.sqrt (c₁ * c₂)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = c₁ * c₂ := Real.sq_sqrt (by positivity)
  have hc₃_pos : 0 < c₃ := by rw [hc₃]; positivity
  have hc₃_ne : c₃ ≠ 0 := hc₃_pos.ne'
  have hr_dx :
      (tangentPointR c₁ c₂ c₃).1 - (circleCenter3 c₁ c₂ c₃).1 =
        (c₂ - c₁) / (c₃ * (c₁ + c₂)) := by
    rw [tangentPointR_fst, circleCenter3_fst_eq_add hc₁.ne' hc₃_ne h₁₂]
    field_simp; ring
  have hr_dy :
      (tangentPointR c₁ c₂ c₃).2 - (circleCenter3 c₁ c₂ c₃).2 =
        2 * s / (c₃ * (c₁ + c₂)) := by
    rw [tangentPointR_snd, circleCenter3_snd]
    change 2 / (c₃ * (c₁ + c₂)) * (Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) + s) -
      2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / ((c₁ + c₂) * c₃) = 2 * s / (c₃ * (c₁ + c₂))
    field_simp; ring
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [circleCenter1_fst, circleCenter1_snd, sub_zero, sub_zero, tangentPointP_fst,
      tangentPointP_snd]
    change ((c₂ - c₁) / (c₁ * (c₂ + c₁))) ^ 2 + (2 / s * (c₂ / (c₂ + c₁))) ^ 2 = (1 / c₁) ^ 2
    field_simp
    ring_nf; rw [hs_sq]; ring
  · rw [circleCenter2_fst, circleCenter2_snd, sub_zero, tangentPointQ_fst, tangentPointQ_snd]
    change ((c₂ + 3 * c₁) / (c₁ * (c₂ + c₁)) - (1 / c₁ + 1 / c₂)) ^ 2 +
      (2 / s * (c₁ / (c₂ + c₁))) ^ 2 = (1 / c₂) ^ 2
    field_simp
    ring_nf; rw [hs_sq]; ring
  · rw [hr_dx, hr_dy]
    field_simp
    linear_combination 4 * hs_sq
  · have h := tangentIntercept_eq_pointP hc₁ hc₂
    rw [tangentLineY_def]; linarith
  · rw [tangentPointQ_snd, tangentLineY_def, tangentTanAlpha_def, tangentPointQ_fst,
      tangentIntercept_def]
    change 2 / s * (c₁ / (c₂ + c₁)) =
      -((c₂ - c₁) / (2 * s)) * ((c₂ + 3 * c₁) / (c₁ * (c₂ + c₁))) + (c₁ + c₂) / (2 * s * c₁)
    field_simp; ring
  · rw [tangentPointR_snd_of_degenerate hc₁ hc₂ hc₃, tangentLineY_def, tangentTanAlpha_def,
      tangentPointR_fst, tangentIntercept_def]
    change 2 / (c₁ + c₂) =
      -((c₂ - c₁) / (2 * s)) * (1 / c₁ + 2 * ((c₂ - c₁) / (c₂ + c₁)) * (1 / c₃)) +
        (c₁ + c₂) / (2 * s * c₁)
    field_simp
    rw [hc₃]
    ring_nf; rw [hs_sq]; ring
  · rw [circleCenter1_fst, circleCenter1_snd, sub_zero, sub_zero, tangentPointP_fst,
      tangentPointP_snd, tangentTanAlpha_def]
    change (c₂ - c₁) / (c₁ * (c₂ + c₁)) * 1 +
      2 / s * (c₂ / (c₂ + c₁)) * -((c₂ - c₁) / (2 * s)) = 0
    field_simp
    linear_combination (c₂ - c₁) * hs_sq
  · rw [circleCenter2_fst, circleCenter2_snd, sub_zero, tangentPointQ_fst, tangentPointQ_snd,
      tangentTanAlpha_def]
    change ((c₂ + 3 * c₁) / (c₁ * (c₂ + c₁)) - (1 / c₁ + 1 / c₂)) * 1 +
      2 / s * (c₁ / (c₂ + c₁)) * -((c₂ - c₁) / (2 * s)) = 0
    field_simp
    ring_nf; rw [hs_sq]; ring
  · rw [hr_dx, hr_dy, tangentTanAlpha_def]
    change (c₂ - c₁) / (c₃ * (c₁ + c₂)) * 1 +
      2 * s / (c₃ * (c₁ + c₂)) * -((c₂ - c₁) / (2 * s)) = 0
    field_simp; ring

/-- Unique single-point contact of the common tangent line with each of the three closed disks:
for every $x \in \mathbb{R}$ and each circle $j \in \{1, 2, 3\}$, the point
$(x, \mathrm{tangentLineY}(c_1, c_2, x))$ has Euclidean distance $\le r_j$ to $M_j$ if and only if
it equals the respective tangent point $P, Q, R$. -/
theorem tangentLineY_unique_inter {c₁ c₂ c₃ : ℝ} (x : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : c₃ = c₁ + c₂ + 2 * Real.sqrt (c₁ * c₂)) :
    let y := tangentLineY c₁ c₂ x
    ((x - circleCenter1.1) ^ 2 + (y - circleCenter1.2) ^ 2 ≤ (1 / c₁) ^ 2 ↔
        (x, y) = tangentPointP c₁ c₂) ∧
      ((x - (circleCenter2 c₁ c₂).1) ^ 2 + (y - (circleCenter2 c₁ c₂).2) ^ 2 ≤ (1 / c₂) ^ 2 ↔
        (x, y) = tangentPointQ c₁ c₂) ∧
      ((x - (circleCenter3 c₁ c₂ c₃).1) ^ 2 + (y - (circleCenter3 c₁ c₂ c₃).2) ^ 2 ≤
          (1 / c₃) ^ 2 ↔
        (x, y) = tangentPointR c₁ c₂ c₃) := by
  have hct := tangentLineY_common_tangent hc₁ hc₂ hc₃
  dsimp only at hct ⊢
  rw [tangentLineY_def]
  exact ⟨tangent_line_dist_sq_iff hct.1.1 hct.2.1.1 hct.2.2.1,
    tangent_line_dist_sq_iff hct.1.2.1 hct.2.1.2.1 hct.2.2.2.1,
    tangent_line_dist_sq_iff hct.1.2.2 hct.2.1.2.2 hct.2.2.2.2⟩

/-- Common tangency and unique contact of `tangentLineY c₁ c₂` directly under the outer-curvature
vanishing condition `realFourthCurvMinus c₁ c₂ c₃ = 0` for $0 < c_1 \le c_2 \le c_3$. -/
theorem tangentLineY_common_tangent_of_zero_curv {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (h₁₂ : c₁ ≤ c₂)
    (h₂₃ : c₂ ≤ c₃) (hc₄ : realFourthCurvMinus c₁ c₂ c₃ = 0) :
    ((tangentPointR c₁ c₂ c₃).2 = tangentLineY c₁ c₂ (tangentPointR c₁ c₂ c₃).1) ∧
      ∀ x : ℝ,
        ((x - circleCenter1.1) ^ 2 +
              (tangentLineY c₁ c₂ x - circleCenter1.2) ^ 2 ≤ (1 / c₁) ^ 2 ↔
            (x, tangentLineY c₁ c₂ x) = tangentPointP c₁ c₂) ∧
          ((x - (circleCenter2 c₁ c₂).1) ^ 2 +
              (tangentLineY c₁ c₂ x - (circleCenter2 c₁ c₂).2) ^ 2 ≤ (1 / c₂) ^ 2 ↔
            (x, tangentLineY c₁ c₂ x) = tangentPointQ c₁ c₂) ∧
          ((x - (circleCenter3 c₁ c₂ c₃).1) ^ 2 +
              (tangentLineY c₁ c₂ x - (circleCenter3 c₁ c₂ c₃).2) ^ 2 ≤ (1 / c₃) ^ 2 ↔
            (x, tangentLineY c₁ c₂ x) = tangentPointR c₁ c₂ c₃) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ h₁₂
  have hc₃ : c₃ = c₁ + c₂ + 2 * Real.sqrt (c₁ * c₂) :=
    (realFourthCurvMinus_eq_zero_iff hc₁ h₁₂ h₂₃).mp hc₄
  exact ⟨(tangentLineY_common_tangent hc₁ hc₂ hc₃).2.1.2.2,
    fun x ↦ tangentLineY_unique_inter x hc₁ hc₂ hc₃⟩

/-- Complete straight-line common tangent evaluation for the degenerate curvature triple
$[1, 4, 9]$: $q = 7$, $c_{4,-} = 0$, $c_{4,+} = 28$, $M_3 = (16 / 15, 14 / 45)$,
$\tan \alpha = 3 / 4$, $\sin \beta = 4 / 5$, $c = 5 / 4$, $C = (9 / 20, 3 / 5)$,
$P = (3 / 5, 4 / 5)$, $Q = (7 / 5, 1 / 5)$, and $R = (17 / 15, 2 / 5)$. -/
theorem tangentConstruction_1_4_9 :
    Real.sqrt (1 * 4 + 1 * 9 + 4 * 9 : ℝ) = 7 ∧
      realFourthCurvMinus 1 4 9 = 0 ∧
      realFourthCurvPlus 1 4 9 = 28 ∧
      circleCenter3 1 4 9 = (16 / 15, 14 / 45) ∧
      tangentTanAlpha 1 4 = 3 / 4 ∧
      tangentSinBeta 1 4 = 4 / 5 ∧
      tangentIntercept 1 4 = 5 / 4 ∧
      tangentAuxPointC 1 4 = (9 / 20, 3 / 5) ∧
      tangentPointP 1 4 = (3 / 5, 4 / 5) ∧
      tangentPointQ 1 4 = (7 / 5, 1 / 5) ∧
      tangentPointR 1 4 9 = (17 / 15, 2 / 5) := by
  have hq : Real.sqrt (1 * 4 + 1 * 9 + 4 * 9 : ℝ) = 7 := by
    rw [show (1 * 4 + 1 * 9 + 4 * 9 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs : Real.sqrt (1 * 4 : ℝ) = 2 := by
    rw [show (1 * 4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [realFourthCurvMinus_def, hq]; norm_num
  · rw [realFourthCurvPlus_def, hq]; norm_num
  · ext <;> [rw [circleCenter3_fst]; rw [circleCenter3_snd, hq]] <;> norm_num
  · rw [tangentTanAlpha_def, hs]; norm_num
  · rw [tangentSinBeta_def, hs]; norm_num
  · rw [tangentIntercept_def, hs]; norm_num
  · ext <;> [rw [tangentAuxPointC_fst]; rw [tangentAuxPointC_snd, hs]] <;> norm_num
  · ext <;> [rw [tangentPointP_fst]; rw [tangentPointP_snd, hs]] <;> norm_num
  · ext <;> [rw [tangentPointQ_fst]; rw [tangentPointQ_snd, hs]] <;> norm_num
  · ext <;> [rw [tangentPointR_fst]; rw [tangentPointR_snd, hq, hs]] <;> norm_num

end Papers.arxiv_2503_08631

end
