module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wolfdieter Lang, "On Positive Integer Descartes-Steiner Curvature Quintuplets",
   arXiv:2503.08631 (v1), https://arxiv.org/abs/2503.08631. Original paper copyright (c) 2025
   Wolfdieter Lang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2503_08631.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Touching Circle Centers, Sawaguchi–Seki Area Formulas, and Fourth-Circle Centers

This module formalizes the Euclidean and complex plane geometry of Descartes–Steiner touching
circle configurations under standard Lean axioms, following Wolfdieter Lang, *On Positive Integer
Descartes-Steiner Curvature Quintuplets* (`arXiv:2503.08631v1`).

Given three mutually externally tangent circles of positive curvatures $c_1, c_2, c_3 > 0$ (radii
$r_j = 1 / c_j$) with $q = \sqrt{c_1 c_2 + c_1 c_3 + c_2 c_3}$, we formalize:
1. Canonical Cartesian centers $M_1, M_2, M_3$ in both curvature and radius coordinates, mutual
   external tangency, uniqueness of $M_3$ in the upper half-plane, the height inequality
   $1 / c_3 < y_3$ for $0 < c_1 \le c_2 \le c_3$, and the $[1, 2, 3]$ benchmark.
2. Characterization of the degenerate straight-line case $c_{4,-} = 0$ under
   $0 < c_1 \le c_2 \le c_3$ by $c_3 = c_1 + c_2 + 2 \sqrt{c_1 c_2}$ (sum of arithmetic and
   geometric means for $c_3 / 2$), exclusion of the minus branch, and the $[1, 4, 9]$ benchmark.
3. The Sawaguchi Kazuyuki (1670) – Seki Takakazu (1674) area formulas $\hat F(a) / \pi$ and
   $\hat F'(a) / \pi$ for two unit circles and a circle of radius $1 + a$, strict negativity of
   $\hat c_{4,-}$ for $a > -3 / 4$, and exact evaluations and scaling at $a = 5 / 2$.
4. The four-circle complex Descartes equation, polar coordinates $(\rho_3, \varphi_3)$ of $z_3$,
   half-angle trigonometric simplifications, Cartesian centers $M_{4,+}$ and $M_{4,-}$ solving
   both the complex Descartes equation and Euclidean tangency to all three circles, and the
   $[2, 3, 6]$ and $[8, 9, 17]$ benchmarks.

## Main declarations

* `circleCenter1`, `circleCenter2`, `circleCenter3`, `circleCenter3_unique_upper`,
  `inv_lt_circleCenter3_snd`, `circleCenter3_1_2_3`, `circleCenter3_1_2_3_snd_ne`:
  canonical centers of three mutually externally tangent circles, uniqueness in the upper
  half-plane, height inequality $1 / c_3 < y_3$, and the $[1, 2, 3]$ benchmark.
* `realFourthCurvPlus`, `realFourthCurvMinus`, `realFourthCurvMinus_eq_zero_iff`,
  `realFourthCurvMinus_eq_zero_iff_am_gm`, `minus_branch_lt_second`:
  real fourth-circle curvatures, characterization of $c_{4,-} = 0$ via
  $c_3 = c_1 + c_2 + 2 \sqrt{c_1 c_2}$, and exclusion of $c_1 + c_2 - 2 \sqrt{c_1 c_2}$.
* `sawaguchiOuterCurv`, `sawaguchiInnerCurv`, `sawaguchiAreaRatio`, `sawaguchiAreaRatio_eq`,
  `sawaguchiAreaRatio_five_halves`, `sawaguchiScale`, `sawaguchiRemainingAreaRatio`,
  `sawaguchiRemainingAreaRatio_eq`, `sawaguchiRemainingAreaRatio_five_halves`:
  Sawaguchi–Seki dimensionless curvatures, remaining area formulas, and $a = 5 / 2$ evaluations.
* `complexDescartesPoly`, `circlePolarRadius3`, `circlePolarAngle3`, `circleCenter4Plus`,
  `circleCenter4Minus`, `complexDescartesPoly_circleCenter4Plus`,
  `complexDescartesPoly_circleCenter4Minus`, `circleCenter4Plus_tangent`,
  `circleCenter4Minus_tangent`, `circleCenter4_2_3_6`, `circleCenter4_8_9_17`:
  complex Descartes equation, polar and half-angle identities for $z_3$, fourth and fifth circle
  centers, Euclidean tangency, and the $[2, 3, 6]$ and $[8, 9, 17]$ benchmarks.

## Source correspondence

`arXiv:2503.08631v1` (`DescartesSteiner.tex`):

* Section 2, Exercise 1, Equations (3)–(4) and $[1, 2, 3]$ example (lines 146–154):
  `circleCenter1`, `circleCenter2`, `circleCenter3`, `circleCenter3_fst_radius`,
  `circleCenter3_snd_radius`, `circleCenter12_tangent`, `circleCenter13_tangent`,
  `circleCenter23_tangent`, `circleCenter3_unique_upper`, `inv_lt_circleCenter3_snd`,
  `circleCenter3_1_2_3`, `circleCenter3_1_2_3_snd_ne`.
* Section 2, Exercise 2, Equation (5) and $[1, 4, 9]$ example (lines 164–172):
  `realFourthCurvPlus`, `realFourthCurvMinus`, `descartesSteinerPoly_zero_eq_neg_quad`,
  `minus_branch_lt_second`, `realFourthCurvMinus_eq_zero_iff`,
  `realFourthCurvMinus_eq_zero_iff_am_gm`, `degenerate_benchmark_1_4_9`.
* Section 2, Exercise 3, Equations (6)–(8) and $a = 5 / 2$ evaluation (lines 176–199):
  `sawaguchiOuterCurv`, `neg_sawaguchiOuterCurv_pos`, `sawaguchiInnerCurv`,
  `sawaguchiAreaRatio`, `sawaguchiAreaRatio_eq`, `sawaguchiAreaRatio_five_halves`,
  `sawaguchiAreaRatio_five_halves_pos`, `sawaguchiScale`, `sawaguchiScale_spec`,
  `sawaguchiRemainingAreaRatio`, `sawaguchiRemainingAreaRatio_eq`,
  `sawaguchiRemainingAreaRatio_five_halves`.
* Section 2, Exercise 4i, Equations (9)–(18) and $[2, 3, 6]$, $[8, 9, 17]$ examples
  (lines 204–231):
  `complexDescartesPoly`, `circlePolarRadius3`, `circlePolarAngle3`, `circleCenter3_polar`,
  `half_angle_cos_term`, `half_angle_sin_term`, `circleCenter4Plus`, `circleCenter4Minus`,
  `circleCenter4Plus_trig`, `circleCenter4Minus_trig`,
  `complexDescartesPoly_circleCenter4Plus`, `complexDescartesPoly_circleCenter4Minus`,
  `circleCenter4Plus_tangent`, `circleCenter4Minus_tangent`, `circleCenter4_2_3_6`,
  `circleCenter4_8_9_17`.
-/

public section

namespace Papers.arxiv_2503_08631

/-! ### Canonical centers of three mutually externally tangent circles -/

/-- Origin center $M_1 = (0, 0)$ of the first circle of radius $r_1 = 1 / c_1$. -/
def circleCenter1 : ℝ × ℝ := (0, 0)

/-- Defining formula for `circleCenter1`. -/
theorem circleCenter1_def : circleCenter1 = (0, 0) := by rfl

@[simp, grind =]
theorem circleCenter1_fst : circleCenter1.1 = 0 := by rfl

@[simp, grind =]
theorem circleCenter1_snd : circleCenter1.2 = 0 := by rfl

/-- Center $M_2 = (1 / c_1 + 1 / c_2, 0)$ on the positive $x$-axis of the second circle externally
tangent to the first circle. -/
noncomputable def circleCenter2 (c₁ c₂ : ℝ) : ℝ × ℝ := (1 / c₁ + 1 / c₂, 0)

/-- Defining formula for `circleCenter2`. -/
theorem circleCenter2_def (c₁ c₂ : ℝ) : circleCenter2 c₁ c₂ = (1 / c₁ + 1 / c₂, 0) := by rfl

@[simp, grind =]
theorem circleCenter2_fst (c₁ c₂ : ℝ) : (circleCenter2 c₁ c₂).1 = 1 / c₁ + 1 / c₂ := by rfl

@[simp, grind =]
theorem circleCenter2_snd (c₁ c₂ : ℝ) : (circleCenter2 c₁ c₂).2 = 0 := by rfl

/-- Upper-half-plane center $M_3 = (x_3, y_3)$ of the third circle externally tangent to the first
two circles of curvatures $c_1, c_2, c_3$. -/
noncomputable def circleCenter3 (c₁ c₂ c₃ : ℝ) : ℝ × ℝ :=
  ((c₁ * c₂ + c₁ * c₃ + c₂ * c₃ - c₁ ^ 2) / (c₁ * c₃ * (c₁ + c₂)),
    2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / ((c₁ + c₂) * c₃))

/-- Defining formula for `circleCenter3`. -/
theorem circleCenter3_def (c₁ c₂ c₃ : ℝ) :
    circleCenter3 c₁ c₂ c₃ =
      ((c₁ * c₂ + c₁ * c₃ + c₂ * c₃ - c₁ ^ 2) / (c₁ * c₃ * (c₁ + c₂)),
        2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / ((c₁ + c₂) * c₃)) := by rfl

@[simp, grind =]
theorem circleCenter3_fst (c₁ c₂ c₃ : ℝ) :
    (circleCenter3 c₁ c₂ c₃).1 =
      (c₁ * c₂ + c₁ * c₃ + c₂ * c₃ - c₁ ^ 2) / (c₁ * c₃ * (c₁ + c₂)) := by rfl

@[simp, grind =]
theorem circleCenter3_snd (c₁ c₂ c₃ : ℝ) :
    (circleCenter3 c₁ c₂ c₃).2 =
      2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / ((c₁ + c₂) * c₃) := by rfl

/-- Simplified rational expression $x_3 = 1 / c_1 + (c_2 - c_1) / (c_3 (c_1 + c_2))$ for the first
coordinate of $M_3$. -/
theorem circleCenter3_fst_eq_add {c₁ c₂ c₃ : ℝ} (hc₁ : c₁ ≠ 0) (hc₃ : c₃ ≠ 0)
    (h₁₂ : c₁ + c₂ ≠ 0) :
    (circleCenter3 c₁ c₂ c₃).1 = 1 / c₁ + (c₂ - c₁) / (c₃ * (c₁ + c₂)) := by
  rw [circleCenter3_fst]; field_simp; ring

/-- Radius-coordinate formula $(r_1^2 + r_1 r_2 - r_2 r_3 + r_1 r_3) / (r_1 + r_2)$ for $x_3$
with $r_j = 1 / c_j$. -/
theorem circleCenter3_fst_radius {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (circleCenter3 c₁ c₂ c₃).1 =
      let r₁ := 1 / c₁; let r₂ := 1 / c₂; let r₃ := 1 / c₃
      (r₁ ^ 2 + r₁ * r₂ - r₂ * r₃ + r₁ * r₃) / (r₁ + r₂) := by
  dsimp only; rw [circleCenter3_fst]
  have h₁₂ : c₁ + c₂ ≠ 0 := by positivity
  field_simp; ring

/-- Radius-coordinate formula $2 \sqrt{r_1 r_2 r_3 (r_1 + r_2 + r_3)} / (r_1 + r_2)$ for $y_3$
with $r_j = 1 / c_j$. -/
theorem circleCenter3_snd_radius {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (circleCenter3 c₁ c₂ c₃).2 =
      let r₁ := 1 / c₁; let r₂ := 1 / c₂; let r₃ := 1 / c₃
      2 * Real.sqrt (r₁ * r₂ * r₃ * (r₁ + r₂ + r₃)) / (r₁ + r₂) := by
  dsimp only; rw [circleCenter3_snd]
  have hrad :
      1 / c₁ * (1 / c₂) * (1 / c₃) * (1 / c₁ + 1 / c₂ + 1 / c₃) =
        (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / (c₁ * c₂ * c₃) ^ 2 := by
    field_simp; ring
  rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  have h₁₂ : c₁ + c₂ ≠ 0 := by positivity
  field_simp; ring

/-- Strict positivity $y_3 > 0$ of the vertical coordinate of $M_3$ for positive curvatures. -/
theorem circleCenter3_snd_pos {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    0 < (circleCenter3 c₁ c₂ c₃).2 := by
  rw [circleCenter3_snd]; positivity

/-- External tangency of the first and second circles at Euclidean distance $1 / c_1 + 1 / c_2$. -/
theorem circleCenter12_tangent (c₁ c₂ : ℝ) :
    ((circleCenter2 c₁ c₂).1 - circleCenter1.1) ^ 2 +
        ((circleCenter2 c₁ c₂).2 - circleCenter1.2) ^ 2 =
      (1 / c₁ + 1 / c₂) ^ 2 := by
  simp

/-- External tangency of the first and third circles: $x_3^2 + y_3^2 = (1 / c_1 + 1 / c_3)^2$. -/
theorem circleCenter13_tangent {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (circleCenter3 c₁ c₂ c₃).1 ^ 2 + (circleCenter3 c₁ c₂ c₃).2 ^ 2 =
      (1 / c₁ + 1 / c₃) ^ 2 := by
  rw [circleCenter3_fst, circleCenter3_snd]
  set q := Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃)
  have hq : q ^ 2 = c₁ * c₂ + c₁ * c₃ + c₂ * c₃ := Real.sq_sqrt (by positivity)
  have h₁₂ : c₁ + c₂ ≠ 0 := by positivity
  field_simp
  linear_combination 4 * c₁ ^ 2 * hq

/-- External tangency of the second and third circles:
$(x_3 - (1 / c_1 + 1 / c_2))^2 + y_3^2 = (1 / c_2 + 1 / c_3)^2$. -/
theorem circleCenter23_tangent {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    ((circleCenter3 c₁ c₂ c₃).1 - (circleCenter2 c₁ c₂).1) ^ 2 +
        ((circleCenter3 c₁ c₂ c₃).2 - (circleCenter2 c₁ c₂).2) ^ 2 =
      (1 / c₂ + 1 / c₃) ^ 2 := by
  have h13 := circleCenter13_tangent hc₁ hc₂ hc₃
  have hdiff :
      ((circleCenter3 c₁ c₂ c₃).1 - (circleCenter2 c₁ c₂).1) ^ 2 - (circleCenter3 c₁ c₂ c₃).1 ^ 2 =
        (1 / c₂ + 1 / c₃) ^ 2 - (1 / c₁ + 1 / c₃) ^ 2 := by
    rw [circleCenter3_fst, circleCenter2_fst]
    have h₁₂ : c₁ + c₂ ≠ 0 := by positivity
    field_simp; ring
  rw [circleCenter2_snd, sub_zero]
  linarith

/-- Existence and uniqueness of `circleCenter3` as the unique point $(x, y)$ in the upper
half-plane $y > 0$ externally tangent to both the first and second circles. -/
theorem circleCenter3_unique_upper {c₁ c₂ c₃ x y : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃) :
    (0 < y ∧ x ^ 2 + y ^ 2 = (1 / c₁ + 1 / c₃) ^ 2 ∧
        (x - (circleCenter2 c₁ c₂).1) ^ 2 + y ^ 2 = (1 / c₂ + 1 / c₃) ^ 2) ↔
      (x, y) = circleCenter3 c₁ c₂ c₃ := by
  constructor
  · rintro ⟨hy, h1, h2⟩
    have h13 := circleCenter13_tangent hc₁ hc₂ hc₃
    have h23 := circleCenter23_tangent hc₁ hc₂ hc₃
    rw [circleCenter2_snd, sub_zero] at h23
    have hx2_pos : 0 < (circleCenter2 c₁ c₂).1 := by rw [circleCenter2_fst]; positivity
    have hx : x = (circleCenter3 c₁ c₂ c₃).1 := by
      have hmul : (circleCenter2 c₁ c₂).1 * (x - (circleCenter3 c₁ c₂ c₃).1) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | hsub
      · linarith
      · exact sub_eq_zero.mp hsub
    have hysq : y ^ 2 = (circleCenter3 c₁ c₂ c₃).2 ^ 2 := by rw [hx] at h1; linarith
    have hy3 : 0 < (circleCenter3 c₁ c₂ c₃).2 := circleCenter3_snd_pos hc₁ hc₂ hc₃
    exact Prod.ext hx (by nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hysq])
  · intro h
    rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
    refine ⟨circleCenter3_snd_pos hc₁ hc₂ hc₃, circleCenter13_tangent hc₁ hc₂ hc₃, ?_⟩
    simpa using circleCenter23_tangent hc₁ hc₂ hc₃

/-- Height inequality $1 / c_3 < y_3$ for non-decreasing positive curvatures
$0 < c_1 \le c_2 \le c_3$. -/
theorem inv_lt_circleCenter3_snd {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (h₁₂ : c₁ ≤ c₂) (h₂₃ : c₂ ≤ c₃) :
    1 / c₃ < (circleCenter3 c₁ c₂ c₃).2 := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ h₁₂
  have hc₃ : 0 < c₃ := lt_of_lt_of_le hc₂ h₂₃
  rw [circleCenter3_snd]
  have hsq : (c₁ + c₂) ^ 2 < 4 * (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) := by
    nlinarith [sq_nonneg (c₂ - c₁)]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt : c₁ + c₂ < 2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) := by
    have hsqrt := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity), hsqrt4] at hsqrt
  rw [div_lt_div_iff₀ hc₃ (by positivity)]
  nlinarith

/-- Concrete center evaluation for the curvature triple $[1, 2, 3]$: $q = \sqrt{11}$,
$M_2 = (3 / 2, 0)$, and $M_3 = (10 / 9, \frac{2}{9}\sqrt{11})$. -/
theorem circleCenter3_1_2_3 :
    Real.sqrt (1 * 2 + 1 * 3 + 2 * 3 : ℝ) = Real.sqrt 11 ∧
      circleCenter2 1 2 = (3 / 2, 0) ∧
      circleCenter3 1 2 3 = (10 / 9, 2 / 9 * Real.sqrt 11) := by
  refine ⟨by norm_num, by ext <;> norm_num, ?_⟩
  ext
  · rw [circleCenter3_fst]; norm_num
  · rw [circleCenter3_snd]; norm_num; ring

/-- Non-equality of the vertical coordinate of `circleCenter3 1 2 3` with $\frac{2}{3}\sqrt{11}$,
and failure of external tangency to the unit circle at $(0, 0)$ for
$(10 / 9, \frac{2}{3}\sqrt{11})$. -/
theorem circleCenter3_1_2_3_snd_ne :
    (circleCenter3 1 2 3).2 ≠ 2 / 3 * Real.sqrt 11 ∧
      (10 / 9 : ℝ) ^ 2 + (2 / 3 * Real.sqrt 11) ^ 2 ≠ (1 / 1 + 1 / 3 : ℝ) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [circleCenter3_1_2_3.2.2]
    intro h
    have h11 : 0 < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num

/-! ### Degenerate straight-line curvature condition -/

/-- Real inner fourth-circle curvature
$c_{4,+} = c_1 + c_2 + c_3 + 2 \sqrt{c_1 c_2 + c_1 c_3 + c_2 c_3}$. -/
noncomputable def realFourthCurvPlus (c₁ c₂ c₃ : ℝ) : ℝ :=
  c₁ + c₂ + c₃ + 2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃)

/-- Defining formula for `realFourthCurvPlus`. -/
theorem realFourthCurvPlus_def (c₁ c₂ c₃ : ℝ) :
    realFourthCurvPlus c₁ c₂ c₃ =
      c₁ + c₂ + c₃ + 2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) := by rfl

/-- Real outer fourth-circle signed curvature
$c_{4,-} = c_1 + c_2 + c_3 - 2 \sqrt{c_1 c_2 + c_1 c_3 + c_2 c_3}$. -/
noncomputable def realFourthCurvMinus (c₁ c₂ c₃ : ℝ) : ℝ :=
  c₁ + c₂ + c₃ - 2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃)

/-- Defining formula for `realFourthCurvMinus`. -/
theorem realFourthCurvMinus_def (c₁ c₂ c₃ : ℝ) :
    realFourthCurvMinus c₁ c₂ c₃ =
      c₁ + c₂ + c₃ - 2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) := by rfl

/-- Compatibility between `realFourthCurvPlus` and integer `fourthCurvaturePlus` on any
$DS$-triple. -/
theorem IsDSTriple.realFourthCurvPlus_eq {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) :
    realFourthCurvPlus (c₁ : ℝ) (c₂ : ℝ) (c₃ : ℝ) = (fourthCurvaturePlus c₁ c₂ c₃ : ℝ) := by
  rw [realFourthCurvPlus_def, h.fourthCurvaturePlus_cast_real, cast_dsQuadSum]

/-- Compatibility between `realFourthCurvMinus` and integer `fourthCurvatureMinus` on any
$DS$-triple. -/
theorem IsDSTriple.realFourthCurvMinus_eq {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) :
    realFourthCurvMinus (c₁ : ℝ) (c₂ : ℝ) (c₃ : ℝ) = (fourthCurvatureMinus c₁ c₂ c₃ : ℝ) := by
  rw [realFourthCurvMinus_def, h.fourthCurvatureMinus_cast_real, cast_dsQuadSum]

/-- Three-curvature specialization of `descartesSteinerPoly` at $c_4 = 0$ as the negated quadratic
$-(c_3^2 - 2 (c_1 + c_2) c_3 + (c_1 - c_2)^2)$. -/
theorem descartesSteinerPoly_zero_eq_neg_quad (c₁ c₂ c₃ : ℝ) :
    descartesSteinerPoly c₁ c₂ c₃ 0 = -(c₃ ^ 2 - 2 * (c₁ + c₂) * c₃ + (c₁ - c₂) ^ 2) := by
  rw [descartesSteinerPoly_zero_right]; ring

/-- Factorization of the three-curvature quadratic $c_3^2 - 2 (c_1 + c_2) c_3 + (c_1 - c_2)^2$
into $(c_3 - (c_1 + c_2 + 2\sqrt{c_1 c_2})) (c_3 - (c_1 + c_2 - 2\sqrt{c_1 c_2}))$ for
$0 \le c_1, c_2$. -/
theorem three_curv_quad_factor {c₁ c₂ : ℝ} (c₃ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    c₃ ^ 2 - 2 * (c₁ + c₂) * c₃ + (c₁ - c₂) ^ 2 =
      (c₃ - (c₁ + c₂ + 2 * Real.sqrt (c₁ * c₂))) *
        (c₃ - (c₁ + c₂ - 2 * Real.sqrt (c₁ * c₂))) := by
  have hsq : Real.sqrt (c₁ * c₂) ^ 2 = c₁ * c₂ := Real.sq_sqrt (mul_nonneg hc₁ hc₂)
  linear_combination 4 * hsq

/-- Exclusion of the minus branch: when $0 < c_1 \le c_2$, the conjugate root
$c_1 + c_2 - 2 \sqrt{c_1 c_2}$ is strictly smaller than $c_2$, so it cannot satisfy $c_2 \le c_3$.
-/
theorem minus_branch_lt_second {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (h₁₂ : c₁ ≤ c₂) :
    c₁ + c₂ - 2 * Real.sqrt (c₁ * c₂) < c₂ := by
  have hsq : c₁ ^ 2 < 4 * (c₁ * c₂) := by nlinarith
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt : c₁ < 2 * Real.sqrt (c₁ * c₂) := by
    have hsqrt := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq hc₁.le, Real.sqrt_mul (by positivity), hsqrt4] at hsqrt
  linarith

/-- Equivalence between $c_{4,-} = 0$, the three-curvature Descartes equation
`descartesSteinerPoly c₁ c₂ c₃ 0 = 0`, and the quadratic equation
$c_3^2 - 2 (c_1 + c_2) c_3 + (c_1 - c_2)^2 = 0$ for positive curvatures. -/
theorem realFourthCurvMinus_eq_zero_iff_quad {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃) :
    realFourthCurvMinus c₁ c₂ c₃ = 0 ↔
      c₃ ^ 2 - 2 * (c₁ + c₂) * c₃ + (c₁ - c₂) ^ 2 = 0 := by
  have hnn : 0 ≤ c₁ * c₂ + c₁ * c₃ + c₂ * c₃ := by positivity
  have hzero : descartesSteinerPoly c₁ c₂ c₃ 0 = 0 ↔ realFourthCurvMinus c₁ c₂ c₃ = 0 := by
    rw [descartesSteinerPoly_eq_zero_iff hnn, realFourthCurvMinus_def]
    constructor
    · rintro (hplus | hminus)
      · exfalso
        have hpos : 0 < c₁ + c₂ + c₃ + 2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) := by
          positivity
        linarith
      · linarith
    · exact fun hminus ↦ Or.inr (by linarith)
  rw [← hzero, descartesSteinerPoly_zero_eq_neg_quad, neg_eq_zero]

/-- Characterization of the straight-line degenerate case $c_{4,-} = 0$ under
$0 < c_1 \le c_2 \le c_3$ by $c_3 = c_1 + c_2 + 2 \sqrt{c_1 c_2}$. -/
theorem realFourthCurvMinus_eq_zero_iff {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (h₁₂ : c₁ ≤ c₂)
    (h₂₃ : c₂ ≤ c₃) :
    realFourthCurvMinus c₁ c₂ c₃ = 0 ↔ c₃ = c₁ + c₂ + 2 * Real.sqrt (c₁ * c₂) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ h₁₂
  have hc₃ : 0 < c₃ := lt_of_lt_of_le hc₂ h₂₃
  rw [realFourthCurvMinus_eq_zero_iff_quad hc₁ hc₂ hc₃,
    three_curv_quad_factor c₃ hc₁.le hc₂.le, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  refine ⟨?_, fun h ↦ Or.inl h⟩
  rintro (hplus | hminus)
  · exact hplus
  · linarith [minus_branch_lt_second hc₁ h₁₂]

/-- Arithmetic-plus-geometric-mean form of the degenerate curvature condition: for
$0 < c_1 \le c_2 \le c_3$, $c_{4,-} = 0$ holds if and only if
$c_3 / 2 = (c_1 + c_2) / 2 + \sqrt{c_1 c_2}$. -/
theorem realFourthCurvMinus_eq_zero_iff_am_gm {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (h₁₂ : c₁ ≤ c₂)
    (h₂₃ : c₂ ≤ c₃) :
    realFourthCurvMinus c₁ c₂ c₃ = 0 ↔ c₃ / 2 = (c₁ + c₂) / 2 + Real.sqrt (c₁ * c₂) := by
  rw [realFourthCurvMinus_eq_zero_iff hc₁ h₁₂ h₂₃]
  constructor <;> intro h <;> linarith

/-- Explicit evaluation $q = c_1 + c_2 + \sqrt{c_1 c_2}$ when
$c_3 = c_1 + c_2 + 2 \sqrt{c_1 c_2}$ and $0 \le c_1, c_2$. -/
theorem sqrt_quad_sum_of_degenerate {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : c₃ = c₁ + c₂ + 2 * Real.sqrt (c₁ * c₂)) :
    Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) = c₁ + c₂ + Real.sqrt (c₁ * c₂) := by
  have hsq : Real.sqrt (c₁ * c₂) ^ 2 = c₁ * c₂ := Real.sq_sqrt (mul_nonneg hc₁ hc₂)
  have hsum : c₁ * c₂ + c₁ * c₃ + c₂ * c₃ = (c₁ + c₂ + Real.sqrt (c₁ * c₂)) ^ 2 := by
    rw [hc₃]; linear_combination -hsq
  rw [hsum, Real.sqrt_sq (by positivity)]

/-- Concrete straight-line degenerate benchmark $[1, 4, 9]$: $c_{4,-} = 0$,
$9 = 1 + 4 + 2 \cdot 2$, and $9 / 2 = 5 / 2 + 2$. -/
theorem degenerate_benchmark_1_4_9 :
    realFourthCurvMinus 1 4 9 = 0 ∧
      fourthCurvatureMinus 1 4 9 = 0 ∧
      (9 : ℝ) = 1 + 4 + 2 * Real.sqrt (1 * 4) ∧
      (9 : ℝ) / 2 = (1 + 4) / 2 + Real.sqrt (1 * 4) := by
  have hsqrt4 : Real.sqrt (1 * 4 : ℝ) = 2 := by
    rw [show (1 * 4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hminus : realFourthCurvMinus 1 4 9 = 0 := by
    rw [realFourthCurvMinus_eq_zero_iff (by norm_num) (by norm_num) (by norm_num), hsqrt4]
    norm_num
  refine ⟨hminus, distinct_case_ii_1_4_9.2.2.2.2.1, ?_, ?_⟩ <;> rw [hsqrt4] <;> norm_num

/-! ### Sawaguchi Kazuyuki – Seki Takakazu remaining area formulas -/

/-- Dimensionless outer signed curvature $\hat c_{4,-}(a) = 2 + \hat c_1 - 2\sqrt{1 + 2\hat c_1}$
with $\hat c_1 = 1 / (1 + a)$ for two unit-radius circles and one circle of radius $1 + a$. -/
noncomputable def sawaguchiOuterCurv (a : ℝ) : ℝ :=
  2 + 1 / (1 + a) - 2 * Real.sqrt (1 + 2 / (1 + a))

/-- Defining formula for `sawaguchiOuterCurv`. -/
theorem sawaguchiOuterCurv_def (a : ℝ) :
    sawaguchiOuterCurv a = 2 + 1 / (1 + a) - 2 * Real.sqrt (1 + 2 / (1 + a)) := by rfl

/-- Agreement between `sawaguchiOuterCurv a` and `realFourthCurvMinus (1 / (1 + a)) 1 1`. -/
theorem sawaguchiOuterCurv_eq_realFourthCurvMinus (a : ℝ) :
    sawaguchiOuterCurv a = realFourthCurvMinus (1 / (1 + a)) 1 1 := by
  rw [sawaguchiOuterCurv_def, realFourthCurvMinus_def]
  congr 1; · ring
  congr 2; ring

/-- Dimensionless inner curvature $\hat c_{4,+}(a) = 2 + \hat c_1 + 2\sqrt{1 + 2\hat c_1}$
with $\hat c_1 = 1 / (1 + a)$. -/
noncomputable def sawaguchiInnerCurv (a : ℝ) : ℝ :=
  2 + 1 / (1 + a) + 2 * Real.sqrt (1 + 2 / (1 + a))

/-- Defining formula for `sawaguchiInnerCurv`. -/
theorem sawaguchiInnerCurv_def (a : ℝ) :
    sawaguchiInnerCurv a = 2 + 1 / (1 + a) + 2 * Real.sqrt (1 + 2 / (1 + a)) := by rfl

/-- Agreement between `sawaguchiInnerCurv a` and `realFourthCurvPlus (1 / (1 + a)) 1 1`. -/
theorem sawaguchiInnerCurv_eq_realFourthCurvPlus (a : ℝ) :
    sawaguchiInnerCurv a = realFourthCurvPlus (1 / (1 + a)) 1 1 := by
  rw [sawaguchiInnerCurv_def, realFourthCurvPlus_def]
  congr 1; · ring
  congr 2; ring

/-- Rewritten radical formula
$-\hat c_{4,-}(a) = 2 \sqrt{(3 + a) / (1 + a)} - (3 + 2 a) / (1 + a)$ for $-1 < a$. -/
theorem neg_sawaguchiOuterCurv_eq {a : ℝ} (ha : -1 < a) :
    -sawaguchiOuterCurv a =
      2 * Real.sqrt ((3 + a) / (1 + a)) - (3 + 2 * a) / (1 + a) := by
  have ha1 : 1 + a ≠ 0 := by linarith
  rw [sawaguchiOuterCurv_def, show 1 + 2 / (1 + a) = (3 + a) / (1 + a) by field_simp; ring]
  field_simp; ring

/-- Rewritten radical formula
$\hat c_{4,+}(a) = (3 + 2 a) / (1 + a) + 2 \sqrt{(3 + a) / (1 + a)}$ for $-1 < a$. -/
theorem sawaguchiInnerCurv_eq {a : ℝ} (ha : -1 < a) :
    sawaguchiInnerCurv a =
      (3 + 2 * a) / (1 + a) + 2 * Real.sqrt ((3 + a) / (1 + a)) := by
  have ha1 : 1 + a ≠ 0 := by linarith
  rw [sawaguchiInnerCurv_def, show 1 + 2 / (1 + a) = (3 + a) / (1 + a) by field_simp; ring]
  field_simp; ring

private theorem sawaguchi_prod_eq {a : ℝ} (ha : -1 < a) :
    (-sawaguchiOuterCurv a) * sawaguchiInnerCurv a = (3 + 4 * a) / (1 + a) ^ 2 := by
  have ha1 : 0 < 1 + a := by linarith
  have ha3 : 0 ≤ 3 + a := by linarith
  set s := Real.sqrt ((3 + a) / (1 + a))
  have hs : s ^ 2 = (3 + a) / (1 + a) := Real.sq_sqrt (div_nonneg ha3 ha1.le)
  rw [neg_sawaguchiOuterCurv_eq ha, sawaguchiInnerCurv_eq ha]
  field_simp
  have hs' : s ^ 2 * (1 + a) = 3 + a := by rw [hs, div_mul_cancel₀ _ ha1.ne']
  linear_combination 4 * (1 + a) * hs'

/-- Strict positivity $-\hat c_{4,-}(a) > 0$ of the circumscribing curvature magnitude whenever
$a > -3 / 4$ (and in particular for every $a > 0$). -/
theorem neg_sawaguchiOuterCurv_pos {a : ℝ} (ha : -3 / 4 < a) :
    0 < -sawaguchiOuterCurv a := by
  have ha' : -1 < a := by linarith
  have ha1 : 0 < 1 + a := by linarith
  have ha3 : 0 < 3 + a := by linarith
  have hinner_pos : 0 < sawaguchiInnerCurv a := by
    rw [sawaguchiInnerCurv_eq ha']
    have h32 : 0 < 3 + 2 * a := by linarith
    positivity
  have hprod : 0 < (-sawaguchiOuterCurv a) * sawaguchiInnerCurv a := by
    rw [sawaguchi_prod_eq ha']
    have h34 : 0 < 3 + 4 * a := by linarith
    positivity
  nlinarith

/-- Dimensionless remaining area ratio $\hat F(a) / \pi = 1 / \hat c_{4,-}(a)^2 - (2 + (1 + a)^2)$
obtained by removing the three interior disks from the circumscribing disk. -/
noncomputable def sawaguchiAreaRatio (a : ℝ) : ℝ :=
  1 / sawaguchiOuterCurv a ^ 2 - (2 + (1 + a) ^ 2)

/-- Defining formula for `sawaguchiAreaRatio`. -/
theorem sawaguchiAreaRatio_def (a : ℝ) :
    sawaguchiAreaRatio a = 1 / sawaguchiOuterCurv a ^ 2 - (2 + (1 + a) ^ 2) := by rfl

private theorem inv_sawaguchiOuterCurv_eq {a : ℝ} (ha : -3 / 4 < a) :
    -1 / sawaguchiOuterCurv a = (1 + a) ^ 2 * sawaguchiInnerCurv a / (3 + 4 * a) := by
  have ha' : -1 < a := by linarith
  have houter : sawaguchiOuterCurv a ≠ 0 := by linarith [neg_sawaguchiOuterCurv_pos ha]
  have h34 : 3 + 4 * a ≠ 0 := by linarith
  have ha1 : 1 + a ≠ 0 := by linarith
  have hprod := sawaguchi_prod_eq ha'
  field_simp at hprod ⊢
  linarith

private theorem inv_sawaguchiInnerCurv_eq {a : ℝ} (ha : -3 / 4 < a) :
    1 / sawaguchiInnerCurv a = (1 + a) ^ 2 * (-sawaguchiOuterCurv a) / (3 + 4 * a) := by
  have ha' : -1 < a := by linarith
  have hinner : 0 < sawaguchiInnerCurv a := by
    rw [sawaguchiInnerCurv_eq ha']
    have h1 : 0 < 1 + a := by linarith
    have h2 : 0 < 3 + 2 * a := by linarith
    have h3 : 0 < 3 + a := by linarith
    positivity
  have h34 : 3 + 4 * a ≠ 0 := by linarith
  have ha1 : 1 + a ≠ 0 := by linarith
  have hprod := sawaguchi_prod_eq ha'
  have hne : sawaguchiInnerCurv a ≠ 0 := hinner.ne'
  field_simp at hprod ⊢
  linarith

/-- Rationalized radical formula for $\hat F(a) / \pi$ over $(3 + 4 a)^2$ for $a > -3 / 4$. -/
theorem sawaguchiAreaRatio_eq {a : ℝ} (ha : -3 / 4 < a) :
    sawaguchiAreaRatio a =
      (4 * (1 + a) ^ 2 * (3 + 5 * a + 2 * a ^ 2) * Real.sqrt ((a + 3) / (a + 1)) -
          2 * (1 + 2 * a) * (3 + 4 * a + 2 * a ^ 2 + 2 * a ^ 3)) /
        (3 + 4 * a) ^ 2 := by
  have ha' : -1 < a := by linarith
  have ha1 : 0 < 1 + a := by linarith
  have ha3 : 0 ≤ 3 + a := by linarith
  have h34 : 3 + 4 * a ≠ 0 := by linarith
  set s := Real.sqrt ((a + 3) / (a + 1))
  have hs_sq : s ^ 2 = (a + 3) / (a + 1) :=
    Real.sq_sqrt (by rw [show a + 3 = 3 + a by ring, show a + 1 = 1 + a by ring]; positivity)
  have hs : (1 + a) * s ^ 2 = 3 + a := by
    have ha1' : a + 1 ≠ 0 := by linarith
    have h : s ^ 2 * (a + 1) = (a + 3) / (a + 1) * (a + 1) := congrArg (· * (a + 1)) hs_sq
    rw [div_mul_cancel₀ _ ha1'] at h
    linarith
  have hinv : 1 / sawaguchiOuterCurv a ^ 2 =
      ((1 + a) * (3 + 2 * a + 2 * (1 + a) * s)) ^ 2 / (3 + 4 * a) ^ 2 := by
    calc
      1 / sawaguchiOuterCurv a ^ 2 = (-1 / sawaguchiOuterCurv a) ^ 2 := by ring
      _ = ((1 + a) ^ 2 * sawaguchiInnerCurv a / (3 + 4 * a)) ^ 2 := by
          rw [inv_sawaguchiOuterCurv_eq ha]
      _ = ((1 + a) * (3 + 2 * a + 2 * (1 + a) * s)) ^ 2 / (3 + 4 * a) ^ 2 := by
          rw [sawaguchiInnerCurv_eq ha', show (3 + a) / (1 + a) = (a + 3) / (a + 1) by ring]
          field_simp; ring
  have hnum :
      ((1 + a) * (3 + 2 * a + 2 * (1 + a) * s)) ^ 2 - (2 + (1 + a) ^ 2) * (3 + 4 * a) ^ 2 =
        4 * (1 + a) ^ 2 * (3 + 5 * a + 2 * a ^ 2) * s -
          2 * (1 + 2 * a) * (3 + 4 * a + 2 * a ^ 2 + 2 * a ^ 3) := by
    linear_combination 4 * (1 + a) ^ 3 * hs
  rw [sawaguchiAreaRatio_def, hinv, ← hnum, sub_div,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 h34)]

/-- Exact evaluation $\hat F(5 / 2) / \pi = (196 \sqrt{77} - 681) / 169$ for Sawaguchi Kazuyuki's
parameter $a = 5 / 2$. -/
theorem sawaguchiAreaRatio_five_halves :
    sawaguchiAreaRatio (5 / 2) = (196 * Real.sqrt 77 - 681) / 169 := by
  rw [sawaguchiAreaRatio_eq (by norm_num)]
  have hrad : Real.sqrt ((5 / 2 + 3 : ℝ) / (5 / 2 + 1)) = Real.sqrt 77 / 7 := by
    rw [show (5 / 2 + 3 : ℝ) / (5 / 2 + 1) = 77 / 7 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hrad]; ring

/-- Strict positivity $\hat F(5 / 2) / \pi > 0$. -/
theorem sawaguchiAreaRatio_five_halves_pos : 0 < sawaguchiAreaRatio (5 / 2) := by
  rw [sawaguchiAreaRatio_five_halves]
  have hlt : (681 : ℝ) < 196 * Real.sqrt 77 := by
    have hsqrt := Real.sqrt_lt_sqrt (by norm_num) (show (681 : ℝ) ^ 2 < 196 ^ 2 * 77 by norm_num)
    rwa [Real.sqrt_sq (by norm_num), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)] at hsqrt
  linarith

/-- Length-unit scaling factor $\lambda = \sqrt{120 / \hat F(5 / 2)}$ for Sawaguchi Kazuyuki's
original problem with remaining area $F = 120$. -/
noncomputable def sawaguchiScale : ℝ :=
  Real.sqrt (120 / (Real.pi * sawaguchiAreaRatio (5 / 2)))

/-- Defining formula for `sawaguchiScale`. -/
theorem sawaguchiScale_def :
    sawaguchiScale = Real.sqrt (120 / (Real.pi * sawaguchiAreaRatio (5 / 2))) := by rfl

/-- Positivity and exact area-rescaling identity $\pi \lambda^2 (\hat F(5 / 2) / \pi) = 120$ for
`sawaguchiScale`, with large radius $(1 + 5 / 2) \lambda = \frac{7}{2} \lambda$. -/
theorem sawaguchiScale_spec :
    0 < sawaguchiScale ∧
      Real.pi * sawaguchiScale ^ 2 * sawaguchiAreaRatio (5 / 2) = 120 ∧
      (1 + 5 / 2 : ℝ) * sawaguchiScale = 7 / 2 * sawaguchiScale := by
  have harea : 0 < sawaguchiAreaRatio (5 / 2) := sawaguchiAreaRatio_five_halves_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hquot : 0 < 120 / (Real.pi * sawaguchiAreaRatio (5 / 2)) := by positivity
  refine ⟨by rw [sawaguchiScale_def]; exact Real.sqrt_pos.mpr hquot, ?_, by ring⟩
  rw [sawaguchiScale_def, Real.sq_sqrt hquot.le]
  have hne1 : Real.pi ≠ 0 := hpi.ne'
  have hne2 : sawaguchiAreaRatio (5 / 2) ≠ 0 := harea.ne'
  field_simp

/-- Dimensionless five-circle remaining area ratio
$\hat F'(a) / \pi = \hat F(a) / \pi - 1 / \hat c_{4,+}(a)^2$ obtained after additionally removing
the fifth interior touching disk. -/
noncomputable def sawaguchiRemainingAreaRatio (a : ℝ) : ℝ :=
  sawaguchiAreaRatio a - 1 / sawaguchiInnerCurv a ^ 2

/-- Defining formula for `sawaguchiRemainingAreaRatio`. -/
theorem sawaguchiRemainingAreaRatio_def (a : ℝ) :
    sawaguchiRemainingAreaRatio a = sawaguchiAreaRatio a - 1 / sawaguchiInnerCurv a ^ 2 := by rfl

/-- Rationalized radical formula for $\hat F'(a) / \pi$ when $a > -3 / 4$. -/
theorem sawaguchiRemainingAreaRatio_eq {a : ℝ} (ha : -3 / 4 < a) :
    sawaguchiRemainingAreaRatio a =
      8 * (1 + a) ^ 3 * (3 + 2 * a) * Real.sqrt ((a + 3) / (a + 1)) / (3 + 4 * a) ^ 2 -
        (2 + (1 + a) ^ 2) := by
  have ha' : -1 < a := by linarith
  have h34 : 3 + 4 * a ≠ 0 := by linarith
  have ha1 : 1 + a ≠ 0 := by linarith
  have hinv_out : 1 / sawaguchiOuterCurv a ^ 2 =
      ((1 + a) ^ 2 * sawaguchiInnerCurv a / (3 + 4 * a)) ^ 2 := by
    rw [show 1 / sawaguchiOuterCurv a ^ 2 = (-1 / sawaguchiOuterCurv a) ^ 2 by ring,
      inv_sawaguchiOuterCurv_eq ha]
  have hinv_in : 1 / sawaguchiInnerCurv a ^ 2 =
      ((1 + a) ^ 2 * (-sawaguchiOuterCurv a) / (3 + 4 * a)) ^ 2 := by
    rw [show 1 / sawaguchiInnerCurv a ^ 2 = (1 / sawaguchiInnerCurv a) ^ 2 by ring,
      inv_sawaguchiInnerCurv_eq ha]
  rw [sawaguchiRemainingAreaRatio_def, sawaguchiAreaRatio_def]
  have hdiff :
      1 / sawaguchiOuterCurv a ^ 2 - 1 / sawaguchiInnerCurv a ^ 2 =
        8 * (1 + a) ^ 3 * (3 + 2 * a) * Real.sqrt ((a + 3) / (a + 1)) / (3 + 4 * a) ^ 2 := by
    rw [hinv_out, hinv_in, neg_sawaguchiOuterCurv_eq ha', sawaguchiInnerCurv_eq ha',
      show (3 + a) / (1 + a) = (a + 3) / (a + 1) by ring]
    field_simp; ring
  linarith

/-- Exact evaluation $\hat F'(5 / 2) / \pi = \frac{392}{169}\sqrt{77} - \frac{57}{4}$ at
$a = 5 / 2$. -/
theorem sawaguchiRemainingAreaRatio_five_halves :
    sawaguchiRemainingAreaRatio (5 / 2) = 392 / 169 * Real.sqrt 77 - 57 / 4 := by
  rw [sawaguchiRemainingAreaRatio_eq (by norm_num)]
  have hrad : Real.sqrt ((5 / 2 + 3 : ℝ) / (5 / 2 + 1)) = Real.sqrt 77 / 7 := by
    rw [show (5 / 2 + 3 : ℝ) / (5 / 2 + 1) = 77 / 7 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hrad]; ring

/-! ### Complex Descartes equation, polar angle of the third center, and fourth/fifth centers -/

/-- Complex four-circle Descartes quadratic polynomial
$(\sum_{j=1}^4 c_j z_j)^2 - 2 \sum_{j=1}^4 (c_j z_j)^2$ over `ℂ`. -/
def complexDescartesPoly (c₁ c₂ c₃ c₄ z₁ z₂ z₃ z₄ : ℂ) : ℂ :=
  (c₁ * z₁ + c₂ * z₂ + c₃ * z₃ + c₄ * z₄) ^ 2 -
    2 * ((c₁ * z₁) ^ 2 + (c₂ * z₂) ^ 2 + (c₃ * z₃) ^ 2 + (c₄ * z₄) ^ 2)

/-- Defining formula for `complexDescartesPoly`. -/
theorem complexDescartesPoly_def (c₁ c₂ c₃ c₄ z₁ z₂ z₃ z₄ : ℂ) :
    complexDescartesPoly c₁ c₂ c₃ c₄ z₁ z₂ z₃ z₄ =
      (c₁ * z₁ + c₂ * z₂ + c₃ * z₃ + c₄ * z₄) ^ 2 -
        2 * ((c₁ * z₁) ^ 2 + (c₂ * z₂) ^ 2 + (c₃ * z₃) ^ 2 + (c₄ * z₄) ^ 2) := by rfl

/-- Completing-the-square identity for `complexDescartesPoly` in $c_4 z_4$. -/
theorem complexDescartesPoly_eq_sub_sq (c₁ c₂ c₃ c₄ z₁ z₂ z₃ z₄ : ℂ) :
    complexDescartesPoly c₁ c₂ c₃ c₄ z₁ z₂ z₃ z₄ =
      4 * (c₁ * c₂ * z₁ * z₂ + c₁ * c₃ * z₁ * z₃ + c₂ * c₃ * z₂ * z₃) -
        (c₄ * z₄ - (c₁ * z₁ + c₂ * z₂ + c₃ * z₃)) ^ 2 := by
  rw [complexDescartesPoly_def]; ring

/-- Polar radius $\rho_3 = (q^2 + c_1^2) / (c_1 c_3 (c_1 + c_2))$ of the third circle center
$z_3 = x_3 + y_3 i$, where $q^2 = c_1 c_2 + c_1 c_3 + c_2 c_3$. -/
noncomputable def circlePolarRadius3 (c₁ c₂ c₃ : ℝ) : ℝ :=
  (c₁ * c₂ + c₁ * c₃ + c₂ * c₃ + c₁ ^ 2) / (c₁ * c₃ * (c₁ + c₂))

/-- Defining formula for `circlePolarRadius3`. -/
theorem circlePolarRadius3_def (c₁ c₂ c₃ : ℝ) :
    circlePolarRadius3 c₁ c₂ c₃ =
      (c₁ * c₂ + c₁ * c₃ + c₂ * c₃ + c₁ ^ 2) / (c₁ * c₃ * (c₁ + c₂)) := by rfl

/-- Simplification $\rho_3 = 1 / c_1 + 1 / c_3$ for nonzero $c_1, c_3, c_1 + c_2$. -/
theorem circlePolarRadius3_eq_add_inv {c₁ c₂ c₃ : ℝ} (hc₁ : c₁ ≠ 0) (hc₃ : c₃ ≠ 0)
    (h₁₂ : c₁ + c₂ ≠ 0) :
    circlePolarRadius3 c₁ c₂ c₃ = 1 / c₁ + 1 / c₃ := by
  rw [circlePolarRadius3_def]; field_simp; ring

/-- Polar angle $\varphi_3 = \arctan(2 q c_1 / (q^2 - c_1^2))$ of the third circle center $z_3$. -/
noncomputable def circlePolarAngle3 (c₁ c₂ c₃ : ℝ) : ℝ :=
  let q2 := c₁ * c₂ + c₁ * c₃ + c₂ * c₃
  Real.arctan (2 * Real.sqrt q2 * c₁ / (q2 - c₁ ^ 2))

/-- Defining formula for `circlePolarAngle3`. -/
theorem circlePolarAngle3_def (c₁ c₂ c₃ : ℝ) :
    circlePolarAngle3 c₁ c₂ c₃ =
      Real.arctan
        (2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) * c₁ /
          (c₁ * c₂ + c₁ * c₃ + c₂ * c₃ - c₁ ^ 2)) := by rfl

private theorem sq_lt_quad_sum {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (h₁₂ : c₁ ≤ c₂) (hc₃ : 0 < c₃) :
    c₁ ^ 2 < c₁ * c₂ + c₁ * c₃ + c₂ * c₃ := by
  nlinarith

/-- Cosine and sine of $\varphi_3$ when $0 < c_1$ and $c_1^2 < c_1 c_2 + c_1 c_3 + c_2 c_3$. -/
theorem cos_sin_circlePolarAngle3 {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁)
    (hq : c₁ ^ 2 < c₁ * c₂ + c₁ * c₃ + c₂ * c₃) :
    let q2 := c₁ * c₂ + c₁ * c₃ + c₂ * c₃
    Real.cos (circlePolarAngle3 c₁ c₂ c₃) = (q2 - c₁ ^ 2) / (q2 + c₁ ^ 2) ∧
      Real.sin (circlePolarAngle3 c₁ c₂ c₃) = 2 * Real.sqrt q2 * c₁ / (q2 + c₁ ^ 2) := by
  dsimp only
  set q2 := c₁ * c₂ + c₁ * c₃ + c₂ * c₃
  have hq2_pos : 0 < q2 := lt_of_le_of_lt (sq_nonneg c₁) hq
  have hsub_pos : 0 < q2 - c₁ ^ 2 := sub_pos.mpr hq
  have hadd_pos : 0 < q2 + c₁ ^ 2 := by positivity
  have hsq : Real.sqrt q2 ^ 2 = q2 := Real.sq_sqrt hq2_pos.le
  have hrad :
      Real.sqrt (1 + (2 * Real.sqrt q2 * c₁ / (q2 - c₁ ^ 2)) ^ 2) =
        (q2 + c₁ ^ 2) / (q2 - c₁ ^ 2) := by
    have hid :
        1 + (2 * Real.sqrt q2 * c₁ / (q2 - c₁ ^ 2)) ^ 2 =
          ((q2 + c₁ ^ 2) / (q2 - c₁ ^ 2)) ^ 2 := by
      field_simp
      linear_combination 4 * c₁ ^ 2 * hsq
    rw [hid, Real.sqrt_sq (by positivity)]
  change Real.cos (Real.arctan (2 * Real.sqrt q2 * c₁ / (q2 - c₁ ^ 2))) =
      (q2 - c₁ ^ 2) / (q2 + c₁ ^ 2) ∧
    Real.sin (Real.arctan (2 * Real.sqrt q2 * c₁ / (q2 - c₁ ^ 2))) =
      2 * Real.sqrt q2 * c₁ / (q2 + c₁ ^ 2)
  rw [Real.cos_arctan, Real.sin_arctan, hrad]
  constructor <;> field_simp

/-- Polar coordinate identities for $z_3 = x_3 + y_3 i$: squared modulus $x_3^2 + y_3^2 = \rho_3^2$,
slope ratio $y_3 / x_3 = 2 q c_1 / (q^2 - c_1^2)$, and Euler representation
$x_3 + y_3 i = \rho_3 e^{\varphi_3 i}$. -/
theorem circleCenter3_polar {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hq : c₁ ^ 2 < c₁ * c₂ + c₁ * c₃ + c₂ * c₃) :
    (circleCenter3 c₁ c₂ c₃).1 ^ 2 + (circleCenter3 c₁ c₂ c₃).2 ^ 2 =
        circlePolarRadius3 c₁ c₂ c₃ ^ 2 ∧
      (circleCenter3 c₁ c₂ c₃).2 / (circleCenter3 c₁ c₂ c₃).1 =
        2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) * c₁ /
          (c₁ * c₂ + c₁ * c₃ + c₂ * c₃ - c₁ ^ 2) ∧
      ((circleCenter3 c₁ c₂ c₃).1 : ℂ) + ((circleCenter3 c₁ c₂ c₃).2 : ℂ) * Complex.I =
        (circlePolarRadius3 c₁ c₂ c₃ : ℂ) *
          Complex.exp ((circlePolarAngle3 c₁ c₂ c₃ : ℂ) * Complex.I) := by
  have h₁₂ : c₁ + c₂ ≠ 0 := by positivity
  have hcs := cos_sin_circlePolarAngle3 hc₁ hq
  refine ⟨?_, ?_, ?_⟩
  · rw [circleCenter13_tangent hc₁ hc₂ hc₃,
      circlePolarRadius3_eq_add_inv hc₁.ne' hc₃.ne' h₁₂]
  · rw [circleCenter3_fst, circleCenter3_snd]
    have hsub : c₁ * c₂ + c₁ * c₃ + c₂ * c₃ - c₁ ^ 2 ≠ 0 := sub_ne_zero.mpr hq.ne'
    field_simp
  · rw [Complex.exp_mul_I]
    have hx :
        circlePolarRadius3 c₁ c₂ c₃ * Real.cos (circlePolarAngle3 c₁ c₂ c₃) =
          (circleCenter3 c₁ c₂ c₃).1 := by
      rw [circlePolarRadius3_def, hcs.1, circleCenter3_fst]
      have hadd : c₁ * c₂ + c₁ * c₃ + c₂ * c₃ + c₁ ^ 2 ≠ 0 := by positivity
      field_simp
    have hy :
        circlePolarRadius3 c₁ c₂ c₃ * Real.sin (circlePolarAngle3 c₁ c₂ c₃) =
          (circleCenter3 c₁ c₂ c₃).2 := by
      rw [circlePolarRadius3_def, hcs.2, circleCenter3_snd]
      have hadd : c₁ * c₂ + c₁ * c₃ + c₂ * c₃ + c₁ ^ 2 ≠ 0 := by positivity
      field_simp
    rw [← hx, ← hy]
    push_cast; ring

/-- Half-angle trigonometric evaluation for $\cos(\varphi_3 / 2)$ and $\sin(\varphi_3 / 2)$ via
$\arctan x = \arccos(1 / \sqrt{1 + x^2})$ and $\cos(\varphi / 2) = \sqrt{(1 + \cos \varphi) / 2}$:
$2 \sqrt{c_2 c_3 z_2 \rho_3} \cos(\varphi_3 / 2) = 2 q / c_1$ and
$2 \sqrt{c_2 c_3 z_2 \rho_3} \sin(\varphi_3 / 2) = 2$. -/
theorem half_angle_trig_terms {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hq : c₁ ^ 2 < c₁ * c₂ + c₁ * c₃ + c₂ * c₃) :
    let z₂ := (circleCenter2 c₁ c₂).1
    let ρ₃ := circlePolarRadius3 c₁ c₂ c₃
    let φ₃ := circlePolarAngle3 c₁ c₂ c₃
    let q := Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃)
    φ₃ = Real.arccos
        (Real.sqrt (1 + (2 * q * c₁ / (c₁ * c₂ + c₁ * c₃ + c₂ * c₃ - c₁ ^ 2)) ^ 2))⁻¹ ∧
      2 * Real.sqrt (c₂ * c₃ * z₂ * ρ₃) * Real.cos (φ₃ / 2) = 2 * q / c₁ ∧
      2 * Real.sqrt (c₂ * c₃ * z₂ * ρ₃) * Real.sin (φ₃ / 2) = 2 := by
  dsimp only
  set q2 := c₁ * c₂ + c₁ * c₃ + c₂ * c₃
  set q := Real.sqrt q2
  set φ₃ := circlePolarAngle3 c₁ c₂ c₃
  have hq2_pos : 0 < q2 := by positivity
  have hsub_pos : 0 < q2 - c₁ ^ 2 := sub_pos.mpr hq
  have harg_nn : 0 ≤ 2 * q * c₁ / (q2 - c₁ ^ 2) := by positivity
  have harccos : φ₃ = Real.arccos (Real.sqrt (1 + (2 * q * c₁ / (q2 - c₁ ^ 2)) ^ 2))⁻¹ :=
    Real.arctan_eq_arccos harg_nn
  have hφ_nn : 0 ≤ φ₃ := Real.arctan_nonneg.mpr harg_nn
  have hφ_lt : φ₃ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_nn : 0 ≤ Real.cos (φ₃ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsin_nn : 0 ≤ Real.sin (φ₃ / 2) := Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcs := (cos_sin_circlePolarAngle3 hc₁ hq).1
  have hsin_sq : Real.sin (φ₃ / 2) ^ 2 = c₁ ^ 2 / (q2 + c₁ ^ 2) := by
    have hhalf := Real.sin_sq_eq_half_sub (φ₃ / 2)
    rw [show 2 * (φ₃ / 2) = φ₃ by ring, hcs] at hhalf
    rw [hhalf]
    have hadd : q2 + c₁ ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hcos_sq : Real.cos (φ₃ / 2) ^ 2 = q ^ 2 / (q2 + c₁ ^ 2) := by
    rw [Real.cos_sq', hsin_sq, Real.sq_sqrt hq2_pos.le]
    have hadd : q2 + c₁ ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hsin_val : Real.sin (φ₃ / 2) = c₁ / Real.sqrt (q2 + c₁ ^ 2) := by
    rw [← Real.sqrt_sq hsin_nn, hsin_sq, Real.sqrt_div (by positivity), Real.sqrt_sq hc₁.le]
  have hcos_val : Real.cos (φ₃ / 2) = q / Real.sqrt (q2 + c₁ ^ 2) := by
    rw [← Real.sqrt_sq hcos_nn, hcos_sq, Real.sqrt_div (by positivity),
      Real.sqrt_sq (Real.sqrt_nonneg _)]
  have hrad_val :
      Real.sqrt (c₂ * c₃ * (circleCenter2 c₁ c₂).1 * circlePolarRadius3 c₁ c₂ c₃) =
        Real.sqrt (q2 + c₁ ^ 2) / c₁ := by
    have hid :
        c₂ * c₃ * (circleCenter2 c₁ c₂).1 * circlePolarRadius3 c₁ c₂ c₃ =
          (q2 + c₁ ^ 2) / c₁ ^ 2 := by
      rw [circleCenter2_fst, circlePolarRadius3_def]
      have h₁₂ : c₁ + c₂ ≠ 0 := by positivity
      field_simp; dsimp [q2]; ring
    rw [hid, Real.sqrt_div (by positivity), Real.sqrt_sq hc₁.le]
  have hadd_sqrt_ne : Real.sqrt (q2 + c₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨harccos, ?_, ?_⟩
  · rw [hrad_val, hcos_val]; field_simp
  · rw [hrad_val, hsin_val]; field_simp

/-- Cosine half-angle simplification $2 \sqrt{c_2 c_3 z_2 \rho_3} \cos(\varphi_3 / 2) = 2 q / c_1$
for $0 < c_1 \le c_2$ and $0 < c_3$. -/
theorem half_angle_cos_term {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (h₁₂ : c₁ ≤ c₂) (hc₃ : 0 < c₃) :
    2 * Real.sqrt (c₂ * c₃ * (circleCenter2 c₁ c₂).1 * circlePolarRadius3 c₁ c₂ c₃) *
        Real.cos (circlePolarAngle3 c₁ c₂ c₃ / 2) =
      2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / c₁ :=
  (half_angle_trig_terms hc₁ (lt_of_lt_of_le hc₁ h₁₂) hc₃ (sq_lt_quad_sum hc₁ h₁₂ hc₃)).2.1

/-- Sine half-angle simplification $2 \sqrt{c_2 c_3 z_2 \rho_3} \sin(\varphi_3 / 2) = 2$ for
$0 < c_1 \le c_2$ and $0 < c_3$. -/
theorem half_angle_sin_term {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (h₁₂ : c₁ ≤ c₂) (hc₃ : 0 < c₃) :
    2 * Real.sqrt (c₂ * c₃ * (circleCenter2 c₁ c₂).1 * circlePolarRadius3 c₁ c₂ c₃) *
        Real.sin (circlePolarAngle3 c₁ c₂ c₃ / 2) = 2 :=
  (half_angle_trig_terms hc₁ (lt_of_lt_of_le hc₁ h₁₂) hc₃ (sq_lt_quad_sum hc₁ h₁₂ hc₃)).2.2

/-- Cartesian center $M_{4,+} = (x_{4,+}, y_{4,+})$ of the inner touching circle with curvature
$c_{4,+}$. -/
noncomputable def circleCenter4Plus (c₁ c₂ c₃ : ℝ) : ℝ × ℝ :=
  (((c₁ + c₂) / c₁ + c₃ * (circleCenter3 c₁ c₂ c₃).1 +
      2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / c₁) / realFourthCurvPlus c₁ c₂ c₃,
    (c₃ * (circleCenter3 c₁ c₂ c₃).2 + 2) / realFourthCurvPlus c₁ c₂ c₃)

/-- Defining formula for `circleCenter4Plus`. -/
theorem circleCenter4Plus_def (c₁ c₂ c₃ : ℝ) :
    circleCenter4Plus c₁ c₂ c₃ =
      (((c₁ + c₂) / c₁ + c₃ * (circleCenter3 c₁ c₂ c₃).1 +
          2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / c₁) / realFourthCurvPlus c₁ c₂ c₃,
        (c₃ * (circleCenter3 c₁ c₂ c₃).2 + 2) / realFourthCurvPlus c₁ c₂ c₃) := by rfl

@[simp, grind =]
theorem circleCenter4Plus_fst (c₁ c₂ c₃ : ℝ) :
    (circleCenter4Plus c₁ c₂ c₃).1 =
      ((c₁ + c₂) / c₁ + c₃ * (circleCenter3 c₁ c₂ c₃).1 +
        2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / c₁) / realFourthCurvPlus c₁ c₂ c₃ := by rfl

@[simp, grind =]
theorem circleCenter4Plus_snd (c₁ c₂ c₃ : ℝ) :
    (circleCenter4Plus c₁ c₂ c₃).2 =
      (c₃ * (circleCenter3 c₁ c₂ c₃).2 + 2) / realFourthCurvPlus c₁ c₂ c₃ := by rfl

/-- Cartesian center $M_{4,-} = (x_{4,-}, y_{4,-})$ of the outer (or second) touching circle with
nonzero curvature $c_{4,-}$. -/
noncomputable def circleCenter4Minus (c₁ c₂ c₃ : ℝ) : ℝ × ℝ :=
  (((c₁ + c₂) / c₁ + c₃ * (circleCenter3 c₁ c₂ c₃).1 -
      2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / c₁) / realFourthCurvMinus c₁ c₂ c₃,
    (c₃ * (circleCenter3 c₁ c₂ c₃).2 - 2) / realFourthCurvMinus c₁ c₂ c₃)

/-- Defining formula for `circleCenter4Minus`. -/
theorem circleCenter4Minus_def (c₁ c₂ c₃ : ℝ) :
    circleCenter4Minus c₁ c₂ c₃ =
      (((c₁ + c₂) / c₁ + c₃ * (circleCenter3 c₁ c₂ c₃).1 -
          2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / c₁) / realFourthCurvMinus c₁ c₂ c₃,
        (c₃ * (circleCenter3 c₁ c₂ c₃).2 - 2) / realFourthCurvMinus c₁ c₂ c₃) := by rfl

@[simp, grind =]
theorem circleCenter4Minus_fst (c₁ c₂ c₃ : ℝ) :
    (circleCenter4Minus c₁ c₂ c₃).1 =
      ((c₁ + c₂) / c₁ + c₃ * (circleCenter3 c₁ c₂ c₃).1 -
        2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / c₁) / realFourthCurvMinus c₁ c₂ c₃ := by rfl

@[simp, grind =]
theorem circleCenter4Minus_snd (c₁ c₂ c₃ : ℝ) :
    (circleCenter4Minus c₁ c₂ c₃).2 =
      (c₃ * (circleCenter3 c₁ c₂ c₃).2 - 2) / realFourthCurvMinus c₁ c₂ c₃ := by rfl

/-- Trigonometric polar-form expressions for the coordinates of `circleCenter4Plus` when
$0 < c_1 \le c_2$ and $0 < c_3$. -/
theorem circleCenter4Plus_trig {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (h₁₂ : c₁ ≤ c₂) (hc₃ : 0 < c₃) :
    let z₂ := (circleCenter2 c₁ c₂).1
    let ρ₃ := circlePolarRadius3 c₁ c₂ c₃
    let φ₃ := circlePolarAngle3 c₁ c₂ c₃
    (circleCenter4Plus c₁ c₂ c₃).1 =
        (c₂ * z₂ + c₃ * (circleCenter3 c₁ c₂ c₃).1 +
          2 * Real.sqrt (c₂ * c₃ * z₂ * ρ₃) * Real.cos (φ₃ / 2)) /
            realFourthCurvPlus c₁ c₂ c₃ ∧
      (circleCenter4Plus c₁ c₂ c₃).2 =
        (c₃ * (circleCenter3 c₁ c₂ c₃).2 +
          2 * Real.sqrt (c₂ * c₃ * z₂ * ρ₃) * Real.sin (φ₃ / 2)) /
            realFourthCurvPlus c₁ c₂ c₃ := by
  dsimp only
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ h₁₂
  have hz₂ : c₂ * (circleCenter2 c₁ c₂).1 = (c₁ + c₂) / c₁ := by
    rw [circleCenter2_fst]; field_simp; ring
  rw [circleCenter4Plus_fst, circleCenter4Plus_snd, half_angle_cos_term hc₁ h₁₂ hc₃,
    half_angle_sin_term hc₁ h₁₂ hc₃, hz₂]
  exact ⟨rfl, rfl⟩

/-- Trigonometric polar-form expressions for the coordinates of `circleCenter4Minus` when
$0 < c_1 \le c_2$ and $0 < c_3$. -/
theorem circleCenter4Minus_trig {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (h₁₂ : c₁ ≤ c₂) (hc₃ : 0 < c₃) :
    let z₂ := (circleCenter2 c₁ c₂).1
    let ρ₃ := circlePolarRadius3 c₁ c₂ c₃
    let φ₃ := circlePolarAngle3 c₁ c₂ c₃
    (circleCenter4Minus c₁ c₂ c₃).1 =
        (c₂ * z₂ + c₃ * (circleCenter3 c₁ c₂ c₃).1 -
          2 * Real.sqrt (c₂ * c₃ * z₂ * ρ₃) * Real.cos (φ₃ / 2)) /
            realFourthCurvMinus c₁ c₂ c₃ ∧
      (circleCenter4Minus c₁ c₂ c₃).2 =
        (c₃ * (circleCenter3 c₁ c₂ c₃).2 -
          2 * Real.sqrt (c₂ * c₃ * z₂ * ρ₃) * Real.sin (φ₃ / 2)) /
            realFourthCurvMinus c₁ c₂ c₃ := by
  dsimp only
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ h₁₂
  have hz₂ : c₂ * (circleCenter2 c₁ c₂).1 = (c₁ + c₂) / c₁ := by
    rw [circleCenter2_fst]; field_simp; ring
  rw [circleCenter4Minus_fst, circleCenter4Minus_snd, half_angle_cos_term hc₁ h₁₂ hc₃,
    half_angle_sin_term hc₁ h₁₂ hc₃, hz₂]
  exact ⟨rfl, rfl⟩

private theorem complex_sq_root_z2_z3 {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃) :
    let q := Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃)
    let z₂ : ℂ := ((circleCenter2 c₁ c₂).1 : ℂ)
    let z₃ : ℂ :=
      ((circleCenter3 c₁ c₂ c₃).1 : ℂ) + ((circleCenter3 c₁ c₂ c₃).2 : ℂ) * Complex.I
    (2 * ((q / c₁ : ℝ) + Complex.I)) ^ 2 = 4 * (c₂ : ℂ) * c₃ * z₂ * z₃ := by
  dsimp only
  set q := Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃)
  have hq : q ^ 2 = c₁ * c₂ + c₁ * c₃ + c₂ * c₃ := Real.sq_sqrt (by positivity)
  have h₁₂ : c₁ + c₂ ≠ 0 := by positivity
  have hre :
      ((q / c₁) ^ 2 - 1 : ℝ) =
        c₂ * c₃ * (circleCenter2 c₁ c₂).1 * (circleCenter3 c₁ c₂ c₃).1 := by
    rw [circleCenter2_fst, circleCenter3_fst, div_pow, hq]; field_simp; ring
  have him :
      (2 * (q / c₁) : ℝ) =
        c₂ * c₃ * (circleCenter2 c₁ c₂).1 * (circleCenter3 c₁ c₂ c₃).2 := by
    rw [circleCenter2_fst, circleCenter3_snd]; dsimp [q]; field_simp; ring
  calc
    (2 * (((q / c₁ : ℝ) : ℂ) + Complex.I)) ^ 2
      = 4 * ((((q / c₁ : ℝ) : ℂ) ^ 2 + Complex.I ^ 2) +
          2 * ((q / c₁ : ℝ) : ℂ) * Complex.I) := by ring
    _ = 4 * ((((q / c₁) ^ 2 - 1 : ℝ) : ℂ) +
          ((2 * (q / c₁) : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.I_sq]; push_cast; ring
    _ = 4 * (c₂ : ℂ) * c₃ * ((circleCenter2 c₁ c₂).1 : ℂ) *
          (((circleCenter3 c₁ c₂ c₃).1 : ℂ) + ((circleCenter3 c₁ c₂ c₃).2 : ℂ) * Complex.I) := by
        rw [hre, him]; push_cast; ring

/-- `circleCenter4Plus` satisfies the complex four-circle Descartes equation for any positive
curvatures $c_1, c_2, c_3 > 0$. -/
theorem complexDescartesPoly_circleCenter4Plus {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃) :
    complexDescartesPoly (c₁ : ℂ) (c₂ : ℂ) (c₃ : ℂ) (realFourthCurvPlus c₁ c₂ c₃ : ℂ)
      0 ((circleCenter2 c₁ c₂).1 : ℂ)
      (((circleCenter3 c₁ c₂ c₃).1 : ℂ) + ((circleCenter3 c₁ c₂ c₃).2 : ℂ) * Complex.I)
      (((circleCenter4Plus c₁ c₂ c₃).1 : ℂ) +
        ((circleCenter4Plus c₁ c₂ c₃).2 : ℂ) * Complex.I) = 0 := by
  have hc4_pos : 0 < realFourthCurvPlus c₁ c₂ c₃ := by rw [realFourthCurvPlus_def]; positivity
  have hc4_ne : (realFourthCurvPlus c₁ c₂ c₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc4_pos.ne'
  have hz₂ : c₂ * (circleCenter2 c₁ c₂).1 = (c₁ + c₂) / c₁ := by
    rw [circleCenter2_fst]; field_simp; ring
  rw [complexDescartesPoly_eq_sub_sq]
  have hdiff :
      (realFourthCurvPlus c₁ c₂ c₃ : ℂ) *
          (((circleCenter4Plus c₁ c₂ c₃).1 : ℂ) +
            ((circleCenter4Plus c₁ c₂ c₃).2 : ℂ) * Complex.I) -
        ((c₁ : ℂ) * 0 + (c₂ : ℂ) * ((circleCenter2 c₁ c₂).1 : ℂ) +
          (c₃ : ℂ) * (((circleCenter3 c₁ c₂ c₃).1 : ℂ) +
            ((circleCenter3 c₁ c₂ c₃).2 : ℂ) * Complex.I)) =
        2 * (((Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / c₁ : ℝ) : ℂ) + Complex.I) := by
    rw [circleCenter4Plus_fst, circleCenter4Plus_snd, ← hz₂]
    push_cast; field_simp [hc4_ne]; ring
  rw [hdiff, complex_sq_root_z2_z3 hc₁ hc₂ hc₃]; ring

/-- `circleCenter4Minus` satisfies the complex four-circle Descartes equation whenever
$c_1, c_2, c_3 > 0$ and $c_{4,-} \ne 0$. -/
theorem complexDescartesPoly_circleCenter4Minus {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃) (hc₄ : realFourthCurvMinus c₁ c₂ c₃ ≠ 0) :
    complexDescartesPoly (c₁ : ℂ) (c₂ : ℂ) (c₃ : ℂ) (realFourthCurvMinus c₁ c₂ c₃ : ℂ)
      0 ((circleCenter2 c₁ c₂).1 : ℂ)
      (((circleCenter3 c₁ c₂ c₃).1 : ℂ) + ((circleCenter3 c₁ c₂ c₃).2 : ℂ) * Complex.I)
      (((circleCenter4Minus c₁ c₂ c₃).1 : ℂ) +
        ((circleCenter4Minus c₁ c₂ c₃).2 : ℂ) * Complex.I) = 0 := by
  have hc4_ne : (realFourthCurvMinus c₁ c₂ c₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₄
  have hz₂ : c₂ * (circleCenter2 c₁ c₂).1 = (c₁ + c₂) / c₁ := by
    rw [circleCenter2_fst]; field_simp; ring
  rw [complexDescartesPoly_eq_sub_sq]
  have hdiff :
      (realFourthCurvMinus c₁ c₂ c₃ : ℂ) *
          (((circleCenter4Minus c₁ c₂ c₃).1 : ℂ) +
            ((circleCenter4Minus c₁ c₂ c₃).2 : ℂ) * Complex.I) -
        ((c₁ : ℂ) * 0 + (c₂ : ℂ) * ((circleCenter2 c₁ c₂).1 : ℂ) +
          (c₃ : ℂ) * (((circleCenter3 c₁ c₂ c₃).1 : ℂ) +
            ((circleCenter3 c₁ c₂ c₃).2 : ℂ) * Complex.I)) =
        -(2 * (((Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / c₁ : ℝ) : ℂ) + Complex.I)) := by
    rw [circleCenter4Minus_fst, circleCenter4Minus_snd, ← hz₂]
    push_cast; field_simp [hc4_ne]; ring
  rw [hdiff, neg_sq, complex_sq_root_z2_z3 hc₁ hc₂ hc₃]; ring

private theorem center4_sign_tangent {c₁ c₂ c₃ ε : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃) (hε : ε ^ 2 = 1)
    (hc₄ : c₁ + c₂ + c₃ + 2 * ε * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) ≠ 0) :
    let q := Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃)
    let c₄ := c₁ + c₂ + c₃ + 2 * ε * q
    let x₄ := ((c₁ + c₂) / c₁ + c₃ * (circleCenter3 c₁ c₂ c₃).1 + 2 * ε * q / c₁) / c₄
    let y₄ := (c₃ * (circleCenter3 c₁ c₂ c₃).2 + 2 * ε) / c₄
    (x₄ ^ 2 + y₄ ^ 2 = (1 / c₁ + 1 / c₄) ^ 2) ∧
      ((x₄ - (circleCenter2 c₁ c₂).1) ^ 2 + y₄ ^ 2 = (1 / c₂ + 1 / c₄) ^ 2) ∧
      ((x₄ - (circleCenter3 c₁ c₂ c₃).1) ^ 2 + (y₄ - (circleCenter3 c₁ c₂ c₃).2) ^ 2 =
        (1 / c₃ + 1 / c₄) ^ 2) := by
  dsimp only
  set q := Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃)
  have hq : q ^ 2 = c₁ * c₂ + c₁ * c₃ + c₂ * c₃ := Real.sq_sqrt (by positivity)
  have h₁₂ : c₁ + c₂ ≠ 0 := by positivity
  set c₄ := c₁ + c₂ + c₃ + 2 * ε * q
  set u := q + ε * (c₁ + c₂)
  set d₃ := (c₁ + c₂) * c₃
  set d := (c₁ + c₂) * c₄
  have hd₃_ne : d₃ ≠ 0 := by positivity
  have hd_ne : d ≠ 0 := mul_ne_zero h₁₂ hc₄
  have hd₃ : d₃ = q ^ 2 - c₁ * c₂ := by dsimp [d₃]; linear_combination -hq
  have hd : d = u ^ 2 - c₁ * c₂ := by
    dsimp [d, c₄, u]; linear_combination -hq - (c₁ + c₂) ^ 2 * hε
  have hx₃ : (circleCenter3 c₁ c₂ c₃).1 = (q ^ 2 - c₁ ^ 2) / (c₁ * d₃) := by
    rw [circleCenter3_fst, ← hq]; dsimp [d₃]; ring
  have hy₃ : (circleCenter3 c₁ c₂ c₃).2 = 2 * q / d₃ := by
    rw [circleCenter3_snd]
  have hx₄ :
      ((c₁ + c₂) / c₁ + c₃ * (circleCenter3 c₁ c₂ c₃).1 + 2 * ε * q / c₁) / c₄ =
        (u ^ 2 - c₁ ^ 2) / (c₁ * d) := by
    rw [hx₃]; dsimp [d, d₃, u]; field_simp
    linear_combination -(c₁ + c₂) ^ 2 * hε
  have hy₄ : (c₃ * (circleCenter3 c₁ c₂ c₃).2 + 2 * ε) / c₄ = 2 * u / d := by
    rw [hy₃]; dsimp [d, d₃, u]; field_simp
  have hc₃_inv : 1 / c₃ = (c₁ + c₂) / d₃ := by dsimp [d₃]; field_simp
  have hc₄_inv : 1 / c₄ = (c₁ + c₂) / d := by dsimp [d]; field_simp
  rw [hx₄, hy₄]
  refine ⟨?_, ?_, ?_⟩
  · have hr1 : 1 / c₁ + 1 / c₄ = (u ^ 2 + c₁ ^ 2) / (c₁ * d) := by
      rw [hc₄_inv]; field_simp; rw [hd]; ring
    rw [hr1]; field_simp; ring
  · have hl2 : (u ^ 2 - c₁ ^ 2) / (c₁ * d) - (circleCenter2 c₁ c₂).1 =
        -(u ^ 2 - c₂ ^ 2) / (c₂ * d) := by
      rw [circleCenter2_fst]; field_simp; rw [hd]; ring
    have hr2 : 1 / c₂ + 1 / c₄ = (u ^ 2 + c₂ ^ 2) / (c₂ * d) := by
      rw [hc₄_inv]; field_simp; rw [hd]; ring
    rw [hl2, hr2]; field_simp; ring
  · have hu_sub : u - q = ε * (c₁ + c₂) := by dsimp [u]; ring
    have hu_sq : (u - q) ^ 2 = (c₁ + c₂) ^ 2 := by rw [hu_sub, mul_pow, hε, one_mul]
    have hdiff_sq : (c₁ - c₂) ^ 2 = (u - q) ^ 2 - 4 * c₁ * c₂ := by rw [hu_sq]; ring
    have hl3x : (u ^ 2 - c₁ ^ 2) / (c₁ * d) - (circleCenter3 c₁ c₂ c₃).1 =
        (c₁ - c₂) * (u - q) * (u + q) / (d * d₃) := by
      rw [hx₃]; field_simp; rw [hd, hd₃]; ring
    have hl3y : 2 * u / d - (circleCenter3 c₁ c₂ c₃).2 =
        -2 * (u - q) * (u * q + c₁ * c₂) / (d * d₃) := by
      rw [hy₃]; field_simp; rw [hd, hd₃]; ring
    have hr3 : 1 / c₃ + 1 / c₄ = (c₁ + c₂) * (u ^ 2 + q ^ 2 - 2 * c₁ * c₂) / (d * d₃) := by
      rw [hc₃_inv, hc₄_inv]; field_simp; rw [hd, hd₃]; ring
    rw [hl3x, hl3y, hr3, div_pow, div_pow, div_pow, ← add_div]
    congr 1
    calc
      ((c₁ - c₂) * (u - q) * (u + q)) ^ 2 + (-2 * (u - q) * (u * q + c₁ * c₂)) ^ 2
        = (c₁ - c₂) ^ 2 * (u - q) ^ 2 * (u + q) ^ 2 +
            4 * (u - q) ^ 2 * (u * q + c₁ * c₂) ^ 2 := by ring
      _ = ((u - q) ^ 2 - 4 * c₁ * c₂) * (u - q) ^ 2 * (u + q) ^ 2 +
            4 * (u - q) ^ 2 * (u * q + c₁ * c₂) ^ 2 := by rw [hdiff_sq]
      _ = (u - q) ^ 2 * (u ^ 2 + q ^ 2 - 2 * c₁ * c₂) ^ 2 := by ring
      _ = (c₁ + c₂) ^ 2 * (u ^ 2 + q ^ 2 - 2 * c₁ * c₂) ^ 2 := by rw [hu_sq]
      _ = ((c₁ + c₂) * (u ^ 2 + q ^ 2 - 2 * c₁ * c₂)) ^ 2 := by ring

/-- Euclidean tangency of `circleCenter4Plus` to all three given circles of curvatures
$c_1, c_2, c_3 > 0$. -/
theorem circleCenter4Plus_tangent {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    let m4 := circleCenter4Plus c₁ c₂ c₃
    let c4 := realFourthCurvPlus c₁ c₂ c₃
    (m4.1 - circleCenter1.1) ^ 2 + (m4.2 - circleCenter1.2) ^ 2 = (1 / c₁ + 1 / c4) ^ 2 ∧
      (m4.1 - (circleCenter2 c₁ c₂).1) ^ 2 + (m4.2 - (circleCenter2 c₁ c₂).2) ^ 2 =
        (1 / c₂ + 1 / c4) ^ 2 ∧
      (m4.1 - (circleCenter3 c₁ c₂ c₃).1) ^ 2 + (m4.2 - (circleCenter3 c₁ c₂ c₃).2) ^ 2 =
        (1 / c₃ + 1 / c4) ^ 2 := by
  dsimp only
  have hc4_pos : 0 < realFourthCurvPlus c₁ c₂ c₃ := by rw [realFourthCurvPlus_def]; positivity
  have h := center4_sign_tangent hc₁ hc₂ hc₃ (ε := 1) (by norm_num)
    (by simpa [realFourthCurvPlus_def] using hc4_pos.ne')
  simpa [circleCenter4Plus_fst, circleCenter4Plus_snd, realFourthCurvPlus_def] using h

/-- Euclidean tangency of `circleCenter4Minus` to all three given circles whenever
$c_1, c_2, c_3 > 0$ and $c_{4,-} \ne 0$. -/
theorem circleCenter4Minus_tangent {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hc₄ : realFourthCurvMinus c₁ c₂ c₃ ≠ 0) :
    let m4 := circleCenter4Minus c₁ c₂ c₃
    let c4 := realFourthCurvMinus c₁ c₂ c₃
    (m4.1 - circleCenter1.1) ^ 2 + (m4.2 - circleCenter1.2) ^ 2 = (1 / c₁ + 1 / c4) ^ 2 ∧
      (m4.1 - (circleCenter2 c₁ c₂).1) ^ 2 + (m4.2 - (circleCenter2 c₁ c₂).2) ^ 2 =
        (1 / c₂ + 1 / c4) ^ 2 ∧
      (m4.1 - (circleCenter3 c₁ c₂ c₃).1) ^ 2 + (m4.2 - (circleCenter3 c₁ c₂ c₃).2) ^ 2 =
        (1 / c₃ + 1 / c4) ^ 2 := by
  dsimp only
  have h := center4_sign_tangent hc₁ hc₂ hc₃ (ε := -1) (by norm_num)
    (by
      rw [realFourthCurvMinus_def] at hc₄
      convert hc₄ using 1; ring)
  dsimp only at h
  convert h using 3 <;>
    simp only [circleCenter1_fst, circleCenter1_snd, circleCenter2_snd, circleCenter4Minus_fst,
      circleCenter4Minus_snd, realFourthCurvMinus_def, sub_zero] <;> ring_nf

/-- Concrete fourth- and fifth-circle center evaluation for $[2, 3, 6]$:
$q = 6$, $M_3 = (8 / 15, 2 / 5)$, $c_{4,-} = -1$, $c_{4,+} = 23$,
$M_{4,+} = (117 / 230, 22 / 115)$, and $M_{4,-} = (3 / 10, -2 / 5)$. -/
theorem circleCenter4_2_3_6 :
    Real.sqrt (2 * 3 + 2 * 6 + 3 * 6 : ℝ) = 6 ∧
      circleCenter3 2 3 6 = (8 / 15, 2 / 5) ∧
      realFourthCurvMinus 2 3 6 = -1 ∧
      realFourthCurvPlus 2 3 6 = 23 ∧
      circleCenter4Plus 2 3 6 = (117 / 230, 22 / 115) ∧
      circleCenter4Minus 2 3 6 = (3 / 10, -2 / 5) := by
  have hq : Real.sqrt (2 * 3 + 2 * 6 + 3 * 6 : ℝ) = 6 := by
    rw [show (2 * 3 + 2 * 6 + 3 * 6 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hm3 : circleCenter3 2 3 6 = (8 / 15, 2 / 5) := by
    ext <;> [rw [circleCenter3_fst]; rw [circleCenter3_snd, hq]] <;> norm_num
  have hc4m : realFourthCurvMinus 2 3 6 = -1 := by
    rw [realFourthCurvMinus_def, hq]; norm_num
  have hc4p : realFourthCurvPlus 2 3 6 = 23 := by
    rw [realFourthCurvPlus_def, hq]; norm_num
  refine ⟨hq, hm3, hc4m, hc4p, ?_, ?_⟩
  · ext <;> [rw [circleCenter4Plus_fst, hm3, hc4p, hq];
      rw [circleCenter4Plus_snd, hm3, hc4p]] <;> norm_num
  · ext <;> [rw [circleCenter4Minus_fst, hm3, hc4m, hq];
      rw [circleCenter4Minus_snd, hm3, hc4m]] <;> norm_num

/-- Concrete fourth- and fifth-circle evaluation for $[8, 9, 17]$:
$q = 19$, $M_3 = (297 / 2312, 38 / 289)$, $c_{4,-} = -4$, $c_{4,+} = 72$,
$M_{4,+} = (77 / 612, 1 / 17)$, and $M_{4,-} = (15 / 136, -1 / 17)$. -/
theorem circleCenter4_8_9_17 :
    Real.sqrt (8 * 9 + 8 * 17 + 9 * 17 : ℝ) = 19 ∧
      circleCenter3 8 9 17 = (297 / 2312, 38 / 289) ∧
      realFourthCurvMinus 8 9 17 = -4 ∧
      realFourthCurvPlus 8 9 17 = 72 ∧
      circleCenter4Plus 8 9 17 = (77 / 612, 1 / 17) ∧
      circleCenter4Minus 8 9 17 = (15 / 136, -1 / 17) := by
  have hq : Real.sqrt (8 * 9 + 8 * 17 + 9 * 17 : ℝ) = 19 := by
    rw [show (8 * 9 + 8 * 17 + 9 * 17 : ℝ) = 19 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hm3 : circleCenter3 8 9 17 = (297 / 2312, 38 / 289) := by
    ext <;> [rw [circleCenter3_fst]; rw [circleCenter3_snd, hq]] <;> norm_num
  have hc4m : realFourthCurvMinus 8 9 17 = -4 := by
    rw [realFourthCurvMinus_def, hq]; norm_num
  have hc4p : realFourthCurvPlus 8 9 17 = 72 := by
    rw [realFourthCurvPlus_def, hq]; norm_num
  refine ⟨hq, hm3, hc4m, hc4p, ?_, ?_⟩
  · ext <;> [rw [circleCenter4Plus_fst, hm3, hc4p, hq];
      rw [circleCenter4Plus_snd, hm3, hc4p]] <;> norm_num
  · ext <;> [rw [circleCenter4Minus_fst, hm3, hc4m, hq];
      rw [circleCenter4Minus_snd, hm3, hc4m]] <;> norm_num

end Papers.arxiv_2503_08631

end
