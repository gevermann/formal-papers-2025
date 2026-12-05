module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Dembny, Mikołaj Sierżęga,
   "Geometric aspects of the Harnack Inequality for a nonlocal heat equation", arXiv:2506.08187,
   https://arxiv.org/abs/2506.08187. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GromovHyperbolicDomains.HyperbolicModels
public import PaperLib.Probability.JumpDirichletHeatKernel.CauchySubordination
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Two-Dimensional Poincaré Half-Plane Semicircle and Chord-Ratio Identity

Formalization of Section 2.1 (Theorem 2.1) of Mateusz Dembny and Mikołaj Sierżęga,
*Geometric aspects of the Harnack Inequality for a nonlocal heat equation*, `arXiv:2506.08187v1`.

Given two points $A = (x_1, t_1)$ and $B = (x_2, t_2)$ in the upper half-plane
$\mathbb{R} \times (0, \infty)$ with $x_1 \neq x_2$, there is a unique semicircle centered at
$(\alpha, 0)$ on the horizontal axis $t = 0$ passing through $A$ and $B$, intersecting $t = 0$ at
$x_* = \alpha - r$ and $x^* = \alpha + r$. The cross-ratio of the four Euclidean chords
$d_{20} d_{13} / (d_{10} d_{23})$ (whose logarithm magnitude gives the hyperbolic arc length in
the Poincaré half-plane `UpperHalfPlane` and `Metric.PoincareHalfSpace ℝ`) equals the square root
of the corresponding cross-ratio of one-dimensional Cauchy–Poisson heat kernels
`ProbabilityTheory.cauchyPoissonHeatKernel`. When $x_1 = x_2$, the Poincaré geodesic is the
vertical ray with hyperbolic distance $|\log(t_2 / t_1)|$.

## Main declarations

* `Papers.arxiv_2506_08187.semicircleCenter2D`,
  `Papers.arxiv_2506_08187.semicircleRadius2D`,
  `Papers.arxiv_2506_08187.semicircleLeftEndpoint2D`,
  `Papers.arxiv_2506_08187.semicircleRightEndpoint2D`: horizontal center, radius, and $t = 0$
  boundary intersections $x_*, x^*$ of the semicircle through $(x_1, t_1)$ and $(x_2, t_2)$.
* `Papers.arxiv_2506_08187.chordLength2D`,
  `Papers.arxiv_2506_08187.poincareHalfPlaneCrossRatio`,
  `Papers.arxiv_2506_08187.poincareHalfPlaneArcDist`: Euclidean chord lengths and Poincaré
  half-plane hyperbolic arc-length distance.
* `Papers.arxiv_2506_08187.mem_semicircle2D_left`,
  `Papers.arxiv_2506_08187.mem_semicircle2D_right`,
  `Papers.arxiv_2506_08187.semicircleCenter2D_unique`,
  `Papers.arxiv_2506_08187.no_semicircle2D_of_eq_x_ne_t`,
  `Papers.arxiv_2506_08187.semicircle_horizontal_axis_intersections`: geometric incidence,
  uniqueness, vertical-ray counterexample, and boundary-intersection characterization.
* `Papers.arxiv_2506_08187.poincareHalfPlaneArcDist_eq_upperHalfPlane_dist`,
  `Papers.arxiv_2506_08187.poincareHalfPlaneArcDist_eq_poincareHalfSpace_dist`,
  `Papers.arxiv_2506_08187.verticalRayHyperbolicDist_eq_upperHalfPlane_dist`: identification of
  `poincareHalfPlaneArcDist` (and the vertical-ray formula for $x_1 = x_2$) with the hyperbolic
  metric on `UpperHalfPlane` and `Metric.PoincareHalfSpace ℝ`.
* `Papers.arxiv_2506_08187.twoDim_semicircle_chord_ratio_eq_kernel_rpow`,
  `Papers.arxiv_2506_08187.twoDim_semicircle_chord_ratio_eq_kernel_rpow_of_swap`: Theorem 2.1
  relating the chord ratio $d_{20} d_{13} / (d_{10} d_{23})$ to the one-dimensional fractional heat
  kernel (and its endpoint-swap invariance).

## Source correspondence

* `main.tex` (`arXiv:2506.08187v1`, Section 2.1):
  - Poincaré half-plane arc-length formula (lines 210–211) and vertical-ray boundary case —
    `poincareHalfPlaneArcDist_eq_upperHalfPlane_dist`,
    `poincareHalfPlaneArcDist_eq_poincareHalfSpace_dist`,
    `verticalRayHyperbolicDist_eq_upperHalfPlane_dist`.
  - Theorem 2.1 (lines 215–324) — `mem_semicircle2D_left`, `mem_semicircle2D_right`,
    `semicircleCenter2D_unique`, `no_semicircle2D_of_eq_x_ne_t`,
    `semicircle_horizontal_axis_intersections`, `twoDim_semicircle_chord_ratio_eq_kernel_rpow`,
    `twoDim_semicircle_chord_ratio_eq_kernel_rpow_of_swap`.

## Formalization notes

* In Theorem 2.1 (lines 215–225), existence of a semicircle centered on $t = 0$ through
  $A(x_1, t_1)$ and $B(x_2, t_2)$ requires $x_1 \neq x_2$; when $x_1 = x_2$ and $t_1 \neq t_2$,
  $(x_1 - \alpha)^2 + t_1^2 = (x_1 - \alpha)^2 + t_2^2$ has no solution (formalized in
  `no_semicircle2D_of_eq_x_ne_t`, and the Poincaré geodesic is a vertical ray with hyperbolic
  distance $|\log(t_2 / t_1)|$).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_08187

open ProbabilityTheory
open scoped Real

/-! ### Semicircle parameters and chords in the Poincaré half-plane -/

/-- Horizontal coordinate $\alpha = (x_1^2 + t_1^2 - x_2^2 - t_2^2) / (2(x_1 - x_2))$ of the center
$(\alpha, 0)$ of the circle passing through $A(x_1, t_1)$ and $B(x_2, t_2)$. -/
def semicircleCenter2D (x₁ t₁ x₂ t₂ : ℝ) : ℝ :=
  (x₁ ^ 2 + t₁ ^ 2 - x₂ ^ 2 - t₂ ^ 2) / (2 * (x₁ - x₂))

/-- Radius $r = \sqrt{(x_1 - \alpha)^2 + t_1^2}$ of the semicircle centered on $t = 0$ passing
through $A(x_1, t_1)$ and $B(x_2, t_2)$. -/
def semicircleRadius2D (x₁ t₁ x₂ t₂ : ℝ) : ℝ :=
  Real.sqrt ((x₁ - semicircleCenter2D x₁ t₁ x₂ t₂) ^ 2 + t₁ ^ 2)

/-- Left intersection point $x_* = \alpha - r$ of the semicircle with the line $t = 0$. -/
def semicircleLeftEndpoint2D (x₁ t₁ x₂ t₂ : ℝ) : ℝ :=
  semicircleCenter2D x₁ t₁ x₂ t₂ - semicircleRadius2D x₁ t₁ x₂ t₂

/-- Right intersection point $x^* = \alpha + r$ of the semicircle with the line $t = 0$. -/
def semicircleRightEndpoint2D (x₁ t₁ x₂ t₂ : ℝ) : ℝ :=
  semicircleCenter2D x₁ t₁ x₂ t₂ + semicircleRadius2D x₁ t₁ x₂ t₂

/-- Euclidean chord length $\sqrt{t^2 + (x - y)^2}$ between $(x, t)$ and $(y, 0)$. -/
def chordLength2D (x t y : ℝ) : ℝ :=
  Real.sqrt (t ^ 2 + (x - y) ^ 2)

/-- Cross-ratio $(d_{20} d_{13}) / (d_{10} d_{23})$ of the four chords connecting $A(x_1, t_1)$ and
$B(x_2, t_2)$ to the boundary endpoints $(x_*, 0)$ and $(x^*, 0)$. -/
def poincareHalfPlaneCrossRatio (x₁ t₁ x₂ t₂ : ℝ) : ℝ :=
  (chordLength2D x₂ t₂ (semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) *
      chordLength2D x₁ t₁ (semicircleRightEndpoint2D x₁ t₁ x₂ t₂)) /
    (chordLength2D x₁ t₁ (semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) *
      chordLength2D x₂ t₂ (semicircleRightEndpoint2D x₁ t₁ x₂ t₂))

/-- Hyperbolic arc-length distance $|\log((d_{20} d_{13}) / (d_{10} d_{23}))|$ between
$A(x_1, t_1)$ and $B(x_2, t_2)$ in the Poincaré half-plane $\mathbb{R} \times (0, \infty)$. -/
def poincareHalfPlaneArcDist (x₁ t₁ x₂ t₂ : ℝ) : ℝ :=
  |Real.log (poincareHalfPlaneCrossRatio x₁ t₁ x₂ t₂)|

@[simp]
theorem semicircleCenter2D_def (x₁ t₁ x₂ t₂ : ℝ) :
    semicircleCenter2D x₁ t₁ x₂ t₂ =
      (x₁ ^ 2 + t₁ ^ 2 - x₂ ^ 2 - t₂ ^ 2) / (2 * (x₁ - x₂)) := rfl

@[simp]
theorem semicircleRadius2D_def (x₁ t₁ x₂ t₂ : ℝ) :
    semicircleRadius2D x₁ t₁ x₂ t₂ =
      Real.sqrt ((x₁ - semicircleCenter2D x₁ t₁ x₂ t₂) ^ 2 + t₁ ^ 2) := rfl

@[simp]
theorem semicircleLeftEndpoint2D_def (x₁ t₁ x₂ t₂ : ℝ) :
    semicircleLeftEndpoint2D x₁ t₁ x₂ t₂ =
      semicircleCenter2D x₁ t₁ x₂ t₂ - semicircleRadius2D x₁ t₁ x₂ t₂ := rfl

@[simp]
theorem semicircleRightEndpoint2D_def (x₁ t₁ x₂ t₂ : ℝ) :
    semicircleRightEndpoint2D x₁ t₁ x₂ t₂ =
      semicircleCenter2D x₁ t₁ x₂ t₂ + semicircleRadius2D x₁ t₁ x₂ t₂ := rfl

@[simp]
theorem chordLength2D_def (x t y : ℝ) :
    chordLength2D x t y = Real.sqrt (t ^ 2 + (x - y) ^ 2) := rfl

/-- When $t_1 > 0$, the semicircle radius $r$ is strictly positive. -/
theorem semicircleRadius2D_pos {x₁ t₁ x₂ t₂ : ℝ} (ht₁ : 0 < t₁) :
    0 < semicircleRadius2D x₁ t₁ x₂ t₂ :=
  Real.sqrt_pos.mpr (by positivity)

/-- Square of the semicircle radius: $r^2 = (x_1 - \alpha)^2 + t_1^2$. -/
theorem semicircleRadius2D_sq (x₁ t₁ x₂ t₂ : ℝ) :
    semicircleRadius2D x₁ t₁ x₂ t₂ ^ 2 =
      (x₁ - semicircleCenter2D x₁ t₁ x₂ t₂) ^ 2 + t₁ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Point $A(x_1, t_1)$ lies on the circle $(x - \alpha)^2 + t^2 = r^2$. -/
theorem mem_semicircle2D_left (x₁ t₁ x₂ t₂ : ℝ) :
    (x₁ - semicircleCenter2D x₁ t₁ x₂ t₂) ^ 2 + t₁ ^ 2 =
      semicircleRadius2D x₁ t₁ x₂ t₂ ^ 2 :=
  (semicircleRadius2D_sq x₁ t₁ x₂ t₂).symm

/-- Whenever $x_1 \neq x_2$, point $B(x_2, t_2)$ also lies on the circle
$(x - \alpha)^2 + t^2 = r^2$. -/
theorem mem_semicircle2D_right {x₁ t₁ x₂ t₂ : ℝ} (hx : x₁ ≠ x₂) :
    (x₂ - semicircleCenter2D x₁ t₁ x₂ t₂) ^ 2 + t₂ ^ 2 =
      semicircleRadius2D x₁ t₁ x₂ t₂ ^ 2 := by
  have hne : 2 * (x₁ - x₂) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx)
  rw [semicircleRadius2D_sq, semicircleCenter2D_def]
  field_simp [hne]
  ring

/-- Uniqueness of the horizontal center $\alpha$ and squared radius $r^2$ of any circle
$(x - \alpha)^2 + t^2 = r^2$ centered on $t = 0$ passing through $A(x_1, t_1)$ and
$B(x_2, t_2)$ with $x_1 \neq x_2$. -/
theorem semicircleCenter2D_unique {x₁ t₁ x₂ t₂ α r : ℝ} (hx : x₁ ≠ x₂)
    (h₁ : (x₁ - α) ^ 2 + t₁ ^ 2 = r ^ 2) (h₂ : (x₂ - α) ^ 2 + t₂ ^ 2 = r ^ 2) :
    α = semicircleCenter2D x₁ t₁ x₂ t₂ ∧
      r ^ 2 = semicircleRadius2D x₁ t₁ x₂ t₂ ^ 2 := by
  have hne : 2 * (x₁ - x₂) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx)
  have hα : α = semicircleCenter2D x₁ t₁ x₂ t₂ := by
    rw [semicircleCenter2D_def, eq_div_iff hne]
    linear_combination h₂ - h₁
  refine ⟨hα, ?_⟩
  rw [semicircleRadius2D_sq, ← hα, h₁]

/-- When $A(x_1, t_1)$ and $B(x_2, t_2)$ lie in $\mathbb{R} \times (0, \infty)$ with $x_1 = x_2$
and $t_1 \neq t_2$, no circle centered on $t = 0$ passes through both $A$ and $B$. -/
theorem no_semicircle2D_of_eq_x_ne_t {x₁ t₁ x₂ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hx : x₁ = x₂) (ht : t₁ ≠ t₂) :
    ¬ ∃ α r : ℝ, (x₁ - α) ^ 2 + t₁ ^ 2 = r ^ 2 ∧ (x₂ - α) ^ 2 + t₂ ^ 2 = r ^ 2 := by
  rintro ⟨α, r, h₁, h₂⟩
  subst hx
  have hsq : t₁ ^ 2 = t₂ ^ 2 := by linear_combination h₁ - h₂
  exact ht ((sq_eq_sq₀ ht₁.le ht₂.le).mp hsq)

/-- Characterization of the two intersection points $x_* < x^*$ of the circle
$(x - \alpha)^2 + t^2 = r^2$ with the horizontal axis $t = 0$ whenever $t_1 > 0$. -/
theorem semicircle_horizontal_axis_intersections {x₁ t₁ x₂ t₂ : ℝ} (ht₁ : 0 < t₁) (x : ℝ) :
    (x - semicircleCenter2D x₁ t₁ x₂ t₂) ^ 2 = semicircleRadius2D x₁ t₁ x₂ t₂ ^ 2 ↔
      x = semicircleLeftEndpoint2D x₁ t₁ x₂ t₂ ∨ x = semicircleRightEndpoint2D x₁ t₁ x₂ t₂ := by
  have hr : 0 ≤ semicircleRadius2D x₁ t₁ x₂ t₂ := (semicircleRadius2D_pos ht₁).le
  rw [sq_eq_sq_iff_eq_or_eq_neg, semicircleLeftEndpoint2D_def, semicircleRightEndpoint2D_def]
  constructor
  · rintro (h | h)
    · right; linarith
    · left; linarith
  · rintro (rfl | rfl)
    · right; ring
    · left; ring

/-- Ordering $x_* < x^*$ of the horizontal-axis endpoints whenever $t_1 > 0$. -/
theorem semicircleLeftEndpoint2D_lt_right {x₁ t₁ x₂ t₂ : ℝ} (ht₁ : 0 < t₁) :
    semicircleLeftEndpoint2D x₁ t₁ x₂ t₂ < semicircleRightEndpoint2D x₁ t₁ x₂ t₂ := by
  have hr := semicircleRadius2D_pos (x₁ := x₁) (x₂ := x₂) (t₂ := t₂) ht₁
  rw [semicircleLeftEndpoint2D_def, semicircleRightEndpoint2D_def]
  linarith

/-- Any point $(x, t)$ on the circle $(x - \alpha)^2 + t^2 = r^2$ satisfies $t^2 + (x - y)^2 > 0$
whenever $t > 0$. -/
theorem chordLength2D_pos {t : ℝ} (ht : 0 < t) (x y : ℝ) : 0 < chordLength2D x t y :=
  Real.sqrt_pos.mpr (by positivity)

/-- Square of the Euclidean chord length: $d(x, t; y)^2 = t^2 + (x - y)^2$. -/
theorem chordLength2D_sq (x t y : ℝ) : chordLength2D x t y ^ 2 = t ^ 2 + (x - y) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Whenever $t_1, t_2 > 0$, the chord cross-ratio
$(d_{20} d_{13}) / (d_{10} d_{23})$ is strictly positive. -/
theorem poincareHalfPlaneCrossRatio_pos {x₁ t₁ x₂ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    0 < poincareHalfPlaneCrossRatio x₁ t₁ x₂ t₂ := by
  have hd20 : 0 < chordLength2D x₂ t₂ (semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) :=
    chordLength2D_pos ht₂ _ _
  have hd13 : 0 < chordLength2D x₁ t₁ (semicircleRightEndpoint2D x₁ t₁ x₂ t₂) :=
    chordLength2D_pos ht₁ _ _
  have hd10 : 0 < chordLength2D x₁ t₁ (semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) :=
    chordLength2D_pos ht₁ _ _
  have hd23 : 0 < chordLength2D x₂ t₂ (semicircleRightEndpoint2D x₁ t₁ x₂ t₂) :=
    chordLength2D_pos ht₂ _ _
  rw [poincareHalfPlaneCrossRatio]
  positivity

/-- Identification of `poincareHalfPlaneArcDist` with the hyperbolic distance in Mathlib's
`UpperHalfPlane` whenever $t_1, t_2 > 0$ and $x_1 \neq x_2$. -/
theorem poincareHalfPlaneArcDist_eq_upperHalfPlane_dist {x₁ t₁ x₂ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hx : x₁ ≠ x₂) :
    let z : UpperHalfPlane := ⟨⟨x₁, t₁⟩, ht₁⟩
    let w : UpperHalfPlane := ⟨⟨x₂, t₂⟩, ht₂⟩
    poincareHalfPlaneArcDist x₁ t₁ x₂ t₂ = dist z w := by
  intro z w
  set α := semicircleCenter2D x₁ t₁ x₂ t₂
  set r := semicircleRadius2D x₁ t₁ x₂ t₂
  set xLow := semicircleLeftEndpoint2D x₁ t₁ x₂ t₂
  set xHigh := semicircleRightEndpoint2D x₁ t₁ x₂ t₂
  set d20 := chordLength2D x₂ t₂ xLow
  set d13 := chordLength2D x₁ t₁ xHigh
  set d10 := chordLength2D x₁ t₁ xLow
  set d23 := chordLength2D x₂ t₂ xHigh
  set cr := poincareHalfPlaneCrossRatio x₁ t₁ x₂ t₂
  have hr_pos : 0 < r := semicircleRadius2D_pos ht₁
  have hd20_pos : 0 < d20 := chordLength2D_pos ht₂ x₂ xLow
  have hd13_pos : 0 < d13 := chordLength2D_pos ht₁ x₁ xHigh
  have hd10_pos : 0 < d10 := chordLength2D_pos ht₁ x₁ xLow
  have hd23_pos : 0 < d23 := chordLength2D_pos ht₂ x₂ xHigh
  have hcr_pos : 0 < cr := poincareHalfPlaneCrossRatio_pos ht₁ ht₂
  have h1 : (x₁ - α) ^ 2 + t₁ ^ 2 = r ^ 2 := mem_semicircle2D_left x₁ t₁ x₂ t₂
  have h2 : (x₂ - α) ^ 2 + t₂ ^ 2 = r ^ 2 := mem_semicircle2D_right hx
  have hd10_sq : d10 ^ 2 = 2 * r * (x₁ - xLow) := by
    rw [chordLength2D_sq, show xLow = α - r from rfl]; linear_combination h1
  have hd13_sq : d13 ^ 2 = 2 * r * (xHigh - x₁) := by
    rw [chordLength2D_sq, show xHigh = α + r from rfl]; linear_combination h1
  have hd20_sq : d20 ^ 2 = 2 * r * (x₂ - xLow) := by
    rw [chordLength2D_sq, show xLow = α - r from rfl]; linear_combination h2
  have hd23_sq : d23 ^ 2 = 2 * r * (xHigh - x₂) := by
    rw [chordLength2D_sq, show xHigh = α + r from rfl]; linear_combination h2
  have h1013 : d10 * d13 = 2 * r * t₁ := by
    have hsq : (d10 * d13) ^ 2 = (2 * r * t₁) ^ 2 := by
      rw [mul_pow, hd10_sq, hd13_sq, show xLow = α - r from rfl, show xHigh = α + r from rfl]
      linear_combination -4 * r ^ 2 * h1
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have h2023 : d20 * d23 = 2 * r * t₂ := by
    have hsq : (d20 * d23) ^ 2 = (2 * r * t₂) ^ 2 := by
      rw [mul_pow, hd20_sq, hd23_sq, show xLow = α - r from rfl, show xHigh = α + r from rfl]
      linear_combination -4 * r ^ 2 * h2
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hnum_eq : d20 ^ 2 * d13 ^ 2 + d10 ^ 2 * d23 ^ 2 =
      4 * r ^ 2 * ((x₁ - x₂) ^ 2 + t₁ ^ 2 + t₂ ^ 2) := by
    rw [hd20_sq, hd13_sq, hd10_sq, hd23_sq,
      show xLow = α - r from rfl, show xHigh = α + r from rfl]
    have ht1_sq : t₁ ^ 2 = r ^ 2 - (x₁ - α) ^ 2 := by linear_combination h1
    have ht2_sq : t₂ ^ 2 = r ^ 2 - (x₂ - α) ^ 2 := by linear_combination h2
    rw [ht1_sq, ht2_sq]
    ring
  have hcosh_eq : Real.cosh (poincareHalfPlaneArcDist x₁ t₁ x₂ t₂) = Real.cosh (dist z w) := by
    rw [poincareHalfPlaneArcDist, Real.cosh_abs, Real.cosh_log hcr_pos,
      UpperHalfPlane.cosh_dist' z w]
    change (cr + cr⁻¹) / 2 = ((x₁ - x₂) ^ 2 + t₁ ^ 2 + t₂ ^ 2) / (2 * t₁ * t₂)
    have hcr_def : cr = (d20 * d13) / (d10 * d23) := rfl
    rw [hcr_def, inv_div]
    have hden : d10 * d13 * (d20 * d23) = 4 * r ^ 2 * (t₁ * t₂) := by
      calc
        d10 * d13 * (d20 * d23) = (2 * r * t₁) * (2 * r * t₂) := by rw [h1013, h2023]
        _ = 4 * r ^ 2 * (t₁ * t₂) := by ring
    calc
      ((d20 * d13) / (d10 * d23) + (d10 * d23) / (d20 * d13)) / 2
          = (d20 ^ 2 * d13 ^ 2 + d10 ^ 2 * d23 ^ 2) / (2 * (d10 * d13 * (d20 * d23))) := by
            field_simp [hd10_pos.ne', hd13_pos.ne', hd20_pos.ne', hd23_pos.ne']
      _ = (4 * r ^ 2 * ((x₁ - x₂) ^ 2 + t₁ ^ 2 + t₂ ^ 2)) / (2 * (4 * r ^ 2 * (t₁ * t₂))) := by
            rw [hnum_eq, hden]
      _ = ((x₁ - x₂) ^ 2 + t₁ ^ 2 + t₂ ^ 2) / (2 * t₁ * t₂) := by
            field_simp [hr_pos.ne', ht₁.ne', ht₂.ne']
  exact Real.cosh_strictMonoOn.injOn (abs_nonneg _) dist_nonneg hcosh_eq

/-- Identification of `poincareHalfPlaneArcDist` with the hyperbolic distance in `PaperLib`'s
`Metric.PoincareHalfSpace ℝ` whenever $t_1, t_2 > 0$ and $x_1 \neq x_2$. -/
theorem poincareHalfPlaneArcDist_eq_poincareHalfSpace_dist {x₁ t₁ x₂ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hx : x₁ ≠ x₂) :
    let z : UpperHalfPlane := ⟨⟨x₁, t₁⟩, ht₁⟩
    let w : UpperHalfPlane := ⟨⟨x₂, t₂⟩, ht₂⟩
    poincareHalfPlaneArcDist x₁ t₁ x₂ t₂ =
      dist (Metric.upperHalfPlaneIsoPoincareHalfSpace z)
        (Metric.upperHalfPlaneIsoPoincareHalfSpace w) := by
  intro z w
  rw [Metric.upperHalfPlaneIsoPoincareHalfSpace.dist_eq]
  exact poincareHalfPlaneArcDist_eq_upperHalfPlane_dist ht₁ ht₂ hx

/-- Vertical-ray hyperbolic distance formula: when $x_1 = x_2 = x$ and $t_1, t_2 > 0$, the
Poincaré geodesic between $(x, t_1)$ and $(x, t_2)$ is the vertical segment and its hyperbolic
distance equals $|\log(t_2 / t_1)|$. -/
theorem verticalRayHyperbolicDist_eq_upperHalfPlane_dist {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (x : ℝ) :
    let z : UpperHalfPlane := ⟨⟨x, t₁⟩, ht₁⟩
    let w : UpperHalfPlane := ⟨⟨x, t₂⟩, ht₂⟩
    |Real.log (t₂ / t₁)| = dist z w := by
  intro z w
  rw [UpperHalfPlane.dist_of_re_eq (z := z) (w := w) rfl, Real.dist_eq, abs_sub_comm]
  change |Real.log (t₂ / t₁)| = |Real.log t₂ - Real.log t₁|
  rw [Real.log_div ht₂.ne' ht₁.ne']

/-- **Theorem 2.1 (Two-dimensional semicircle chord-ratio identity)**:
For two points $A(x_1, t_1)$ and $B(x_2, t_2)$ in $\mathbb{R} \times (0, \infty)$ with
$x_1 \neq x_2$, let $x_*$ and $x^*$ be the intersections with $t = 0$ of the semicircle centered
on $t = 0$ passing through $A$ and $B$. Then
$$\frac{d_{20} d_{13}}{d_{10} d_{23}} =
  \left(\frac{k(x_1, t_1; x_*)}{k(x_2, t_2; x_*)}
        \frac{k(x_2, t_2; x^*)}{k(x_1, t_1; x^*)}\right)^{1/2},$$
where $k(x, t; y) = \frac{1}{\pi}\frac{t}{t^2 + (x - y)^2}$ is `cauchyPoissonHeatKernel t (x - y)`
on $\mathbb{R}$. -/
theorem twoDim_semicircle_chord_ratio_eq_kernel_rpow {x₁ t₁ x₂ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hx : x₁ ≠ x₂) :
    let α := semicircleCenter2D x₁ t₁ x₂ t₂
    let r := semicircleRadius2D x₁ t₁ x₂ t₂
    let xLow := semicircleLeftEndpoint2D x₁ t₁ x₂ t₂
    let xHigh := semicircleRightEndpoint2D x₁ t₁ x₂ t₂
    (x₁ - α) ^ 2 + t₁ ^ 2 = r ^ 2 ∧
      (x₂ - α) ^ 2 + t₂ ^ 2 = r ^ 2 ∧
      xLow < xHigh ∧
      (∀ x : ℝ, (x - α) ^ 2 = r ^ 2 ↔ x = xLow ∨ x = xHigh) ∧
      (chordLength2D x₂ t₂ xLow * chordLength2D x₁ t₁ xHigh) /
          (chordLength2D x₁ t₁ xLow * chordLength2D x₂ t₂ xHigh) =
        ((cauchyPoissonHeatKernel t₁ (x₁ - xLow) / cauchyPoissonHeatKernel t₂ (x₂ - xLow)) *
            (cauchyPoissonHeatKernel t₂ (x₂ - xHigh) / cauchyPoissonHeatKernel t₁ (x₁ - xHigh))) ^
          ((1 : ℝ) / 2) := by
  intro α r xLow xHigh
  have hd20 : 0 < chordLength2D x₂ t₂ xLow := chordLength2D_pos ht₂ x₂ xLow
  have hd10 : 0 < chordLength2D x₁ t₁ xLow := chordLength2D_pos ht₁ x₁ xLow
  have hd23 : 0 < chordLength2D x₂ t₂ xHigh := chordLength2D_pos ht₂ x₂ xHigh
  have hd13 : 0 < chordLength2D x₁ t₁ xHigh := chordLength2D_pos ht₁ x₁ xHigh
  have hlhs_pos : 0 < (chordLength2D x₂ t₂ xLow * chordLength2D x₁ t₁ xHigh) /
      (chordLength2D x₁ t₁ xLow * chordLength2D x₂ t₂ xHigh) := by positivity
  have hker_eq :
      (cauchyPoissonHeatKernel t₁ (x₁ - xLow) / cauchyPoissonHeatKernel t₂ (x₂ - xLow)) *
          (cauchyPoissonHeatKernel t₂ (x₂ - xHigh) / cauchyPoissonHeatKernel t₁ (x₁ - xHigh)) =
        ((chordLength2D x₂ t₂ xLow * chordLength2D x₁ t₁ xHigh) /
          (chordLength2D x₁ t₁ xLow * chordLength2D x₂ t₂ xHigh)) ^ 2 := by
    rw [cauchyPoissonHeatKernel_real_of_pos ht₁, cauchyPoissonHeatKernel_real_of_pos ht₂,
      cauchyPoissonHeatKernel_real_of_pos ht₂, cauchyPoissonHeatKernel_real_of_pos ht₁]
    rw [div_pow, mul_pow, mul_pow,
      chordLength2D_sq, chordLength2D_sq, chordLength2D_sq, chordLength2D_sq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have ht1_ne : t₁ ≠ 0 := ht₁.ne'
    have ht2_ne : t₂ ≠ 0 := ht₂.ne'
    have hd1 : t₁ ^ 2 + (x₁ - xLow) ^ 2 ≠ 0 := by positivity
    have hd2 : t₂ ^ 2 + (x₂ - xLow) ^ 2 ≠ 0 := by positivity
    have hd3 : t₂ ^ 2 + (x₂ - xHigh) ^ 2 ≠ 0 := by positivity
    have hd4 : t₁ ^ 2 + (x₁ - xHigh) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, ht1_ne, ht2_ne, hd1, hd2, hd3, hd4]
  refine ⟨mem_semicircle2D_left x₁ t₁ x₂ t₂, mem_semicircle2D_right hx,
    semicircleLeftEndpoint2D_lt_right ht₁,
    semicircle_horizontal_axis_intersections ht₁, ?_⟩
  rw [hker_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlhs_pos.le]
  norm_num

/-- Symmetry of the semicircle center, radius, and $t = 0$ boundary intersections under
swapping $A(x_1, t_1)$ and $B(x_2, t_2)$ whenever $x_1 \neq x_2$. -/
theorem twoDim_semicircle_chord_ratio_eq_kernel_rpow_of_swap {x₁ t₁ x₂ t₂ : ℝ}
    (hx : x₁ ≠ x₂) :
    semicircleCenter2D x₂ t₂ x₁ t₁ = semicircleCenter2D x₁ t₁ x₂ t₂ ∧
      semicircleRadius2D x₂ t₂ x₁ t₁ = semicircleRadius2D x₁ t₁ x₂ t₂ ∧
      semicircleLeftEndpoint2D x₂ t₂ x₁ t₁ = semicircleLeftEndpoint2D x₁ t₁ x₂ t₂ ∧
      semicircleRightEndpoint2D x₂ t₂ x₁ t₁ = semicircleRightEndpoint2D x₁ t₁ x₂ t₂ := by
  have hcenter : semicircleCenter2D x₂ t₂ x₁ t₁ = semicircleCenter2D x₁ t₁ x₂ t₂ := by
    have hne₁ : 2 * (x₁ - x₂) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx)
    have hne₂ : 2 * (x₂ - x₁) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.symm)
    rw [semicircleCenter2D_def, semicircleCenter2D_def]
    field_simp [hne₁, hne₂]
    ring
  have hradius : semicircleRadius2D x₂ t₂ x₁ t₁ = semicircleRadius2D x₁ t₁ x₂ t₂ := by
    rw [semicircleRadius2D_def, semicircleRadius2D_def, hcenter]
    congr 1
    rw [mem_semicircle2D_right hx, semicircleRadius2D_sq]
  refine ⟨hcenter, hradius, ?_, ?_⟩
  · rw [semicircleLeftEndpoint2D_def, semicircleLeftEndpoint2D_def, hcenter, hradius]
  · rw [semicircleRightEndpoint2D_def, semicircleRightEndpoint2D_def, hcenter, hradius]

/-- Non-degenerate intended-domain check for Theorem 2.1 at $A(0, 1)$ and $B(1, 2)$, where
$\alpha = 2$, $r = \sqrt{5}$, $x_* = 2 - \sqrt{5}$, $x^* = 2 + \sqrt{5}$, and the chord-ratio
arc distance agrees with the hyperbolic distances in `UpperHalfPlane` and
`Metric.PoincareHalfSpace ℝ`. -/
theorem twoDim_semicircle_concrete_witness :
    let z : UpperHalfPlane := ⟨⟨0, 1⟩, one_pos⟩
    let w : UpperHalfPlane := ⟨⟨1, 2⟩, two_pos⟩
    semicircleCenter2D 0 1 1 2 = 2 ∧
      semicircleRadius2D 0 1 1 2 = Real.sqrt 5 ∧
      (0 - semicircleCenter2D 0 1 1 2) ^ 2 + 1 ^ 2 = semicircleRadius2D 0 1 1 2 ^ 2 ∧
      (1 - semicircleCenter2D 0 1 1 2) ^ 2 + 2 ^ 2 = semicircleRadius2D 0 1 1 2 ^ 2 ∧
      poincareHalfPlaneArcDist 0 1 1 2 = dist z w ∧
      poincareHalfPlaneArcDist 0 1 1 2 =
        dist (Metric.upperHalfPlaneIsoPoincareHalfSpace z)
          (Metric.upperHalfPlaneIsoPoincareHalfSpace w) := by
  refine ⟨?_, ?_, mem_semicircle2D_left 0 1 1 2,
    mem_semicircle2D_right (by norm_num),
    poincareHalfPlaneArcDist_eq_upperHalfPlane_dist one_pos two_pos (by norm_num),
    poincareHalfPlaneArcDist_eq_poincareHalfSpace_dist one_pos two_pos (by norm_num)⟩
  · unfold semicircleCenter2D; norm_num
  · rw [semicircleRadius2D_def, show semicircleCenter2D 0 1 1 2 = 2 by
      unfold semicircleCenter2D; norm_num]
    norm_num

end Papers.arxiv_2506_08187
