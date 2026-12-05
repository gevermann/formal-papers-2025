module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Hou, Xizhi Liu, Yixiao Zhang, "On
   a refinement of the Ahlswede--Katona Theorem", arXiv:2510.19681,
   https://arxiv.org/abs/2510.19681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix: Algebraic Optimization Bounds

This file formalizes the Appendix of Jianfeng Hou, Xizhi Liu, and Yixiao Zhang, *On a refinement
of the Ahlswede--Katona Theorem* (`arXiv:2510.19681`), under standard Lean axioms. Rather than
relying on external computer algebra systems or differential calculus, every optimization bound is
established directly via elementary polynomial factorizations, secant/tangent bounds on square
roots, and linear/quadratic nonnegativity certificates.

## Main declarations

* `Papers.arxiv_2510_19681.rpow_three_div_two_eq_mul_sqrt` and
  `Papers.arxiv_2510_19681.one_sub_rpow_three_div_two`: equivalence between `(1 - x) ^ (3 / 2)`
  and `(1 - x) * Real.sqrt (1 - x)` for `x ≤ 1`.
* `Papers.arxiv_2510_19681.lt_alpha_cube_add_sqrt_of_mem_Icc` and
  `Papers.arxiv_2510_19681.two_mul_sub_one_add_rpow_lt_alpha_cube_add_sqrt`: strict comparison
  between the two asymptotic star-density upper-bound branches.
* `Papers.arxiv_2510_19681.appendixF1`, `Papers.arxiv_2510_19681.appendixF2`,
  `Papers.arxiv_2510_19681.appendixF3`, `Papers.arxiv_2510_19681.appendixF4`: the four cubic
  polynomial objective functions appearing in the asymptotic degree-square optimizations.
* `Papers.arxiv_2510_19681.appendixF1_le`, `Papers.arxiv_2510_19681.appendixF2_le`,
  `Papers.arxiv_2510_19681.appendixF3_le`, `Papers.arxiv_2510_19681.appendixF4_lt`: exact
  constrained optimization bounds over `d ∈ [17 / 50, 7 / 20]`, together with relaxed `0 ≤ y`
  variants (`appendixF1_le_of_nonneg`, `appendixF2_le_of_nonneg`, `appendixF3_le_of_nonneg`) and
  explicit `O(δ)` perturbation bounds (`appendixF1_le_add_error`, `appendixF2_le_add_error`,
  `appendixF3_le_add_error`, `appendixF4_le_add_error`).

## Source correspondence

* `\label{LEM:alpha-inequality-star-two-upper-bounds}` ↔
  `lt_alpha_cube_add_sqrt_of_mem_Icc`, `two_mul_sub_one_add_rpow_lt_alpha_cube_add_sqrt`
* `\label{Lem:Appe-calculation_1}` ↔ `appendixF1_le`, `appendixF1_eq_at_endpoint`
* `\label{Lem:calculation_2}` ↔ `appendixF2_le`, `appendixF2_eq_at_endpoint`
* `\label{Lem:calculation_3}` ↔ `appendixF3_le`, `appendixF3_eq_at_endpoint`
* `\label{Lem:calculation_5}` ↔ `appendixF4_lt`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_19681

/-! ### Fractional power `(3 / 2)` and elementary `Real.sqrt` bounds -/

/-- For a nonnegative real number `u`, `u ^ (3 / 2)` equals `u * Real.sqrt u`. -/
theorem rpow_three_div_two_eq_mul_sqrt {u : ℝ} (hu : 0 ≤ u) :
    u ^ ((3 : ℝ) / 2) = u * Real.sqrt u := by
  have h32 : ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 := by norm_num
  rw [h32, Real.rpow_add' hu (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

/-- For `x ≤ 1`, `(1 - x) ^ (3 / 2)` equals `(1 - x) * Real.sqrt (1 - x)`. -/
theorem one_sub_rpow_three_div_two {x : ℝ} (hx : x ≤ 1) :
    (1 - x) ^ ((3 : ℝ) / 2) = (1 - x) * Real.sqrt (1 - x) :=
  rpow_three_div_two_eq_mul_sqrt (sub_nonneg.mpr hx)

/-- Elementary AM-GM tangent upper bound `Real.sqrt u ≤ (u + r ^ 2) / (2 * r)` for `r > 0`. -/
private lemma sqrt_le_add_sq_div {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) :
    Real.sqrt u ≤ (u + r ^ 2) / (2 * r) := by
  rw [le_div_iff₀ (by positivity)]
  have hsq : 0 ≤ (Real.sqrt u - r) ^ 2 := sq_nonneg _
  have hu2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have h_id : (Real.sqrt u - r) ^ 2 = Real.sqrt u ^ 2 - 2 * r * Real.sqrt u + r ^ 2 := by ring
  linarith

/-- Elementary secant lower bound `(u + r₀ * r₁) / (r₀ + r₁) ≤ Real.sqrt u` on `[r₀ ^ 2, r₁ ^ 2]`.
-/
private lemma add_mul_div_le_sqrt {u r₀ r₁ : ℝ} (hr₀₁ : 0 < r₀ + r₁)
    (hu₀ : r₀ ^ 2 ≤ u) (hu₁ : u ≤ r₁ ^ 2) :
    (u + r₀ * r₁) / (r₀ + r₁) ≤ Real.sqrt u := by
  rw [div_le_iff₀ hr₀₁]
  have hu : 0 ≤ u := le_trans (sq_nonneg r₀) hu₀
  have h_id : (r₀ + r₁) ^ 2 * u - (u + r₀ * r₁) ^ 2 = (u - r₀ ^ 2) * (r₁ ^ 2 - u) := by ring
  have h_prod : 0 ≤ (u - r₀ ^ 2) * (r₁ ^ 2 - u) :=
    mul_nonneg (sub_nonneg.mpr hu₀) (sub_nonneg.mpr hu₁)
  have h_sq : (u + r₀ * r₁) ^ 2 ≤ (Real.sqrt u * (r₀ + r₁)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hu]
    linarith
  have h_rhs_nonneg : 0 ≤ Real.sqrt u * (r₀ + r₁) := mul_nonneg (Real.sqrt_nonneg u) hr₀₁.le
  by_cases h_lhs : u + r₀ * r₁ ≤ 0
  · linarith
  · push Not at h_lhs
    by_contra hlt
    push Not at hlt
    have h_diff_pos : 0 < (u + r₀ * r₁ - Real.sqrt u * (r₀ + r₁)) *
        (u + r₀ * r₁ + Real.sqrt u * (r₀ + r₁)) :=
      mul_pos (by linarith) (by linarith)
    have h_diff_eq : (u + r₀ * r₁ - Real.sqrt u * (r₀ + r₁)) *
        (u + r₀ * r₁ + Real.sqrt u * (r₀ + r₁)) =
        (u + r₀ * r₁) ^ 2 - (Real.sqrt u * (r₀ + r₁)) ^ 2 := by ring
    linarith

/-- Nonnegative square-difference bound `a ^ 2 ≤ b ^ 2` implies `a ≤ b` when `0 ≤ b`. -/
private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have ha : 0 < a := lt_of_le_of_lt hb hlt
  have hpos : 0 < (a - b) * (a + b) := mul_pos (by linarith) (by linarith)
  have heq : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
  linarith

/-- Unit-interval product bound `x * y ≤ 1` for `0 ≤ x ≤ 1` and `0 ≤ y ≤ 1`. -/
private lemma mul_le_one_of_Icc {x y : ℝ} (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    x * y ≤ 1 :=
  calc
    x * y ≤ 1 * y := mul_le_mul_of_nonneg_right hx₁ hy₀
    _ = y := one_mul y
    _ ≤ 1 := hy₁

/-- Unit-interval square bound `x ^ 2 ≤ 1` for `0 ≤ x ≤ 1`. -/
private lemma sq_le_one_of_Icc {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : x ^ 2 ≤ 1 := by
  have : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  have : 0 ≤ (1 - x) * (1 + x) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Monotonicity of squaring on nonnegative intervals: `0 ≤ l ≤ x` implies `l ^ 2 ≤ x ^ 2`. -/
private lemma sq_le_sq_of_nonneg_le {l x : ℝ} (hl : 0 ≤ l) (hx : l ≤ x) : l ^ 2 ≤ x ^ 2 := by
  have : x ^ 2 - l ^ 2 = (x - l) * (x + l) := by ring
  have : 0 ≤ (x - l) * (x + l) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Monotonicity of squaring on nonnegative upper bounds: `0 ≤ x ≤ u` implies `x ^ 2 ≤ u ^ 2`. -/
private lemma sq_le_sq_of_le_nonneg {x u : ℝ} (hx : 0 ≤ x) (hu : x ≤ u) : x ^ 2 ≤ u ^ 2 := by
  have : u ^ 2 - x ^ 2 = (u - x) * (u + x) := by ring
  have : 0 ≤ (u - x) * (u + x) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Lower bound `c ≤ |x|` extracted from `c * |x| ≤ |y * x|` when `0 ≤ c ≤ y`. -/
private lemma abs_le_of_mul_le_abs {c x y rhs : ℝ} (hc : 0 ≤ c) (hy : c ≤ y)
    (h_prod : |x * y| ≤ rhs) : c * |x| ≤ rhs := by
  rw [abs_mul, abs_of_nonneg (le_trans hc hy)] at h_prod
  have : c * |x| ≤ |x| * y := by
    rw [mul_comm c |x|]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg x)
  linarith

/-! ### Strict comparison between the two upper-bound branches -/

/-- For `d ∈ [17 / 50, 7 / 20]` and `a ∈ [17 / 100, 23 / 100]`, the second extremal density branch
strictly dominates `4 * d - 1 + (1 - 2 * d) ^ (3 / 2)`. -/
theorem lt_alpha_cube_add_sqrt_of_mem_Icc {d a : ℝ}
    (hd : d ∈ Set.Icc (17 / 50 : ℝ) (7 / 20))
    (ha : a ∈ Set.Icc (17 / 100 : ℝ) (23 / 100)) :
    4 * d - 1 + (1 - 2 * d) ^ ((3 : ℝ) / 2) <
      a ^ 3 + (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2) := by
  rcases hd with ⟨hd₁, hd₂⟩
  rcases ha with ⟨ha₁, ha₂⟩
  rw [one_sub_rpow_three_div_two (by linarith)]
  have hs₁ : Real.sqrt (1 - 2 * d) ≤ ((1 - 2 * d) + (14 / 25 : ℝ) ^ 2) / (2 * (14 / 25)) :=
    sqrt_le_add_sq_div (by linarith) (by norm_num)
  have ha_sq₁ : (17 / 100 : ℝ) ^ 2 ≤ a ^ 2 := sq_le_sq_of_nonneg_le (by norm_num) ha₁
  have ha_sq₂ : a ^ 2 ≤ (23 / 100 : ℝ) ^ 2 := sq_le_sq_of_le_nonneg (by linarith) ha₂
  have hs₂ : (2 * d + a ^ 2 + (21 / 25 : ℝ) * (22 / 25)) / ((21 / 25 : ℝ) + 22 / 25) ≤
      Real.sqrt (2 * d + a ^ 2) :=
    add_mul_div_le_sqrt (by norm_num) (by linarith) (by linarith)
  have h1 : (1 - 2 * d) * Real.sqrt (1 - 2 * d) ≤
      (1 - 2 * d) * (((1 - 2 * d) + (14 / 25 : ℝ) ^ 2) / (2 * (14 / 25))) :=
    mul_le_mul_of_nonneg_left hs₁ (by linarith)
  have h2 : (2 * d - a ^ 2) *
      ((2 * d + a ^ 2 + (21 / 25 : ℝ) * (22 / 25)) / ((21 / 25 : ℝ) + 22 / 25)) ≤
      (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2) :=
    mul_le_mul_of_nonneg_left hs₂ (by linarith)
  have ha_cube : (17 / 100 : ℝ) ^ 2 * a ≤ a ^ 3 := by
    have : a ^ 3 - (17 / 100 : ℝ) ^ 2 * a = a * (a ^ 2 - (17 / 100 : ℝ) ^ 2) := by ring
    have : 0 ≤ a * (a ^ 2 - (17 / 100 : ℝ) ^ 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  have ha_quart : a ^ 4 ≤ (23 / 100 : ℝ) ^ 2 * a ^ 2 := by
    have : (23 / 100 : ℝ) ^ 2 * a ^ 2 - a ^ 4 = a ^ 2 * ((23 / 100 : ℝ) ^ 2 - a ^ 2) := by ring
    have : 0 ≤ a ^ 2 * ((23 / 100 : ℝ) ^ 2 - a ^ 2) := mul_nonneg (sq_nonneg a) (by linarith)
    linarith
  have hd_sec : d ^ 2 ≤ (69 / 100) * d - 119 / 1000 := by
    have h_eq : (69 / 100) * d - 119 / 1000 - d ^ 2 = (d - 17 / 50) * (7 / 20 - d) := by ring
    have h_p : 0 ≤ (d - 17 / 50) * (7 / 20 - d) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hd_tan : (17 / 25) * d - (17 / 50 : ℝ) ^ 2 ≤ d ^ 2 := by
    have h_eq : d ^ 2 - ((17 / 25) * d - (17 / 50 : ℝ) ^ 2) = (d - 17 / 50) ^ 2 := by ring
    have h_p : 0 ≤ (d - 17 / 50) ^ 2 := sq_nonneg _
    linarith
  have ha_sec : a ^ 2 ≤ (2 / 5) * a - (17 / 100) * (23 / 100) := by
    have h_eq : (2 / 5) * a - (17 / 100) * (23 / 100) - a ^ 2 =
        (a - 17 / 100) * (23 / 100 - a) := by ring
    have h_p : 0 ≤ (a - 17 / 100) * (23 / 100 - a) := mul_nonneg (by linarith) (by linarith)
    linarith
  have h_lhs_exp : 4 * d - 1 + (1 - 2 * d) * (((1 - 2 * d) + (14 / 25 : ℝ) ^ 2) / (2 * (14 / 25))) =
      4 * d - 1 + (25 / 28 : ℝ) * (821 / 625 - (2892 / 625) * d + 4 * d ^ 2) := by ring
  have h_rhs_exp : (2 * d - a ^ 2) *
      ((2 * d + a ^ 2 + (21 / 25 : ℝ) * (22 / 25)) / ((21 / 25 : ℝ) + 22 / 25)) =
      (100 / 43 : ℝ) * d ^ 2 + (924 / 1075 : ℝ) * d - (25 / 43 : ℝ) * a ^ 4 -
        (462 / 1075 : ℝ) * a ^ 2 := by ring
  linarith

/-- Substitution `ρ = 2 * d` form of `lt_alpha_cube_add_sqrt_of_mem_Icc` for
`ρ ∈ [17 / 25, 7 / 10]` and `α ∈ [17 / 100, 23 / 100]`. -/
theorem two_mul_sub_one_add_rpow_lt_alpha_cube_add_sqrt {ρ α : ℝ}
    (hρ : ρ ∈ Set.Icc (17 / 25 : ℝ) (7 / 10))
    (hα : α ∈ Set.Icc (17 / 100 : ℝ) (23 / 100)) :
    2 * ρ - 1 + (1 - ρ) ^ ((3 : ℝ) / 2) <
      α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2) := by
  rcases hρ with ⟨hρ₁, hρ₂⟩
  have h := lt_alpha_cube_add_sqrt_of_mem_Icc (d := ρ / 2)
    ⟨by linarith, by linarith⟩ hα
  have h2 : 2 * (ρ / 2) = ρ := by ring
  have h4 : 4 * (ρ / 2) = 2 * ρ := by ring
  rw [h2, h4] at h
  exact h

/-! ### Polynomial objective functions `appendixF1`–`appendixF4` -/

/-- First cubic objective function `x * y ^ 2 + (a - x) * a ^ 2 + a * (a + y) ^ 2 +
(y - a) * (x + y) ^ 2` for the equal-threshold degree-square bound. -/
noncomputable def appendixF1 (a x y : ℝ) : ℝ :=
  x * y ^ 2 + (a - x) * a ^ 2 + a * (a + y) ^ 2 + (y - a) * (x + y) ^ 2

/-- Unfolding lemma for `appendixF1`. -/
@[simp, grind =]
theorem appendixF1_def (a x y : ℝ) :
    appendixF1 a x y =
      x * y ^ 2 + (a - x) * a ^ 2 + a * (a + y) ^ 2 + (y - a) * (x + y) ^ 2 := by
  rfl

/-- Second cubic objective function `(x + 1 / 5) * (y + a) ^ 2 + (y - x - 1 / 5) * y ^ 2 +
a * (x + 1 / 5) ^ 2` for the minimum-degree `n / 5` regime. -/
noncomputable def appendixF2 (a x y : ℝ) : ℝ :=
  (x + 1 / 5) * (y + a) ^ 2 + (y - x - 1 / 5) * y ^ 2 + a * (x + 1 / 5) ^ 2

/-- Unfolding lemma for `appendixF2`. -/
@[simp, grind =]
theorem appendixF2_def (a x y : ℝ) :
    appendixF2 a x y =
      (x + 1 / 5) * (y + a) ^ 2 + (y - x - 1 / 5) * y ^ 2 + a * (x + 1 / 5) ^ 2 := by
  rfl

/-- Third cubic objective function `(1 / 5) * (y + a) ^ 2 + (y - 1 / 5) * (x + y) ^ 2 +
x * y ^ 2 + (a - x) * (1 / 5) ^ 2` for the minimum-degree `n / 5` regime. -/
noncomputable def appendixF3 (a x y : ℝ) : ℝ :=
  (1 / 5) * (y + a) ^ 2 + (y - 1 / 5) * (x + y) ^ 2 + x * y ^ 2 + (a - x) * (1 / 5 : ℝ) ^ 2

/-- Unfolding lemma for `appendixF3`. -/
@[simp, grind =]
theorem appendixF3_def (a x y : ℝ) :
    appendixF3 a x y =
      (1 / 5) * (y + a) ^ 2 + (y - 1 / 5) * (x + y) ^ 2 + x * y ^ 2 +
        (a - x) * (1 / 5 : ℝ) ^ 2 := by
  rfl

/-- Fourth cubic objective function `x + (y - x) * y ^ 2 + (1 - y) * x ^ 2` for the boundary case
`j₀ = n - ω₂` in the minimum-degree `n / 5` regime. -/
noncomputable def appendixF4 (x y : ℝ) : ℝ :=
  x + (y - x) * y ^ 2 + (1 - y) * x ^ 2

/-- Unfolding lemma for `appendixF4`. -/
@[simp, grind =]
theorem appendixF4_def (x y : ℝ) :
    appendixF4 x y = x + (y - x) * y ^ 2 + (1 - y) * x ^ 2 := by
  rfl

/-! ### Bound for `appendixF1` -/

/-- Endpoint evaluation of `appendixF1` at `x = a` and `y = -a + Real.sqrt (2 * d + a ^ 2)`. -/
theorem appendixF1_eq_at_endpoint {d a : ℝ} (hda : 0 ≤ 2 * d + a ^ 2) :
    appendixF1 a a (-a + Real.sqrt (2 * d + a ^ 2)) =
      a ^ 3 + (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2) := by
  rw [appendixF1_def]
  set s := Real.sqrt (2 * d + a ^ 2)
  have hs2 : s ^ 2 = 2 * d + a ^ 2 := Real.sq_sqrt hda
  calc
    a * (-a + s) ^ 2 + (a - a) * a ^ 2 + a * (a + (-a + s)) ^ 2 +
        (-a + s - a) * (a + (-a + s)) ^ 2
      = a ^ 3 + (s ^ 2 - 2 * a ^ 2) * s := by ring
    _ = a ^ 3 + (2 * d - a ^ 2) * s := by rw [hs2]; ring

/-- Constrained upper bound on `appendixF1` assuming only `0 ≤ y` (without `y ≤ 1 - a`). -/
theorem appendixF1_le_of_nonneg {d a x y : ℝ}
    (hd : d ∈ Set.Icc (17 / 50 : ℝ) (7 / 20))
    (ha : a ∈ Set.Icc (17 / 100 : ℝ) (23 / 100))
    (hx : x ∈ Set.Icc 0 a) (hy0 : 0 ≤ y)
    (hxy : y ^ 2 / 2 + x * y + a ^ 2 - a * x = d) :
    appendixF1 a x y ≤ a ^ 3 + (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2) := by
  have ⟨hd₁, _hd₂⟩ := hd
  have ⟨ha₁, ha₂⟩ := ha
  have ⟨hx₁, hx₂⟩ := hx
  set s := Real.sqrt (2 * d + a ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * d + a ^ 2 := Real.sq_sqrt (add_nonneg (by linarith) (sq_nonneg a))
  have ha_sq₂ : a ^ 2 ≤ (23 / 100 : ℝ) ^ 2 := sq_le_sq_of_le_nonneg (by linarith) ha₂
  have hs_gt : 2 * a ≤ s := by
    apply le_of_sq_le_sq_nonneg hs_nonneg
    have h4 : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
    linarith
  have hy_gt : a < y := by
    by_contra hle
    push Not at hle
    have h1 : y ^ 2 ≤ a ^ 2 := sq_le_sq_of_le_nonneg hy0 hle
    have h2 : x * (y - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx₁ (by linarith)
    have hxy_lin : y ^ 2 + 2 * x * (y - a) + 2 * a ^ 2 = 2 * d := by linarith
    linarith
  have hG1 : (y + a) ^ 2 - s ^ 2 - 2 * (y - a) * (a - x) = 0 := by
    have : (y + a) ^ 2 - (2 * d + a ^ 2) - 2 * (y - a) * (a - x) =
        2 * (y ^ 2 / 2 + x * y + a ^ 2 - a * x - d) := by ring
    linarith
  set t := y + a - s
  have ht : 0 ≤ t := by
    have ht_mul : t * (y + a + s) = 2 * (y - a) * (a - x) := by
      have : t * (y + a + s) = (y + a) ^ 2 - s ^ 2 := by dsimp [t]; ring
      linarith
    have h_pos : 0 < y + a + s := by linarith
    have h_rhs : 0 ≤ 2 * (y - a) * (a - x) :=
      mul_nonneg (by linarith) (by linarith)
    by_contra hlt
    push Not at hlt
    have : t * (y + a + s) < 0 := mul_neg_of_neg_of_pos hlt h_pos
    linarith
  have h_rhs_eq : a ^ 3 + (2 * d - a ^ 2) * s = s ^ 3 - 2 * a ^ 2 * s + a ^ 3 := by
    have : 2 * d - a ^ 2 = s ^ 2 - 2 * a ^ 2 := by linarith
    rw [this]; ring
  have h_id : 4 * (y - a) * (s ^ 3 - 2 * a ^ 2 * s + a ^ 3 - appendixF1 a x y) =
      t * (8 * a * (y - a) * x + 2 * s * (s - 2 * a) * t + 4 * s * t ^ 2 + t ^ 3) +
        (a ^ 2 + 4 * a * s + 2 * a * x - s ^ 2 - 2 * x * y - 5 * y ^ 2) *
          ((y + a) ^ 2 - s ^ 2 - 2 * (y - a) * (a - x)) := by
    rw [appendixF1_def]; dsimp [t]; ring
  rw [h_rhs_eq]
  rw [hG1, mul_zero, add_zero] at h_id
  have h_inner : 0 ≤ 8 * a * (y - a) * x + 2 * s * (s - 2 * a) * t + 4 * s * t ^ 2 + t ^ 3 := by
    have hya : 0 ≤ y - a := by linarith
    have hs2a : 0 ≤ s - 2 * a := by linarith
    positivity
  have h_prod : 0 ≤ 4 * (y - a) * (s ^ 3 - 2 * a ^ 2 * s + a ^ 3 - appendixF1 a x y) := by
    rw [h_id]; exact mul_nonneg ht h_inner
  by_contra hlt
  push Not at hlt
  have : 4 * (y - a) * (s ^ 3 - 2 * a ^ 2 * s + a ^ 3 - appendixF1 a x y) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith

/-- Constrained upper bound on `appendixF1` over `x ∈ [0, a]` and `y ∈ [0, 1 - a]`. -/
theorem appendixF1_le {d a x y : ℝ}
    (hd : d ∈ Set.Icc (17 / 50 : ℝ) (7 / 20))
    (ha : a ∈ Set.Icc (17 / 100 : ℝ) (23 / 100))
    (hx : x ∈ Set.Icc 0 a) (hy : y ∈ Set.Icc 0 (1 - a))
    (hxy : y ^ 2 / 2 + x * y + a ^ 2 - a * x = d) :
    appendixF1 a x y ≤ a ^ 3 + (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2) :=
  appendixF1_le_of_nonneg hd ha hx hy.1 hxy

/-! ### Bound for `appendixF2` -/

/-- Endpoint evaluation of `appendixF2` at `x = Real.sqrt (2 * d + a ^ 2) - a - 1 / 5` and
`y = Real.sqrt (2 * d + a ^ 2) - a`. -/
theorem appendixF2_eq_at_endpoint {d a : ℝ} (hda : 0 ≤ 2 * d + a ^ 2) :
    appendixF2 a (Real.sqrt (2 * d + a ^ 2) - a - 1 / 5) (Real.sqrt (2 * d + a ^ 2) - a) =
      a ^ 3 + (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2) := by
  rw [appendixF2_def]
  set s := Real.sqrt (2 * d + a ^ 2)
  have hs2 : s ^ 2 = 2 * d + a ^ 2 := Real.sq_sqrt hda
  calc
    (s - a - 1 / 5 + 1 / 5) * (s - a + a) ^ 2 +
        (s - a - (s - a - 1 / 5) - 1 / 5) * (s - a) ^ 2 +
        a * (s - a - 1 / 5 + 1 / 5) ^ 2
      = a ^ 3 + (s ^ 2 - 2 * a ^ 2) * s := by ring
    _ = a ^ 3 + (2 * d - a ^ 2) * s := by rw [hs2]; ring

/-- Constrained upper bound on `appendixF2` assuming only `0 ≤ y` (without `y ≤ 1 - a`). -/
theorem appendixF2_le_of_nonneg {d a x y : ℝ}
    (hd : d ∈ Set.Icc (17 / 50 : ℝ) (7 / 20))
    (ha : a ∈ Set.Icc (1 / 3 : ℝ) (2 / 5))
    (hx : x ∈ Set.Icc 0 (y - 1 / 5)) (_hy0 : 0 ≤ y)
    (hxy : y ^ 2 / 2 + a * x + a / 5 = d) :
    appendixF2 a x y ≤ a ^ 3 + (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2) := by
  rcases hd with ⟨hd₁, hd₂⟩
  rcases ha with ⟨ha₁, ha₂⟩
  rcases hx with ⟨hx₁, hx₂⟩
  set s := Real.sqrt (2 * d + a ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * d + a ^ 2 := Real.sq_sqrt (add_nonneg (by linarith) (sq_nonneg a))
  have ha_sq₁ : (1 / 3 : ℝ) ^ 2 ≤ a ^ 2 := sq_le_sq_of_nonneg_le (by norm_num) ha₁
  have hs_lb : (111 / 125 : ℝ) ≤ s :=
    le_of_sq_le_sq_nonneg hs_nonneg (by linarith)
  have hG2 : (y + a) ^ 2 - s ^ 2 - 2 * a * (y - 1 / 5 - x) = 0 := by
    have : (y + a) ^ 2 - (2 * d + a ^ 2) - 2 * a * (y - 1 / 5 - x) =
        2 * (y ^ 2 / 2 + a * x + a / 5 - d) := by ring
    linarith
  set t := y + a - s
  have ht : 0 ≤ t := by
    have ht_mul : t * (y + a + s) = 2 * a * (y - 1 / 5 - x) := by
      have : t * (y + a + s) = (y + a) ^ 2 - s ^ 2 := by dsimp [t]; ring
      linarith
    have h_pos : 0 < y + a + s := by linarith
    have h_rhs : 0 ≤ 2 * a * (y - 1 / 5 - x) :=
      mul_nonneg (by linarith) (by linarith)
    by_contra hlt
    push Not at hlt
    have : t * (y + a + s) < 0 := mul_neg_of_neg_of_pos hlt h_pos
    linarith
  have hy_lb : s - a ≤ y := by dsimp [t] at ht; linarith
  have hy2_ub : y ^ 2 ≤ 7 / 10 - 2 * a / 5 := by
    have h_ax : 0 ≤ a * x := mul_nonneg (by linarith) hx₁
    linarith
  set ym : ℝ := ((7 / 10 - 2 * a / 5) + (37 / 50 : ℝ) ^ 2) / (37 / 25)
  have hy_ub : y ≤ ym := by
    have hsq : 0 ≤ (y - 37 / 50) ^ 2 := sq_nonneg _
    have h_exp : (y - 37 / 50) ^ 2 = y ^ 2 - (37 / 25) * y + (37 / 50 : ℝ) ^ 2 := by ring
    dsimp [ym]
    linarith
  have h_rhs_eq : a ^ 3 + (2 * d - a ^ 2) * s = s ^ 3 - 2 * a ^ 2 * s + a ^ 3 := by
    have : 2 * d - a ^ 2 = s ^ 2 - 2 * a ^ 2 := by linarith
    rw [this]; ring
  have h_id : 4 * a * (s ^ 3 - 2 * a ^ 2 * s + a ^ 3 - appendixF2 a x y) =
      t * ((s + y - 3 * a) * (2 * a * x) +
          a * (s * (2 * y + 2 / 5 - 2 * a) + 2 / 5 * y - 2 * y ^ 2 + 2 * a ^ 2 - 6 / 5 * a)) +
        (2 * a ^ 2 - 4 * a * s - 2 * a * x - 2 * a * y - 2 / 5 * a) *
          ((y + a) ^ 2 - s ^ 2 - 2 * a * (y - 1 / 5 - x)) := by
    rw [appendixF2_def]; dsimp [t]; ring
  rw [h_rhs_eq]
  rw [hG2, mul_zero, add_zero] at h_id
  have h_term1 : 0 ≤ (s + y - 3 * a) * (2 * a * x) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) hx₁)
  have h_quad : 0 ≤ s * (2 * y + 2 / 5 - 2 * a) + 2 / 5 * y - 2 * y ^ 2 + 2 * a ^ 2 -
      6 / 5 * a := by
    have h_decomp : s * (2 * y + 2 / 5 - 2 * a) + 2 / 5 * y - 2 * y ^ 2 + 2 * a ^ 2 - 6 / 5 * a =
        2 * (y - (s - a)) * (ym - y) +
          (2 * ym - 2 * a - 2 / 5) * (ym - y) +
          (2 * ym - 2 * a + 2 / 5) * (s - 111 / 125) +
          ((2538 / 1369 : ℝ) * (a - 2 / 5) ^ 2 +
            (200158 / 171125 : ℝ) * (2 / 5 - a) +
            130507 / 34225000) := by
      dsimp [ym]; ring
    have hp1 : 0 ≤ 2 * (y - (s - a)) * (ym - y) :=
      mul_nonneg (by linarith) (by linarith)
    have hp2 : 0 ≤ (2 * ym - 2 * a - 2 / 5) * (ym - y) :=
      mul_nonneg (by dsimp [ym]; linarith) (by linarith)
    have hp3 : 0 ≤ (2 * ym - 2 * a + 2 / 5) * (s - 111 / 125) :=
      mul_nonneg (by dsimp [ym]; linarith) (by linarith)
    have hp4 : 0 ≤ (2538 / 1369 : ℝ) * (a - 2 / 5) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  have h_inner : 0 ≤ (s + y - 3 * a) * (2 * a * x) +
      a * (s * (2 * y + 2 / 5 - 2 * a) + 2 / 5 * y - 2 * y ^ 2 + 2 * a ^ 2 - 6 / 5 * a) :=
    add_nonneg h_term1 (mul_nonneg (by linarith) h_quad)
  have h_prod : 0 ≤ 4 * a * (s ^ 3 - 2 * a ^ 2 * s + a ^ 3 - appendixF2 a x y) := by
    rw [h_id]; exact mul_nonneg ht h_inner
  by_contra hlt
  push Not at hlt
  have : 4 * a * (s ^ 3 - 2 * a ^ 2 * s + a ^ 3 - appendixF2 a x y) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith

/-- Constrained upper bound on `appendixF2` over `x ∈ [0, y - 1 / 5]` and `y ∈ [0, 1 - a]`. -/
theorem appendixF2_le {d a x y : ℝ}
    (hd : d ∈ Set.Icc (17 / 50 : ℝ) (7 / 20))
    (ha : a ∈ Set.Icc (1 / 3 : ℝ) (2 / 5))
    (hx : x ∈ Set.Icc 0 (y - 1 / 5)) (hy : y ∈ Set.Icc 0 (1 - a))
    (hxy : y ^ 2 / 2 + a * x + a / 5 = d) :
    appendixF2 a x y ≤ a ^ 3 + (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2) :=
  appendixF2_le_of_nonneg hd ha hx hy.1 hxy

/-! ### Bound for `appendixF3` -/

/-- Endpoint evaluation of `appendixF3` at `x = a` and `y = Real.sqrt (2 * d + a ^ 2) - a`. -/
theorem appendixF3_eq_at_endpoint {d a : ℝ} (hda : 0 ≤ 2 * d + a ^ 2) :
    appendixF3 a a (Real.sqrt (2 * d + a ^ 2) - a) =
      a ^ 3 + (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2) := by
  rw [appendixF3_def]
  set s := Real.sqrt (2 * d + a ^ 2)
  have hs2 : s ^ 2 = 2 * d + a ^ 2 := Real.sq_sqrt hda
  calc
    1 / 5 * (s - a + a) ^ 2 + (s - a - 1 / 5) * (a + (s - a)) ^ 2 +
        a * (s - a) ^ 2 + (a - a) * (1 / 5 : ℝ) ^ 2
      = a ^ 3 + (s ^ 2 - 2 * a ^ 2) * s := by ring
    _ = a ^ 3 + (2 * d - a ^ 2) * s := by rw [hs2]; ring

/-- Positivity certificate for the cubic cofactor `Q3` in `appendixF3_le_of_nonneg`. -/
private lemma appendixF3_Q3_nonneg {d a s y : ℝ}
    (hd₁ : 17 / 50 ≤ d) (hd₂ : d ≤ 7 / 20)
    (ha₁ : 1 / 3 ≤ a) (ha₂ : a ≤ 2 / 5)
    (hy0 : 0 ≤ y) (hy_lb : s - a ≤ y)
    (hs_lb : 8 / 9 ≤ s) (_hs_ub : s ≤ 93 / 100) (hs2 : s ^ 2 = 2 * d + a ^ 2)
    (hy2_le : y ^ 2 ≤ 2 * d - 2 * a / 5) :
    0 ≤ -a ^ 3 - a ^ 2 * s + 5 * a ^ 2 * y - 8 / 5 * a ^ 2 + a * s ^ 2 - 2 * a * s * y -
        a * y ^ 2 - 2 / 25 * a + s ^ 3 - 3 * s ^ 2 * y + 4 / 5 * s ^ 2 + s * y ^ 2 -
        2 / 25 * s + y ^ 3 - 2 / 25 * y := by
  have hy_ub_calc : y ≤ ((2 * d - 2 * a / 5) + (37 / 50 : ℝ) ^ 2) / (37 / 25) := by
    have hsq : 0 ≤ (y - 37 / 50) ^ 2 := sq_nonneg _
    have h_exp : (y - 37 / 50) ^ 2 = y ^ 2 - (37 / 25) * y + (37 / 50 : ℝ) ^ 2 := by ring
    linarith
  let y_ub : ℝ := ((2 * d - 2 * a / 5) + (37 / 50 : ℝ) ^ 2) / (37 / 25)
  have hy_ub : y ≤ y_ub := hy_ub_calc
  have hy_ub_lb : (1 / 2 : ℝ) ≤ y_ub := by dsimp [y_ub]; linarith
  let Q3 : ℝ := -a ^ 3 - a ^ 2 * s + 5 * a ^ 2 * y - 8 / 5 * a ^ 2 + a * s ^ 2 - 2 * a * s * y -
      a * y ^ 2 - 2 / 25 * a + s ^ 3 - 3 * s ^ 2 * y + 4 / 5 * s ^ 2 + s * y ^ 2 -
      2 / 25 * s + y ^ 3 - 2 / 25 * y
  have hQ3_sub : Q3 = y ^ 3 + (s - a) * y ^ 2 + (2 * a ^ 2 - 2 * a * s - 6 * d - 2 / 25) * y +
      (-4 / 5 * a ^ 2 + 2 * a * d + 2 * d * s + 8 / 5 * d - 2 / 25 * a - 2 / 25 * s) := by
    have h_diff : Q3 - (y ^ 3 + (s - a) * y ^ 2 + (2 * a ^ 2 - 2 * a * s - 6 * d - 2 / 25) * y +
        (-4 / 5 * a ^ 2 + 2 * a * d + 2 * d * s + 8 / 5 * d - 2 / 25 * a - 2 / 25 * s)) =
        (s + a - 3 * y + 4 / 5) * (s ^ 2 - 2 * d - a ^ 2) := by
      dsimp [Q3]; ring
    have hz : s ^ 2 - 2 * d - a ^ 2 = 0 := by linarith
    rw [hz, mul_zero] at h_diff
    linarith
  have h_sq1 : 0 ≤ (y - 18 / 25) ^ 2 * (y + 36 / 25) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have h_sq2 : 0 ≤ (s - a) * (y - 18 / 25) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h_mc : 0 ≤ (2 / 5 - a) * (2 * (s - a) * y - 9 / 20) := by
    have h_p1 : 0 ≤ (s - a - 12 / 25) * y := mul_nonneg (by linarith) hy0
    have h_p2 : 0 ≤ (12 / 25 : ℝ) * (y - 12 / 25) := mul_nonneg (by norm_num) (by linarith)
    have h_id_mc : 2 * (s - a) * y - 288 / 625 =
        2 * ((s - a - 12 / 25) * y + (12 / 25 : ℝ) * (y - 12 / 25)) := by ring
    exact mul_nonneg (by linarith) (by linarith)
  let W3 : ℝ := (3 * (18 / 25 : ℝ) ^ 2 * y - 2 * (18 / 25 : ℝ) ^ 3) +
      (s - a) * (2 * (18 / 25 : ℝ) * y - (18 / 25 : ℝ) ^ 2) -
      (4 / 5) * (s - a) * y + (9 / 20) * (2 / 5 - a) +
      (-6 * d - 2 / 25) * y +
      (-4 / 5 * a ^ 2 + 2 * a * d + 2 * d * s + 8 / 5 * d - 2 / 25 * a - 2 / 25 * s)
  have hQ3_decomp : Q3 = (y - 18 / 25) ^ 2 * (y + 36 / 25) + (s - a) * (y - 18 / 25) ^ 2 +
      (2 / 5 - a) * (2 * (s - a) * y - 9 / 20) + W3 := by
    rw [hQ3_sub]; dsimp [W3]; ring
  have hW3 : 0 ≤ W3 := by
    have hp1 : 0 ≤ (6 * d + 2 / 25 - 972 / 625 - (16 / 25) * (s - a)) * (y_ub - y) :=
      mul_nonneg (by linarith) (by linarith)
    have hp2 : 0 ≤ ((16 / 25) * y_ub - (18 / 25 : ℝ) ^ 2 + 2 * d - 2 / 25) * (s - 8 / 9) :=
      mul_nonneg (by linarith) (by linarith)
    have hp3 : 0 ≤ (116 / 185 : ℝ) * (a - 1 / 3) * (2 / 5 - a) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    have hp4 : 0 ≤ (300 / 37 : ℝ) * (d - 17 / 50) * (7 / 20 - d) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    have hp5 : 0 ≤ (102 / 37 : ℝ) * (a - 1 / 3) * (d - 17 / 50) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    have hR3 : 0 ≤ (269213 / 832500 : ℝ) * (2 / 5 - a) +
        (12581 / 16650 : ℝ) * (7 / 20 - d) + 577 / 4625000 := by
      have h1 : 0 ≤ (269213 / 832500 : ℝ) * (2 / 5 - a) := mul_nonneg (by norm_num) (by linarith)
      have h2 : 0 ≤ (12581 / 16650 : ℝ) * (7 / 20 - d) := mul_nonneg (by norm_num) (by linarith)
      linarith
    have hW3_eq : W3 =
        (6 * d + 2 / 25 - 972 / 625 - (16 / 25) * (s - a)) * (y_ub - y) +
          ((16 / 25) * y_ub - (18 / 25 : ℝ) ^ 2 + 2 * d - 2 / 25) * (s - 8 / 9) +
          (116 / 185 : ℝ) * (a - 1 / 3) * (2 / 5 - a) +
          (300 / 37 : ℝ) * (d - 17 / 50) * (7 / 20 - d) +
          (102 / 37 : ℝ) * (a - 1 / 3) * (d - 17 / 50) +
          ((269213 / 832500 : ℝ) * (2 / 5 - a) +
            (12581 / 16650 : ℝ) * (7 / 20 - d) + 577 / 4625000) := by
      dsimp [W3, y_ub]; ring
    rw [hW3_eq]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hp1 hp2) hp3) hp4) hp5) hR3
  change 0 ≤ Q3
  rw [hQ3_decomp]
  exact add_nonneg (add_nonneg (add_nonneg h_sq1 h_sq2) h_mc) hW3

/-- Constrained upper bound on `appendixF3` assuming only `0 ≤ y` (without `y ≤ 1 - a`). -/
theorem appendixF3_le_of_nonneg {d a x y : ℝ}
    (hd : d ∈ Set.Icc (17 / 50 : ℝ) (7 / 20))
    (ha : a ∈ Set.Icc (1 / 3 : ℝ) (2 / 5))
    (hx : x ∈ Set.Icc 0 a) (hy0 : 0 ≤ y)
    (hxy : y ^ 2 / 2 + x * y + a / 5 - x / 5 = d) :
    appendixF3 a x y ≤ a ^ 3 + (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2) := by
  rcases hd with ⟨hd₁, hd₂⟩
  rcases ha with ⟨ha₁, ha₂⟩
  rcases hx with ⟨hx₁, hx₂⟩
  set s := Real.sqrt (2 * d + a ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * d + a ^ 2 := Real.sq_sqrt (add_nonneg (by linarith) (sq_nonneg a))
  have ha_sq₁ : (1 / 3 : ℝ) ^ 2 ≤ a ^ 2 := sq_le_sq_of_nonneg_le (by norm_num) ha₁
  have ha_sq₂ : a ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := sq_le_sq_of_le_nonneg (by linarith) ha₂
  have hs_lb : (8 / 9 : ℝ) ≤ s :=
    le_of_sq_le_sq_nonneg hs_nonneg (by linarith)
  have hs_ub : s ≤ 93 / 100 :=
    le_of_sq_le_sq_nonneg (by norm_num) (by linarith)
  have hy_gt : (9 / 20 : ℝ) < y := by
    by_contra hle
    push Not at hle
    have h1 : y ^ 2 ≤ (9 / 20 : ℝ) ^ 2 := sq_le_sq_of_le_nonneg hy0 hle
    have h2 : x * (y - 1 / 5) ≤ (2 / 5) * (9 / 20 - 1 / 5) := by
      by_cases hy5 : y - 1 / 5 ≤ 0
      · have : x * (y - 1 / 5) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx₁ hy5
        linarith
      · push Not at hy5
        have h_step1 : x * (y - 1 / 5) ≤ (2 / 5) * (y - 1 / 5) :=
          mul_le_mul_of_nonneg_right (by linarith) hy5.le
        linarith
    have hxy_lin : y ^ 2 + 2 * (x * (y - 1 / 5)) + 2 * a / 5 = 2 * d := by linarith
    linarith
  have hG3 : (y + a) ^ 2 - s ^ 2 - 2 * (y - 1 / 5) * (a - x) = 0 := by
    have : (y + a) ^ 2 - (2 * d + a ^ 2) - 2 * (y - 1 / 5) * (a - x) =
        2 * (y ^ 2 / 2 + x * y + a / 5 - x / 5 - d) := by ring
    linarith
  set t := y + a - s
  have ht : 0 ≤ t := by
    have ht_mul : t * (y + a + s) = 2 * (y - 1 / 5) * (a - x) := by
      have : t * (y + a + s) = (y + a) ^ 2 - s ^ 2 := by dsimp [t]; ring
      linarith
    have h_pos : 0 < y + a + s := by linarith
    have h_rhs : 0 ≤ 2 * (y - 1 / 5) * (a - x) :=
      mul_nonneg (by linarith) (by linarith)
    by_contra hlt
    push Not at hlt
    have : t * (y + a + s) < 0 := mul_neg_of_neg_of_pos hlt h_pos
    linarith
  have hy_lb : s - a ≤ y := by dsimp [t] at ht; linarith
  have hy2_le : y ^ 2 ≤ 2 * d - 2 * a / 5 := by
    have h_p : 0 ≤ x * (y - 1 / 5) := mul_nonneg hx₁ (by linarith)
    have h_eq : y ^ 2 + 2 * (x * (y - 1 / 5)) + 2 * a / 5 = 2 * d := by linarith
    linarith
  have h_rhs_eq : a ^ 3 + (2 * d - a ^ 2) * s = s ^ 3 - 2 * a ^ 2 * s + a ^ 3 := by
    have : 2 * d - a ^ 2 = s ^ 2 - 2 * a ^ 2 := by linarith
    rw [this]; ring
  have hQ3_nonneg := appendixF3_Q3_nonneg hd₁ hd₂ ha₁ ha₂ hy0 hy_lb hs_lb hs_ub hs2 hy2_le
  have h_id : 4 * (y - 1 / 5) * (s ^ 3 - 2 * a ^ 2 * s + a ^ 3 - appendixF3 a x y) =
      t * (-a ^ 3 - a ^ 2 * s + 5 * a ^ 2 * y - 8 / 5 * a ^ 2 + a * s ^ 2 - 2 * a * s * y -
        a * y ^ 2 - 2 / 25 * a + s ^ 3 - 3 * s ^ 2 * y + 4 / 5 * s ^ 2 + s * y ^ 2 -
        2 / 25 * s + y ^ 3 - 2 / 25 * y) +
        (a ^ 2 + 2 / 5 * a - s ^ 2 - 2 * x * y + 2 / 5 * x - 5 * y ^ 2 + 4 / 5 * y + 2 / 25) *
          ((y + a) ^ 2 - s ^ 2 - 2 * (y - 1 / 5) * (a - x)) := by
    rw [appendixF3_def]; dsimp [t]; ring
  rw [h_rhs_eq]
  rw [hG3, mul_zero, add_zero] at h_id
  have h_prod : 0 ≤ 4 * (y - 1 / 5) * (s ^ 3 - 2 * a ^ 2 * s + a ^ 3 - appendixF3 a x y) := by
    rw [h_id]; exact mul_nonneg ht hQ3_nonneg
  by_contra hlt
  push Not at hlt
  have : 4 * (y - 1 / 5) * (s ^ 3 - 2 * a ^ 2 * s + a ^ 3 - appendixF3 a x y) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith

/-- Constrained upper bound on `appendixF3` over `x ∈ [0, a]` and `y ∈ [0, 1 - a]`. -/
theorem appendixF3_le {d a x y : ℝ}
    (hd : d ∈ Set.Icc (17 / 50 : ℝ) (7 / 20))
    (ha : a ∈ Set.Icc (1 / 3 : ℝ) (2 / 5))
    (hx : x ∈ Set.Icc 0 a) (hy : y ∈ Set.Icc 0 (1 - a))
    (hxy : y ^ 2 / 2 + x * y + a / 5 - x / 5 = d) :
    appendixF3 a x y ≤ a ^ 3 + (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2) :=
  appendixF3_le_of_nonneg hd ha hx hy.1 hxy

/-! ### Strict bound for `appendixF4` -/

/-- Linear lower-bound helper for `4 * (a ^ 3 + (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2))` on
`d ∈ [17 / 50, 7 / 20]` and `a ∈ [1 / 3, 2 / 5]`. -/
private lemma linear_le_four_mul_rhs {d a : ℝ}
    (hd : d ∈ Set.Icc (17 / 50 : ℝ) (7 / 20))
    (ha : a ∈ Set.Icc (1 / 3 : ℝ) (2 / 5)) :
    -(10794 / 10000 : ℝ) - (23 / 150) * a + (971 / 100) * d ≤
      4 * (a ^ 3 + (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2)) := by
  rcases hd with ⟨hd₁, hd₂⟩
  rcases ha with ⟨ha₁, ha₂⟩
  have ha_sq₁ : (1 / 3 : ℝ) ^ 2 ≤ a ^ 2 := sq_le_sq_of_nonneg_le (by norm_num) ha₁
  have ha_sq₂ : a ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := sq_le_sq_of_le_nonneg (by linarith) ha₂
  have hs_sec : (2 * d + a ^ 2 + (8 / 9 : ℝ) * (116 / 125)) / ((8 / 9 : ℝ) + 116 / 125) ≤
      Real.sqrt (2 * d + a ^ 2) :=
    add_mul_div_le_sqrt (by norm_num) (by linarith) (by linarith)
  have h_mul : 4 * (2 * d - a ^ 2) *
      ((2 * d + a ^ 2 + (8 / 9 : ℝ) * (116 / 125)) / ((8 / 9 : ℝ) + 116 / 125)) ≤
      4 * (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2) :=
    mul_le_mul_of_nonneg_left hs_sec (by linarith)
  have h_sep : 4 * a ^ 3 + 4 * (2 * d - a ^ 2) *
      ((2 * d + a ^ 2 + (8 / 9 : ℝ) * (116 / 125)) / ((8 / 9 : ℝ) + 116 / 125)) -
      (-(10794 / 10000 : ℝ) - (23 / 150) * a + (971 / 100) * d) =
      (4 * a ^ 3 - (1125 / 511 : ℝ) * a ^ 4 - (928 / 511 : ℝ) * a ^ 2 + (23 / 150) * a) +
        ((4500 / 511 : ℝ) * d ^ 2 + ((1856 / 511 : ℝ) - 971 / 100) * d + 10794 / 10000) := by
    ring
  have ha_part : -(305701 / 10000000 : ℝ) ≤
      4 * a ^ 3 - (1125 / 511 : ℝ) * a ^ 4 - (928 / 511 : ℝ) * a ^ 2 + (23 / 150) * a := by
    have h_div : (4 * a ^ 3 - (1125 / 511 : ℝ) * a ^ 4 - (928 / 511 : ℝ) * a ^ 2 +
        (23 / 150) * a) -
        (-(842831 / 27594000 : ℝ) + (2 / 2555 : ℝ) * (a - 11 / 30)) =
        (a - 11 / 30) ^ 2 *
          ((1125 / 511 : ℝ) * (a - 1 / 3) * (2 / 5 - a) +
            (-(1125 / 511 : ℝ) * ((11 / 15) * a - 2 / 15) +
              (4 - (2250 / 511 : ℝ) * (11 / 30)) * a +
              (8 * (11 / 30 : ℝ) - (3375 / 511 : ℝ) * (11 / 30) ^ 2 - 928 / 511))) := by
      ring
    have h_q1 : 0 ≤ (1125 / 511 : ℝ) * (a - 1 / 3) * (2 / 5 - a) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    have h_qpos : 0 ≤ (1125 / 511 : ℝ) * (a - 1 / 3) * (2 / 5 - a) +
        (-(1125 / 511 : ℝ) * ((11 / 15) * a - 2 / 15) +
          (4 - (2250 / 511 : ℝ) * (11 / 30)) * a +
          (8 * (11 / 30 : ℝ) - (3375 / 511 : ℝ) * (11 / 30) ^ 2 - 928 / 511)) := by
      linarith
    have h_sq : 0 ≤ (a - 11 / 30) ^ 2 *
        ((1125 / 511 : ℝ) * (a - 1 / 3) * (2 / 5 - a) +
          (-(1125 / 511 : ℝ) * ((11 / 15) * a - 2 / 15) +
            (4 - (2250 / 511 : ℝ) * (11 / 30)) * a +
            (8 * (11 / 30 : ℝ) - (3375 / 511 : ℝ) * (11 / 30) ^ 2 - 928 / 511))) :=
      mul_nonneg (sq_nonneg _) h_qpos
    linarith
  have hd_part : (306798 / 10000000 : ℝ) ≤
      (4500 / 511 : ℝ) * d ^ 2 + ((1856 / 511 : ℝ) - 971 / 100) * d + 10794 / 10000 := by
    have h_eq : (4500 / 511 : ℝ) * d ^ 2 + ((1856 / 511 : ℝ) - 971 / 100) * d +
        10794 / 10000 =
        (4500 / 511 : ℝ) * (d - 69 / 200) ^ 2 +
          ((4500 / 511 : ℝ) * ((69 / 100) * d - (69 / 200) ^ 2) +
            ((1856 / 511 : ℝ) - 971 / 100) * d + 10794 / 10000) := by
      ring
    have h_sq : 0 ≤ (4500 / 511 : ℝ) * (d - 69 / 200) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  linarith

/-- Strict upper bound on `appendixF4` over `x ∈ [1 - a / 2 - (1 - 2 * d) / (2 * a), 2 * d - 1 / 4]`
and `y ∈ [0, 1 - a]` with `x ≤ y` and `y ^ 2 / 2 + (1 - y) * x = d`. -/
theorem appendixF4_lt {d a x y : ℝ}
    (hd : d ∈ Set.Icc (17 / 50 : ℝ) (7 / 20))
    (ha : a ∈ Set.Icc (1 / 3 : ℝ) (2 / 5))
    (hx : x ∈ Set.Icc (1 - a / 2 - (1 - 2 * d) / (2 * a)) (2 * d - 1 / 4))
    (hy : y ∈ Set.Icc 0 (1 - a)) (hyx : x ≤ y)
    (hxy : y ^ 2 / 2 + (1 - y) * x = d) :
    appendixF4 x y < a ^ 3 + (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2) := by
  rcases hd with ⟨hd₁, hd₂⟩
  rcases ha with ⟨ha₁, ha₂⟩
  rcases hx with ⟨hx₁, hx₂⟩
  rcases hy with ⟨_hy₁, hy₂⟩
  have _ := hx₁
  have hy_half : (1 / 2 : ℝ) ≤ y := by
    by_contra hlt
    push Not at hlt
    have h_step1 : (y - 1 / 2) * (y / 2 + 1 / 2 - 2 * d) =
        (1 - y) * (2 * d - 1 / 4 - x) + (y ^ 2 / 2 + (1 - y) * x - d) := by ring
    have h_nonneg : 0 ≤ (1 - y) * (2 * d - 1 / 4 - x) + (y ^ 2 / 2 + (1 - y) * x - d) := by
      have hp : 0 ≤ (1 - y) * (2 * d - 1 / 4 - x) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hy_le_4d : y ≤ 4 * d - 1 := by
      by_contra hgt
      push Not at hgt
      have h_neg : (y - 1 / 2) * (y / 2 + 1 / 2 - 2 * d) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
    have hy_le_25 : y ≤ 2 / 5 := by linarith
    have h_step2 : (8 / 25 : ℝ) - (y ^ 2 / 2 + (1 - y) * x) =
        (1 - y) * (y - x) + (2 / 5 - y) * (8 / 5 - y) / 2 := by ring
    have hp_a : 0 ≤ (1 - y) * (y - x) := mul_nonneg (by linarith) (by linarith)
    have hp_b : 0 ≤ (2 / 5 - y) * (8 / 5 - y) / 2 := by
      have : 0 ≤ (2 / 5 - y) * (8 / 5 - y) := mul_nonneg (by linarith) (by linarith)
      linarith
    linarith
  set s := Real.sqrt (2 * d + a ^ 2)
  have hs2 : s ^ 2 = 2 * d + a ^ 2 := Real.sq_sqrt (add_nonneg (by linarith) (sq_nonneg a))
  have hG4 : y ^ 2 + 2 * (1 - y) * x - (s ^ 2 - a ^ 2) = 0 := by
    have : y ^ 2 + 2 * (1 - y) * x - (2 * d + a ^ 2 - a ^ 2) =
        2 * (y ^ 2 / 2 + (1 - y) * x - d) := by ring
    linarith
  have h_rhs_eq : a ^ 3 + (2 * d - a ^ 2) * s = s ^ 3 - 2 * a ^ 2 * s + a ^ 3 := by
    have : 2 * d - a ^ 2 = s ^ 2 - 2 * a ^ 2 := by linarith
    rw [this]; ring
  set Q4 := -a ^ 4 - 4 * a ^ 3 * y + 4 * a ^ 3 + 2 * a ^ 2 * s ^ 2 + 8 * a ^ 2 * s * y -
      8 * a ^ 2 * s - 4 * a ^ 2 * y ^ 2 + 2 * a ^ 2 - s ^ 4 - 4 * s ^ 3 * y + 4 * s ^ 3 +
      4 * s ^ 2 * y ^ 2 - 2 * s ^ 2 + y ^ 4 - 4 * y ^ 3 + 2 * y ^ 2
  have h_id : 4 * (1 - y) * (s ^ 3 - 2 * a ^ 2 * s + a ^ 3 - appendixF4 x y) =
      Q4 + (a ^ 2 - s ^ 2 + 2 * x * y - 2 * x + 3 * y ^ 2 - 2) *
        (y ^ 2 + 2 * (1 - y) * x - (s ^ 2 - a ^ 2)) := by
    rw [appendixF4_def]; dsimp [Q4]; ring
  rw [hG4, mul_zero, add_zero] at h_id
  have hQ4_sub : Q4 = (1 - y) * (4 * (a ^ 3 + (2 * d - a ^ 2) * s)) +
      (y ^ 4 - 4 * y ^ 3 + (8 * d + 2) * y ^ 2 - 4 * d ^ 2 - 4 * d) := by
    have h_diff : Q4 - ((1 - y) * (4 * (a ^ 3 + (2 * d - a ^ 2) * s)) +
        (y ^ 4 - 4 * y ^ 3 + (8 * d + 2) * y ^ 2 - 4 * d ^ 2 - 4 * d)) =
        -(s ^ 2 - 2 * d - a ^ 2) * (s ^ 2 + 4 * s * y - 4 * s - a ^ 2 - 4 * y ^ 2 + 2 * d + 2) := by
      dsimp [Q4]; ring
    have hz : s ^ 2 - 2 * d - a ^ 2 = 0 := by linarith
    rw [hz, neg_zero, zero_mul] at h_diff
    linarith
  set L : ℝ := -(10794 / 10000 : ℝ) - (23 / 150) * a + (971 / 100) * d
  have hL : L ≤ 4 * (a ^ 3 + (2 * d - a ^ 2) * s) :=
    linear_le_four_mul_rhs ⟨hd₁, hd₂⟩ ⟨ha₁, ha₂⟩
  have hL_mul : (1 - y) * L ≤ (1 - y) * (4 * (a ^ 3 + (2 * d - a ^ 2) * s)) :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have hd_sec : 0 ≤ 4 * (d - 17 / 50) * (7 / 20 - d) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hQ4_pos : 0 < Q4 := by
    by_cases hy_mid : y ≤ 7 / 12
    · set r : ℝ := 13 / 25
      have h_tan : (r ^ 4 - 4 * r ^ 3 + (26 / 5) * r ^ 2) +
          (4 * r ^ 3 - 12 * r ^ 2 + (52 / 5) * r) * (y - r) ≤
          y ^ 4 - 4 * y ^ 3 + (26 / 5) * y ^ 2 := by
        have h_eq : (y ^ 4 - 4 * y ^ 3 + (26 / 5) * y ^ 2) -
            ((r ^ 4 - 4 * r ^ 3 + (26 / 5) * r ^ 2) +
              (4 * r ^ 3 - 12 * r ^ 2 + (52 / 5) * r) * (y - r)) =
            (y - r) ^ 2 * (y ^ 2 + (2 * r - 4) * y + (3 * r ^ 2 - 8 * r + 26 / 5)) := by ring
        have h_fac : 0 ≤ y ^ 2 + (2 * r - 4) * y + (3 * r ^ 2 - 8 * r + 26 / 5) := by
          have : 0 ≤ y ^ 2 := sq_nonneg y
          dsimp [r]; linarith
        have h_sq : 0 ≤ (y - r) ^ 2 * (y ^ 2 + (2 * r - 4) * y + (3 * r ^ 2 - 8 * r + 26 / 5)) :=
          mul_nonneg (sq_nonneg _) h_fac
        linarith
      have h_sec_y2 : y ^ 2 ≤ (13 / 12 : ℝ) * y - 7 / 24 := by
        have h_eq : (13 / 12 : ℝ) * y - 7 / 24 - y ^ 2 = (y - 1 / 2) * (7 / 12 - y) := by ring
        have h_p : 0 ≤ (y - 1 / 2) * (7 / 12 - y) := mul_nonneg (by linarith) (by linarith)
        linarith
      have h_conc : (8 * d - 16 / 5) * ((13 / 12 : ℝ) * y - 7 / 24) ≤ (8 * d - 16 / 5) * y ^ 2 :=
        mul_le_mul_of_nonpos_left h_sec_y2 (by linarith)
      set U1 := (1 - y) * L + (r ^ 4 - 4 * r ^ 3 + (26 / 5) * r ^ 2) +
          (4 * r ^ 3 - 12 * r ^ 2 + (52 / 5) * r) * (y - r) +
          (8 * d - 16 / 5) * ((13 / 12 : ℝ) * y - 7 / 24) - 4 * d ^ 2 - 4 * d
      have hU1_le : U1 ≤ Q4 := by dsimp [U1]; linarith
      have hU1_pos : 0 < U1 := by
        set E11 : ℝ := (-23 / 300 : ℝ) * a + (19 / 200 : ℝ) * d - 9053 / 6250000
        set E12 : ℝ := (-23 / 360 : ℝ) * a + (29 / 3600 : ℝ) * d + 3009221 / 112500000
        have h_aff : U1 =
            12 * (7 / 12 - y) * (4 * (d - 17 / 50) * (7 / 20 - d) + E11) +
              12 * (y - 1 / 2) * (4 * (d - 17 / 50) * (7 / 20 - d) + E12) := by
          dsimp [U1, L, r, E11, E12]; ring
        have he1_lin : 0 < E11 := by dsimp [E11]; linarith
        have he2_lin : 0 < E12 := by dsimp [E12]; linarith
        have he1 : 0 < 4 * (d - 17 / 50) * (7 / 20 - d) + E11 :=
          add_pos_of_nonneg_of_pos hd_sec he1_lin
        have he2 : 0 < 4 * (d - 17 / 50) * (7 / 20 - d) + E12 :=
          add_pos_of_nonneg_of_pos hd_sec he2_lin
        by_cases hy_eq : y = 1 / 2
        · rw [h_aff, hy_eq]; norm_num; exact he1
        · have hy_gt_half : 1 / 2 < y := lt_of_le_of_ne hy_half (Ne.symm hy_eq)
          have hp1 : 0 ≤ 12 * (7 / 12 - y) * (4 * (d - 17 / 50) * (7 / 20 - d) + E11) :=
            mul_nonneg (by linarith) he1.le
          have hp2 : 0 < 12 * (y - 1 / 2) * (4 * (d - 17 / 50) * (7 / 20 - d) + E12) :=
            mul_pos (by linarith) he2
          linarith
      linarith
    · push Not at hy_mid
      set r : ℝ := 61 / 100
      have hy_twothirds : y ≤ 2 / 3 := by linarith
      have h_tan : (r ^ 4 - 4 * r ^ 3 + (26 / 5) * r ^ 2) +
          (4 * r ^ 3 - 12 * r ^ 2 + (52 / 5) * r) * (y - r) ≤
          y ^ 4 - 4 * y ^ 3 + (26 / 5) * y ^ 2 := by
        have h_eq : (y ^ 4 - 4 * y ^ 3 + (26 / 5) * y ^ 2) -
            ((r ^ 4 - 4 * r ^ 3 + (26 / 5) * r ^ 2) +
              (4 * r ^ 3 - 12 * r ^ 2 + (52 / 5) * r) * (y - r)) =
            (y - r) ^ 2 * (y ^ 2 + (2 * r - 4) * y + (3 * r ^ 2 - 8 * r + 26 / 5)) := by ring
        have h_fac : 0 ≤ y ^ 2 + (2 * r - 4) * y + (3 * r ^ 2 - 8 * r + 26 / 5) := by
          have h_p : 0 ≤ (y - 7 / 12) ^ 2 := sq_nonneg _
          have h_id_f : y ^ 2 + (2 * r - 4) * y + (3 * r ^ 2 - 8 * r + 26 / 5) =
              (y - 7 / 12) ^ 2 + (7 / 6 + 2 * r - 4) * y +
                (3 * r ^ 2 - 8 * r + 26 / 5 - (7 / 12 : ℝ) ^ 2) := by ring
          dsimp [r] at h_id_f ⊢; linarith
        have h_sq : 0 ≤ (y - r) ^ 2 * (y ^ 2 + (2 * r - 4) * y + (3 * r ^ 2 - 8 * r + 26 / 5)) :=
          mul_nonneg (sq_nonneg _) h_fac
        linarith
      have h_sec_y2 : y ^ 2 ≤ (5 / 4 : ℝ) * y - 7 / 18 := by
        have h_eq : (5 / 4 : ℝ) * y - 7 / 18 - y ^ 2 = (y - 7 / 12) * (2 / 3 - y) := by ring
        have h_p : 0 ≤ (y - 7 / 12) * (2 / 3 - y) := mul_nonneg (by linarith) (by linarith)
        linarith
      have h_conc : (8 * d - 16 / 5) * ((5 / 4 : ℝ) * y - 7 / 18) ≤ (8 * d - 16 / 5) * y ^ 2 :=
        mul_le_mul_of_nonpos_left h_sec_y2 (by linarith)
      set U2 := (1 - y) * L + (r ^ 4 - 4 * r ^ 3 + (26 / 5) * r ^ 2) +
          (4 * r ^ 3 - 12 * r ^ 2 + (52 / 5) * r) * (y - r) +
          (8 * d - 16 / 5) * ((5 / 4 : ℝ) * y - 7 / 18) - 4 * d ^ 2 - 4 * d
      have hU2_le : U2 ≤ Q4 := by dsimp [U2]; linarith
      have hU2_pos : 0 < U2 := by
        set E21 : ℝ := (-23 / 360 : ℝ) * a + (29 / 3600 : ℝ) * d + 25652593 / 900000000
        set E22 : ℝ := (-23 / 450 : ℝ) * a + (29 / 900 : ℝ) * d + 15611893 / 900000000
        have h_aff : U2 =
            12 * (2 / 3 - y) * (4 * (d - 17 / 50) * (7 / 20 - d) + E21) +
              12 * (y - 7 / 12) * (4 * (d - 17 / 50) * (7 / 20 - d) + E22) := by
          dsimp [U2, L, r, E21, E22]; ring
        have he1_lin : 0 < E21 := by dsimp [E21]; linarith
        have he2_lin : 0 < E22 := by dsimp [E22]; linarith
        have he1 : 0 < 4 * (d - 17 / 50) * (7 / 20 - d) + E21 :=
          add_pos_of_nonneg_of_pos hd_sec he1_lin
        have he2 : 0 < 4 * (d - 17 / 50) * (7 / 20 - d) + E22 :=
          add_pos_of_nonneg_of_pos hd_sec he2_lin
        have hp1 : 0 ≤ 12 * (2 / 3 - y) * (4 * (d - 17 / 50) * (7 / 20 - d) + E21) :=
          mul_nonneg (by linarith) he1.le
        have hp2 : 0 < 12 * (y - 7 / 12) * (4 * (d - 17 / 50) * (7 / 20 - d) + E22) :=
          mul_pos (by linarith) he2
        rw [h_aff]
        exact add_pos_of_nonneg_of_pos hp1 hp2
      linarith
  rw [h_rhs_eq]
  have h1y_pos : 0 < 4 * (1 - y) := by linarith
  by_contra hlt
  push Not at hlt
  have : 4 * (1 - y) * (s ^ 3 - 2 * a ^ 2 * s + a ^ 3 - appendixF4 x y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1y_pos.le (by linarith)
  linarith

/-! ### Perturbed / asymptotic Lipschitz wrappers for Sections 4 and 5 -/

/-- Explicit `O(δ)` perturbation wrapper for `appendixF1`: for `x, y ∈ [0, 1]` with `x ≤ a + δ`
and `|y ^ 2 / 2 + x * y + a ^ 2 - a * x - d| ≤ δ`, `appendixF1 a x y` exceeds the exact optimum by
at most `120 * δ`. -/
theorem appendixF1_le_add_error {d a x y δ : ℝ}
    (hd : d ∈ Set.Icc (17 / 50 : ℝ) (7 / 20))
    (ha : a ∈ Set.Icc (17 / 100 : ℝ) (23 / 100))
    (hδ : 0 ≤ δ) (hx : x ∈ Set.Icc 0 1) (hx_ub : x ≤ a + δ) (hy : y ∈ Set.Icc 0 1)
    (hxy : |y ^ 2 / 2 + x * y + a ^ 2 - a * x - d| ≤ δ) :
    appendixF1 a x y ≤
      a ^ 3 + (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2) + 120 * δ := by
  rcases hd with ⟨hd₁, hd₂⟩
  rcases ha with ⟨ha₁, ha₂⟩
  rcases hx with ⟨hx₀, hx₁⟩
  rcases hy with ⟨hy₀, hy₁⟩
  set x₁ := min x a
  have hx₁_mem : x₁ ∈ Set.Icc 0 a := ⟨le_min hx₀ (by linarith), min_le_right x a⟩
  have hx₁_le_one : x₁ ≤ 1 := le_trans (min_le_left x a) hx₁
  have hx_diff_nonneg : 0 ≤ x - x₁ := sub_nonneg.mpr (min_le_left x a)
  have hx_diff : |x - x₁| ≤ δ := by
    rw [abs_of_nonneg hx_diff_nonneg]
    rcases le_total x a with hxa | hax
    · simp [x₁, hxa, hδ]
    · simp [x₁, hax]; linarith
  have ha_sq₂ : a ^ 2 ≤ (23 / 100 : ℝ) ^ 2 := sq_le_sq_of_le_nonneg (by linarith) ha₂
  set disc := x₁ ^ 2 + 2 * a * x₁ + 2 * d - 2 * a ^ 2
  have hdisc_lb : (x₁ + 1 / 2) ^ 2 ≤ disc := by
    have h_diff : disc - (x₁ + 1 / 2) ^ 2 = (2 * d - 2 * a ^ 2 - 1 / 4) - (1 - 2 * a) * x₁ := by
      dsimp [disc]; ring
    have hx₁_a : (1 - 2 * a) * x₁ ≤ (1 - 2 * a) * a :=
      mul_le_mul_of_nonneg_left hx₁_mem.2 (by linarith)
    linarith
  have hdisc_nonneg : 0 ≤ disc := le_trans (sq_nonneg _) hdisc_lb
  set y₁ := -x₁ + Real.sqrt disc
  have hy₁_half : (1 / 2 : ℝ) ≤ y₁ := by
    have hsq : x₁ + 1 / 2 ≤ Real.sqrt disc :=
      le_of_sq_le_sq_nonneg (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hdisc_nonneg]; exact hdisc_lb)
    dsimp [y₁]; linarith
  have hy₁_le_one : y₁ ≤ 1 := by
    have hdisc_ub : disc ≤ (x₁ + 1) ^ 2 := by
      have : (x₁ + 1) ^ 2 - disc = 2 * (1 - a) * x₁ + (1 - 2 * d + 2 * a ^ 2) := by
        dsimp [disc]; ring
      have hp1 : 0 ≤ 2 * (1 - a) * x₁ := mul_nonneg (by linarith) hx₁_mem.1
      have hp2 : 0 ≤ 2 * a ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      linarith
    have hsq : Real.sqrt disc ≤ x₁ + 1 :=
      le_of_sq_le_sq_nonneg (by linarith [hx₁_mem.1])
        (by rw [Real.sq_sqrt hdisc_nonneg]; exact hdisc_ub)
    dsimp [y₁]; linarith
  have hxy₁ : y₁ ^ 2 / 2 + x₁ * y₁ + a ^ 2 - a * x₁ = d := by
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_nonneg
    have h1 : (y₁ + x₁) ^ 2 = disc := by dsimp [y₁]; linarith
    dsimp [disc] at h1
    linarith
  have h_opt := appendixF1_le_of_nonneg ⟨hd₁, hd₂⟩ ⟨ha₁, ha₂⟩ hx₁_mem (by linarith) hxy₁
  have hy_diff : |y - y₁| ≤ 8 * δ := by
    have h_eq : (y - y₁) * ((y + y₁) / 2 + x₁) =
        (y ^ 2 / 2 + x * y + a ^ 2 - a * x - d) - (x - x₁) * (y - a) := by
      linarith
    have h_abs_rhs : |(y ^ 2 / 2 + x * y + a ^ 2 - a * x - d) - (x - x₁) * (y - a)| ≤ 2 * δ := by
      have h_ya : |y - a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h_prod : |(x - x₁) * (y - a)| ≤ δ := by
        rw [abs_mul]
        calc
          |x - x₁| * |y - a| ≤ δ * 1 := mul_le_mul hx_diff h_ya (abs_nonneg _) hδ
          _ = δ := mul_one δ
      calc
        |(y ^ 2 / 2 + x * y + a ^ 2 - a * x - d) - (x - x₁) * (y - a)| ≤
            |y ^ 2 / 2 + x * y + a ^ 2 - a * x - d| + |(x - x₁) * (y - a)| := abs_sub _ _
        _ ≤ δ + δ := add_le_add hxy h_prod
        _ = 2 * δ := by ring
    have h_abs_lhs : |(y - y₁) * ((y + y₁) / 2 + x₁)| ≤ 2 * δ := h_eq ▸ h_abs_rhs
    have h_res := abs_le_of_mul_le_abs (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by linarith [hx₁_mem.1]) h_abs_lhs
    linarith
  have h_lip_x : |appendixF1 a x y - appendixF1 a x₁ y| ≤ 8 * δ := by
    have h_fac : appendixF1 a x y - appendixF1 a x₁ y =
        (x - x₁) * ((y - a) * (x + x₁) + 3 * y ^ 2 - 2 * a * y - a ^ 2) := by
      rw [appendixF1_def, appendixF1_def]; ring
    have h_b1 : |(y - a) * (x + x₁)| ≤ 2 := by
      rw [abs_mul]
      have h_ya : |y - a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h_xx : |x + x₁| ≤ 2 := abs_le.mpr ⟨by linarith [hx₁_mem.1], by linarith⟩
      linarith [mul_le_mul h_ya h_xx (abs_nonneg _) (by norm_num)]
    have h_b2 : 0 ≤ 3 * y ^ 2 := mul_nonneg (by norm_num) (sq_nonneg y)
    have h_b2u : 3 * y ^ 2 ≤ 3 := by linarith [sq_le_one_of_Icc hy₀ hy₁]
    have h_b3 : 0 ≤ 2 * a * y := by positivity
    have h_b3u : 2 * a * y ≤ 2 := by
      linarith [mul_le_one_of_Icc (by linarith : a ≤ 1) hy₀ hy₁]
    have h_b4 : 0 ≤ a ^ 2 := sq_nonneg a
    have h_b4u : a ^ 2 ≤ 1 := by linarith
    have h_coef : |(y - a) * (x + x₁) + 3 * y ^ 2 - 2 * a * y - a ^ 2| ≤ 8 := by
      have h1 := abs_le.mp h_b1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [h_fac, abs_mul]
    calc
      |x - x₁| * |(y - a) * (x + x₁) + 3 * y ^ 2 - 2 * a * y - a ^ 2| ≤ δ * 8 :=
        mul_le_mul hx_diff h_coef (abs_nonneg _) hδ
      _ = 8 * δ := by ring
  have h_lip_y : |appendixF1 a x₁ y - appendixF1 a x₁ y₁| ≤ 14 * (8 * δ) := by
    have h_fac : appendixF1 a x₁ y - appendixF1 a x₁ y₁ =
        (y - y₁) *
          (x₁ ^ 2 + (3 * (y + y₁) - 2 * a) * x₁ + y ^ 2 + y * y₁ + y₁ ^ 2 + 2 * a ^ 2) := by
      rw [appendixF1_def, appendixF1_def]; ring
    have hx₁_sq : x₁ ^ 2 ≤ 1 := sq_le_one_of_Icc hx₁_mem.1 hx₁_le_one
    have hy_sq : y ^ 2 ≤ 1 := sq_le_one_of_Icc hy₀ hy₁
    have hy₁_sq : y₁ ^ 2 ≤ 1 := sq_le_one_of_Icc (by linarith) hy₁_le_one
    have hyy₁ : y * y₁ ≤ 1 := mul_le_one_of_Icc hy₁ (by linarith) hy₁_le_one
    have h_abs_c : |x₁ ^ 2 + (3 * (y + y₁) - 2 * a) * x₁ + y ^ 2 + y * y₁ + y₁ ^ 2 + 2 * a ^ 2| ≤
        14 := by
      have hm1 : |(3 * (y + y₁) - 2 * a) * x₁| ≤ 8 := by
        rw [abs_mul]
        have ha_b : |3 * (y + y₁) - 2 * a| ≤ 8 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hx_b : |x₁| ≤ 1 := abs_le.mpr ⟨by linarith [hx₁_mem.1], hx₁_le_one⟩
        linarith [mul_le_mul ha_b hx_b (abs_nonneg _) (by norm_num)]
      have hm2 : 0 ≤ x₁ ^ 2 := sq_nonneg _
      have hm3 : 0 ≤ y ^ 2 := sq_nonneg _
      have hm4 : 0 ≤ y * y₁ := mul_nonneg hy₀ (by linarith)
      have hm5 : 0 ≤ y₁ ^ 2 := sq_nonneg _
      have hm6 : 0 ≤ 2 * a ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      rw [abs_le]
      constructor <;> linarith [abs_le.mp hm1]
    rw [h_fac, abs_mul]
    calc
      |y - y₁| * |x₁ ^ 2 + (3 * (y + y₁) - 2 * a) * x₁ + y ^ 2 + y * y₁ + y₁ ^ 2 + 2 * a ^ 2| ≤
          (8 * δ) * 14 := mul_le_mul hy_diff h_abs_c (abs_nonneg _) (by linarith)
      _ = 14 * (8 * δ) := by ring
  have h1 := (abs_le.mp h_lip_x).2
  have h2 := (abs_le.mp h_lip_y).2
  linarith

/-- Explicit `O(δ)` perturbation wrapper for `appendixF2`: for `x, y ∈ [0, 1]` with
`x ≤ y - 1 / 5 + δ` and `|y ^ 2 / 2 + a * x + a / 5 - d| ≤ δ`, `appendixF2 a x y` exceeds the
exact optimum by at most `110 * δ`. -/
theorem appendixF2_le_add_error {d a x y δ : ℝ}
    (hd : d ∈ Set.Icc (17 / 50 : ℝ) (7 / 20))
    (ha : a ∈ Set.Icc (1 / 3 : ℝ) (2 / 5))
    (hδ : 0 ≤ δ) (hx : x ∈ Set.Icc 0 1) (hx_ub : x ≤ y - 1 / 5 + δ) (hy : y ∈ Set.Icc 0 1)
    (hxy : |y ^ 2 / 2 + a * x + a / 5 - d| ≤ δ) :
    appendixF2 a x y ≤
      a ^ 3 + (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2) + 110 * δ := by
  rcases hd with ⟨hd₁, hd₂⟩
  rcases ha with ⟨ha₁, ha₂⟩
  rcases hx with ⟨hx₀, hx₁⟩
  rcases hy with ⟨hy₀, hy₁⟩
  set s := Real.sqrt (2 * d + a ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * d + a ^ 2 := Real.sq_sqrt (add_nonneg (by linarith) (sq_nonneg a))
  have ha_sq₁ : (1 / 3 : ℝ) ^ 2 ≤ a ^ 2 := sq_le_sq_of_nonneg_le (by norm_num) ha₁
  have hs_lb : (8 / 9 : ℝ) ≤ s := le_of_sq_le_sq_nonneg hs_nonneg (by linarith)
  set θ := s - a - 1 / 5
  have hθ_pos : (1 / 4 : ℝ) ≤ θ := by dsimp [θ]; linarith
  set x₁ := min x θ
  have hx₁_nonneg : 0 ≤ x₁ := le_min hx₀ (by linarith)
  have hx₁_le_θ : x₁ ≤ θ := min_le_right x θ
  have hx₁_le_one : x₁ ≤ 1 := le_trans (min_le_left x θ) hx₁
  set disc := 2 * (d - a * x₁ - a / 5)
  have hdisc_lb : (s - a) ^ 2 ≤ disc := by
    have h_eq : disc - (s - a) ^ 2 = 2 * a * (θ - x₁) := by dsimp [disc, θ]; linarith
    have hp : 0 ≤ 2 * a * (θ - x₁) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hdisc_nonneg : 0 ≤ disc := le_trans (sq_nonneg _) hdisc_lb
  set y₁ := Real.sqrt disc
  have hy₁_lb : s - a ≤ y₁ :=
    le_of_sq_le_sq_nonneg (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hdisc_nonneg]; exact hdisc_lb)
  have hy₁_ge_25 : (2 / 5 : ℝ) ≤ y₁ := by linarith
  have hy₁_le_one : y₁ ≤ 1 := by
    have hdisc_ub : disc ≤ 1 ^ 2 := by
      have : 0 ≤ a * x₁ := mul_nonneg (by linarith) hx₁_nonneg
      dsimp [disc]; linarith
    exact le_of_sq_le_sq_nonneg (by norm_num) (by rw [Real.sq_sqrt hdisc_nonneg]; exact hdisc_ub)
  have hx₁_mem : x₁ ∈ Set.Icc 0 (y₁ - 1 / 5) := ⟨hx₁_nonneg, by dsimp [θ] at hx₁_le_θ; linarith⟩
  have hxy₁ : y₁ ^ 2 / 2 + a * x₁ + a / 5 = d := by
    have hsq : y₁ ^ 2 = disc := Real.sq_sqrt hdisc_nonneg
    dsimp [disc] at hsq
    linarith
  have h_opt := appendixF2_le_of_nonneg ⟨hd₁, hd₂⟩ ⟨ha₁, ha₂⟩ hx₁_mem (by linarith) hxy₁
  have hx_diff : |x - x₁| ≤ 3 * δ := by
    have hx_nonneg : 0 ≤ x - x₁ := sub_nonneg.mpr (min_le_left x θ)
    rw [abs_of_nonneg hx_nonneg]
    by_cases hxt : x ≤ θ
    · simp [x₁, hxt, hδ]
    · push Not at hxt
      have hx₁_eq : x₁ = θ := min_eq_right hxt.le
      have hy₁_eq : y₁ = x₁ + 1 / 5 := by
        have h_eq : disc = (s - a) ^ 2 := by
          have : disc - (s - a) ^ 2 = 2 * a * (θ - x₁) := by dsimp [disc, θ]; linarith
          rw [hx₁_eq, sub_self, mul_zero] at this
          linarith
        have hy₁_sq : y₁ ^ 2 = (s - a) ^ 2 := by rw [Real.sq_sqrt hdisc_nonneg, h_eq]
        have h_sa_nonneg : 0 ≤ s - a := by linarith
        have hy₁_le : y₁ ≤ s - a := le_of_sq_le_sq_nonneg h_sa_nonneg (by linarith)
        dsimp [θ] at hx₁_eq; linarith
      by_cases hxd : x - x₁ ≤ δ
      · linarith
      · push Not at hxd
        have hy_gt : y₁ < y := by linarith
        have h_sub : (y - y₁) * ((y + y₁) / 2) + a * (x - x₁) = y ^ 2 / 2 + a * x + a / 5 - d := by
          linarith
        have hp_y : 0 ≤ (y - y₁) * ((y + y₁) / 2) := mul_nonneg (by linarith) (by linarith)
        have h_ax : a * (x - x₁) ≤ δ := by linarith [(abs_le.mp hxy).2]
        have h_a3 : (1 / 3 : ℝ) * (x - x₁) ≤ a * (x - x₁) :=
          mul_le_mul_of_nonneg_right ha₁ hx_nonneg
        linarith
  have hy_diff : |y - y₁| ≤ 15 * δ := by
    have h_eq : (y - y₁) * ((y + y₁) / 2) = (y ^ 2 / 2 + a * x + a / 5 - d) - a * (x - x₁) := by
      linarith
    have h_abs_a : |a * (x - x₁)| ≤ 2 * δ := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      calc
        a * |x - x₁| ≤ (2 / 5) * (3 * δ) := mul_le_mul ha₂ hx_diff (abs_nonneg _) (by norm_num)
        _ ≤ 2 * δ := by linarith
    have h_abs_rhs : |(y ^ 2 / 2 + a * x + a / 5 - d) - a * (x - x₁)| ≤ 3 * δ := by
      calc
        |(y ^ 2 / 2 + a * x + a / 5 - d) - a * (x - x₁)| ≤
            |y ^ 2 / 2 + a * x + a / 5 - d| + |a * (x - x₁)| := abs_sub _ _
        _ ≤ δ + 2 * δ := add_le_add hxy h_abs_a
        _ = 3 * δ := by ring
    have h_abs_lhs : |(y - y₁) * ((y + y₁) / 2)| ≤ 3 * δ := h_eq ▸ h_abs_rhs
    have h_res := abs_le_of_mul_le_abs (by norm_num : (0 : ℝ) ≤ 1 / 5) (by linarith) h_abs_lhs
    linarith
  have h_lip_x : |appendixF2 a x y - appendixF2 a x₁ y| ≤ 6 * (3 * δ) := by
    have h_fac : appendixF2 a x y - appendixF2 a x₁ y =
        (x - x₁) * (a * (x + x₁ + 2 / 5) + 2 * a * y + a ^ 2) := by
      rw [appendixF2_def, appendixF2_def]; ring
    have ha_sq : a ^ 2 ≤ 1 := sq_le_one_of_Icc (by linarith) (by linarith)
    have h_c1 : a * (x + x₁ + 2 / 5) ≤ 3 := by
      have : a ≤ 1 := by linarith
      have : x + x₁ + 2 / 5 ≤ 3 := by linarith
      exact le_trans (mul_le_mul_of_nonneg_left this (by linarith)) (by linarith)
    have h_c2 : 2 * a * y ≤ 2 := by
      linarith [mul_le_one_of_Icc (by linarith : a ≤ 1) hy₀ hy₁]
    have h_coef : |a * (x + x₁ + 2 / 5) + 2 * a * y + a ^ 2| ≤ 6 := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    rw [h_fac, abs_mul]
    calc
      |x - x₁| * |a * (x + x₁ + 2 / 5) + 2 * a * y + a ^ 2| ≤ (3 * δ) * 6 :=
        mul_le_mul hx_diff h_coef (abs_nonneg _) (by linarith)
      _ = 6 * (3 * δ) := by ring
  have h_lip_y : |appendixF2 a x₁ y - appendixF2 a x₁ y₁| ≤ 6 * (15 * δ) := by
    have h_fac : appendixF2 a x₁ y - appendixF2 a x₁ y₁ =
        (y - y₁) * (2 * a * (x₁ + 1 / 5) + y ^ 2 + y * y₁ + y₁ ^ 2) := by
      rw [appendixF2_def, appendixF2_def]; ring
    have h_c1 : 2 * a * (x₁ + 1 / 5) ≤ 3 := by
      have : a * (x₁ + 1 / 5) ≤ 1 * (1 + 1 / 5) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      linarith
    have h_c2 : y ^ 2 ≤ 1 := sq_le_one_of_Icc hy₀ hy₁
    have h_c3 : y * y₁ ≤ 1 := mul_le_one_of_Icc hy₁ (by linarith) hy₁_le_one
    have h_c4 : y₁ ^ 2 ≤ 1 := sq_le_one_of_Icc (by linarith) hy₁_le_one
    have h_coef : |2 * a * (x₁ + 1 / 5) + y ^ 2 + y * y₁ + y₁ ^ 2| ≤ 6 := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    rw [h_fac, abs_mul]
    calc
      |y - y₁| * |2 * a * (x₁ + 1 / 5) + y ^ 2 + y * y₁ + y₁ ^ 2| ≤ (15 * δ) * 6 :=
        mul_le_mul hy_diff h_coef (abs_nonneg _) (by linarith)
      _ = 6 * (15 * δ) := by ring
  have h1 := (abs_le.mp h_lip_x).2
  have h2 := (abs_le.mp h_lip_y).2
  linarith

/-- Explicit `O(δ)` perturbation wrapper for `appendixF3`: for `x, y ∈ [0, 1]` with `x ≤ a + δ`
and `|y ^ 2 / 2 + x * y + a / 5 - x / 5 - d| ≤ δ`, `appendixF3 a x y` exceeds the exact optimum by
at most `130 * δ`. -/
theorem appendixF3_le_add_error {d a x y δ : ℝ}
    (hd : d ∈ Set.Icc (17 / 50 : ℝ) (7 / 20))
    (ha : a ∈ Set.Icc (1 / 3 : ℝ) (2 / 5))
    (hδ : 0 ≤ δ) (hx : x ∈ Set.Icc 0 1) (hx_ub : x ≤ a + δ) (hy : y ∈ Set.Icc 0 1)
    (hxy : |y ^ 2 / 2 + x * y + a / 5 - x / 5 - d| ≤ δ) :
    appendixF3 a x y ≤
      a ^ 3 + (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2) + 130 * δ := by
  rcases hd with ⟨hd₁, hd₂⟩
  rcases ha with ⟨ha₁, ha₂⟩
  rcases hx with ⟨hx₀, hx₁⟩
  rcases hy with ⟨hy₀, hy₁⟩
  set x₁ := min x a
  have hx₁_mem : x₁ ∈ Set.Icc 0 a := ⟨le_min hx₀ (by linarith), min_le_right x a⟩
  have hx₁_le_one : x₁ ≤ 1 := le_trans (min_le_left x a) hx₁
  have hx_diff_nonneg : 0 ≤ x - x₁ := sub_nonneg.mpr (min_le_left x a)
  have hx_diff : |x - x₁| ≤ δ := by
    rw [abs_of_nonneg hx_diff_nonneg]
    rcases le_total x a with hxa | hax
    · simp [x₁, hxa, hδ]
    · simp [x₁, hax]; linarith
  set disc := x₁ ^ 2 + 2 / 5 * x₁ + 2 * d - 2 / 5 * a
  have hdisc_lb : (x₁ + 9 / 20) ^ 2 ≤ disc := by
    have h_diff : disc - (x₁ + 9 / 20) ^ 2 = 2 * d - 2 / 5 * a - 81 / 400 - 1 / 2 * x₁ := by
      dsimp [disc]; ring
    linarith [hx₁_mem.2]
  have hdisc_nonneg : 0 ≤ disc := le_trans (sq_nonneg _) hdisc_lb
  set y₁ := -x₁ + Real.sqrt disc
  have hy₁_lb : (9 / 20 : ℝ) ≤ y₁ := by
    have hsq : x₁ + 9 / 20 ≤ Real.sqrt disc :=
      le_of_sq_le_sq_nonneg (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hdisc_nonneg]; exact hdisc_lb)
    dsimp [y₁]; linarith
  have hy₁_le_one : y₁ ≤ 1 := by
    have hdisc_ub : disc ≤ (x₁ + 1) ^ 2 := by
      have : (x₁ + 1) ^ 2 - disc = 8 / 5 * x₁ + 1 - 2 * d + 2 / 5 * a := by
        dsimp [disc]; ring
      linarith [hx₁_mem.1]
    have hsq : Real.sqrt disc ≤ x₁ + 1 :=
      le_of_sq_le_sq_nonneg (by linarith [hx₁_mem.1])
        (by rw [Real.sq_sqrt hdisc_nonneg]; exact hdisc_ub)
    dsimp [y₁]; linarith
  have hxy₁ : y₁ ^ 2 / 2 + x₁ * y₁ + a / 5 - x₁ / 5 = d := by
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_nonneg
    have h1 : (y₁ + x₁) ^ 2 = disc := by dsimp [y₁]; linarith
    dsimp [disc] at h1
    linarith
  have h_opt := appendixF3_le_of_nonneg ⟨hd₁, hd₂⟩ ⟨ha₁, ha₂⟩ hx₁_mem (by linarith) hxy₁
  have hy_diff : |y - y₁| ≤ 10 * δ := by
    have h_eq : (y - y₁) * ((y + y₁) / 2 + x₁) =
        (y ^ 2 / 2 + x * y + a / 5 - x / 5 - d) - (x - x₁) * (y - 1 / 5) := by
      linarith
    have h_abs_rhs : |(y ^ 2 / 2 + x * y + a / 5 - x / 5 - d) - (x - x₁) * (y - 1 / 5)| ≤
        2 * δ := by
      have h_y5 : |y - 1 / 5| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h_prod : |(x - x₁) * (y - 1 / 5)| ≤ δ := by
        rw [abs_mul]
        calc
          |x - x₁| * |y - 1 / 5| ≤ δ * 1 := mul_le_mul hx_diff h_y5 (abs_nonneg _) hδ
          _ = δ := mul_one δ
      calc
        |(y ^ 2 / 2 + x * y + a / 5 - x / 5 - d) - (x - x₁) * (y - 1 / 5)| ≤
            |y ^ 2 / 2 + x * y + a / 5 - x / 5 - d| + |(x - x₁) * (y - 1 / 5)| := abs_sub _ _
        _ ≤ δ + δ := add_le_add hxy h_prod
        _ = 2 * δ := by ring
    have h_abs_lhs : |(y - y₁) * ((y + y₁) / 2 + x₁)| ≤ 2 * δ := h_eq ▸ h_abs_rhs
    have h_res := abs_le_of_mul_le_abs (by norm_num : (0 : ℝ) ≤ 1 / 5)
      (by linarith [hx₁_mem.1]) h_abs_lhs
    linarith
  have h_lip_x : |appendixF3 a x y - appendixF3 a x₁ y| ≤ 7 * δ := by
    have h_fac : appendixF3 a x y - appendixF3 a x₁ y =
        (x - x₁) * ((y - 1 / 5) * (x + x₁) + 3 * y ^ 2 - 2 / 5 * y - 1 / 25) := by
      rw [appendixF3_def, appendixF3_def]; ring
    have h_b1 : |(y - 1 / 5) * (x + x₁)| ≤ 2 := by
      rw [abs_mul]
      have h_ya : |y - 1 / 5| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h_xx : |x + x₁| ≤ 2 := abs_le.mpr ⟨by linarith [hx₁_mem.1], by linarith⟩
      linarith [mul_le_mul h_ya h_xx (abs_nonneg _) (by norm_num)]
    have h_b2 : 0 ≤ 3 * y ^ 2 := mul_nonneg (by norm_num) (sq_nonneg y)
    have h_b3 : 3 * y ^ 2 ≤ 3 := by linarith [sq_le_one_of_Icc hy₀ hy₁]
    have h_coef : |(y - 1 / 5) * (x + x₁) + 3 * y ^ 2 - 2 / 5 * y - 1 / 25| ≤ 7 := by
      have h1 := abs_le.mp h_b1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [h_fac, abs_mul]
    calc
      |x - x₁| * |(y - 1 / 5) * (x + x₁) + 3 * y ^ 2 - 2 / 5 * y - 1 / 25| ≤ δ * 7 :=
        mul_le_mul hx_diff h_coef (abs_nonneg _) hδ
      _ = 7 * δ := by ring
  have h_lip_y : |appendixF3 a x₁ y - appendixF3 a x₁ y₁| ≤ 12 * (10 * δ) := by
    have h_fac : appendixF3 a x₁ y - appendixF3 a x₁ y₁ =
        (y - y₁) *
          (x₁ ^ 2 + (3 * (y + y₁) - 2 / 5) * x₁ + y ^ 2 + y * y₁ + y₁ ^ 2 + 2 / 5 * a) := by
      rw [appendixF3_def, appendixF3_def]; ring
    have hx₁_sq : x₁ ^ 2 ≤ 1 := sq_le_one_of_Icc hx₁_mem.1 hx₁_le_one
    have hy_sq : y ^ 2 ≤ 1 := sq_le_one_of_Icc hy₀ hy₁
    have hy₁_sq : y₁ ^ 2 ≤ 1 := sq_le_one_of_Icc (by linarith) hy₁_le_one
    have hyy₁ : y * y₁ ≤ 1 := mul_le_one_of_Icc hy₁ (by linarith) hy₁_le_one
    have hm1 : |(3 * (y + y₁) - 2 / 5) * x₁| ≤ 7 := by
      rw [abs_mul]
      have ha_b : |3 * (y + y₁) - 2 / 5| ≤ 7 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hx_b : |x₁| ≤ 1 := abs_le.mpr ⟨by linarith [hx₁_mem.1], hx₁_le_one⟩
      linarith [mul_le_mul ha_b hx_b (abs_nonneg _) (by norm_num)]
    have h_coef :
        |x₁ ^ 2 + (3 * (y + y₁) - 2 / 5) * x₁ + y ^ 2 + y * y₁ + y₁ ^ 2 + 2 / 5 * a| ≤ 12 := by
      have h_x1_nonneg : 0 ≤ x₁ ^ 2 := sq_nonneg _
      have h_y_nonneg : 0 ≤ y ^ 2 := sq_nonneg _
      have h_yy1_nonneg : 0 ≤ y * y₁ := mul_nonneg hy₀ (by linarith)
      have h_y1_nonneg : 0 ≤ y₁ ^ 2 := sq_nonneg _
      rw [abs_le]
      constructor <;> linarith [abs_le.mp hm1]
    rw [h_fac, abs_mul]
    calc
      |y - y₁| * |x₁ ^ 2 + (3 * (y + y₁) - 2 / 5) * x₁ + y ^ 2 + y * y₁ + y₁ ^ 2 + 2 / 5 * a| ≤
          (10 * δ) * 12 := mul_le_mul hy_diff h_coef (abs_nonneg _) (by linarith)
      _ = 12 * (10 * δ) := by ring
  have h1 := (abs_le.mp h_lip_x).2
  have h2 := (abs_le.mp h_lip_y).2
  linarith

/-- Explicit `O(δ)` perturbation wrapper for `appendixF4`: for `x, y ∈ [0, 1]` with
`1 - a / 2 - (1 - 2 * d) / (2 * a) - δ ≤ x ≤ 2 * d - 1 / 4 + δ`, `x ≤ y + δ`, and
`|y ^ 2 / 2 + (1 - y) * x - d| ≤ δ`, `appendixF4 x y` exceeds the exact bound by at most
`1000 * δ`. -/
theorem appendixF4_le_add_error {d a x y δ : ℝ}
    (hd : d ∈ Set.Icc (17 / 50 : ℝ) (7 / 20))
    (ha : a ∈ Set.Icc (1 / 3 : ℝ) (2 / 5))
    (hδ : 0 ≤ δ) (hx : x ∈ Set.Icc 0 1)
    (hx_lb : 1 - a / 2 - (1 - 2 * d) / (2 * a) - δ ≤ x)
    (hx_ub : x ≤ 2 * d - 1 / 4 + δ)
    (hy : y ∈ Set.Icc 0 1) (hyx : x ≤ y + δ)
    (hxy : |y ^ 2 / 2 + (1 - y) * x - d| ≤ δ) :
    appendixF4 x y ≤
      a ^ 3 + (2 * d - a ^ 2) * Real.sqrt (2 * d + a ^ 2) + 1000 * δ := by
  rcases hd with ⟨hd₁, hd₂⟩
  rcases ha with ⟨ha₁, ha₂⟩
  rcases hx with ⟨hx₀, hx₁⟩
  rcases hy with ⟨hy₀, hy₁⟩
  set x_L := 1 - a / 2 - (1 - 2 * d) / (2 * a)
  set x_R := 2 * d - 1 / 4
  have h2a_pos : (0 : ℝ) < 2 * a := by linarith
  have h2a_ne : (2 * a : ℝ) ≠ 0 := h2a_pos.ne'
  have hxL_nonneg : 0 ≤ x_L := by
    have h_num : (1 - 2 * d) / (2 * a) ≤ 1 / 2 := by
      rw [div_le_iff₀ h2a_pos]
      linarith
    dsimp [x_L]; linarith
  have hxR_le_one : x_R ≤ 1 := by dsimp [x_R]; linarith
  have hxL_le_hxR : x_L ≤ x_R := by
    have h_diff : 2 * a * (x_R - x_L) = 4 * a * d - 5 / 2 * a + a ^ 2 + 1 - 2 * d := by
      dsimp [x_L, x_R]; field_simp [h2a_ne]; ring
    have h_exp : 4 * a * d - 5 / 2 * a + a ^ 2 + 1 - 2 * d =
        1 / 50 + 3 / 10 * (2 / 5 - a) + 2 / 5 * (7 / 20 - d) +
          (2 / 5 - a) ^ 2 + 4 * (2 / 5 - a) * (7 / 20 - d) := by
      ring
    have hp1 : 0 ≤ (2 / 5 - a) ^ 2 := sq_nonneg _
    have hp2 : 0 ≤ 4 * (2 / 5 - a) * (7 / 20 - d) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    have h_pos_num : 0 ≤ 4 * a * d - 5 / 2 * a + a ^ 2 + 1 - 2 * d := by linarith
    by_contra hlt
    push Not at hlt
    have : 2 * a * (x_R - x_L) < 0 := mul_neg_of_pos_of_neg h2a_pos (by linarith)
    linarith
  set x₁ := min (max x x_L) x_R
  have hx₁_mem : x₁ ∈ Set.Icc x_L x_R :=
    ⟨le_min (le_max_right x x_L) hxL_le_hxR, min_le_right _ x_R⟩
  have hx₁_01 : x₁ ∈ Set.Icc 0 1 := ⟨le_trans hxL_nonneg hx₁_mem.1, le_trans hx₁_mem.2 hxR_le_one⟩
  have hx_diff : |x - x₁| ≤ δ := by
    rw [abs_le]
    rcases le_total x x_L with h1 | h1
    · have h_eq : x₁ = x_L := by
        change min (max x x_L) x_R = x_L
        rw [max_eq_right h1, min_eq_left hxL_le_hxR]
      rw [h_eq]; constructor <;> linarith
    · rcases le_total x x_R with h2 | h2
      · have h_eq : x₁ = x := by
          change min (max x x_L) x_R = x
          rw [max_eq_left h1, min_eq_left h2]
        rw [h_eq]; constructor <;> linarith
      · have h_eq : x₁ = x_R := by
          change min (max x x_L) x_R = x_R
          rw [max_eq_left h1, min_eq_right h2]
        rw [h_eq]; constructor <;> linarith
  set disc := x₁ ^ 2 - 2 * x₁ + 2 * d
  have hdisc_lb : (3 / 4 - 2 * d) ^ 2 ≤ disc := by
    have h_id : disc - (3 / 4 - 2 * d) ^ 2 = (x_R - x₁) * ((5 / 4 - 2 * d) + (1 - x₁)) := by
      dsimp [disc, x_R]; ring
    have hp : 0 ≤ (x_R - x₁) * ((5 / 4 - 2 * d) + (1 - x₁)) :=
      mul_nonneg (by linarith [hx₁_mem.2]) (by linarith [hx₁_01.2])
    linarith
  have hdisc_nonneg : 0 ≤ disc := le_trans (sq_nonneg _) hdisc_lb
  set y₁ := x₁ + Real.sqrt disc
  have hsqrt_lb : (1 / 20 : ℝ) ≤ Real.sqrt disc := by
    have h_sq_lb : (3 / 4 - 2 * d) ^ 2 ≤ Real.sqrt disc ^ 2 := by
      rw [Real.sq_sqrt hdisc_nonneg]; exact hdisc_lb
    have h_34 : 3 / 4 - 2 * d ≤ Real.sqrt disc :=
      le_of_sq_le_sq_nonneg (Real.sqrt_nonneg _) h_sq_lb
    linarith
  have hy₁_ge_x₁ : x₁ ≤ y₁ := by dsimp [y₁]; linarith
  have hy₁_le_one_sub_a : y₁ ≤ 1 - a := by
    have h_rem : 0 ≤ 1 - a - x₁ := by dsimp [x_R] at hx₁_mem; linarith [hx₁_mem.2]
    have h_sq : disc ≤ (1 - a - x₁) ^ 2 := by
      have h_mul : 2 * a * (x₁ - x_L) = (1 - a - x₁) ^ 2 - disc := by
        dsimp [disc, x_L]; field_simp [h2a_ne]; ring
      have hp : 0 ≤ 2 * a * (x₁ - x_L) := mul_nonneg h2a_pos.le (by linarith [hx₁_mem.1])
      linarith
    have h_sqrt : Real.sqrt disc ≤ 1 - a - x₁ :=
      le_of_sq_le_sq_nonneg h_rem (by rw [Real.sq_sqrt hdisc_nonneg]; exact h_sq)
    dsimp [y₁]; linarith
  have hy₁_01 : y₁ ∈ Set.Icc 0 1 :=
    ⟨le_trans hx₁_01.1 hy₁_ge_x₁, le_trans hy₁_le_one_sub_a (by linarith)⟩
  have hxy₁ : y₁ ^ 2 / 2 + (1 - y₁) * x₁ = d := by
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_nonneg
    have h1 : (y₁ - x₁) ^ 2 = disc := by dsimp [y₁]; linarith
    dsimp [disc] at h1
    linarith
  have h_opt := appendixF4_lt ⟨hd₁, hd₂⟩ ⟨ha₁, ha₂⟩ hx₁_mem
    ⟨hy₁_01.1, hy₁_le_one_sub_a⟩ hy₁_ge_x₁ hxy₁
  have hy_diff : |y - y₁| ≤ 160 * δ := by
    by_cases hδ_big : (1 / 80 : ℝ) ≤ δ
    · have h_abs : |y - y₁| ≤ 1 := abs_le.mpr ⟨by linarith [hy₁_01.2], by linarith [hy₁_01.1]⟩
      linarith
    · push Not at hδ_big
      have h_eq : (y - y₁) * ((y + y₁) / 2 - x₁) =
          (y ^ 2 / 2 + (1 - y) * x - d) - (1 - y) * (x - x₁) := by
        linarith
      have h_abs_rhs : |(y ^ 2 / 2 + (1 - y) * x - d) - (1 - y) * (x - x₁)| ≤ 2 * δ := by
        have h_1y : |1 - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h_prod : |(1 - y) * (x - x₁)| ≤ δ := by
          rw [abs_mul]
          calc
            |1 - y| * |x - x₁| ≤ 1 * δ := mul_le_mul h_1y hx_diff (abs_nonneg _) (by norm_num)
            _ = δ := one_mul δ
        calc
          |(y ^ 2 / 2 + (1 - y) * x - d) - (1 - y) * (x - x₁)| ≤
              |y ^ 2 / 2 + (1 - y) * x - d| + |(1 - y) * (x - x₁)| := abs_sub _ _
          _ ≤ δ + δ := add_le_add hxy h_prod
          _ = 2 * δ := by ring
      have h_yx₁ : -2 * δ ≤ y - x₁ := by
        have h1 := (abs_le.mp hx_diff).1
        linarith
      have h_den : (1 / 80 : ℝ) ≤ (y + y₁) / 2 - x₁ := by
        have hy₁_gap : (1 / 20 : ℝ) ≤ y₁ - x₁ := by dsimp [y₁]; linarith
        linarith
      have h_abs_lhs : |(y - y₁) * ((y + y₁) / 2 - x₁)| ≤ 2 * δ := h_eq ▸ h_abs_rhs
      have h_res := abs_le_of_mul_le_abs (by norm_num : (0 : ℝ) ≤ 1 / 80) h_den h_abs_lhs
      linarith
  have h_lip_x : |appendixF4 x y - appendixF4 x₁ y| ≤ 4 * δ := by
    have h_fac : appendixF4 x y - appendixF4 x₁ y =
        (x - x₁) * ((1 - y) * (x + x₁) + 1 - y ^ 2) := by
      rw [appendixF4_def, appendixF4_def]; ring
    have hy_sq : y ^ 2 ≤ 1 := sq_le_one_of_Icc hy₀ hy₁
    have h_b1 : (1 - y) * (x + x₁) ≤ 2 := by
      have : (1 - y) * (x + x₁) ≤ 1 * 2 :=
        mul_le_mul (by linarith) (by linarith [hx₁_01.2]) (by linarith [hx₁_01.1]) (by norm_num)
      linarith
    have h_coef : |(1 - y) * (x + x₁) + 1 - y ^ 2| ≤ 4 := by
      have hp1 : 0 ≤ (1 - y) * (x + x₁) := mul_nonneg (by linarith) (by linarith [hx₁_01.1])
      have hp2 : 0 ≤ 1 - y ^ 2 := by linarith
      rw [abs_of_nonneg (by linarith)]
      linarith [sq_nonneg y]
    rw [h_fac, abs_mul]
    calc
      |x - x₁| * |(1 - y) * (x + x₁) + 1 - y ^ 2| ≤ δ * 4 :=
        mul_le_mul hx_diff h_coef (abs_nonneg _) hδ
      _ = 4 * δ := by ring
  have h_lip_y : |appendixF4 x₁ y - appendixF4 x₁ y₁| ≤ 6 * (160 * δ) := by
    have h_fac : appendixF4 x₁ y - appendixF4 x₁ y₁ =
        (y - y₁) * (-x₁ ^ 2 - (y + y₁) * x₁ + y ^ 2 + y * y₁ + y₁ ^ 2) := by
      rw [appendixF4_def, appendixF4_def]; ring
    have hx₁_sq : x₁ ^ 2 ≤ 1 := sq_le_one_of_Icc hx₁_01.1 hx₁_01.2
    have hy_sq : y ^ 2 ≤ 1 := sq_le_one_of_Icc hy₀ hy₁
    have hy₁_sq : y₁ ^ 2 ≤ 1 := sq_le_one_of_Icc hy₁_01.1 hy₁_01.2
    have hyy₁ : y * y₁ ≤ 1 := mul_le_one_of_Icc hy₁ hy₁_01.1 hy₁_01.2
    have h_yx : (y + y₁) * x₁ ≤ 2 := by
      have : (y + y₁) * x₁ ≤ 2 * 1 :=
        mul_le_mul (by linarith [hy₁_01.2]) hx₁_01.2 hx₁_01.1 (by norm_num)
      linarith
    have h_coef : |-x₁ ^ 2 - (y + y₁) * x₁ + y ^ 2 + y * y₁ + y₁ ^ 2| ≤ 6 := by
      have hp1 : 0 ≤ x₁ ^ 2 := sq_nonneg _
      have hp2 : 0 ≤ (y + y₁) * x₁ := mul_nonneg (by linarith [hy₁_01.1]) hx₁_01.1
      have hp3 : 0 ≤ y ^ 2 := sq_nonneg _
      have hp4 : 0 ≤ y * y₁ := mul_nonneg hy₀ hy₁_01.1
      have hp5 : 0 ≤ y₁ ^ 2 := sq_nonneg _
      rw [abs_le]
      constructor <;> linarith
    rw [h_fac, abs_mul]
    calc
      |y - y₁| * |-x₁ ^ 2 - (y + y₁) * x₁ + y ^ 2 + y * y₁ + y₁ ^ 2| ≤ (160 * δ) * 6 :=
        mul_le_mul hy_diff h_coef (abs_nonneg _) (by linarith)
      _ = 6 * (160 * δ) := by ring
  have h1 := (abs_le.mp h_lip_x).2
  have h2 := (abs_le.mp h_lip_y).2
  linarith

end Papers.arxiv_2510_19681
