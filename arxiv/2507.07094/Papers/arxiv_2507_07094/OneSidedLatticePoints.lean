module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsz Ho Chan,
   "Numbers with three close factorizations and central lattice points on hyperbolas",
   arXiv:2507.07094 (v1), https://arxiv.org/abs/2507.07094. Original paper copyright (c) 2025
   Tsz Ho Chan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2507_07094.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# One-Sided Close Lattice Points on Hyperbolas (`arXiv:2507.07094v1`, Sections 6–7)

Formalization of the one-sided hyperbola lattice-point bounds from Tsz Ho Chan, *Numbers with
three close factorizations and central lattice points on hyperbolas* (`arXiv:2507.07094v1`,
`New3CloseFactor.tex`, Section 1 ll. 111–131 and Sections 6–7
ll. 399–580).

## Main declarations (in `namespace Papers.«arxiv-2507.07094»`)

- `one_sub_div_le_div_of_sub_le_real`: ratio bound `1 - C / A ≤ B / A` from `0 < B ≤ A` and
  `A - B ≤ C`.
- `two_mul_sqrt_mul_add_sq_div_four_mul_le_add_real`,
  `exists_pos_le_sub_ge_lt_two_mul_sqrt_mul_add_sq_div_four_mul_real`: repaired AM--GM gap bound
  with `0 ≤ d` and counterexample when `d < 0`.
- `one_add_rpow_quarter_lt_real`, `div_add_mul_rpow_quarter_lt_real`: fourth-root upper bounds
  for `(1 + t) ^ (1 / 4)` and `((x + 1) * (x + 2) / (x * (x + 3))) ^ (1 / 4)`.
- `sub_mul_eq_mul_add_add_of_add_mul_sub_eq_int`, `max_abs_sub_eq_of_sqrt_le_int`,
  `two_mul_sqrt_two_mul_rpow_quarter_lt_sub_int`,
  `two_mul_sqrt_two_mul_rpow_quarter_lt_max_abs_sub_int`,
  `floor_two_mul_sqrt_two_mul_rpow_quarter_add_half_le_max_abs_sub_of_pos_int`,
  `floor_two_mul_sqrt_two_mul_rpow_quarter_add_half_le_max_abs_sub_int`,
  `two_mul_sqrt_two_mul_rpow_quarter_sub_two_lt_max_abs_sub_int`,
  `floor_two_mul_sqrt_two_mul_rpow_quarter_add_half_le_max_abs_sub_nat`,
  `floor_two_mul_sqrt_two_mul_rpow_quarter_add_half_le_sub_nat`: sharp one-sided lower bounds on
  `max |xᵢ - yᵢ|`, including the exact `⌊2 √2 N^(1/4) + 1/2⌋` bound and its generalization to
  all `1 ≤ N` and `√N ≤ x₁`.
- `even_pellThreeTwoB2`, `pellThreeTwoB_sub_b1`, `pellThreeTwoA_add_a1`,
  `pellThreeTwoB_sub_b2`, `pellThreeTwoA_add_a2`, `pellThreeTwo_max_abs_sub_eq_floor`,
  `exists_ge_max_abs_sub_eq_floor_int`: infinite Pell-equation family `(3 + 2 √2)^n` (using
  `Pell.Solution₁ 2` from `Papers.«arxiv-2507.07094».Defs`) proving that the
  `⌊2 √2 N^(1/4) + 1/2⌋` bound is best possible.
- `concrete_5997600_witness_int`, `one_sided_poly_lattice_points_int`: concrete `n = 3` witness
  `N = 5997600` (`140 = ⌊2 √2 · 5997600^(1/4) + 1/2⌋`) and the one-sided polynomial family with
  `max |xᵢ - yᵢ| = 5 K - 1`.

## Source correspondence

- Section 1 (`ll. 111–131`, `\label{thm3}`):
  `floor_two_mul_sqrt_two_mul_rpow_quarter_add_half_le_max_abs_sub_int`,
  `floor_two_mul_sqrt_two_mul_rpow_quarter_add_half_le_max_abs_sub_nat`,
  `two_mul_sqrt_two_mul_rpow_quarter_sub_two_lt_max_abs_sub_int`,
  `exists_ge_max_abs_sub_eq_floor_int`, `concrete_5997600_witness_int`.
- Section 6 (`ll. 399–440`): `sub_mul_eq_mul_add_add_of_add_mul_sub_eq_int`,
  `max_abs_sub_eq_of_sqrt_le_int`,
  `two_mul_sqrt_two_mul_rpow_quarter_sub_two_lt_max_abs_sub_int`.
- Section 7 (`ll. 443–580`, `\label{lem1}`, `\label{lem2}`, `\label{pell}`):
  `one_sub_div_le_div_of_sub_le_real`, `two_mul_sqrt_mul_add_sq_div_four_mul_le_add_real`,
  `exists_pos_le_sub_ge_lt_two_mul_sqrt_mul_add_sq_div_four_mul_real`,
  `two_mul_sqrt_two_mul_rpow_quarter_lt_max_abs_sub_int`,
  `floor_two_mul_sqrt_two_mul_rpow_quarter_add_half_le_max_abs_sub_of_pos_int`,
  `pellThreeTwo_max_abs_sub_eq_floor`, `one_sided_poly_lattice_points_int`.

## Formalization notes

- In Section 7, Lemma 2 (`ll. 458–471`), the source lemma states
  `x + y ≥ 2 √(x y) + d^2 / (4 y)` under `0 < x ≤ y` and `y - x ≥ d` without assuming `0 ≤ d`.
  Squaring `√y - √x ≥ d / (2 √y)` requires `0 ≤ d`; for negative `d` of large magnitude (such as
  `x = 1`, `y = 2`, `d = -4`), `x + y = 3 < 2 √2 + 2 = 2 √(x y) + d^2 / (4 y)`.
  `two_mul_sqrt_mul_add_sq_div_four_mul_le_add_real` adds the missing hypothesis `0 ≤ d`, and
  `exists_pos_le_sub_ge_lt_two_mul_sqrt_mul_add_sq_div_four_mul_real` witnesses its necessity.
-/

public section

namespace Papers.arxiv_2507_07094

/-- Ratio lower bound from a difference upper bound: if `0 < B ≤ A` and `A - B ≤ C`, then
`1 - C / A ≤ B / A`. -/
theorem one_sub_div_le_div_of_sub_le_real {A B C : ℝ} (hB : 0 < B) (hBA : B ≤ A)
    (hsub : A - B ≤ C) : 1 - C / A ≤ B / A := by
  have hA : 0 < A := lt_of_lt_of_le hB hBA
  have hdiv : (A - B) / A ≤ C / A := div_le_div_of_nonneg_right hsub hA.le
  rw [sub_div, div_self hA.ne'] at hdiv
  linarith

/-- Sharp AM--GM gap lower bound with explicit nonnegativity `0 ≤ d`: if `0 < x ≤ y` and
`0 ≤ d ≤ y - x`, then `2 * √(x * y) + d^2 / (4 * y) ≤ x + y`. -/
theorem two_mul_sqrt_mul_add_sq_div_four_mul_le_add_real {x y d : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hd0 : 0 ≤ d) (hd : d ≤ y - x) :
    2 * Real.sqrt (x * y) + d ^ 2 / (4 * y) ≤ x + y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hsqrt_le : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  have hdiff_nonneg : 0 ≤ Real.sqrt y - Real.sqrt x := sub_nonneg.mpr hsqrt_le
  have hmul_eq : (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) = y - x := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hy.le, Real.sq_sqrt hx.le]
  have hsum_le : Real.sqrt y + Real.sqrt x ≤ 2 * Real.sqrt y := by linarith
  have hd_le : d ≤ (Real.sqrt y - Real.sqrt x) * (2 * Real.sqrt y) := by
    calc
      d ≤ y - x := hd
      _ = (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) := hmul_eq.symm
      _ ≤ (Real.sqrt y - Real.sqrt x) * (2 * Real.sqrt y) :=
        mul_le_mul_of_nonneg_left hsum_le hdiff_nonneg
  have hsq : d ^ 2 ≤ ((Real.sqrt y - Real.sqrt x) * (2 * Real.sqrt y)) ^ 2 :=
    pow_le_pow_left₀ hd0 hd_le 2
  have hrhs :
      ((Real.sqrt y - Real.sqrt x) * (2 * Real.sqrt y)) ^ 2 =
        (x + y - 2 * Real.sqrt (x * y)) * (4 * y) := by
    rw [mul_pow, sub_sq, mul_pow, Real.sq_sqrt hy.le, Real.sq_sqrt hx.le, Real.sqrt_mul hx.le]
    ring
  rw [hrhs] at hsq
  have hdiv : d ^ 2 / (4 * y) ≤ x + y - 2 * Real.sqrt (x * y) :=
    (div_le_iff₀ (by positivity)).mpr hsq
  linarith

/-- Witness showing that the nonnegativity hypothesis `0 ≤ d` cannot be omitted in the AM--GM
gap lower bound: taking `x = 1`, `y = 2`, `d = -4` satisfies `0 < x < y` and `d ≤ y - x`, yet
`x + y = 3 < 2 * √2 + 2 = 2 * √(x * y) + d^2 / (4 * y)`. -/
theorem exists_pos_le_sub_ge_lt_two_mul_sqrt_mul_add_sq_div_four_mul_real :
    ∃ x y d : ℝ, 0 < x ∧ x < y ∧ d ≤ y - x ∧
      x + y < 2 * Real.sqrt (x * y) + d ^ 2 / (4 * y) := by
  refine ⟨1, 2, -4, by norm_num, by norm_num, by norm_num, ?_⟩
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  norm_num
  linarith

/-- Fourth-root upper bound `(1 + t) ^ (1 / 4) < 1 + t / 4` for all `0 < t`. -/
theorem one_add_rpow_quarter_lt_real {t : ℝ} (ht : 0 < t) :
    (1 + t) ^ (1 / 4 : ℝ) < 1 + t / 4 := by
  have h1t : 0 < 1 + t := by linarith
  have h4 : ((1 + t) ^ (1 / 4 : ℝ)) ^ 4 < (1 + t / 4) ^ 4 := by
    have hpow : ((1 + t) ^ (1 / 4 : ℝ)) ^ 4 = 1 + t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1t.le]
      norm_num
    rw [hpow]
    have hexpand :
        (1 + t / 4) ^ 4 - (1 + t) =
          3 / 8 * t ^ 2 + 1 / 16 * t ^ 3 + 1 / 256 * t ^ 4 := by ring
    have hpos : 0 < 3 / 8 * t ^ 2 + 1 / 16 * t ^ 3 + 1 / 256 * t ^ 4 := by positivity
    linarith
  exact lt_of_pow_lt_pow_left₀ 4 (by positivity) h4

/-- Fourth-root ratio bound used in the Pell optimality verification: for `1 ≤ x`,
`((x + 1) * (x + 2) / (x * (x + 3))) ^ (1 / 4) < 1 + 1 / √(x * (x + 1) * (x + 2) * (x + 3))`. -/
theorem div_add_mul_rpow_quarter_lt_real {x : ℝ} (hx : 1 ≤ x) :
    ((x + 1) * (x + 2) / (x * (x + 3))) ^ (1 / 4 : ℝ) <
      1 + 1 / Real.sqrt (x * (x + 1) * (x + 2) * (x + 3)) := by
  have hx0 : 0 < x := by linarith
  have hden : 0 < x * (x + 3) := by positivity
  have hfrac : (x + 1) * (x + 2) / (x * (x + 3)) = 1 + 2 / (x * (x + 3)) := by
    field_simp
    ring
  rw [hfrac]
  have h1 : (1 + 2 / (x * (x + 3))) ^ (1 / 4 : ℝ) < 1 + 2 / (x * (x + 3)) / 4 :=
    one_add_rpow_quarter_lt_real (by positivity)
  have h2 : 2 / (x * (x + 3)) / 4 = 1 / (2 * (x * (x + 3))) := by
    field_simp
    ring
  have hsq : x * (x + 1) * (x + 2) * (x + 3) < (2 * (x * (x + 3))) ^ 2 := by
    have hdiff :
        (2 * (x * (x + 3))) ^ 2 - x * (x + 1) * (x + 2) * (x + 3) =
          x * (x + 3) * (3 * x ^ 2 + 9 * x - 2) := by ring
    have hquad : 0 < 3 * x ^ 2 + 9 * x - 2 := by nlinarith
    have hpos : 0 < x * (x + 3) * (3 * x ^ 2 + 9 * x - 2) := by positivity
    linarith
  have hsqrt_lt : Real.sqrt (x * (x + 1) * (x + 2) * (x + 3)) < 2 * (x * (x + 3)) :=
    (Real.sqrt_lt' (by positivity)).mpr hsq
  have hsqrt_pos : 0 < Real.sqrt (x * (x + 1) * (x + 2) * (x + 3)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hinv : 1 / (2 * (x * (x + 3))) < 1 / Real.sqrt (x * (x + 1) * (x + 2) * (x + 3)) :=
    one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt
  linarith

/-- Exact identity `(a - b) * B = b * (b + (A - B) + (a - b))` arising from
`(A + a) * (B - b) = A * B`. -/
theorem sub_mul_eq_mul_add_add_of_add_mul_sub_eq_int {A B a b : ℤ}
    (h : (A + a) * (B - b) = A * B) :
    (a - b) * B = b * (b + (A - B) + (a - b)) := by
  linear_combination h

private lemma hyperbola_ordering {N x₁ y₁ x₂ y₂ x₃ y₃ : ℤ}
    (hN : 1 ≤ N) (h1 : x₁ * y₁ = N) (h2 : x₂ * y₂ = N) (h3 : x₃ * y₃ = N)
    (hx1 : Real.sqrt N ≤ x₁) (hx12 : x₁ < x₂) (hx23 : x₂ < x₃) :
    0 < y₃ ∧ y₃ < y₂ ∧ y₂ < y₁ ∧ y₁ ≤ x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hx1r : (0 : ℝ) < (x₁ : ℝ) := lt_of_lt_of_le (Real.sqrt_pos.mpr hNr) hx1
  have hx1_pos : 0 < x₁ := Int.cast_pos.mp hx1r
  have hx2_pos : 0 < x₂ := by omega
  have hx3_pos : 0 < x₃ := by omega
  have hy1_pos : 0 < y₁ := by nlinarith
  have hy2_pos : 0 < y₂ := by nlinarith
  have hy3_pos : 0 < y₃ := by nlinarith
  have hN_le_sq : (N : ℝ) ≤ (x₁ : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (N : ℝ)) hx1 2
    rwa [Real.sq_sqrt hNr.le] at hsq
  have hN_le_mul : N ≤ x₁ * x₁ := by
    have : (N : ℝ) ≤ ((x₁ * x₁ : ℤ) : ℝ) := by push_cast; linarith [sq (x₁ : ℝ)]
    exact_mod_cast this
  have hy1_le_x1 : y₁ ≤ x₁ := by nlinarith
  have hy2_lt_y1 : y₂ < y₁ := by nlinarith
  have hy3_lt_y2 : y₃ < y₂ := by nlinarith
  exact ⟨hy3_pos, hy3_lt_y2, hy2_lt_y1, hy1_le_x1, hx12, hx23⟩

/-- When `1 ≤ N` and three lattice points `(xᵢ, yᵢ)` on `x * y = N` satisfy
`√N ≤ x₁ < x₂ < x₃`, the maximum `max_i |xᵢ - yᵢ|` is attained at `i = 3` and equals `x₃ - y₃`. -/
theorem max_abs_sub_eq_of_sqrt_le_int {N x₁ y₁ x₂ y₂ x₃ y₃ : ℤ}
    (hN : 1 ≤ N) (h1 : x₁ * y₁ = N) (h2 : x₂ * y₂ = N) (h3 : x₃ * y₃ = N)
    (hx1 : Real.sqrt N ≤ x₁) (hx12 : x₁ < x₂) (hx23 : x₂ < x₃) :
    max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃| = x₃ - y₃ := by
  obtain ⟨_, hy32, hy21, hy1x1, _, _⟩ :=
    hyperbola_ordering hN h1 h2 h3 hx1 hx12 hx23
  rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
  omega

/-- Strict real lower bound `2 * √2 * N^(1/4) < x₃ - y₃` for all integers `1 ≤ N` and lattice
points on `x * y = N` with `√N ≤ x₁ < x₂ < x₃`. -/
theorem two_mul_sqrt_two_mul_rpow_quarter_lt_sub_int {N x₁ y₁ x₂ y₂ x₃ y₃ : ℤ}
    (hN : 1 ≤ N) (h1 : x₁ * y₁ = N) (h2 : x₂ * y₂ = N) (h3 : x₃ * y₃ = N)
    (hx1 : Real.sqrt N ≤ x₁) (hx12 : x₁ < x₂) (hx23 : x₂ < x₃) :
    2 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ) < (x₃ - y₃ : ℝ) := by
  obtain ⟨hy3_pos, hy32, hy21, hy1x1, _, _⟩ :=
    hyperbola_ordering hN h1 h2 h3 hx1 hx12 hx23
  set A := x₁
  set B := y₁
  set a₁ := x₂ - A
  set a₂ := x₃ - A
  set b₁ := B - y₂
  set b₂ := B - y₃
  set k := A - B
  set d₁ := a₁ - b₁
  set d₂ := a₂ - b₂
  have ha1 : 1 ≤ a₁ := by omega
  have ha12 : a₁ < a₂ := by omega
  have hb1 : 1 ≤ b₁ := by omega
  have hb12 : b₁ < b₂ := by omega
  have hk : 0 ≤ k := by omega
  have hB : 1 ≤ B := by omega
  have h2' : (A + a₁) * (B - b₁) = A * B := by
    have hx2_eq : A + a₁ = x₂ := by omega
    have hy2_eq : B - b₁ = y₂ := by omega
    rw [hx2_eq, hy2_eq, h2, h1]
  have h3' : (A + a₂) * (B - b₂) = A * B := by
    have hx3_eq : A + a₂ = x₃ := by omega
    have hy3_eq : B - b₂ = y₃ := by omega
    rw [hx3_eq, hy3_eq, h3, h1]
  have hd1B : d₁ * B = b₁ * (b₁ + k + d₁) := sub_mul_eq_mul_add_add_of_add_mul_sub_eq_int h2'
  have hd2B : d₂ * B = b₂ * (b₂ + k + d₂) := sub_mul_eq_mul_add_add_of_add_mul_sub_eq_int h3'
  have hd1_pos : 1 ≤ d₁ := by
    have hmul : d₁ * B = b₁ * k + b₁ * a₁ := by
      have : b₁ + k + d₁ = k + a₁ := by omega
      rw [hd1B, this]
      ring
    have hprod_pos : 1 ≤ d₁ * B := by nlinarith
    nlinarith
  have hd12 : d₁ < d₂ := by
    have hcross : (d₂ * b₁ - d₁ * b₂) * B = b₁ * b₂ * (a₂ - a₁) := by
      have hA1 : a₁ * B = b₁ * (A + a₁) := by linear_combination h2'
      have hA2 : a₂ * B = b₂ * (A + a₂) := by linear_combination h3'
      have hd1_eq : d₁ = a₁ - b₁ := rfl
      have hd2_eq : d₂ = a₂ - b₂ := rfl
      rw [hd1_eq, hd2_eq]
      calc
        ((a₂ - b₂) * b₁ - (a₁ - b₁) * b₂) * B = b₁ * (a₂ * B) - b₂ * (a₁ * B) := by ring
        _ = b₁ * (b₂ * (A + a₂)) - b₂ * (b₁ * (A + a₁)) := by rw [hA1, hA2]
        _ = b₁ * b₂ * (a₂ - a₁) := by ring
    have hcross_pos : 0 < (d₂ * b₁ - d₁ * b₂) * B := by
      have hb1_pos : 0 < b₁ := by omega
      have hb2_pos : 0 < b₂ := by omega
      have h12_pos : 0 < a₂ - a₁ := by omega
      rw [hcross]
      exact mul_pos (mul_pos hb1_pos hb2_pos) h12_pos
    have hdiff_pos : 0 < d₂ * b₁ - d₁ * b₂ := pos_of_mul_pos_left hcross_pos (by omega)
    have hlt_b : d₁ * b₁ < d₁ * b₂ := by nlinarith
    nlinarith
  have hd2_ge : 2 ≤ d₂ := by omega
  have hsub_eq : x₃ - y₃ = 2 * b₂ + k + d₂ := by omega
  have hsq_int : 8 * B + 4 * k + k ^ 2 + 4 ≤ (x₃ - y₃) ^ 2 := by
    have hsq_id : (x₃ - y₃) ^ 2 = 4 * d₂ * B + (k + d₂) ^ 2 := by
      calc
        (x₃ - y₃) ^ 2 = (2 * b₂ + k + d₂) ^ 2 := by rw [hsub_eq]
        _ = 4 * (b₂ * (b₂ + k + d₂)) + (k + d₂) ^ 2 := by ring
        _ = 4 * (d₂ * B) + (k + d₂) ^ 2 := by rw [← hd2B]
        _ = 4 * d₂ * B + (k + d₂) ^ 2 := by ring
    have h1_bd : 8 * B ≤ 4 * d₂ * B := by nlinarith
    have h2_bd : (k + 2) ^ 2 ≤ (k + d₂) ^ 2 := by nlinarith
    linarith [hsq_id, h1_bd, h2_bd]
  have hsq_real :
      8 * (B : ℝ) + 4 * (k : ℝ) + (k : ℝ) ^ 2 + 4 ≤ ((x₃ - y₃ : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast hsq_int
  have hBk_nonneg : 0 ≤ (B : ℝ) + (k : ℝ) / 2 := by positivity
  have hN_le_Bk : (N : ℝ) ≤ ((B : ℝ) + (k : ℝ) / 2) ^ 2 := by
    have hAB_eq : (A : ℝ) * (B : ℝ) = (N : ℝ) := by exact_mod_cast h1
    have hk_eq : (A : ℝ) = (B : ℝ) + (k : ℝ) := by exact_mod_cast show A = B + k by omega
    have hquad_nonneg : 0 ≤ (k : ℝ) ^ 2 / 4 := by positivity
    calc
      (N : ℝ) = ((B : ℝ) + (k : ℝ)) * (B : ℝ) := by rw [← hAB_eq, hk_eq]
      _ ≤ ((B : ℝ) + (k : ℝ)) * (B : ℝ) + (k : ℝ) ^ 2 / 4 := le_add_of_nonneg_right hquad_nonneg
      _ = ((B : ℝ) + (k : ℝ) / 2) ^ 2 := by ring
  have hsqrtN_le : Real.sqrt (N : ℝ) ≤ (B : ℝ) + (k : ℝ) / 2 :=
    (Real.sqrt_le_left hBk_nonneg).mpr hN_le_Bk
  have hlhs_sq : (2 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 8 * Real.sqrt (N : ℝ) := by
    have hNr : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 0 ≤ N)
    rw [mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt (by norm_num),
      ← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hNr]
    norm_num [Real.sqrt_eq_rpow]
  have hsq_lt : (2 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 < ((x₃ - y₃ : ℤ) : ℝ) ^ 2 := by
    rw [hlhs_sq]
    have hk_sq : 0 ≤ (k : ℝ) ^ 2 := by positivity
    linarith
  have hx3y3_nonneg : 0 ≤ ((x₃ - y₃ : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ x₃ - y₃)
  have hlt := lt_of_pow_lt_pow_left₀ 2 hx3y3_nonneg hsq_lt
  simpa using hlt

/-- Strict real lower bound `2 * √2 * N^(1/4) < max_i |xᵢ - yᵢ|` for all integers `1 ≤ N` and
lattice points on `x * y = N` with `√N ≤ x₁ < x₂ < x₃`. -/
theorem two_mul_sqrt_two_mul_rpow_quarter_lt_max_abs_sub_int {N x₁ y₁ x₂ y₂ x₃ y₃ : ℤ}
    (hN : 1 ≤ N) (h1 : x₁ * y₁ = N) (h2 : x₂ * y₂ = N) (h3 : x₃ * y₃ = N)
    (hx1 : Real.sqrt N ≤ x₁) (hx12 : x₁ < x₂) (hx23 : x₂ < x₃) :
    2 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ) <
      (max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃| : ℝ) := by
  have hmax := max_abs_sub_eq_of_sqrt_le_int hN h1 h2 h3 hx1 hx12 hx23
  have hlt := two_mul_sqrt_two_mul_rpow_quarter_lt_sub_int hN h1 h2 h3 hx1 hx12 hx23
  have hcast :
      max (max |(x₁ : ℝ) - y₁| |(x₂ : ℝ) - y₂|) |(x₃ : ℝ) - y₃| = (x₃ : ℝ) - y₃ := by
    have h : ((max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃| : ℤ) : ℝ) = ((x₃ - y₃ : ℤ) : ℝ) := by
      exact_mod_cast hmax
    push_cast at h
    exact h
  rw [hcast]
  exact hlt

/-- Sharp floor lower bound `⌊2 * √2 * N^(1/4) + 1/2⌋ ≤ max_i |xᵢ - yᵢ|` generalized to all
integers `1 ≤ N` and `√N ≤ x₁ < x₂ < x₃`. -/
theorem floor_two_mul_sqrt_two_mul_rpow_quarter_add_half_le_max_abs_sub_of_pos_int
    {N x₁ y₁ x₂ y₂ x₃ y₃ : ℤ}
    (hN : 1 ≤ N) (h1 : x₁ * y₁ = N) (h2 : x₂ * y₂ = N) (h3 : x₃ * y₃ = N)
    (hx1 : Real.sqrt N ≤ x₁) (hx12 : x₁ < x₂) (hx23 : x₂ < x₃) :
    ⌊2 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / 2⌋ ≤
      max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃| := by
  have hmax := max_abs_sub_eq_of_sqrt_le_int hN h1 h2 h3 hx1 hx12 hx23
  have hlt := two_mul_sqrt_two_mul_rpow_quarter_lt_sub_int hN h1 h2 h3 hx1 hx12 hx23
  have hlt1 : 2 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / 2 < ((x₃ - y₃ + 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hfloor_lt : ⌊2 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / 2⌋ < x₃ - y₃ + 1 :=
    Int.floor_lt.mpr hlt1
  omega

/-- Optimal lower bound for three one-sided lattice points on `x * y = N`: if `2 ^ 20 ≤ N` and
`√N < x₁ < x₂ < x₃` with `xᵢ * yᵢ = N`, then
`⌊2 * √2 * N^(1/4) + 1/2⌋ ≤ max_i |xᵢ - yᵢ|`. -/
theorem floor_two_mul_sqrt_two_mul_rpow_quarter_add_half_le_max_abs_sub_int
    {N x₁ y₁ x₂ y₂ x₃ y₃ : ℤ}
    (hN : 2 ^ 20 ≤ N) (h1 : x₁ * y₁ = N) (h2 : x₂ * y₂ = N) (h3 : x₃ * y₃ = N)
    (hx1 : Real.sqrt N < x₁) (hx12 : x₁ < x₂) (hx23 : x₂ < x₃) :
    ⌊2 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / 2⌋ ≤
      max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃| :=
  floor_two_mul_sqrt_two_mul_rpow_quarter_add_half_le_max_abs_sub_of_pos_int
    (le_trans (by norm_num) hN) h1 h2 h3 hx1.le hx12 hx23

/-- Weaker real lower bound: for `1024 ≤ N` and `√N ≤ x₁ < x₂ < x₃` with `xᵢ * yᵢ = N`,
`2 * √2 * N^(1/4) - 2 < max_i |xᵢ - yᵢ|`. -/
theorem two_mul_sqrt_two_mul_rpow_quarter_sub_two_lt_max_abs_sub_int
    {N x₁ y₁ x₂ y₂ x₃ y₃ : ℤ}
    (hN : 1024 ≤ N) (h1 : x₁ * y₁ = N) (h2 : x₂ * y₂ = N) (h3 : x₃ * y₃ = N)
    (hx1 : Real.sqrt N ≤ x₁) (hx12 : x₁ < x₂) (hx23 : x₂ < x₃) :
    2 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ) - 2 <
      (max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃| : ℝ) := by
  have hlt := two_mul_sqrt_two_mul_rpow_quarter_lt_max_abs_sub_int
    (le_trans (by norm_num) hN) h1 h2 h3 hx1 hx12 hx23
  linarith

/-- Natural-number version of the optimal one-sided lower bound: if `2 ^ 20 ≤ N` and
`√N < x₁ < x₂ < x₃` with `xᵢ * yᵢ = N`, then `⌊2 * √2 * N^(1/4) + 1/2⌋₊` is bounded above by
`max (max ((x₁ : ℤ) - y₁).natAbs ((x₂ : ℤ) - y₂).natAbs) ((x₃ : ℤ) - y₃).natAbs`. -/
theorem floor_two_mul_sqrt_two_mul_rpow_quarter_add_half_le_max_abs_sub_nat
    {N x₁ y₁ x₂ y₂ x₃ y₃ : ℕ}
    (hN : 2 ^ 20 ≤ N) (h1 : x₁ * y₁ = N) (h2 : x₂ * y₂ = N) (h3 : x₃ * y₃ = N)
    (hx1 : Real.sqrt N < x₁) (hx12 : x₁ < x₂) (hx23 : x₂ < x₃) :
    ⌊2 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / 2⌋₊ ≤
      max (max ((x₁ : ℤ) - y₁).natAbs ((x₂ : ℤ) - y₂).natAbs) ((x₃ : ℤ) - y₃).natAbs := by
  have hN_int : (2 ^ 20 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have h1_int : (x₁ : ℤ) * y₁ = N := by exact_mod_cast h1
  have h2_int : (x₂ : ℤ) * y₂ = N := by exact_mod_cast h2
  have h3_int : (x₃ : ℤ) * y₃ = N := by exact_mod_cast h3
  have hx1_int : Real.sqrt (N : ℤ) < (x₁ : ℤ) := by simpa using hx1
  have hx12_int : (x₁ : ℤ) < x₂ := by exact_mod_cast hx12
  have hx23_int : (x₂ : ℤ) < x₃ := by exact_mod_cast hx23
  have hfloor_int := floor_two_mul_sqrt_two_mul_rpow_quarter_add_half_le_max_abs_sub_int
    hN_int h1_int h2_int h3_int hx1_int hx12_int hx23_int
  have hnonneg : 0 ≤ 2 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / 2 := by positivity
  rw [← Int.ofNat_le]
  have hnatFloor : (⌊2 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / 2⌋₊ : ℤ) =
      ⌊2 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / 2⌋ :=
    Int.natCast_floor_eq_floor hnonneg
  rw [hnatFloor]
  simpa [Int.natCast_natAbs, Nat.cast_max] using hfloor_int

/-- Natural-number difference version of the optimal one-sided lower bound: if `2 ^ 20 ≤ N` and
`√N < x₁ < x₂ < x₃` with `xᵢ * yᵢ = N`, then `⌊2 * √2 * N^(1/4) + 1/2⌋₊ ≤ x₃ - y₃`. -/
theorem floor_two_mul_sqrt_two_mul_rpow_quarter_add_half_le_sub_nat
    {N x₁ y₁ x₂ y₂ x₃ y₃ : ℕ}
    (hN : 2 ^ 20 ≤ N) (h1 : x₁ * y₁ = N) (h2 : x₂ * y₂ = N) (h3 : x₃ * y₃ = N)
    (hx1 : Real.sqrt N < x₁) (hx12 : x₁ < x₂) (hx23 : x₂ < x₃) :
    ⌊2 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / 2⌋₊ ≤ x₃ - y₃ := by
  have hN_int : (2 ^ 20 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have h1_int : (x₁ : ℤ) * y₁ = N := by exact_mod_cast h1
  have h2_int : (x₂ : ℤ) * y₂ = N := by exact_mod_cast h2
  have h3_int : (x₃ : ℤ) * y₃ = N := by exact_mod_cast h3
  have hx1_int : Real.sqrt (N : ℤ) < (x₁ : ℤ) := by simpa using hx1
  have hx12_int : (x₁ : ℤ) < x₂ := by exact_mod_cast hx12
  have hx23_int : (x₂ : ℤ) < x₃ := by exact_mod_cast hx23
  have hmax := max_abs_sub_eq_of_sqrt_le_int (le_trans (by norm_num) hN_int)
    h1_int h2_int h3_int hx1_int.le hx12_int hx23_int
  have hfloor_int := floor_two_mul_sqrt_two_mul_rpow_quarter_add_half_le_max_abs_sub_int
    hN_int h1_int h2_int h3_int hx1_int hx12_int hx23_int
  rw [hmax] at hfloor_int
  have hord := hyperbola_ordering (le_trans (by norm_num) hN_int)
    h1_int h2_int h3_int hx1_int.le hx12_int hx23_int
  have hy3_lt_x3 : y₃ < x₃ := by omega
  have hnonneg : 0 ≤ 2 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / 2 := by positivity
  rw [← Int.ofNat_le, Int.natCast_floor_eq_floor hnonneg, Nat.cast_sub hy3_lt_x3.le]
  exact hfloor_int

@[simp, grind =]
theorem pellThreeTwoX_zero : pellThreeTwoX 0 = 1 := by
  rw [pellThreeTwoX_def, pow_zero, _root_.Pell.Solution₁.x_one]

@[simp, grind =]
theorem pellThreeTwoY_zero : pellThreeTwoY 0 = 0 := by
  rw [pellThreeTwoY_def, pow_zero, _root_.Pell.Solution₁.y_one]

/-- First value `x₁ = 3` of the `(3 + 2√2)^n` Pell sequence. -/
@[grind =]
theorem pellThreeTwoX_one : pellThreeTwoX 1 = 3 := by
  rw [pellThreeTwoX_def, pow_one, pellThreeTwoSol_x]

/-- First value `y₁ = 2` of the `(3 + 2√2)^n` Pell sequence. -/
@[grind =]
theorem pellThreeTwoY_one : pellThreeTwoY 1 = 2 := by
  rw [pellThreeTwoY_def, pow_one, pellThreeTwoSol_y]

@[simp, grind =]
theorem pellThreeTwoX_succ (n : ℕ) :
    pellThreeTwoX (n + 1) = 3 * pellThreeTwoX n + 4 * pellThreeTwoY n := by
  rw [pellThreeTwoX_def, pow_succ, _root_.Pell.Solution₁.x_mul, ← pellThreeTwoX_def,
    ← pellThreeTwoY_def, ← pow_one pellThreeTwoSol, ← pellThreeTwoX_def, ← pellThreeTwoY_def,
    pellThreeTwoX_one, pellThreeTwoY_one]
  ring

@[simp, grind =]
theorem pellThreeTwoY_succ (n : ℕ) :
    pellThreeTwoY (n + 1) = 2 * pellThreeTwoX n + 3 * pellThreeTwoY n := by
  rw [pellThreeTwoY_def, pow_succ, _root_.Pell.Solution₁.y_mul, ← pellThreeTwoX_def,
    ← pellThreeTwoY_def, ← pow_one pellThreeTwoSol, ← pellThreeTwoX_def, ← pellThreeTwoY_def,
    pellThreeTwoX_one, pellThreeTwoY_one]
  ring

/-- `pellThreeTwoX 2 = 17`. -/
theorem pellThreeTwoX_two : pellThreeTwoX 2 = 17 := by
  simp

/-- `pellThreeTwoY 2 = 12`. -/
theorem pellThreeTwoY_two : pellThreeTwoY 2 = 12 := by
  simp

/-- `pellThreeTwoX 3 = 99`. -/
theorem pellThreeTwoX_three : pellThreeTwoX 3 = 99 := by
  simp

/-- `pellThreeTwoY 3 = 70`. -/
theorem pellThreeTwoY_three : pellThreeTwoY 3 = 70 := by
  simp

/-- Every pair `(pellThreeTwoX n, pellThreeTwoY n)` solves the Pell equation `x^2 - 2 * y^2 = 1`. -/
theorem pellThreeTwoX_sq_sub_two_mul_sq (n : ℕ) :
    pellThreeTwoX n ^ 2 - 2 * pellThreeTwoY n ^ 2 = 1 := by
  exact (pellThreeTwoSol ^ n).prop

/-- Every `pellThreeTwoX n` is odd. -/
theorem odd_pellThreeTwoX (n : ℕ) : Odd (pellThreeTwoX n) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨3 * m + 2 * pellThreeTwoY k + 1, ?_⟩
    rw [pellThreeTwoX_succ, hm]
    ring

/-- Positivity bound `1 ≤ pellThreeTwoX n` and `0 ≤ pellThreeTwoY n`. -/
private lemma one_le_pellThreeTwoX_and_zero_le_Y (n : ℕ) :
    1 ≤ pellThreeTwoX n ∧ 0 ≤ pellThreeTwoY n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pellThreeTwoX_succ, pellThreeTwoY_succ]
    omega

/-- `1 ≤ pellThreeTwoX n` for all `n : ℕ`. -/
theorem one_le_pellThreeTwoX (n : ℕ) : 1 ≤ pellThreeTwoX n :=
  (one_le_pellThreeTwoX_and_zero_le_Y n).1

/-- `0 ≤ pellThreeTwoY n` for all `n : ℕ`. -/
theorem zero_le_pellThreeTwoY (n : ℕ) : 0 ≤ pellThreeTwoY n :=
  (one_le_pellThreeTwoX_and_zero_le_Y n).2

/-- Strict monotonicity of `pellThreeTwoX`. -/
theorem strictMono_pellThreeTwoX : StrictMono pellThreeTwoX := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hx := one_le_pellThreeTwoX n
  have hy := zero_le_pellThreeTwoY n
  rw [pellThreeTwoX_succ]
  omega

/-- Strict monotonicity of `pellThreeTwoY`. -/
theorem strictMono_pellThreeTwoY : StrictMono pellThreeTwoY := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hx := one_le_pellThreeTwoX n
  have hy := zero_le_pellThreeTwoY n
  rw [pellThreeTwoY_succ]
  omega

/-- Linear lower bound `(n : ℤ) + 1 ≤ pellThreeTwoX n` for all `n : ℕ`. -/
theorem add_one_le_pellThreeTwoX (n : ℕ) : (n : ℤ) + 1 ≤ pellThreeTwoX n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hy := zero_le_pellThreeTwoY k
    rw [pellThreeTwoX_succ]
    push_cast
    omega

@[simp, grind =]
theorem two_mul_pellThreeTwoB1_add_three (n : ℕ) :
    2 * pellThreeTwoB1 n + 3 = pellThreeTwoX n := by
  rcases odd_pellThreeTwoX n with ⟨m, hm⟩
  rw [pellThreeTwoB1_def, hm]
  omega

@[simp, grind =]
theorem pellThreeTwoA1_eq_add_one (n : ℕ) :
    pellThreeTwoA1 n = pellThreeTwoB1 n + 1 := by
  rcases odd_pellThreeTwoX n with ⟨m, hm⟩
  rw [pellThreeTwoA1_def, pellThreeTwoB1_def, hm]
  omega

@[simp, grind =]
theorem pellThreeTwoA_eq_add_two (n : ℕ) :
    pellThreeTwoA n = pellThreeTwoB n + 2 := by
  rw [pellThreeTwoA_def, pellThreeTwoB_def]
  ring

@[simp, grind =]
theorem pellThreeTwoB1_three : pellThreeTwoB1 3 = 48 := by
  rw [pellThreeTwoB1_def, pellThreeTwoX_three]
  norm_num

@[simp, grind =]
theorem pellThreeTwoB2_three : pellThreeTwoB2 3 = 68 := by
  rw [pellThreeTwoB2_def, pellThreeTwoY_three]
  norm_num

/-- Value `a₁ = 49` at index `n = 3` in the Pell close-factorization family. -/
@[grind =]
theorem pellThreeTwoA1_three : pellThreeTwoA1 3 = 49 := by
  rw [pellThreeTwoA1_eq_add_one, pellThreeTwoB1_three]
  norm_num

@[simp, grind =]
theorem pellThreeTwoA2_three : pellThreeTwoA2 3 = 70 := by
  rw [pellThreeTwoA2_def, pellThreeTwoY_three]

@[simp, grind =]
theorem pellThreeTwoB_three : pellThreeTwoB 3 = 2448 := by
  rw [pellThreeTwoB_def, pellThreeTwoB1_three]
  norm_num

/-- Value `A = 2450` at index `n = 3` in the Pell close-factorization family. -/
@[grind =]
theorem pellThreeTwoA_three : pellThreeTwoA 3 = 2450 := by
  rw [pellThreeTwoA_def, pellThreeTwoB1_three]
  norm_num

@[simp, grind =]
theorem pellThreeTwoN_three : pellThreeTwoN 3 = 5997600 := by
  rw [pellThreeTwoN_def, pellThreeTwoA_three, pellThreeTwoB_three]
  norm_num

/-- Pell-induced quadratic relation `b₂ * (b₂ + 4) = 2 * b₁ * (b₁ + 3)`. -/
theorem pellThreeTwoB2_mul_add_four (n : ℕ) :
    pellThreeTwoB2 n * (pellThreeTwoB2 n + 4) =
      2 * (pellThreeTwoB1 n * (pellThreeTwoB1 n + 3)) := by
  have hpell := pellThreeTwoX_sq_sub_two_mul_sq n
  have hx := two_mul_pellThreeTwoB1_add_three n
  have hy : pellThreeTwoB2 n + 2 = pellThreeTwoY n := by
    rw [pellThreeTwoB2_def]
    ring
  rw [← hx, ← hy] at hpell
  linarith

/-- Parity property: `pellThreeTwoB2 n` is even for all `n : ℕ`. -/
theorem even_pellThreeTwoB2 (n : ℕ) : Even (pellThreeTwoB2 n) := by
  rcases Int.even_or_odd (pellThreeTwoB2 n) with he | ⟨m, hm⟩
  · exact he
  · have hpell := pellThreeTwoB2_mul_add_four n
    rw [hm] at hpell
    have hodd : (2 * m + 1) * (2 * m + 1 + 4) = 2 * (2 * m ^ 2 + 6 * m + 2) + 1 := by ring
    rw [hodd] at hpell
    omega

/-- Factor identity `B - b₁ = b₁ * (b₁ + 2)` in the Pell family. -/
theorem pellThreeTwoB_sub_b1 (n : ℕ) :
    pellThreeTwoB n - pellThreeTwoB1 n = pellThreeTwoB1 n * (pellThreeTwoB1 n + 2) := by
  rw [pellThreeTwoB_def]
  ring

/-- Factor identity `A + a₁ = (b₁ + 1) * (b₁ + 3)` in the Pell family. -/
theorem pellThreeTwoA_add_a1 (n : ℕ) :
    pellThreeTwoA n + pellThreeTwoA1 n =
      (pellThreeTwoB1 n + 1) * (pellThreeTwoB1 n + 3) := by
  rw [pellThreeTwoA_def, pellThreeTwoA1_eq_add_one]
  ring

/-- Factor identity `B - b₂ = b₂ * (b₂ + 2) / 2` in the Pell family. -/
theorem pellThreeTwoB_sub_b2 (n : ℕ) :
    pellThreeTwoB n - pellThreeTwoB2 n = pellThreeTwoB2 n * (pellThreeTwoB2 n + 2) / 2 := by
  rcases even_pellThreeTwoB2 n with ⟨m, hm⟩
  have hm' : pellThreeTwoB2 n = 2 * m := by omega
  have hpell := pellThreeTwoB2_mul_add_four n
  have h2B : 2 * pellThreeTwoB n = pellThreeTwoB2 n * (pellThreeTwoB2 n + 4) := by
    rw [pellThreeTwoB_def]
    linarith
  rw [hm'] at h2B ⊢
  rw [show 2 * m * (2 * m + 2) = 2 * (m * (2 * m + 2)) by ring,
    Int.mul_ediv_cancel_left _ (by norm_num)]
  linarith

/-- Factor identity `A + a₂ = (b₂ + 2) * (b₂ + 4) / 2` in the Pell family. -/
theorem pellThreeTwoA_add_a2 (n : ℕ) :
    pellThreeTwoA n + pellThreeTwoA2 n =
      (pellThreeTwoB2 n + 2) * (pellThreeTwoB2 n + 4) / 2 := by
  rcases even_pellThreeTwoB2 n with ⟨m, hm⟩
  have hm' : pellThreeTwoB2 n = 2 * m := by omega
  have hpell := pellThreeTwoB2_mul_add_four n
  have h2A : 2 * pellThreeTwoA n = (pellThreeTwoB2 n + 2) ^ 2 := by
    rw [pellThreeTwoA_def]
    linarith
  have ha2 : pellThreeTwoA2 n = pellThreeTwoB2 n + 2 := by
    rw [pellThreeTwoA2_def, pellThreeTwoB2_def]
    ring
  rw [hm'] at h2A
  rw [ha2, hm', show (2 * m + 2) * (2 * m + 4) = 2 * ((m + 1) * (2 * m + 4)) by ring,
    Int.mul_ediv_cancel_left _ (by norm_num)]
  linarith

/-- Second factorization `(A + a₁) * (B - b₁) = N` in the Pell family. -/
theorem pellThreeTwoA_add_a1_mul_sub_b1 (n : ℕ) :
    (pellThreeTwoA n + pellThreeTwoA1 n) * (pellThreeTwoB n - pellThreeTwoB1 n) =
      pellThreeTwoN n := by
  rw [pellThreeTwoA_add_a1, pellThreeTwoB_sub_b1, pellThreeTwoN_def,
    pellThreeTwoA_def, pellThreeTwoB_def]
  ring

/-- Third factorization `(A + a₂) * (B - b₂) = N` in the Pell family. -/
theorem pellThreeTwoA_add_a2_mul_sub_b2 (n : ℕ) :
    (pellThreeTwoA n + pellThreeTwoA2 n) * (pellThreeTwoB n - pellThreeTwoB2 n) =
      pellThreeTwoN n := by
  have hpell := pellThreeTwoB2_mul_add_four n
  have h2A : 2 * pellThreeTwoA n = (pellThreeTwoB2 n + 2) ^ 2 := by
    rw [pellThreeTwoA_def]
    linarith
  have h2B : 2 * pellThreeTwoB n = pellThreeTwoB2 n * (pellThreeTwoB2 n + 4) := by
    rw [pellThreeTwoB_def]
    linarith
  have ha2 : pellThreeTwoA2 n = pellThreeTwoB2 n + 2 := by
    rw [pellThreeTwoA2_def, pellThreeTwoB2_def]
    ring
  have h4 :
      4 * ((pellThreeTwoA n + pellThreeTwoA2 n) * (pellThreeTwoB n - pellThreeTwoB2 n)) =
        4 * pellThreeTwoN n := by
    calc
      4 * ((pellThreeTwoA n + pellThreeTwoA2 n) * (pellThreeTwoB n - pellThreeTwoB2 n))
          = (2 * pellThreeTwoA n + 2 * (pellThreeTwoB2 n + 2)) *
              (2 * pellThreeTwoB n - 2 * pellThreeTwoB2 n) := by
            rw [ha2]
            ring
      _ = ((pellThreeTwoB2 n + 2) ^ 2 + 2 * (pellThreeTwoB2 n + 2)) *
              (pellThreeTwoB2 n * (pellThreeTwoB2 n + 4) - 2 * pellThreeTwoB2 n) := by
            rw [h2A, h2B]
      _ = (pellThreeTwoB2 n + 2) ^ 2 * (pellThreeTwoB2 n * (pellThreeTwoB2 n + 4)) := by ring
      _ = (2 * pellThreeTwoA n) * (2 * pellThreeTwoB n) := by rw [← h2A, ← h2B]
      _ = 4 * pellThreeTwoN n := by
            rw [pellThreeTwoN_def]
            ring
  linarith

/-- Exact difference identity `(A + a₂) - (B - b₂) = 2 * y_n` in the Pell family. -/
theorem pellThreeTwo_sub_eq_two_mul_y (n : ℕ) :
    (pellThreeTwoA n + pellThreeTwoA2 n) - (pellThreeTwoB n - pellThreeTwoB2 n) =
      2 * pellThreeTwoY n := by
  rw [pellThreeTwoA_eq_add_two, pellThreeTwoA2_def, pellThreeTwoB2_def]
  ring

private lemma seven_le_pellThreeTwoB1 {n : ℕ} (hn : 2 ≤ n) : 7 ≤ pellThreeTwoB1 n := by
  have hx : 17 ≤ pellThreeTwoX n := by
    rw [← pellThreeTwoX_two]
    exact strictMono_pellThreeTwoX.monotone hn
  have h2 := two_mul_pellThreeTwoB1_add_three n
  omega

/-- Strict ordering `√N < A < A + a₁ < A + a₂` for all `n ≥ 2` in the Pell family. -/
theorem sqrt_pellThreeTwoN_lt_chain {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (pellThreeTwoN n) < pellThreeTwoA n ∧
      pellThreeTwoA n < pellThreeTwoA n + pellThreeTwoA1 n ∧
      pellThreeTwoA n + pellThreeTwoA1 n < pellThreeTwoA n + pellThreeTwoA2 n := by
  have hb1 : 7 ≤ pellThreeTwoB1 n := seven_le_pellThreeTwoB1 hn
  have hB : 0 < pellThreeTwoB n := by
    rw [pellThreeTwoB_def]
    nlinarith
  have hA : pellThreeTwoB n < pellThreeTwoA n := by
    rw [pellThreeTwoA_eq_add_two]
    omega
  have hA_pos : 0 < pellThreeTwoA n := by omega
  have hN_lt : (pellThreeTwoN n : ℝ) < (pellThreeTwoA n : ℝ) ^ 2 := by
    have hmul : pellThreeTwoN n < pellThreeTwoA n * pellThreeTwoA n := by
      rw [pellThreeTwoN_def]
      nlinarith
    exact_mod_cast (by simpa [sq] using hmul)
  have hsqrt : Real.sqrt (pellThreeTwoN n) < pellThreeTwoA n :=
    (Real.sqrt_lt' (by exact_mod_cast hA_pos)).mpr hN_lt
  have ha1 : 0 < pellThreeTwoA1 n := by
    rw [pellThreeTwoA1_eq_add_one]
    omega
  have ha12 : pellThreeTwoA1 n < pellThreeTwoA2 n := by
    have hpell := pellThreeTwoX_sq_sub_two_mul_sq n
    have hx : 17 ≤ pellThreeTwoX n := by
      rw [← pellThreeTwoX_two]
      exact strictMono_pellThreeTwoX.monotone hn
    have hy : 12 ≤ pellThreeTwoY n := by
      rw [← pellThreeTwoY_two]
      exact strictMono_pellThreeTwoY.monotone hn
    have h2a1 : 2 * pellThreeTwoA1 n = pellThreeTwoX n - 1 := by
      rw [pellThreeTwoA1_eq_add_one]
      have h2b1 := two_mul_pellThreeTwoB1_add_three n
      omega
    have hsq : (2 * pellThreeTwoA1 n) ^ 2 < (2 * pellThreeTwoA2 n) ^ 2 := by
      rw [h2a1, pellThreeTwoA2_def]
      nlinarith
    rw [pellThreeTwoA2_def] at hsq ⊢
    nlinarith
  exact ⟨hsqrt, by omega, by omega⟩

/-- Sharp two-sided bounds
`2 * √2 * N^(1/4) < x₃ - y₃ < 2 * √2 * N^(1/4) + 2 * √2 / N^(1/4)`
for all `n ≥ 2` in the Pell family. -/
theorem pellThreeTwo_sub_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 * Real.sqrt 2 * (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) <
        ((pellThreeTwoA n + pellThreeTwoA2 n) - (pellThreeTwoB n - pellThreeTwoB2 n) : ℝ) ∧
      ((pellThreeTwoA n + pellThreeTwoA2 n) - (pellThreeTwoB n - pellThreeTwoB2 n) : ℝ) <
        2 * Real.sqrt 2 * (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) +
          2 * Real.sqrt 2 / (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) := by
  have hb1 : 7 ≤ pellThreeTwoB1 n := seven_le_pellThreeTwoB1 hn
  have hB : 0 < pellThreeTwoB n := by
    rw [pellThreeTwoB_def]
    nlinarith
  have hA : pellThreeTwoB n < pellThreeTwoA n := by
    rw [pellThreeTwoA_eq_add_two]
    omega
  have hA_pos : 0 < pellThreeTwoA n := by omega
  have hN_pos : 0 < pellThreeTwoN n := by
    rw [pellThreeTwoN_def]
    positivity
  have hy_ge : 12 ≤ pellThreeTwoY n := by
    rw [← pellThreeTwoY_two]
    exact strictMono_pellThreeTwoY.monotone hn
  have hy_pos : 0 < pellThreeTwoY n := by omega
  have hsub_eq :
      ((pellThreeTwoA n + pellThreeTwoA2 n) - (pellThreeTwoB n - pellThreeTwoB2 n) : ℝ) =
        2 * (pellThreeTwoY n : ℝ) := by
    exact_mod_cast pellThreeTwo_sub_eq_two_mul_y n
  have hsub_sq :
      (2 * (pellThreeTwoY n : ℝ)) ^ 2 = 8 * (pellThreeTwoA n : ℝ) := by
    have hpell := pellThreeTwoB2_mul_add_four n
    have h2A : 2 * pellThreeTwoA n = pellThreeTwoY n ^ 2 := by
      have hy : pellThreeTwoB2 n + 2 = pellThreeTwoY n := by
        rw [pellThreeTwoB2_def]
        ring
      rw [pellThreeTwoA_def]
      nlinarith
    exact_mod_cast (by linarith : (2 * pellThreeTwoY n) ^ 2 = 8 * pellThreeTwoA n)
  have hsub_eq_sqrt :
      2 * (pellThreeTwoY n : ℝ) = 2 * Real.sqrt 2 * Real.sqrt (pellThreeTwoA n : ℝ) := by
    have hrhs_sq :
        (2 * Real.sqrt 2 * Real.sqrt (pellThreeTwoA n : ℝ)) ^ 2 = 8 * (pellThreeTwoA n : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by exact_mod_cast hA_pos.le)]
      ring
    have hy_nonneg : 0 ≤ 2 * (pellThreeTwoY n : ℝ) := by positivity
    have hrhs_nonneg : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt (pellThreeTwoA n : ℝ) := by positivity
    nlinarith [sq_nonneg (2 * (pellThreeTwoY n : ℝ) -
      2 * Real.sqrt 2 * Real.sqrt (pellThreeTwoA n : ℝ)), hsub_sq, hrhs_sq]
  have hN_real : (pellThreeTwoN n : ℝ) = (pellThreeTwoA n : ℝ) * (pellThreeTwoB n : ℝ) := by
    exact_mod_cast pellThreeTwoN_def n
  have hAr_pos : (0 : ℝ) < (pellThreeTwoA n : ℝ) := by exact_mod_cast hA_pos
  have hBr_pos : (0 : ℝ) < (pellThreeTwoB n : ℝ) := by exact_mod_cast hB
  have hNr_pos : (0 : ℝ) < (pellThreeTwoN n : ℝ) := by exact_mod_cast hN_pos
  have hlower :
      2 * Real.sqrt 2 * (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) < 2 * (pellThreeTwoY n : ℝ) := by
    have hlhs_sq :
        (2 * Real.sqrt 2 * (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
          8 * Real.sqrt (pellThreeTwoN n : ℝ) := by
      rw [mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt (by norm_num),
        ← Real.rpow_natCast ((pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul hNr_pos.le]
      norm_num [Real.sqrt_eq_rpow]
    have hsqrt_lt : Real.sqrt (pellThreeTwoN n : ℝ) < (pellThreeTwoA n : ℝ) :=
      (sqrt_pellThreeTwoN_lt_chain hn).1
    have hsq_lt :
        (2 * Real.sqrt 2 * (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 <
          (2 * (pellThreeTwoY n : ℝ)) ^ 2 := by
      rw [hlhs_sq, hsub_sq]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hupper :
      2 * (pellThreeTwoY n : ℝ) <
        2 * Real.sqrt 2 * (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) +
          2 * Real.sqrt 2 / (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) := by
    have hx_ge : (1 : ℝ) ≤ (pellThreeTwoB1 n : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ pellThreeTwoB1 n)
    have hratio := div_add_mul_rpow_quarter_lt_real hx_ge
    have hA_eq : (pellThreeTwoA n : ℝ) =
        ((pellThreeTwoB1 n : ℝ) + 1) * ((pellThreeTwoB1 n : ℝ) + 2) := by
      exact_mod_cast pellThreeTwoA_def n
    have hB_eq : (pellThreeTwoB n : ℝ) =
        (pellThreeTwoB1 n : ℝ) * ((pellThreeTwoB1 n : ℝ) + 3) := by
      exact_mod_cast pellThreeTwoB_def n
    have hN_prod :
        (pellThreeTwoN n : ℝ) =
          (pellThreeTwoB1 n : ℝ) * ((pellThreeTwoB1 n : ℝ) + 1) *
            ((pellThreeTwoB1 n : ℝ) + 2) * ((pellThreeTwoB1 n : ℝ) + 3) := by
      rw [hN_real, hA_eq, hB_eq]
      ring
    rw [← hA_eq, ← hB_eq, ← hN_prod] at hratio
    have hsqrtA_eq :
        Real.sqrt (pellThreeTwoA n : ℝ) =
          (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) *
            ((pellThreeTwoA n : ℝ) / (pellThreeTwoB n : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [hN_real, ← Real.mul_rpow (mul_pos hAr_pos hBr_pos).le (div_pos hAr_pos hBr_pos).le]
      have hmul_div :
          (pellThreeTwoA n : ℝ) * (pellThreeTwoB n : ℝ) *
              ((pellThreeTwoA n : ℝ) / (pellThreeTwoB n : ℝ)) =
            (pellThreeTwoA n : ℝ) ^ 2 := by
        field_simp
      rw [hmul_div, ← Real.rpow_natCast (pellThreeTwoA n : ℝ) 2, ← Real.rpow_mul hAr_pos.le]
      norm_num [Real.sqrt_eq_rpow]
    have hN_quarter_pos : 0 < (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hNr_pos _
    have hsqrtN_eq :
        (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (pellThreeTwoN n : ℝ) =
          1 / (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow,
        show (1 / 2 : ℝ) = (1 / 4 : ℝ) + (1 / 4 : ℝ) by norm_num,
        Real.rpow_add hNr_pos]
      field_simp
    rw [hsub_eq_sqrt, hsqrtA_eq]
    calc
      2 * Real.sqrt 2 *
          ((pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) *
            ((pellThreeTwoA n : ℝ) / (pellThreeTwoB n : ℝ)) ^ (1 / 4 : ℝ))
        < 2 * Real.sqrt 2 *
            ((pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) *
              (1 + 1 / Real.sqrt (pellThreeTwoN n : ℝ))) := by
          gcongr
      _ = 2 * Real.sqrt 2 * (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) +
            2 * Real.sqrt 2 *
              ((pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (pellThreeTwoN n : ℝ)) := by
          ring
      _ = 2 * Real.sqrt 2 * (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) +
            2 * Real.sqrt 2 / (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [hsqrtN_eq]
          ring
  rw [hsub_eq]
  exact ⟨hlower, hupper⟩

/-- `2 ^ 20 ≤ pellThreeTwoN n` for all `n ≥ 3`. -/
theorem two_pow_twenty_le_pellThreeTwoN {n : ℕ} (hn : 3 ≤ n) : 2 ^ 20 ≤ pellThreeTwoN n := by
  have hb1 : 48 ≤ pellThreeTwoB1 n := by
    have hx : 99 ≤ pellThreeTwoX n := by
      rw [← pellThreeTwoX_three]
      exact strictMono_pellThreeTwoX.monotone hn
    have h2 := two_mul_pellThreeTwoB1_add_three n
    omega
  have hA : 2450 ≤ pellThreeTwoA n := by
    rw [pellThreeTwoA_def]
    nlinarith
  have hB : 2448 ≤ pellThreeTwoB n := by
    rw [pellThreeTwoB_def]
    nlinarith
  have hN : 2450 * 2448 ≤ pellThreeTwoN n := by
    rw [pellThreeTwoN_def]
    nlinarith
  linarith

/-- `2 * √2 / (pellThreeTwoN n) ^ (1 / 4) ≤ 1 / 10` for all `n ≥ 3`. -/
theorem two_mul_sqrt_two_div_rpow_quarter_le_one_tenth {n : ℕ} (hn : 3 ≤ n) :
    2 * Real.sqrt 2 / (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) ≤ 1 / 10 := by
  have hN_ge : (2 ^ 20 : ℝ) ≤ (pellThreeTwoN n : ℝ) := by
    exact_mod_cast two_pow_twenty_le_pellThreeTwoN hn
  have hN_pos : (0 : ℝ) < (pellThreeTwoN n : ℝ) := by linarith
  have hpow4 : (20 * Real.sqrt 2) ^ 4 < (pellThreeTwoN n : ℝ) := by
    have hlhs : (20 * Real.sqrt 2) ^ 4 = 640000 := by
      rw [mul_pow, show (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hlhs]
    linarith
  have h20_le : 20 * Real.sqrt 2 ≤ (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) := by
    have h4_lt : (20 * Real.sqrt 2) ^ 4 < ((pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [← Real.rpow_natCast ((pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hN_pos.le]
      norm_num
      exact hpow4
    exact (lt_of_pow_lt_pow_left₀ 4 (Real.rpow_nonneg hN_pos.le _) h4_lt).le
  have hq_pos : 0 < (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hN_pos _
  rw [div_le_iff₀ hq_pos]
  linarith

/-- Exact equality `max_i |xᵢ - yᵢ| = ⌊2 * √2 * N^(1/4) + 1/2⌋` for all `n ≥ 3` in the Pell
construction. -/
theorem pellThreeTwo_max_abs_sub_eq_floor {n : ℕ} (hn : 3 ≤ n) :
    max (max |pellThreeTwoA n - pellThreeTwoB n|
        |(pellThreeTwoA n + pellThreeTwoA1 n) - (pellThreeTwoB n - pellThreeTwoB1 n)|)
      |(pellThreeTwoA n + pellThreeTwoA2 n) - (pellThreeTwoB n - pellThreeTwoB2 n)| =
      ⌊2 * Real.sqrt 2 * (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) + 1 / 2⌋ := by
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn
  have hN_ge : 1 ≤ pellThreeTwoN n := le_trans (by norm_num) (two_pow_twenty_le_pellThreeTwoN hn)
  have h1 : pellThreeTwoA n * pellThreeTwoB n = pellThreeTwoN n := (pellThreeTwoN_def n).symm
  have h2 := pellThreeTwoA_add_a1_mul_sub_b1 n
  have h3 := pellThreeTwoA_add_a2_mul_sub_b2 n
  obtain ⟨hx1, hx12, hx23⟩ := sqrt_pellThreeTwoN_lt_chain hn2
  have hmax := max_abs_sub_eq_of_sqrt_le_int hN_ge h1 h2 h3 hx1.le hx12 hx23
  rw [hmax]
  obtain ⟨hlow, hupp⟩ := pellThreeTwo_sub_bounds hn2
  have herr := two_mul_sqrt_two_div_rpow_quarter_le_one_tenth hn
  set k : ℤ := (pellThreeTwoA n + pellThreeTwoA2 n) - (pellThreeTwoB n - pellThreeTwoB2 n)
  have hk_cast :
      (k : ℝ) =
        ((pellThreeTwoA n + pellThreeTwoA2 n) - (pellThreeTwoB n - pellThreeTwoB2 n) : ℝ) := by
    dsimp [k]
    push_cast
    ring
  have hle : (k : ℝ) ≤ 2 * Real.sqrt 2 * (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) + 1 / 2 := by
    linarith [hk_cast, hupp, herr]
  have hlt : 2 * Real.sqrt 2 * (pellThreeTwoN n : ℝ) ^ (1 / 4 : ℝ) + 1 / 2 < (k : ℝ) + 1 := by
    linarith [hk_cast, hlow]
  exact (Int.floor_eq_iff.mpr ⟨hle, hlt⟩).symm

/-- Optimality ("best possible") of the one-sided lower bound: for every `M : ℤ`, there exist
`N ≥ max M (2 ^ 20)` and three lattice points `(xᵢ, yᵢ)` on `x * y = N` with `√N < x₁ < x₂ < x₃`
such that `max_i |xᵢ - yᵢ| = ⌊2 * √2 * N^(1/4) + 1/2⌋`. -/
theorem exists_ge_max_abs_sub_eq_floor_int (M : ℤ) :
    ∃ N ≥ max M (2 ^ 20), ∃ x₁ y₁ x₂ y₂ x₃ y₃ : ℤ,
      x₁ * y₁ = N ∧ x₂ * y₂ = N ∧ x₃ * y₃ = N ∧
        Real.sqrt N < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
        max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃| =
          ⌊2 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / 2⌋ := by
  let n : ℕ := max 3 (2 * M.toNat + 4)
  have hn3 : 3 ≤ n := le_max_left 3 _
  have hnM : 2 * M.toNat + 4 ≤ n := le_max_right 3 _
  have hx_ge : (n : ℤ) + 1 ≤ pellThreeTwoX n := add_one_le_pellThreeTwoX n
  have hb1_ge_M : M ≤ pellThreeTwoB1 n := by
    have h2b1 := two_mul_pellThreeTwoB1_add_three n
    have hnM_int : (2 * M.toNat + 4 : ℤ) ≤ n := by exact_mod_cast hnM
    have hM_le : M ≤ (M.toNat : ℤ) := Int.self_le_toNat M
    omega
  have hb1_ge_48 : 48 ≤ pellThreeTwoB1 n := by
    have hx99 : 99 ≤ pellThreeTwoX n := by
      rw [← pellThreeTwoX_three]
      exact strictMono_pellThreeTwoX.monotone hn3
    have h2b1 := two_mul_pellThreeTwoB1_add_three n
    omega
  have hN_ge_M : M ≤ pellThreeTwoN n := by
    have hB_ge : pellThreeTwoB1 n ≤ pellThreeTwoB n := by
      rw [pellThreeTwoB_def]
      nlinarith
    have hA_ge : 1 ≤ pellThreeTwoA n := by
      rw [pellThreeTwoA_def]
      nlinarith
    have hN_ge_B : pellThreeTwoB n ≤ pellThreeTwoN n := by
      rw [pellThreeTwoN_def]
      nlinarith
    omega
  have hN_ge : max M (2 ^ 20) ≤ pellThreeTwoN n :=
    max_le hN_ge_M (two_pow_twenty_le_pellThreeTwoN hn3)
  obtain ⟨hx1, hx12, hx23⟩ := sqrt_pellThreeTwoN_lt_chain (le_trans (by norm_num) hn3)
  exact ⟨pellThreeTwoN n, hN_ge,
    pellThreeTwoA n, pellThreeTwoB n,
    pellThreeTwoA n + pellThreeTwoA1 n, pellThreeTwoB n - pellThreeTwoB1 n,
    pellThreeTwoA n + pellThreeTwoA2 n, pellThreeTwoB n - pellThreeTwoB2 n,
    (pellThreeTwoN_def n).symm,
    pellThreeTwoA_add_a1_mul_sub_b1 n,
    pellThreeTwoA_add_a2_mul_sub_b2 n,
    hx1, hx12, hx23, pellThreeTwo_max_abs_sub_eq_floor hn3⟩

/-- Concrete non-vacuity witness at `N = 5997600` (`n = 3` in the Pell family):
`2 ^ 20 ≤ 5997600 = 2450 * 2448 = 2499 * 2400 = 2520 * 2380`, `√5997600 < 2450 < 2499 < 2520`,
`|2520 - 2380| = 140`, and `⌊2 * √2 * 5997600^(1/4) + 1/2⌋ = 140`. -/
theorem concrete_5997600_witness_int :
    (2 ^ 20 : ℤ) ≤ 5997600 ∧
      (2450 : ℤ) * 2448 = 5997600 ∧
      (2499 : ℤ) * 2400 = 5997600 ∧
      (2520 : ℤ) * 2380 = 5997600 ∧
      Real.sqrt (5997600 : ℝ) < 2450 ∧
      (2450 : ℤ) < 2499 ∧
      (2499 : ℤ) < 2520 ∧
      |(2520 : ℤ) - 2380| = 140 ∧
      ⌊2 * Real.sqrt 2 * (5997600 : ℝ) ^ (1 / 4 : ℝ) + 1 / 2⌋ = 140 := by
  have hsqrt := (sqrt_pellThreeTwoN_lt_chain (n := 3) (by norm_num)).1
  have hfloor := pellThreeTwo_max_abs_sub_eq_floor (n := 3) (by norm_num)
  simp only [pellThreeTwoN_three, pellThreeTwoA_three, pellThreeTwoB_three,
    pellThreeTwoA1_three, pellThreeTwoB1_three, pellThreeTwoA2_three,
    pellThreeTwoB2_three] at hsqrt hfloor
  norm_num at hfloor
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num,
    by norm_num, hfloor.symm⟩
  simpa using hsqrt

/-- Polynomial family of one-sided close lattice points: for every `K ≥ 3`, the three points
`(2 (K + 1)(K - 1), K (2 K - 1))`, `((2 K - 1)(K + 1), 2 K (K - 1))`, and
`(2 K (K + 1), (2 K - 1)(K - 1))` lie on `x * y = (K - 1)(K + 1)(2 K)(2 K - 1)` with
`√N < x₁ < x₂ < x₃` and `max_i |xᵢ - yᵢ| = 5 * K - 1`. -/
theorem one_sided_poly_lattice_points_int {K : ℤ} (hK : 3 ≤ K) :
    let x₁ := 2 * (K + 1) * (K - 1)
    let y₁ := K * (2 * K - 1)
    let x₂ := (2 * K - 1) * (K + 1)
    let y₂ := 2 * K * (K - 1)
    let x₃ := 2 * K * (K + 1)
    let y₃ := (2 * K - 1) * (K - 1)
    let N := (K - 1) * (K + 1) * (2 * K) * (2 * K - 1)
    x₁ * y₁ = N ∧ x₂ * y₂ = N ∧ x₃ * y₃ = N ∧
      Real.sqrt N < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
      max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃| = 5 * K - 1 := by
  intro x₁ y₁ x₂ y₂ x₃ y₃ N
  have h1 : x₁ * y₁ = N := by dsimp [x₁, y₁, N]; ring
  have h2 : x₂ * y₂ = N := by dsimp [x₂, y₂, N]; ring
  have h3 : x₃ * y₃ = N := by dsimp [x₃, y₃, N]; ring
  have hx1_pos : 0 < x₁ := by dsimp [x₁]; nlinarith
  have hy1_pos : 0 < y₁ := by dsimp [y₁]; nlinarith
  have hy1_lt_x1 : y₁ < x₁ := by
    have hdiff : x₁ - y₁ = K - 2 := by dsimp [x₁, y₁]; ring
    linarith
  have hN_lt_sq : (N : ℝ) < (x₁ : ℝ) ^ 2 := by
    have hmul : N < x₁ * x₁ := by
      rw [← h1]
      nlinarith
    exact_mod_cast (by simpa [sq] using hmul)
  have hsqrt : Real.sqrt (N : ℝ) < (x₁ : ℝ) :=
    (Real.sqrt_lt' (by exact_mod_cast hx1_pos)).mpr hN_lt_sq
  have hx12 : x₁ < x₂ := by
    have hdiff : x₂ - x₁ = K + 1 := by dsimp [x₁, x₂]; ring
    linarith
  have hx23 : x₂ < x₃ := by
    have hdiff : x₃ - x₂ = K + 1 := by dsimp [x₂, x₃]; ring
    linarith
  have hN_ge : 1 ≤ N := by
    rw [← h1]
    nlinarith
  have hmax : max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃| = x₃ - y₃ :=
    max_abs_sub_eq_of_sqrt_le_int hN_ge h1 h2 h3 hsqrt.le hx12 hx23
  have hx3y3 : x₃ - y₃ = 5 * K - 1 := by dsimp [x₃, y₃]; ring
  exact ⟨h1, h2, h3, hsqrt, hx12, hx23, by rw [hmax, hx3y3]⟩

end Papers.arxiv_2507_07094
