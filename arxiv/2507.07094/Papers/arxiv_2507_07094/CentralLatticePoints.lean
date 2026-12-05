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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.IntervalCases

/-!
# Central Lattice Points on Hyperbolas

Formalization of the $L^1$-distance identity, sharp fourth-root lower bound, and optimality
polynomial families for three positive lattice points on the hyperbola $x y = N$ from
Tsz Ho Chan, *"Numbers with three close factorizations and central lattice points on hyperbolas"*
(`arXiv:2507.07094v1`).

## Main declarations

- **Hyperbola $L^1$-distance identities**:
  - `abs_sub_sqrt_add_abs_sub_sqrt_real`, `max_abs_sub_sqrt_add_abs_sub_sqrt_real`
  - `abs_sub_sqrt_add_abs_sub_sqrt_int`, `max_abs_sub_sqrt_add_abs_sub_sqrt_int`
  - `abs_sub_sqrt_add_abs_sub_sqrt_nat`, `max_abs_sub_sqrt_add_abs_sub_sqrt_nat`
- **Auxiliary root inequalities**:
  - `one_sub_div_four_sub_sq_div_four_lt_rpow_one_quarter`
  - `one_add_div_four_le_sqrt_one_add`
- **Lower bounds for three lattice points on $x y = N$**:
  - `floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_of_lt_int`
  - `floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_int`
  - `floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_nat`
  - `floor_two_mul_rpow_quarter_le_max_abs_sub_nat`
- **Optimality and polynomial examples**:
  - `optimal_poly_lattice_points_int`, `optimal_poly_max_abs_sub_int`
  - `two_mul_rpow_quarter_lt_optimal_poly_int`
  - `optimal_poly_lt_two_mul_rpow_quarter_add_inv_int`
  - `optimal_poly_max_abs_sub_eq_floor_int`
  - `optimal_poly_lattice_points_nat`, `optimal_poly_max_abs_sub_nat`
  - `optimal_poly_max_abs_sub_eq_floor_nat`
  - `exists_ge_floor_two_mul_rpow_quarter_add_inv_eq_max_abs_sub_int`
  - `floor_two_mul_rpow_quarter_add_inv_99990000_int`
  - `nonoptimal_poly_lattice_points_int`, `nonoptimal_poly_max_abs_sub_int`

## Source correspondence

Corresponds to `New3CloseFactor.tex`:
- Section 1 (Question, $L^1$-distance identity): `abs_sub_sqrt_add_abs_sub_sqrt_real`,
  `max_abs_sub_sqrt_add_abs_sub_sqrt_real`, `*_int`, `*_nat`.
- Section 1 (`\label{thm2}`, optimality and $K = 99$ example):
  `floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_int`,
  `exists_ge_floor_two_mul_rpow_quarter_add_inv_eq_max_abs_sub_int`,
  `floor_two_mul_rpow_quarter_add_inv_99990000_int`.
- Section 5 (proof of `\label{thm2}`, `\eqref{lem0}`, `\eqref{poly-xy}`, `\eqref{poly-N}`,
  and the non-optimal polynomial family):
  `one_sub_div_four_sub_sq_div_four_lt_rpow_one_quarter`,
  `one_add_div_four_le_sqrt_one_add`, `optimal_poly_*`, `nonoptimal_poly_*`.
-/

public section

namespace Papers.arxiv_2507_07094

/-- For positive real numbers `x` and `y` with `x * y = N`, the $L^1$-distance from `(x, y)` to
the hyperbola center `(Real.sqrt N, Real.sqrt N)` equals `|x - y|`. -/
theorem abs_sub_sqrt_add_abs_sub_sqrt_real {x y N : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x * y = N) : |x - Real.sqrt N| + |y - Real.sqrt N| = |x - y| := by
  have hN : 0 < N := by nlinarith
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
  have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  rcases le_total x (Real.sqrt N) with hxN | hNx
  · have hNy : Real.sqrt N ≤ y := by nlinarith
    rw [abs_of_nonpos (sub_nonpos.mpr hxN), abs_of_nonneg (sub_nonneg.mpr hNy),
      abs_of_nonpos (sub_nonpos.mpr (hxN.trans hNy))]
    ring
  · have hyN : y ≤ Real.sqrt N := by nlinarith
    rw [abs_of_nonneg (sub_nonneg.mpr hNx), abs_of_nonpos (sub_nonpos.mpr hyN),
      abs_of_nonneg (sub_nonneg.mpr (hyN.trans hNx))]
    ring

/-- For three positive real points `(xᵢ, yᵢ)` on `x * y = N`, the maximal $L^1$-distance to the
hyperbola center `(Real.sqrt N, Real.sqrt N)` equals `max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃|`. -/
theorem max_abs_sub_sqrt_add_abs_sub_sqrt_real {x₁ y₁ x₂ y₂ x₃ y₃ N : ℝ}
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx₂ : 0 < x₂) (hy₂ : 0 < y₂)
    (hx₃ : 0 < x₃) (hy₃ : 0 < y₃)
    (h₁ : x₁ * y₁ = N) (h₂ : x₂ * y₂ = N) (h₃ : x₃ * y₃ = N) :
    max (max (|x₁ - Real.sqrt N| + |y₁ - Real.sqrt N|)
      (|x₂ - Real.sqrt N| + |y₂ - Real.sqrt N|))
      (|x₃ - Real.sqrt N| + |y₃ - Real.sqrt N|) =
    max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃| := by
  rw [abs_sub_sqrt_add_abs_sub_sqrt_real hx₁ hy₁ h₁,
    abs_sub_sqrt_add_abs_sub_sqrt_real hx₂ hy₂ h₂,
    abs_sub_sqrt_add_abs_sub_sqrt_real hx₃ hy₃ h₃]

/-- Auxiliary fourth-root lower bound: for `0 < x ≤ 1 / 2`,
`1 - x / 4 - x ^ 2 / 4 < (1 - x) ^ (1 / 4 : ℝ)`. -/
theorem one_sub_div_four_sub_sq_div_four_lt_rpow_one_quarter {x : ℝ}
    (hx₀ : 0 < x) (hx₁ : x ≤ 1 / 2) :
    1 - x / 4 - x ^ 2 / 4 < (1 - x) ^ (1 / 4 : ℝ) := by
  have ha₀ : 0 ≤ 1 - x / 4 - x ^ 2 / 4 := by nlinarith
  have hb₀ : 0 ≤ 1 - x := by linarith
  have h4pos : (0 : ℝ) < 4 := by norm_num
  rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num,
    Real.lt_rpow_inv_iff_of_pos ha₀ hb₀ h4pos,
    show (1 - x / 4 - x ^ 2 / 4) ^ (4 : ℝ) =
      ((1 - x / 4 - x ^ 2 / 4) ^ 2) ^ 2 by norm_cast; ring]
  have h1 : (1 - x / 4 - x ^ 2 / 4) ^ 2 < 1 - x / 2 - x ^ 2 / 4 := by
    have hdiff : 1 - x / 2 - x ^ 2 / 4 - (1 - x / 4 - x ^ 2 / 4) ^ 2 =
        x ^ 2 * (3 - 2 * x - x ^ 2) / 16 := by ring
    have hpos : 0 < x ^ 2 * (3 - 2 * x - x ^ 2) / 16 := by
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx₀
      have hquad : 0 < 3 - 2 * x - x ^ 2 := by nlinarith
      positivity
    linarith
  have hm0 : 0 ≤ (1 - x / 4 - x ^ 2 / 4) ^ 2 := sq_nonneg _
  have hm1 : 0 ≤ 1 - x / 2 - x ^ 2 / 4 := by nlinarith
  have h2 : ((1 - x / 4 - x ^ 2 / 4) ^ 2) ^ 2 < (1 - x / 2 - x ^ 2 / 4) ^ 2 :=
    pow_lt_pow_left₀ h1 hm0 (by norm_num)
  have h3 : (1 - x / 2 - x ^ 2 / 4) ^ 2 < 1 - x := by
    have hdiff : 1 - x - (1 - x / 2 - x ^ 2 / 4) ^ 2 =
        x ^ 2 * (4 - 4 * x - x ^ 2) / 16 := by ring
    have hpos : 0 < x ^ 2 * (4 - 4 * x - x ^ 2) / 16 := by
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx₀
      have hquad : 0 < 4 - 4 * x - x ^ 2 := by nlinarith
      positivity
    linarith
  exact h2.trans h3

/-- Auxiliary square-root lower bound: for `0 ≤ x ≤ 8`, `1 + x / 4 ≤ Real.sqrt (1 + x)`. -/
theorem one_add_div_four_le_sqrt_one_add {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 8) :
    1 + x / 4 ≤ Real.sqrt (1 + x) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hdiff : 1 + x - (1 + x / 4) ^ 2 = x * (8 - x) / 16 := by ring
  have hnonneg : 0 ≤ x * (8 - x) / 16 := by positivity
  linarith

/-- For positive integer lattice points `(x, y)` on `x * y = N`, the $L^1$-distance to
`(Real.sqrt N, Real.sqrt N)` equals `|x - y|`. -/
theorem abs_sub_sqrt_add_abs_sub_sqrt_int {N x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x * y = N) :
    |(x : ℝ) - Real.sqrt N| + |(y : ℝ) - Real.sqrt N| = (|x - y| : ℝ) := by
  have hxR : (0 : ℝ) < x := Int.cast_pos.mpr hx
  have hyR : (0 : ℝ) < y := Int.cast_pos.mpr hy
  have hxyR : (x : ℝ) * y = N := by exact_mod_cast hxy
  rw [abs_sub_sqrt_add_abs_sub_sqrt_real hxR hyR hxyR]

/-- For three positive integer lattice points `(xᵢ, yᵢ)` on `x * y = N`, the maximal
$L^1$-distance to `(Real.sqrt N, Real.sqrt N)` equals `max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃|`. -/
theorem max_abs_sub_sqrt_add_abs_sub_sqrt_int {N x₁ y₁ x₂ y₂ x₃ y₃ : ℤ}
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx₂ : 0 < x₂) (hy₂ : 0 < y₂)
    (hx₃ : 0 < x₃) (hy₃ : 0 < y₃)
    (h₁ : x₁ * y₁ = N) (h₂ : x₂ * y₂ = N) (h₃ : x₃ * y₃ = N) :
    max (max (|(x₁ : ℝ) - Real.sqrt N| + |(y₁ : ℝ) - Real.sqrt N|)
      (|(x₂ : ℝ) - Real.sqrt N| + |(y₂ : ℝ) - Real.sqrt N|))
      (|(x₃ : ℝ) - Real.sqrt N| + |(y₃ : ℝ) - Real.sqrt N|) =
    (max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃| : ℝ) := by
  rw [abs_sub_sqrt_add_abs_sub_sqrt_int hx₁ hy₁ h₁,
    abs_sub_sqrt_add_abs_sub_sqrt_int hx₂ hy₂ h₂,
    abs_sub_sqrt_add_abs_sub_sqrt_int hx₃ hy₃ h₃]

private lemma three_lt_two_mul_rpow_quarter_int {N : ℤ} (hN : 6 ≤ N) :
    3 < 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hNpos : (0 : ℝ) ≤ N := by exact_mod_cast (by omega : (0 : ℤ) ≤ N)
  have ht0 : 0 ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hpow4 : (2 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 16 * (N : ℝ) := by
    rw [mul_pow, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow hNpos (by norm_num)]
    norm_num
  have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have hlt4 : (3 : ℝ) ^ 4 < (2 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by linarith
  exact lt_of_pow_lt_pow_left₀ 4 ht0 hlt4

private lemma two_mul_rpow_quarter_sub_one_add_inv_lt_max_abs_sub_left
    {N x₁ y₁ x₂ y₂ : ℤ} (hN : 6 ≤ N) (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hx₁₂ : x₁ < x₂) (h₁ : x₁ * y₁ = N) (h₂ : x₂ * y₂ = N) (hx₂_le : (x₂ : ℝ) ≤ Real.sqrt N) :
    2 * (N : ℝ) ^ (1 / 4 : ℝ) - 1 + 1 / (2 * (N : ℝ) ^ (1 / 4 : ℝ) - 1) <
      (max |x₁ - y₁| |x₂ - y₂| : ℝ) := by
  set t : ℝ := 2 * (N : ℝ) ^ (1 / 4 : ℝ)
  have ht3 : 3 < t := three_lt_two_mul_rpow_quarter_int hN
  have ht1 : 2 < t - 1 := by linarith
  have hinv_half : 1 / (t - 1) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) ht1
  by_cases hmid : t - 1 / 2 < (|x₂ - y₂| : ℝ)
  · have hlt : t - 1 + 1 / (t - 1) < (|x₂ - y₂| : ℝ) := by linarith
    exact hlt.trans_le (by exact_mod_cast le_max_right |x₁ - y₁| |x₂ - y₂|)
  · push Not at hmid
    have hx₂pos : 0 < x₂ := by omega
    have hy₂pos : 0 < y₂ := hy₂
    have hy₁pos : 0 < y₁ := hy₁
    have hy₂₁ : y₂ < y₁ := by nlinarith
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : (0 : ℤ) < N)
    have hsq_N : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
    have hx₂R : (0 : ℝ) < x₂ := Int.cast_pos.mpr hx₂pos
    have hxy₂R : (x₂ : ℝ) * y₂ = N := by exact_mod_cast h₂
    have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    have hNy₂ : Real.sqrt N ≤ y₂ := by nlinarith only [hx₂R, hspos, hsq_N, hx₂_le, hxy₂R]
    have hx₂y₂R : (x₂ : ℝ) ≤ y₂ := hx₂_le.trans hNy₂
    have hx₂y₂ : x₂ ≤ y₂ := by exact_mod_cast hx₂y₂R
    have hdiff_le : (y₂ : ℝ) - x₂ ≤ t - 1 / 2 := by
      have habs : |(x₂ : ℝ) - y₂| = y₂ - x₂ := by
        rw [abs_of_nonpos (sub_nonpos.mpr hx₂y₂R)]
        ring
      have hmidR : |(x₂ : ℝ) - y₂| ≤ t - 1 / 2 := by exact_mod_cast hmid
      linarith only [habs, hmidR]
    have hmul_sym : (Real.sqrt N - x₂) ≤ (y₂ - Real.sqrt N) := by
      have heq : (x₂ : ℝ) * (y₂ - Real.sqrt N) = Real.sqrt N * (Real.sqrt N - x₂) := by
        nlinarith only [hsq_N, hxy₂R]
      nlinarith only [heq, hx₂R, hx₂_le]
    have hx₂_lower : (x₂ : ℝ) ≥ Real.sqrt N - (N : ℝ) ^ (1 / 4 : ℝ) + 1 / 4 := by
      have h2 : 2 * (Real.sqrt N - x₂) ≤ (y₂ - Real.sqrt N) + (Real.sqrt N - x₂) := by
        linarith only [hmul_sym]
      have hsum : (y₂ - Real.sqrt N) + (Real.sqrt N - x₂) = y₂ - x₂ := by ring
      have ht_half : t / 2 = (N : ℝ) ^ (1 / 4 : ℝ) := by simp [t]
      linarith only [h2, hsum, hdiff_le, ht_half]
    have hq_sq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt N := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      norm_num
    have h4x₂_lower : (t - 1) ^ 2 ≤ 4 * (x₂ : ℝ) := by
      have ht_sq : (t - 1) ^ 2 = 4 * Real.sqrt N - 4 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 := by
        calc
          (t - 1) ^ 2 = 4 * ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 - 4 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 := by
            simp [t]; ring
          _ = 4 * Real.sqrt N - 4 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 := by rw [hq_sq]
      linarith only [hx₂_lower, ht_sq]
    set b : ℤ := x₂ - x₁
    set a : ℤ := y₁ - y₂
    set Δ : ℤ := y₂ - x₂
    have hb : 1 ≤ b := by omega
    have ha : 1 ≤ a := by omega
    have hΔ0 : 0 ≤ Δ := by omega
    have hkey : (a - b) * x₂ = a * b + b * Δ := by
      have hx₁eq : x₁ = x₂ - b := by ring
      have hy₁eq : y₁ = y₂ + a := by ring
      have hΔeq : y₂ = x₂ + Δ := by ring
      nlinarith only [h₁, h₂, hx₁eq, hy₁eq, hΔeq]
    have hab_pos : 1 ≤ a - b := by nlinarith only [ha, hb, hΔ0, hx₂pos, hkey]
    have hid : (|x₁ - y₁| : ℤ) ^ 2 = 4 * (a - b) * x₂ + (Δ + a - b) ^ 2 := by
      have hx₁y₁ : x₁ - y₁ = -(a + b + Δ) := by simp [a, b, Δ]; ring
      rw [hx₁y₁, abs_neg]
      have hnonneg : 0 ≤ a + b + Δ := by omega
      rw [abs_of_nonneg hnonneg]
      nlinarith only [hkey]
    have hsq_lt : (t - 1 + 1 / (t - 1)) ^ 2 < (|x₁ - y₁| : ℝ) ^ 2 := by
      have hinv_sq : (1 / (t - 1)) ^ 2 < 1 / 4 := by
        have hpos1 : 0 < 1 / (t - 1) := by positivity
        nlinarith only [hinv_half, hpos1]
      have hmul_inv : (t - 1) * (1 / (t - 1)) = 1 := mul_one_div_cancel (by linarith only [ht1])
      have hexp : (t - 1 + 1 / (t - 1)) ^ 2 = (t - 1) ^ 2 + 2 + (1 / (t - 1)) ^ 2 := by
        calc
          (t - 1 + 1 / (t - 1)) ^ 2 =
              (t - 1) ^ 2 + 2 * ((t - 1) * (1 / (t - 1))) + (1 / (t - 1)) ^ 2 := by ring
          _ = (t - 1) ^ 2 + 2 + (1 / (t - 1)) ^ 2 := by rw [hmul_inv]; ring
      rcases eq_or_lt_of_le hΔ0 with hΔzero | hΔpos
      · have hy₂eq : y₂ = x₂ := by omega
        have hNx₂ : N = x₂ ^ 2 := by rw [← h₂, hy₂eq]; ring
        have hsqrt_x₂ : Real.sqrt N = x₂ := by
          rw [show (N : ℝ) = (x₂ : ℝ) ^ 2 by exact_mod_cast hNx₂,
            Real.sqrt_sq hx₂R.le]
        have h4x₂_t2 : 4 * (x₂ : ℝ) = t ^ 2 := by
          calc
            4 * (x₂ : ℝ) = 4 * Real.sqrt N := by rw [hsqrt_x₂]
            _ = 4 * ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by rw [hq_sq]
            _ = t ^ 2 := by simp [t]; ring
        have hidR : (t ^ 2 + 1 : ℝ) ≤ (|x₁ - y₁| : ℝ) ^ 2 := by
          have hmul4 : 4 * x₂ ≤ 4 * (a - b) * x₂ := by nlinarith only [hab_pos, hx₂pos]
          have hZ : 4 * x₂ + 1 ≤ (|x₁ - y₁| : ℤ) ^ 2 := by
            have h1sq : 1 ≤ (Δ + a - b) ^ 2 := by nlinarith only [hΔzero, hab_pos]
            linarith only [hid, hmul4, h1sq]
          have hR : (4 * x₂ + 1 : ℝ) ≤ (|x₁ - y₁| : ℝ) ^ 2 := by exact_mod_cast hZ
          linarith only [h4x₂_t2, hR]
        have hexp2 : (t - 1 + 1 / (t - 1)) ^ 2 = t ^ 2 - 2 * t + 3 + (1 / (t - 1)) ^ 2 := by
          rw [hexp]; ring
        have hlt_t2 : (t - 1 + 1 / (t - 1)) ^ 2 < t ^ 2 + 1 := by
          linarith only [hexp2, ht3, hinv_sq]
        exact hlt_t2.trans_le hidR
      · have h1z : 2 ≤ Δ + a - b := by omega
        have h2z : 4 ≤ (Δ + a - b) ^ 2 := by nlinarith only [h1z]
        have hmul4 : 4 * x₂ ≤ 4 * (a - b) * x₂ := by nlinarith only [hab_pos, hx₂pos]
        have hZ : 4 * x₂ + 4 ≤ (|x₁ - y₁| : ℤ) ^ 2 := by linarith only [hid, hmul4, h2z]
        have hR : 4 * (x₂ : ℝ) + 4 ≤ (|x₁ - y₁| : ℝ) ^ 2 := by exact_mod_cast hZ
        have hlt4 : (t - 1 + 1 / (t - 1)) ^ 2 < (t - 1) ^ 2 + 4 := by
          linarith only [hexp, hinv_sq]
        linarith only [h4x₂_lower, hR, hlt4]
    have hlt_abs : t - 1 + 1 / (t - 1) < (|x₁ - y₁| : ℝ) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
    exact hlt_abs.trans_le (by exact_mod_cast le_max_left |x₁ - y₁| |x₂ - y₂|)

private lemma floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_of_lt_aux
    {N x₁ y₁ x₂ y₂ x₃ y₃ : ℤ} (hN : 6 ≤ N)
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hy₃ : 0 < y₃)
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃)
    (h₁ : x₁ * y₁ = N) (h₂ : x₂ * y₂ = N) (h₃ : x₃ * y₃ = N) :
    ⌊2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / (2 * (N : ℝ) ^ (1 / 4 : ℝ) - 1)⌋ ≤
      max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃| := by
  rw [Int.floor_le_iff]
  have hgoal : 2 * (N : ℝ) ^ (1 / 4 : ℝ) - 1 + 1 / (2 * (N : ℝ) ^ (1 / 4 : ℝ) - 1) <
      (max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃| : ℝ) := by
    rcases le_total (x₂ : ℝ) (Real.sqrt N) with hx₂_le | hN_le
    · have hlt := two_mul_rpow_quarter_sub_one_add_inv_lt_max_abs_sub_left
        hN hx₁ hy₁ hy₂ hx₁₂ h₁ h₂ hx₂_le
      exact hlt.trans_le (by exact_mod_cast le_max_left _ |x₃ - y₃|)
    · have hx₂pos : 0 < x₂ := by omega
      have hx₃pos : 0 < x₃ := by omega
      have hy₃₂ : y₃ < y₂ := by nlinarith only [hx₂pos, hx₂₃, hy₃, h₂, h₃]
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : (0 : ℤ) < N)
      have hsq_N : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
      have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
      have hxy₂R : (x₂ : ℝ) * y₂ = N := by exact_mod_cast h₂
      have hy₂_le : (y₂ : ℝ) ≤ Real.sqrt N := by nlinarith only [hN_le, hspos, hsq_N, hxy₂R]
      have h₃' : y₃ * x₃ = N := by rw [mul_comm]; exact h₃
      have h₂' : y₂ * x₂ = N := by rw [mul_comm]; exact h₂
      have hlt := two_mul_rpow_quarter_sub_one_add_inv_lt_max_abs_sub_left
        hN hy₃ hx₃pos hx₂pos hy₃₂ h₃' h₂' hy₂_le
      have hsym : max |y₃ - x₃| |y₂ - x₂| ≤ max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃| := by
        rw [abs_sub_comm y₃ x₃, abs_sub_comm y₂ x₂]
        omega
      exact hlt.trans_le (by exact_mod_cast hsym)
  push_cast at hgoal ⊢
  linarith

/-- Ordered integer version of the sharp lower bound for three positive lattice points on
`x * y = N` when `6 ≤ N` and `x₁ < x₂ < x₃`. -/
theorem floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_of_lt_int
    {N x₁ y₁ x₂ y₂ x₃ y₃ : ℤ} (hN : 6 ≤ N)
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃)
    (h₁ : x₁ * y₁ = N) (h₂ : x₂ * y₂ = N) (h₃ : x₃ * y₃ = N) :
    ⌊2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / (2 * (N : ℝ) ^ (1 / 4 : ℝ) - 1)⌋ ≤
      max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃| := by
  have hy₁ : 0 < y₁ := by nlinarith
  have hy₂ : 0 < y₂ := by nlinarith
  have hy₃ : 0 < y₃ := by nlinarith
  exact floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_of_lt_aux
    hN hx₁ hy₁ hy₂ hy₃ hx₁₂ hx₂₃ h₁ h₂ h₃

/-- Sharp lower bound for three distinct positive integer lattice points `(xᵢ, yᵢ)` on
`x * y = N` with `6 ≤ N`: `⌊2 * N^(1/4) + 1 / (2 * N^(1/4) - 1)⌋ ≤ max_i |xᵢ - yᵢ|`. -/
theorem floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_int
    {N x₁ y₁ x₂ y₂ x₃ y₃ : ℤ} (hN : 6 ≤ N)
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx₂ : 0 < x₂) (hy₂ : 0 < y₂)
    (hx₃ : 0 < x₃) (hy₃ : 0 < y₃)
    (h₁ : x₁ * y₁ = N) (h₂ : x₂ * y₂ = N) (h₃ : x₃ * y₃ = N)
    (hne₁₂ : (x₁, y₁) ≠ (x₂, y₂)) (hne₁₃ : (x₁, y₁) ≠ (x₃, y₃))
    (hne₂₃ : (x₂, y₂) ≠ (x₃, y₃)) :
    ⌊2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / (2 * (N : ℝ) ^ (1 / 4 : ℝ) - 1)⌋ ≤
      max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃| := by
  have hx₁₂ : x₁ ≠ x₂ := by
    intro heq
    apply hne₁₂
    ext
    · exact heq
    · have : x₁ * y₁ = x₁ * y₂ := by rw [h₁, ← h₂, heq]
      exact mul_left_cancel₀ hx₁.ne' this
  have hx₁₃ : x₁ ≠ x₃ := by
    intro heq
    apply hne₁₃
    ext
    · exact heq
    · have : x₁ * y₁ = x₁ * y₃ := by rw [h₁, ← h₃, heq]
      exact mul_left_cancel₀ hx₁.ne' this
  have hx₂₃ : x₂ ≠ x₃ := by
    intro heq
    apply hne₂₃
    ext
    · exact heq
    · have : x₂ * y₂ = x₂ * y₃ := by rw [h₂, ← h₃, heq]
      exact mul_left_cancel₀ hx₂.ne' this
  rcases lt_or_gt_of_ne hx₁₂ with h12 | h21
  · rcases lt_or_gt_of_ne hx₂₃ with h23 | h32
    · exact floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_of_lt_aux
        hN hx₁ hy₁ hy₂ hy₃ h12 h23 h₁ h₂ h₃
    · rcases lt_or_gt_of_ne hx₁₃ with h13 | h31
      · have hle := floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_of_lt_aux
          hN hx₁ hy₁ hy₃ hy₂ h13 h32 h₁ h₃ h₂
        exact hle.trans (by omega)
      · have hle := floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_of_lt_aux
          hN hx₃ hy₃ hy₁ hy₂ h31 h12 h₃ h₁ h₂
        exact hle.trans (by omega)
  · rcases lt_or_gt_of_ne hx₁₃ with h13 | h31
    · have hle := floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_of_lt_aux
        hN hx₂ hy₂ hy₁ hy₃ h21 h13 h₂ h₁ h₃
      exact hle.trans (by omega)
    · rcases lt_or_gt_of_ne hx₂₃ with h23 | h32
      · have hle := floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_of_lt_aux
          hN hx₂ hy₂ hy₃ hy₁ h23 h31 h₂ h₃ h₁
        exact hle.trans (by omega)
      · have hle := floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_of_lt_aux
          hN hx₃ hy₃ hy₂ hy₁ h32 h21 h₃ h₂ h₁
        exact hle.trans (by omega)

/-- For positive natural lattice points `(x, y)` on `x * y = N`, the $L^1$-distance to
`(Real.sqrt N, Real.sqrt N)` equals `((x : ℤ) - y).natAbs`. -/
theorem abs_sub_sqrt_add_abs_sub_sqrt_nat {N x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x * y = N) :
    |(x : ℝ) - Real.sqrt N| + |(y : ℝ) - Real.sqrt N| = (((x : ℤ) - y).natAbs : ℝ) := by
  have hxR : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have hyR : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have hxyR : (x : ℝ) * y = N := by exact_mod_cast hxy
  have hrhs : (((x : ℤ) - y).natAbs : ℝ) = |(x : ℝ) - y| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    push_cast
    rfl
  rw [abs_sub_sqrt_add_abs_sub_sqrt_real hxR hyR hxyR, hrhs]

/-- For three positive natural lattice points `(xᵢ, yᵢ)` on `x * y = N`, the maximal
$L^1$-distance to `(Real.sqrt N, Real.sqrt N)` equals the maximum of `((xᵢ : ℤ) - yᵢ).natAbs`. -/
theorem max_abs_sub_sqrt_add_abs_sub_sqrt_nat {N x₁ y₁ x₂ y₂ x₃ y₃ : ℕ}
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx₂ : 0 < x₂) (hy₂ : 0 < y₂)
    (hx₃ : 0 < x₃) (hy₃ : 0 < y₃)
    (h₁ : x₁ * y₁ = N) (h₂ : x₂ * y₂ = N) (h₃ : x₃ * y₃ = N) :
    max (max (|(x₁ : ℝ) - Real.sqrt N| + |(y₁ : ℝ) - Real.sqrt N|)
      (|(x₂ : ℝ) - Real.sqrt N| + |(y₂ : ℝ) - Real.sqrt N|))
      (|(x₃ : ℝ) - Real.sqrt N| + |(y₃ : ℝ) - Real.sqrt N|) =
    (max (max ((x₁ : ℤ) - y₁).natAbs ((x₂ : ℤ) - y₂).natAbs)
      ((x₃ : ℤ) - y₃).natAbs : ℝ) := by
  rw [abs_sub_sqrt_add_abs_sub_sqrt_nat hx₁ hy₁ h₁,
    abs_sub_sqrt_add_abs_sub_sqrt_nat hx₂ hy₂ h₂,
    abs_sub_sqrt_add_abs_sub_sqrt_nat hx₃ hy₃ h₃]

private lemma three_lt_two_mul_rpow_quarter_nat {N : ℕ} (hN : 6 ≤ N) :
    3 < 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hNpos : (0 : ℝ) ≤ N := by positivity
  have ht0 : 0 ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hpow4 : (2 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 16 * (N : ℝ) := by
    rw [mul_pow, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow hNpos (by norm_num)]
    norm_num
  have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast hN
  exact lt_of_pow_lt_pow_left₀ 4 ht0 (by linarith [show (3 : ℝ) ^ 4 < 16 * (N : ℝ) by linarith])

/-- Natural-number specialization of the sharp fourth-root lower bound for three ordered
positive factorizations `x₁ < x₂ < x₃` of `N ≥ 6`. -/
theorem floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_nat
    {N x₁ y₁ x₂ y₂ x₃ y₃ : ℕ} (hN : 6 ≤ N)
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃)
    (h₁ : x₁ * y₁ = N) (h₂ : x₂ * y₂ = N) (h₃ : x₃ * y₃ = N) :
    ⌊2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / (2 * (N : ℝ) ^ (1 / 4 : ℝ) - 1)⌋₊ ≤
      max (max ((x₁ : ℤ) - y₁).natAbs ((x₂ : ℤ) - y₂).natAbs)
        ((x₃ : ℤ) - y₃).natAbs := by
  have hZ := floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_of_lt_int
    (N := (N : ℤ)) (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) (x₃ := x₃) (y₃ := y₃)
    (by exact_mod_cast hN) (by exact_mod_cast hx₁) (by exact_mod_cast hx₁₂)
    (by exact_mod_cast hx₂₃) (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    (by exact_mod_cast h₃)
  have ht3 : 3 < 2 * (N : ℝ) ^ (1 / 4 : ℝ) := three_lt_two_mul_rpow_quarter_nat hN
  have hinv : 0 < 1 / (2 * (N : ℝ) ^ (1 / 4 : ℝ) - 1) := one_div_pos.mpr (by linarith)
  have hXpos : 0 ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / (2 * (N : ℝ) ^ (1 / 4 : ℝ) - 1) := by
    linarith
  rw [← Int.ofNat_le, Int.natCast_floor_eq_floor hXpos]
  push_cast
  exact hZ

/-- Consequence for `⌊2 * N ^ (1 / 4)⌋₊` across all positive natural numbers `N > 0` with three
ordered positive factorizations `x₁ < x₂ < x₃`. -/
theorem floor_two_mul_rpow_quarter_le_max_abs_sub_nat
    {N x₁ y₁ x₂ y₂ x₃ y₃ : ℕ} (hN : 0 < N)
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃)
    (h₁ : x₁ * y₁ = N) (h₂ : x₂ * y₂ = N) (h₃ : x₃ * y₃ = N) :
    ⌊2 * (N : ℝ) ^ (1 / 4 : ℝ)⌋₊ ≤
      max (max ((x₁ : ℤ) - y₁).natAbs ((x₂ : ℤ) - y₂).natAbs)
        ((x₃ : ℤ) - y₃).natAbs := by
  by_cases hN6 : 6 ≤ N
  · have hstep := floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_nat
      hN6 hx₁ hx₁₂ hx₂₃ h₁ h₂ h₃
    have hlt3 : 3 < 2 * (N : ℝ) ^ (1 / 4 : ℝ) := three_lt_two_mul_rpow_quarter_nat hN6
    have hinv0 : 0 ≤ 1 / (2 * (N : ℝ) ^ (1 / 4 : ℝ) - 1) := one_div_nonneg.mpr (by linarith)
    exact (Nat.floor_mono (by linarith)).trans hstep
  · have hy₂pos : 0 < y₂ := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at h₂; omega)
    have hy₃pos : 0 < y₃ := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at h₃; omega)
    have hx₃le : x₃ ≤ N := by nlinarith
    have hNlt : N ≤ 5 := by omega
    have hN4 : N = 4 := by
      interval_cases N
      · omega
      · omega
      · have hx₂_eq : x₂ = 2 := by omega
        rw [hx₂_eq] at h₂
        omega
      · rfl
      · have hx₂le : x₂ ≤ 4 := by omega
        interval_cases x₂ <;> omega
    subst hN4
    have hx₃_eq : x₃ = 4 := by
      have hx₃_rng : x₃ = 3 ∨ x₃ = 4 := by omega
      rcases hx₃_rng with h3' | h4'
      · rw [h3'] at h₃; omega
      · exact h4'
    subst hx₃_eq
    have hx₂_eq : x₂ = 2 := by
      have hx₂_rng : x₂ = 2 ∨ x₂ = 3 := by omega
      rcases hx₂_rng with h2' | h3'
      · exact h2'
      · rw [h3'] at h₂; omega
    subst hx₂_eq
    have hx₁_eq : x₁ = 1 := by omega
    subst hx₁_eq
    have hy₁_eq : y₁ = 4 := by omega
    have hy₂_eq : y₂ = 2 := by omega
    have hy₃_eq : y₃ = 1 := by omega
    subst hy₁_eq hy₂_eq hy₃_eq
    have h4lt : 2 * ((4 : ℕ) : ℝ) ^ (1 / 4 : ℝ) < 3 := by
      have hpow4 : (2 * ((4 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 64 := by
        rw [mul_pow, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
          Real.rpow_inv_natCast_pow (by positivity) (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by linarith [show (64 : ℝ) < 3 ^ 4 by norm_num])
    have hfl : ⌊2 * ((4 : ℕ) : ℝ) ^ (1 / 4 : ℝ)⌋₊ < 3 :=
      (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast h4lt)
    omega

/-- Optimal polynomial family of three positive lattice points on `x * y = N`:
`(K * (K + 1), (K + 1) * (K + 2))`, `(K * (K + 2), (K + 1) ^ 2)`, `((K + 1) ^ 2, K * (K + 2))`
with `N = K * (K + 1) ^ 2 * (K + 2)`. -/
theorem optimal_poly_lattice_points_int {K : ℤ} (hK : 1 ≤ K) :
    12 ≤ K * (K + 1) ^ 2 * (K + 2) ∧
      0 < K * (K + 1) ∧
      K * (K + 1) < K * (K + 2) ∧
      K * (K + 2) < (K + 1) ^ 2 ∧
      K * (K + 1) * ((K + 1) * (K + 2)) = K * (K + 1) ^ 2 * (K + 2) ∧
      K * (K + 2) * (K + 1) ^ 2 = K * (K + 1) ^ 2 * (K + 2) ∧
      (K + 1) ^ 2 * (K * (K + 2)) = K * (K + 1) ^ 2 * (K + 2) := by
  have hsq : 4 ≤ (K + 1) ^ 2 := by nlinarith
  have hk2 : 3 ≤ K + 2 := by omega
  have hmul : 12 ≤ (K + 1) ^ 2 * (K + 2) := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, ?_, by ring, by ring, by ring⟩ <;> nlinarith

/-- Maximal coordinate difference of the optimal polynomial family equals `2 * (K + 1)`. -/
theorem optimal_poly_max_abs_sub_int {K : ℤ} (hK : 1 ≤ K) :
    max (max |K * (K + 1) - (K + 1) * (K + 2)| |K * (K + 2) - (K + 1) ^ 2|)
      |(K + 1) ^ 2 - K * (K + 2)| = 2 * (K + 1) := by
  have h1 : K * (K + 1) - (K + 1) * (K + 2) = -(2 * (K + 1)) := by ring
  have h2 : K * (K + 2) - (K + 1) ^ 2 = -1 := by ring
  have h3 : (K + 1) ^ 2 - K * (K + 2) = 1 := by ring
  rw [h1, h2, h3, abs_neg, abs_neg, abs_one]
  have hpos : 0 ≤ 2 * (K + 1) := by omega
  rw [abs_of_nonneg hpos]
  omega

/-- For `K ≥ 1` and `N = K * (K + 1) ^ 2 * (K + 2)`, `2 * N ^ (1 / 4) < 2 * (K + 1)`. -/
theorem two_mul_rpow_quarter_lt_optimal_poly_int {K : ℤ} (hK : 1 ≤ K) :
    2 * ((K * (K + 1) ^ 2 * (K + 2) : ℤ) : ℝ) ^ (1 / 4 : ℝ) < 2 * (K + 1 : ℝ) := by
  set N : ℤ := K * (K + 1) ^ 2 * (K + 2)
  have hNpos : (0 : ℝ) ≤ N := by
    have : 12 ≤ N := (optimal_poly_lattice_points_int hK).1
    exact_mod_cast (by omega : (0 : ℤ) ≤ N)
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlt_pow4 : (N : ℝ) < (K + 1 : ℝ) ^ 4 := by
    have hZ : N < (K + 1) ^ 4 := by
      have : (K + 1) ^ 4 - N = (K + 1) ^ 2 := by simp [N]; ring
      nlinarith
    exact_mod_cast hZ
  have hlt_q : (N : ℝ) ^ (1 / 4 : ℝ) < K + 1 := by
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num,
      Real.rpow_inv_lt_iff_of_pos hNpos (by linarith) (by norm_num)]
    exact_mod_cast hlt_pow4
  linarith

/-- For `K ≥ 1` and `N = K * (K + 1) ^ 2 * (K + 2)`,
`2 * (K + 1) < 2 * N ^ (1 / 4) + 1 / (2 * N ^ (1 / 4) - 1)`. -/
theorem optimal_poly_lt_two_mul_rpow_quarter_add_inv_int {K : ℤ} (hK : 1 ≤ K) :
    2 * (K + 1 : ℝ) <
      2 * ((K * (K + 1) ^ 2 * (K + 2) : ℤ) : ℝ) ^ (1 / 4 : ℝ) +
        1 / (2 * ((K * (K + 1) ^ 2 * (K + 2) : ℤ) : ℝ) ^ (1 / 4 : ℝ) - 1) := by
  set N : ℤ := K * (K + 1) ^ 2 * (K + 2)
  have hN12 : 12 ≤ N := (optimal_poly_lattice_points_int hK).1
  have hNpos : (0 : ℝ) ≤ N := by exact_mod_cast (by omega : (0 : ℤ) ≤ N)
  have ht3 : 3 < 2 * (N : ℝ) ^ (1 / 4 : ℝ) :=
    three_lt_two_mul_rpow_quarter_int (by omega)
  have ht_lt : 2 * (N : ℝ) ^ (1 / 4 : ℝ) < 2 * (K + 1 : ℝ) :=
    two_mul_rpow_quarter_lt_optimal_poly_int hK
  set u : ℝ := K + 1
  have hu2 : 2 ≤ u := by
    have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  set x : ℝ := 1 / u ^ 2
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    have hu4 : 4 ≤ u ^ 2 := by nlinarith
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu4).trans (by norm_num)
  have hlem0 : 1 - x / 4 - x ^ 2 / 4 < (1 - x) ^ (1 / 4 : ℝ) :=
    one_sub_div_four_sub_sq_div_four_lt_rpow_one_quarter hx0 hx1
  have hN_eq : (N : ℝ) = u ^ 4 * (1 - x) := by
    have hu0 : u ≠ 0 := by linarith
    have hNZ : (N : ℝ) = ((K * (K + 1) ^ 2 * (K + 2) : ℤ) : ℝ) := rfl
    rw [hNZ]
    push_cast
    change (K : ℝ) * (K + 1 : ℝ) ^ 2 * (K + 2 : ℝ) = u ^ 4 * (1 - 1 / u ^ 2)
    have hKeq : (K : ℝ) = u - 1 := by simp [u]
    have hdiv : u ^ 4 * (1 / u ^ 2) = u ^ 2 := by
      rw [mul_one_div, show u ^ 4 = u ^ 2 * u ^ 2 by ring,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 hu0)]
    rw [hKeq, mul_sub, mul_one, hdiv]
    ring
  have hrpow_N : (N : ℝ) ^ (1 / 4 : ℝ) = u * (1 - x) ^ (1 / 4 : ℝ) := by
    have hu0 : 0 ≤ u := by linarith
    have h1x : 0 ≤ 1 - x := by linarith
    rw [hN_eq, Real.mul_rpow (by positivity) h1x,
      ← Real.rpow_natCast u 4, ← Real.rpow_mul hu0]
    norm_num
  have hdiff_lt : 2 * u - 2 * (N : ℝ) ^ (1 / 4 : ℝ) < 1 / (2 * u) + 1 / (2 * u ^ 3) := by
    have hu0 : 0 < u := by linarith
    have h1 : u - (N : ℝ) ^ (1 / 4 : ℝ) = u * (1 - (1 - x) ^ (1 / 4 : ℝ)) := by
      rw [hrpow_N]; ring
    have h2 : 1 - (1 - x) ^ (1 / 4 : ℝ) < x / 4 + x ^ 2 / 4 := by linarith
    have h3 : u * (x / 4 + x ^ 2 / 4) = 1 / (4 * u) + 1 / (4 * u ^ 3) := by
      simp only [x]
      have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0.ne'
      have hu3_ne : u ^ 3 ≠ 0 := pow_ne_zero 3 hu0.ne'
      have hu4_ne : u ^ 4 ≠ 0 := pow_ne_zero 4 hu0.ne'
      field_simp [hu0.ne', hu2_ne, hu3_ne, hu4_ne]
    have h4 : u * (1 - (1 - x) ^ (1 / 4 : ℝ)) < u * (x / 4 + x ^ 2 / 4) :=
      mul_lt_mul_of_pos_left h2 hu0
    have h5 : 2 * (1 / (4 * u) + 1 / (4 * u ^ 3)) = 1 / (2 * u) + 1 / (2 * u ^ 3) := by
      have hu3_ne : u ^ 3 ≠ 0 := pow_ne_zero 3 hu0.ne'
      have ha : 2 * (1 / (4 * u)) = 1 / (2 * u) := by field_simp [hu0.ne']; norm_num
      have hb : 2 * (1 / (4 * u ^ 3)) = 1 / (2 * u ^ 3) := by field_simp [hu3_ne]; norm_num
      rw [mul_add, ha, hb]
    linarith
  have hpoly_lt : 1 / (2 * u) + 1 / (2 * u ^ 3) < 1 / (2 * u - 1) := by
    have hu0 : 0 < u := by linarith
    have h2u1 : 0 < 2 * u - 1 := by linarith
    have hsum : 1 / (2 * u) + 1 / (2 * u ^ 3) = (u ^ 2 + 1) / (2 * u ^ 3) := by
      have hu3_ne : u ^ 3 ≠ 0 := pow_ne_zero 3 hu0.ne'
      field_simp [hu0.ne', hu3_ne]
    rw [hsum, div_lt_div_iff₀ (by positivity) h2u1]
    have hdiff_pos : 0 < 2 * u ^ 3 - (u ^ 2 + 1) * (2 * u - 1) := by
      have hid : 2 * u ^ 3 - (u ^ 2 + 1) * (2 * u - 1) = (u - 1) ^ 2 := by ring
      rw [hid]
      nlinarith
    linarith
  have hinv_lt : 1 / (2 * u - 1) < 1 / (2 * (N : ℝ) ^ (1 / 4 : ℝ) - 1) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  linarith

/-- Exact floor equality for the optimal polynomial family when `1 ≤ K`:
`max_i |xᵢ - yᵢ| = ⌊2 * N ^ (1 / 4) + 1 / (2 * N ^ (1 / 4) - 1)⌋`. -/
theorem optimal_poly_max_abs_sub_eq_floor_int {K : ℤ} (hK : 1 ≤ K) :
    max (max |K * (K + 1) - (K + 1) * (K + 2)| |K * (K + 2) - (K + 1) ^ 2|)
      |(K + 1) ^ 2 - K * (K + 2)| =
    ⌊2 * ((K * (K + 1) ^ 2 * (K + 2) : ℤ) : ℝ) ^ (1 / 4 : ℝ) +
      1 / (2 * ((K * (K + 1) ^ 2 * (K + 2) : ℤ) : ℝ) ^ (1 / 4 : ℝ) - 1)⌋ := by
  rw [optimal_poly_max_abs_sub_int hK]
  symm
  rw [Int.floor_eq_iff]
  set N : ℤ := K * (K + 1) ^ 2 * (K + 2)
  have hN12 : 12 ≤ N := (optimal_poly_lattice_points_int hK).1
  have ht3 : 3 < 2 * (N : ℝ) ^ (1 / 4 : ℝ) :=
    three_lt_two_mul_rpow_quarter_int (by omega)
  have hinv_half : 1 / (2 * (N : ℝ) ^ (1 / 4 : ℝ) - 1) < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hlt1 : 2 * (N : ℝ) ^ (1 / 4 : ℝ) < 2 * (K + 1 : ℝ) :=
    two_mul_rpow_quarter_lt_optimal_poly_int hK
  have hlt2 : 2 * (K + 1 : ℝ) <
      2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / (2 * (N : ℝ) ^ (1 / 4 : ℝ) - 1) :=
    optimal_poly_lt_two_mul_rpow_quarter_add_inv_int hK
  push_cast
  exact ⟨hlt2.le, by linarith⟩

/-- The lower bound `⌊2 * N ^ (1 / 4) + 1 / (2 * N ^ (1 / 4) - 1)⌋` is best possible:
for every `M : ℤ`, there exists `N ≥ max M 6` with three positive lattice points attaining
equality. -/
theorem exists_ge_floor_two_mul_rpow_quarter_add_inv_eq_max_abs_sub_int (M : ℤ) :
    ∃ N ≥ max M 6, ∃ x₁ y₁ x₂ y₂ x₃ y₃ : ℤ,
      0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
      x₁ * y₁ = N ∧ x₂ * y₂ = N ∧ x₃ * y₃ = N ∧
      max (max |x₁ - y₁| |x₂ - y₂|) |x₃ - y₃| =
        ⌊2 * (N : ℝ) ^ (1 / 4 : ℝ) + 1 / (2 * (N : ℝ) ^ (1 / 4 : ℝ) - 1)⌋ := by
  set K : ℤ := max M 1
  have hK : 1 ≤ K := le_max_right M 1
  have hMK : M ≤ K := le_max_left M 1
  have hpts := optimal_poly_lattice_points_int hK
  have hNge6 : 6 ≤ K * (K + 1) ^ 2 * (K + 2) := by omega
  have hNgeM : M ≤ K * (K + 1) ^ 2 * (K + 2) := by
    have hsq : 4 ≤ (K + 1) ^ 2 := by nlinarith
    have hk2 : 3 ≤ K + 2 := by omega
    have hAB : 12 ≤ (K + 1) ^ 2 * (K + 2) := by nlinarith
    have hmul : 12 * K ≤ K * (K + 1) ^ 2 * (K + 2) := by nlinarith
    omega
  refine ⟨K * (K + 1) ^ 2 * (K + 2), max_le hNgeM hNge6,
    K * (K + 1), (K + 1) * (K + 2), K * (K + 2), (K + 1) ^ 2, (K + 1) ^ 2, K * (K + 2),
    hpts.2.1, hpts.2.2.1, hpts.2.2.2.1, hpts.2.2.2.2.1, hpts.2.2.2.2.2.1,
    hpts.2.2.2.2.2.2, optimal_poly_max_abs_sub_eq_floor_int hK⟩

/-- Concrete `K = 99` example: `99990000 = 9900 * 10100 = 9999 * 10000 = 10100 * 9900` with
maximal coordinate difference `200` and
`⌊2 * 99990000 ^ (1 / 4) + 1 / (2 * 99990000 ^ (1 / 4) - 1)⌋ = 200`. -/
theorem floor_two_mul_rpow_quarter_add_inv_99990000_int :
    (99990000 : ℤ) = 9900 * 10100 ∧
      (99990000 : ℤ) = 9999 * 10000 ∧
      (99990000 : ℤ) = 10100 * 9900 ∧
      (10100 : ℤ) - 9900 = 200 ∧
      max (max |(9900 : ℤ) - 10100| |(9999 : ℤ) - 10000|) |(10100 : ℤ) - 9900| = 200 ∧
      ⌊2 * (99990000 : ℝ) ^ (1 / 4 : ℝ) +
        1 / (2 * (99990000 : ℝ) ^ (1 / 4 : ℝ) - 1)⌋ = 200 := by
  have heq := optimal_poly_max_abs_sub_eq_floor_int (K := 99) (by norm_num)
  have hmax : max (max |(99 : ℤ) * (99 + 1) - (99 + 1) * (99 + 2)|
      |(99 : ℤ) * (99 + 2) - (99 + 1) ^ 2|)
      |(99 + 1 : ℤ) ^ 2 - 99 * (99 + 2)| = 200 := by norm_num
  have hN : ((99 : ℤ) * (99 + 1) ^ 2 * (99 + 2) : ℤ) = 99990000 := by norm_num
  rw [hmax, hN] at heq
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, heq.symm⟩

/-- Second (non-optimal) polynomial family of three positive lattice points on `x * y = N`:
`(6 * K ^ 2, (2 * K + 1) * (3 * K + 1))`, `(2 * K * (3 * K + 1), 3 * K * (2 * K + 1))`,
and `(3 * K * (2 * K + 1), 2 * K * (3 * K + 1))` with
`N = 6 * K ^ 2 * (2 * K + 1) * (3 * K + 1)`. -/
theorem nonoptimal_poly_lattice_points_int {K : ℤ} (hK : 1 ≤ K) :
    0 < 6 * K ^ 2 ∧
      6 * K ^ 2 < 2 * K * (3 * K + 1) ∧
      2 * K * (3 * K + 1) < 3 * K * (2 * K + 1) ∧
      6 * K ^ 2 * ((2 * K + 1) * (3 * K + 1)) = 6 * K ^ 2 * (2 * K + 1) * (3 * K + 1) ∧
      2 * K * (3 * K + 1) * (3 * K * (2 * K + 1)) =
        6 * K ^ 2 * (2 * K + 1) * (3 * K + 1) ∧
      3 * K * (2 * K + 1) * (2 * K * (3 * K + 1)) =
        6 * K ^ 2 * (2 * K + 1) * (3 * K + 1) := by
  refine ⟨?_, ?_, ?_, by ring, by ring, by ring⟩ <;> nlinarith

/-- Maximal coordinate difference of the second (non-optimal) polynomial family equals
`5 * K + 1`. -/
theorem nonoptimal_poly_max_abs_sub_int {K : ℤ} (hK : 1 ≤ K) :
    max (max |6 * K ^ 2 - (2 * K + 1) * (3 * K + 1)|
        |2 * K * (3 * K + 1) - 3 * K * (2 * K + 1)|)
      |3 * K * (2 * K + 1) - 2 * K * (3 * K + 1)| = 5 * K + 1 := by
  have h1 : 6 * K ^ 2 - (2 * K + 1) * (3 * K + 1) = -(5 * K + 1) := by ring
  have h2 : 2 * K * (3 * K + 1) - 3 * K * (2 * K + 1) = -K := by ring
  have h3 : 3 * K * (2 * K + 1) - 2 * K * (3 * K + 1) = K := by ring
  rw [h1, h2, h3, abs_neg, abs_neg, abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
  omega

/-- Optimal natural-number polynomial family of three ordered positive lattice points on
`x * y = N` for `1 ≤ K`. -/
theorem optimal_poly_lattice_points_nat {K : ℕ} (hK : 1 ≤ K) :
    12 ≤ K * (K + 1) ^ 2 * (K + 2) ∧
      0 < K * (K + 1) ∧
      K * (K + 1) < K * (K + 2) ∧
      K * (K + 2) < (K + 1) ^ 2 ∧
      K * (K + 1) * ((K + 1) * (K + 2)) = K * (K + 1) ^ 2 * (K + 2) ∧
      K * (K + 2) * (K + 1) ^ 2 = K * (K + 1) ^ 2 * (K + 2) ∧
      (K + 1) ^ 2 * (K * (K + 2)) = K * (K + 1) ^ 2 * (K + 2) := by
  have hsq : 4 ≤ (K + 1) ^ 2 := by nlinarith
  have hk2 : 3 ≤ K + 2 := by omega
  have hAB : 12 ≤ (K + 1) ^ 2 * (K + 2) := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, ?_, by ring, by ring, by ring⟩ <;> nlinarith

/-- Maximal coordinate difference of the natural-number optimal polynomial family equals
`2 * (K + 1)`. -/
theorem optimal_poly_max_abs_sub_nat {K : ℕ} (hK : 1 ≤ K) :
    max (max ((K * (K + 1) : ℤ) - ((K + 1) * (K + 2) : ℕ)).natAbs
        ((K * (K + 2) : ℤ) - ((K + 1) ^ 2 : ℕ)).natAbs)
      (((K + 1) ^ 2 : ℕ) - (K * (K + 2) : ℕ) : ℤ).natAbs = 2 * (K + 1) := by
  have h1 : (K * (K + 1) : ℤ) - ((K + 1) * (K + 2) : ℕ) = -((2 * (K + 1) : ℕ) : ℤ) := by
    push_cast; ring
  have h2 : (K * (K + 2) : ℤ) - ((K + 1) ^ 2 : ℕ) = -((1 : ℕ) : ℤ) := by
    push_cast; ring
  have h3 : (((K + 1) ^ 2 : ℕ) - (K * (K + 2) : ℕ) : ℤ) = ((1 : ℕ) : ℤ) := by
    push_cast; ring
  rw [h1, h2, h3, Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
  omega

/-- Exact natural-floor equality for the optimal polynomial family when `1 ≤ K`. -/
theorem optimal_poly_max_abs_sub_eq_floor_nat {K : ℕ} (hK : 1 ≤ K) :
    max (max ((K * (K + 1) : ℤ) - ((K + 1) * (K + 2) : ℕ)).natAbs
        ((K * (K + 2) : ℤ) - ((K + 1) ^ 2 : ℕ)).natAbs)
      (((K + 1) ^ 2 : ℕ) - (K * (K + 2) : ℕ) : ℤ).natAbs =
    ⌊2 * ((K * (K + 1) ^ 2 * (K + 2) : ℕ) : ℝ) ^ (1 / 4 : ℝ) +
      1 / (2 * ((K * (K + 1) ^ 2 * (K + 2) : ℕ) : ℝ) ^ (1 / 4 : ℝ) - 1)⌋₊ := by
  have hZ := optimal_poly_max_abs_sub_eq_floor_int (K := (K : ℤ)) (by exact_mod_cast hK)
  have h1 : (K : ℤ) * (K + 1) ^ 2 * (K + 2) = (K * (K + 1) ^ 2 * (K + 2) : ℕ) := by
    push_cast; rfl
  have hN12 : 12 ≤ K * (K + 1) ^ 2 * (K + 2) := (optimal_poly_lattice_points_nat hK).1
  have ht3 : 3 < 2 * ((K * (K + 1) ^ 2 * (K + 2) : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
    three_lt_two_mul_rpow_quarter_nat (by omega)
  have hinv : 0 < 1 / (2 * ((K * (K + 1) ^ 2 * (K + 2) : ℕ) : ℝ) ^ (1 / 4 : ℝ) - 1) :=
    one_div_pos.mpr (by linarith)
  have hXpos : 0 ≤ 2 * ((K * (K + 1) ^ 2 * (K + 2) : ℕ) : ℝ) ^ (1 / 4 : ℝ) +
      1 / (2 * ((K * (K + 1) ^ 2 * (K + 2) : ℕ) : ℝ) ^ (1 / 4 : ℝ) - 1) := by linarith
  rw [← Int.ofNat_inj, Int.natCast_floor_eq_floor hXpos]
  rw [optimal_poly_max_abs_sub_int (by exact_mod_cast hK), h1] at hZ
  have hnat : max (max ((K * (K + 1) : ℤ) - ((K + 1) * (K + 2) : ℕ)).natAbs
      ((K * (K + 2) : ℤ) - ((K + 1) ^ 2 : ℕ)).natAbs)
      (((K + 1) ^ 2 : ℕ) - (K * (K + 2) : ℕ) : ℤ).natAbs = 2 * (K + 1) :=
    optimal_poly_max_abs_sub_nat hK
  rw [hnat]
  exact_mod_cast hZ

end Papers.arxiv_2507_07094
