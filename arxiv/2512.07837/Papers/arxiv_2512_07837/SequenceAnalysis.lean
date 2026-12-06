module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Selime Beyza Özçevik and Abdullah Dertli, "Cartan Horadam Spinors", arXiv:2512.07837 (v1),
   https://arxiv.org/abs/2512.07837v1. Original paper copyright (c) 2025 Selime Beyza Özçevik and
   Abdullah Dertli, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import PaperLib.Algebra.LinearRecurrence.Horadam

import Papers.arxiv_2512_07837.Sequences

/-!
# Horadam Binet Formulas and Generating Functions

This file develops the quadratic-root Binet formulas and formal as well as convergent analytic
generating functions for Horadam sequences underlying the Cartan--Horadam numbers and spinors of
Selime Beyza Özçevik and Abdullah Dertli, *Cartan Horadam Spinors* (`arXiv:2512.07837v1`).

Building on `Papers.arxiv_2512_07837.Sequences`, `LinearRecurrence.orderTwo`,
`LinearRecurrence.denomPoly`, and `LinearRecurrence.numeratorPoly`, we establish:
* general field-valued, real hyperbolic, and complex quadratic-root Binet formulas for both
  `horadam a b p q n` and shifted components `horadam a b p q (n + k)`;
* formal power series rational generating function identities in `R⟦X⟧`;
* convergent analytic `tsum` generating functions over complete normed fields on the disc
  `‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 < 1`.

## Main declarations

* `Papers.arxiv_2512_07837.horadam_charRootPlus_sq_sub`,
  `Papers.arxiv_2512_07837.horadam_charRootMinus_sq_sub`,
  `Papers.arxiv_2512_07837.horadamRootPlus_sq_sub`,
  `Papers.arxiv_2512_07837.horadamRootMinus_sq_sub`: Horadam characteristic equation root
  identities `x ^ 2 - p * x - q = 0` over fields of characteristic `≠ 2` and `ℝ`.
* `Papers.arxiv_2512_07837.horadam_eq_binet_of_sq_eq`,
  `Papers.arxiv_2512_07837.horadam_add_eq_binet_of_sq_eq`,
  `Papers.arxiv_2512_07837.horadam_real_eq_binet`,
  `Papers.arxiv_2512_07837.horadam_real_add_eq_binet`,
  `Papers.arxiv_2512_07837.horadam_complex_eq_binet`,
  `Papers.arxiv_2512_07837.horadam_complex_add_eq_binet`: quadratic-root Binet and shifted Binet
  formulas over fields, `ℝ`, and `ℂ`.
* `Papers.arxiv_2512_07837.denomPoly_orderTwo`,
  `Papers.arxiv_2512_07837.numeratorPoly_orderTwo_horadam`,
  `Papers.arxiv_2512_07837.denom_mul_mk_horadam`,
  `Papers.arxiv_2512_07837.denom_mul_mk_horadam_add`: formal power series generating function
  identities in `R⟦X⟧`.
* `Papers.arxiv_2512_07837.one_sub_ne_zero_of_norm_mul_add_lt_one`,
  `Papers.arxiv_2512_07837.summable_horadam_mul_pow`,
  `Papers.arxiv_2512_07837.summable_horadam_add_mul_pow`,
  `Papers.arxiv_2512_07837.mul_tsum_horadam_mul_pow`,
  `Papers.arxiv_2512_07837.tsum_horadam_mul_pow_of_summable`,
  `Papers.arxiv_2512_07837.tsum_horadam_mul_pow`,
  `Papers.arxiv_2512_07837.mul_tsum_horadam_add_mul_pow`,
  `Papers.arxiv_2512_07837.tsum_horadam_add_mul_pow`: convergent analytic generating functions.

## Source correspondence

* `arXiv:2512.07837v1`, Section 1, p. 2, lines 80--88 (characteristic equation roots):
  `horadam_charRootPlus_sq_sub`, `horadam_charRootMinus_sq_sub`, `horadamRootPlus_sq_sub`,
  `horadamRootMinus_sq_sub`.
* `arXiv:2512.07837v1`, Section 2, Theorem 2.11 (Binet formulas):
  `horadam_eq_binet_of_sq_eq`, `horadam_add_eq_binet_of_sq_eq`, `horadam_real_eq_binet`,
  `horadam_real_add_eq_binet`, `horadam_complex_eq_binet`, `horadam_complex_add_eq_binet`.
* `arXiv:2512.07837v1`, Section 2, Theorem 2.12 (generating functions):
  `denomPoly_orderTwo`, `numeratorPoly_orderTwo_horadam`, `denom_mul_mk_horadam`,
  `denom_mul_mk_horadam_add`, `summable_horadam_mul_pow`, `summable_horadam_add_mul_pow`,
  `mul_tsum_horadam_mul_pow`, `tsum_horadam_mul_pow_of_summable`, `tsum_horadam_mul_pow`,
  `mul_tsum_horadam_add_mul_pow`, `tsum_horadam_add_mul_pow`.

## Formalization notes

* In Theorem 2.12 of `arXiv:2512.07837v1`, multiplying the generating series
  $\sum_{n \ge 0} w_n x^n$ by $(1 - p x - q x^2)$ yields the linear numerator polynomial
  $w_0 + (w_1 - p w_0) x$ for general recurrence parameter $p$ (specializing to
  $w_0 + (w_1 - w_0) x$ when $p = 1$). Both the formal power series identities and the convergent
  analytic `tsum` formulas are proved with the general numerator $w_0 + (w_1 - p w_0) x$.
* The final witness illustrates the three Pell-companion initial-value conventions
  (`pellLucasSeq`, `modifiedPellSeq`, `pellCompanionSeq` from `Papers.arxiv_2512_07837.Sequences`)
  at index `n = 2`.
-/

public section

namespace Papers.arxiv_2512_07837

open LinearRecurrence Polynomial
open scoped PowerSeries

/-! ### Quadratic-root Binet and shifted Binet formulas -/

section Binet

/-- **Positive characteristic equation root identity for `horadam` over a field `K`.**
Whenever `(2 : K) ≠ 0` and `s ^ 2 = p ^ 2 + 4 * q`, the root `(p + s) / 2` satisfies
`x ^ 2 - p * x - q = 0`. -/
theorem horadam_charRootPlus_sq_sub {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {p q s : K}
    (hs_sq : s ^ 2 = p ^ 2 + 4 * q) :
    ((p + s) / 2) ^ 2 - p * ((p + s) / 2) - q = 0 := by
  field_simp [h2]
  linear_combination hs_sq

/-- **Negative characteristic equation root identity for `horadam` over a field `K`.**
Whenever `(2 : K) ≠ 0` and `s ^ 2 = p ^ 2 + 4 * q`, the root `(p - s) / 2` satisfies
`x ^ 2 - p * x - q = 0`. -/
theorem horadam_charRootMinus_sq_sub {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {p q s : K}
    (hs_sq : s ^ 2 = p ^ 2 + 4 * q) :
    ((p - s) / 2) ^ 2 - p * ((p - s) / 2) - q = 0 := by
  field_simp [h2]
  linear_combination hs_sq

/-- **Real positive characteristic equation root identity.** Whenever `0 ≤ p ^ 2 + 4 * q`,
`horadamRootPlus p q` satisfies `x ^ 2 - p * x - q = 0`. -/
theorem horadamRootPlus_sq_sub (p q : ℝ) (hΔ : 0 ≤ p ^ 2 + 4 * q) :
    horadamRootPlus p q ^ 2 - p * horadamRootPlus p q - q = 0 := by
  rw [horadamRootPlus_def]
  exact horadam_charRootPlus_sq_sub two_ne_zero (Real.sq_sqrt hΔ)

/-- **Real negative characteristic equation root identity.** Whenever `0 ≤ p ^ 2 + 4 * q`,
`horadamRootMinus p q` satisfies `x ^ 2 - p * x - q = 0`. -/
theorem horadamRootMinus_sq_sub (p q : ℝ) (hΔ : 0 ≤ p ^ 2 + 4 * q) :
    horadamRootMinus p q ^ 2 - p * horadamRootMinus p q - q = 0 := by
  rw [horadamRootMinus_def]
  exact horadam_charRootMinus_sq_sub two_ne_zero (Real.sq_sqrt hΔ)

/-- **Quadratic-root Binet formula for `horadam` over a field `K` of characteristic `≠ 2`.**
Whenever `s ^ 2 = p ^ 2 + 4 * q` and `s ≠ 0`, `horadam a b p q n` is expressed in terms of the
characteristic roots `(p + s) / 2` and `(p - s) / 2`. -/
theorem horadam_eq_binet_of_sq_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b : K)
    {p q s : K} (hs_sq : s ^ 2 = p ^ 2 + 4 * q) (hs : s ≠ 0) (n : ℕ) :
    horadam a b p q n =
      ((2 * b - p * a + s * a) * ((p + s) / 2) ^ n +
        ((s + p) * a - 2 * b) * ((p - s) / 2) ^ n) / (2 * s) := by
  let α : K := (p + s) / 2
  let β : K := (p - s) / 2
  have hadd : α + β = p := by dsimp [α, β]; field_simp [h2]; ring
  have hmul : -(α * β) = q := by
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    dsimp [α, β]
    apply mul_left_cancel₀ h4
    field_simp [h2]
    linear_combination hs_sq
  have hsub : α - β = s := by dsimp [α, β]; field_simp [h2]; ring
  have hne : α ≠ β := by rw [← sub_ne_zero, hsub]; exact hs
  have h := horadam_eq_div_of_ne a b hne n
  rw [hadd, hmul] at h
  have hbβ : b - a * β = (2 * b - p * a + s * a) / 2 := by dsimp [β]; field_simp [h2]; ring
  have hbα : -(b - a * α) = ((s + p) * a - 2 * b) / 2 := by dsimp [α]; field_simp [h2]; ring
  rw [h, hsub, sub_eq_add_neg, ← neg_mul, hbβ, hbα]
  dsimp [α, β]
  field_simp [h2, hs]

/-- **Shifted quadratic-root Binet formula for `horadam a b p q (n + k)` over a field `K`.**
Whenever `(2 : K) ≠ 0`, `s ^ 2 = p ^ 2 + 4 * q`, and `s ≠ 0`, the shifted sequence
`n ↦ horadam a b p q (n + k)` satisfies the Binet formula with initial terms `horadam a b p q k`
and `horadam a b p q (k + 1)`. -/
theorem horadam_add_eq_binet_of_sq_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b : K)
    {p q s : K} (hs_sq : s ^ 2 = p ^ 2 + 4 * q) (hs : s ≠ 0) (n k : ℕ) :
    horadam a b p q (n + k) =
      ((2 * horadam a b p q (k + 1) - p * horadam a b p q k + s * horadam a b p q k) *
          ((p + s) / 2) ^ n +
        ((s + p) * horadam a b p q k - 2 * horadam a b p q (k + 1)) *
          ((p - s) / 2) ^ n) / (2 * s) := by
  rw [horadam_add a b p q n k]
  exact horadam_eq_binet_of_sq_eq h2 (horadam a b p q k) (horadam a b p q (k + 1)) hs_sq hs n

/-- **Real hyperbolic Binet formula in `2 * √(p ^ 2 + 4 * q)` form.** Whenever
`0 < p ^ 2 + 4 * q`, `horadam a b p q n` is given in terms of `horadamRootPlus p q` and
`horadamRootMinus p q`. -/
theorem horadam_real_eq_binet (a b : ℝ) {p q : ℝ} (hΔ : 0 < p ^ 2 + 4 * q) (n : ℕ) :
    horadam a b p q n =
      ((2 * b - p * a + Real.sqrt (p ^ 2 + 4 * q) * a) * horadamRootPlus p q ^ n +
        ((Real.sqrt (p ^ 2 + 4 * q) + p) * a - 2 * b) * horadamRootMinus p q ^ n) /
      (2 * Real.sqrt (p ^ 2 + 4 * q)) := by
  rw [horadamRootPlus_def, horadamRootMinus_def]
  exact horadam_eq_binet_of_sq_eq two_ne_zero a b (Real.sq_sqrt hΔ.le)
    (Real.sqrt_pos.mpr hΔ).ne' n

/-- **Real hyperbolic shifted Binet formula for `horadam a b p q (n + k)`.** -/
theorem horadam_real_add_eq_binet (a b : ℝ) {p q : ℝ} (hΔ : 0 < p ^ 2 + 4 * q) (n k : ℕ) :
    horadam a b p q (n + k) =
      ((2 * horadam a b p q (k + 1) - p * horadam a b p q k +
            Real.sqrt (p ^ 2 + 4 * q) * horadam a b p q k) *
          horadamRootPlus p q ^ n +
        ((Real.sqrt (p ^ 2 + 4 * q) + p) * horadam a b p q k -
            2 * horadam a b p q (k + 1)) *
          horadamRootMinus p q ^ n) /
      (2 * Real.sqrt (p ^ 2 + 4 * q)) := by
  rw [horadam_add a b p q n k]
  exact horadam_real_eq_binet (horadam a b p q k) (horadam a b p q (k + 1)) hΔ n

/-- **Complex Binet formula for `horadam` with nonzero discriminant.** Given `p ^ 2 + 4 * q ≠ 0`
and any square root `s : ℂ` satisfying `s ^ 2 = p ^ 2 + 4 * q`, `horadam a b p q n` is expressed in
terms of `(p + s) / 2` and `(p - s) / 2`. -/
theorem horadam_complex_eq_binet (a b : ℂ) {p q s : ℂ} (hΔ : p ^ 2 + 4 * q ≠ 0)
    (hs_sq : s ^ 2 = p ^ 2 + 4 * q) (n : ℕ) :
    horadam a b p q n =
      ((2 * b - p * a + s * a) * ((p + s) / 2) ^ n +
        ((s + p) * a - 2 * b) * ((p - s) / 2) ^ n) / (2 * s) := by
  have hs : s ≠ 0 := by
    intro h0
    apply hΔ
    rw [← hs_sq, h0, zero_pow two_ne_zero]
  exact horadam_eq_binet_of_sq_eq two_ne_zero a b hs_sq hs n

/-- **Complex shifted Binet formula for `horadam a b p q (n + k)` with nonzero discriminant.** -/
theorem horadam_complex_add_eq_binet (a b : ℂ) {p q s : ℂ} (hΔ : p ^ 2 + 4 * q ≠ 0)
    (hs_sq : s ^ 2 = p ^ 2 + 4 * q) (n k : ℕ) :
    horadam a b p q (n + k) =
      ((2 * horadam a b p q (k + 1) - p * horadam a b p q k + s * horadam a b p q k) *
          ((p + s) / 2) ^ n +
        ((s + p) * horadam a b p q k - 2 * horadam a b p q (k + 1)) *
          ((p - s) / 2) ^ n) / (2 * s) := by
  rw [horadam_add a b p q n k]
  exact horadam_complex_eq_binet (horadam a b p q k) (horadam a b p q (k + 1)) hΔ hs_sq n

end Binet

/-! ### Formal power series generating functions for Horadam sequences -/

section FormalGeneratingFunction

variable {R : Type*} [CommRing R]

/-- The reciprocal characteristic polynomial `(orderTwo p (-q)).denomPoly` equals
`1 - C p * X - C q * X ^ 2`. -/
theorem denomPoly_orderTwo (p q : R) :
    (orderTwo p (-q)).denomPoly =
      1 - Polynomial.C p * Polynomial.X - Polynomial.C q * Polynomial.X ^ 2 := by
  ext k
  rcases k with _ | _ | _ | k
  · simp
  · rw [(orderTwo p (-q)).denomPoly_coeff_of_pos (by omega) (by simp)]
    have hidx : (⟨(orderTwo p (-q)).order - 1, by simp⟩ : Fin (orderTwo p (-q)).order) = 1 := by
      ext
      simp
    rw [hidx, orderTwo_coeffs_one]
    simp [coeff_one]
  · rw [(orderTwo p (-q)).denomPoly_coeff_of_pos (by omega) (by simp)]
    have hidx : (⟨(orderTwo p (-q)).order - 2, by simp⟩ : Fin (orderTwo p (-q)).order) = 0 := by
      ext
      simp
    rw [hidx, orderTwo_coeffs_zero, neg_neg]
    simp [coeff_one, coeff_X_pow]
  · rw [(orderTwo p (-q)).denomPoly_coeff_of_gt (by simp)]
    simp [coeff_one]

/-- The numerator polynomial `(orderTwo p (-q)).numeratorPoly (horadam a b p q)` equals
`C a + C (b - p * a) * X`. -/
theorem numeratorPoly_orderTwo_horadam (a b p q : R) :
    (orderTwo p (-q)).numeratorPoly (horadam a b p q) =
      Polynomial.C a + Polynomial.C (b - p * a) * Polynomial.X := by
  ext m
  rcases m with _ | _ | m
  · rw [(orderTwo p (-q)).coeff_numeratorPoly_of_lt _ (by simp), denomPoly_orderTwo]
    simp
  · rw [(orderTwo p (-q)).coeff_numeratorPoly_of_lt _ (by simp), denomPoly_orderTwo]
    have hcoe :
        ((1 - Polynomial.C p * Polynomial.X - Polynomial.C q * Polynomial.X ^ 2 : Polynomial R) :
            PowerSeries R) * PowerSeries.mk (horadam a b p q) =
          PowerSeries.mk (horadam a b p q) -
            PowerSeries.C p * (PowerSeries.X * PowerSeries.mk (horadam a b p q)) -
            PowerSeries.C q *
              (PowerSeries.X * (PowerSeries.X * PowerSeries.mk (horadam a b p q))) := by
      push_cast
      ring
    rw [hcoe]
    simp [PowerSeries.coeff_succ_X_mul]
  · rw [(orderTwo p (-q)).coeff_numeratorPoly_of_le _ (by simp)]
    simp

/-- **Formal generating function identity for `horadam` in `R⟦X⟧`.** Over any commutative ring `R`,
`((1 - C p * X - C q * X ^ 2 : R[X]) : R⟦X⟧) * PowerSeries.mk (horadam a b p q)` equals
`((C a + C (b - p * a) * X : R[X]) : R⟦X⟧)`. -/
theorem denom_mul_mk_horadam (a b p q : R) :
    ((1 - Polynomial.C p * Polynomial.X - Polynomial.C q * Polynomial.X ^ 2 : Polynomial R) :
        PowerSeries R) *
      PowerSeries.mk (horadam a b p q) =
    ((Polynomial.C a + Polynomial.C (b - p * a) * Polynomial.X : Polynomial R) :
        PowerSeries R) := by
  rw [← denomPoly_orderTwo p q, ← numeratorPoly_orderTwo_horadam a b p q]
  exact ((orderTwo p (-q)).isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly
    (horadam a b p q)).mp (isSolution_orderTwo_horadam a b p q)

/-- **Shifted formal generating function identity for `n ↦ horadam a b p q (n + k)` in `R⟦X⟧`.** -/
theorem denom_mul_mk_horadam_add (a b p q : R) (k : ℕ) :
    ((1 - Polynomial.C p * Polynomial.X - Polynomial.C q * Polynomial.X ^ 2 : Polynomial R) :
        PowerSeries R) *
      PowerSeries.mk (fun n ↦ horadam a b p q (n + k)) =
    ((Polynomial.C (horadam a b p q k) +
        Polynomial.C (horadam a b p q (k + 1) - p * horadam a b p q k) * Polynomial.X :
          Polynomial R) : PowerSeries R) := by
  have hshift : (fun n ↦ horadam a b p q (n + k)) =
      horadam (horadam a b p q k) (horadam a b p q (k + 1)) p q := by
    funext n
    exact horadam_add a b p q n k
  rw [hshift]
  exact denom_mul_mk_horadam (horadam a b p q k) (horadam a b p q (k + 1)) p q

end FormalGeneratingFunction

/-! ### Convergent analytic generating functions for Horadam sequences -/

section AnalyticGeneratingFunction

/-- Whenever `‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 < 1` in a normed field `𝕜`, the quadratic denominator
`1 - p * x - q * x ^ 2` is nonzero. -/
theorem one_sub_ne_zero_of_norm_mul_add_lt_one {𝕜 : Type*} [NormedField 𝕜] {p q x : 𝕜}
    (hx : ‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 < 1) :
    1 - p * x - q * x ^ 2 ≠ 0 := by
  intro h0
  have h1 : (1 : 𝕜) = p * x + q * x ^ 2 := by linear_combination h0
  have hle : (1 : ℝ) ≤ ‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 := by
    calc
      (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
      _ = ‖p * x + q * x ^ 2‖ := by rw [h1]
      _ ≤ ‖p * x‖ + ‖q * x ^ 2‖ := norm_add_le _ _
      _ ≤ ‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 := by
          gcongr
          · exact norm_mul_le _ _
          · rw [norm_mul, norm_pow]
  linarith

/-- **Summability of the Horadam power series on `‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 < 1`.** Over any
complete normed field `𝕜` (including `ℝ`, `ℂ`, and any `[RCLike 𝕜]`), the series
`∑' n, horadam a b p q n * x ^ n` converges absolutely whenever
`‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 < 1`. -/
theorem summable_horadam_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (a b p q x : 𝕜)
    (hx : ‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 < 1) :
    Summable (fun n : ℕ ↦ horadam a b p q n * x ^ n) := by
  let t : ℝ := (1 + ‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2) / 2
  have hpx : 0 ≤ ‖p‖ * ‖x‖ := by positivity
  have hqx : 0 ≤ ‖q‖ * ‖x‖ ^ 2 := by positivity
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have ht_lt : t < 1 := by dsimp [t]; linarith
  have ht_rec : ‖p‖ * ‖x‖ * t + ‖q‖ * ‖x‖ ^ 2 ≤ t ^ 2 := by
    have hid :
        t ^ 2 - (‖p‖ * ‖x‖ * t + ‖q‖ * ‖x‖ ^ 2) =
          (1 - ‖p‖ * ‖x‖ - ‖q‖ * ‖x‖ ^ 2) ^ 2 / 4 +
            ‖p‖ * ‖x‖ * (1 - ‖p‖ * ‖x‖ - ‖q‖ * ‖x‖ ^ 2) / 2 := by
      dsimp [t]
      ring
    have hrem : 0 < 1 - ‖p‖ * ‖x‖ - ‖q‖ * ‖x‖ ^ 2 := by linarith
    nlinarith
  let C : ℝ := max ‖a‖ (‖b‖ * ‖x‖ / t)
  have hbound : ∀ n : ℕ, ‖horadam a b p q n * x ^ n‖ ≤ C * t ^ n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero =>
      simp only [horadam_zero, pow_zero, mul_one]
      exact le_max_left _ _
    | one =>
      simp only [horadam_one, pow_one, norm_mul]
      exact (div_le_iff₀ ht_pos).mp (le_max_right _ _)
    | more n ih0 ih1 =>
      have hexp :
          horadam a b p q (n + 2) * x ^ (n + 2) =
            p * x * (horadam a b p q (n + 1) * x ^ (n + 1)) +
              q * x ^ 2 * (horadam a b p q n * x ^ n) := by
        rw [horadam_add_two]
        ring
      rw [hexp]
      calc
        ‖p * x * (horadam a b p q (n + 1) * x ^ (n + 1)) +
            q * x ^ 2 * (horadam a b p q n * x ^ n)‖
          ≤ ‖p * x * (horadam a b p q (n + 1) * x ^ (n + 1))‖ +
              ‖q * x ^ 2 * (horadam a b p q n * x ^ n)‖ := norm_add_le _ _
        _ = ‖p‖ * ‖x‖ * ‖horadam a b p q (n + 1) * x ^ (n + 1)‖ +
              ‖q‖ * ‖x‖ ^ 2 * ‖horadam a b p q n * x ^ n‖ := by
            simp only [norm_mul, norm_pow]
        _ ≤ ‖p‖ * ‖x‖ * (C * t ^ (n + 1)) + ‖q‖ * ‖x‖ ^ 2 * (C * t ^ n) := by gcongr
        _ = C * t ^ n * (‖p‖ * ‖x‖ * t + ‖q‖ * ‖x‖ ^ 2) := by ring
        _ ≤ C * t ^ n * t ^ 2 := by
            have hCt : 0 ≤ C * t ^ n :=
              mul_nonneg (le_trans (norm_nonneg a) (le_max_left _ _)) (pow_nonneg ht_pos.le n)
            exact mul_le_mul_of_nonneg_left ht_rec hCt
        _ = C * t ^ (n + 2) := by ring
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one ht_pos.le ht_lt).mul_left C) hbound

/-- **Summability of the shifted Horadam power series `∑' n, horadam a b p q (n + k) * x ^ n`.** -/
theorem summable_horadam_add_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a b p q x : 𝕜) (k : ℕ) (hx : ‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 < 1) :
    Summable (fun n : ℕ ↦ horadam a b p q (n + k) * x ^ n) := by
  have hshift : (fun n : ℕ ↦ horadam a b p q (n + k) * x ^ n) =
      (fun n : ℕ ↦ horadam (horadam a b p q k) (horadam a b p q (k + 1)) p q n * x ^ n) := by
    funext n
    rw [horadam_add]
  rw [hshift]
  exact summable_horadam_mul_pow (horadam a b p q k) (horadam a b p q (k + 1)) p q x hx

/-- **Cleared-denominator analytic generating function for `horadam` under `Summable`.** Over any
normed field `𝕜`, whenever `fun n ↦ horadam a b p q n * x ^ n` is summable,
`(1 - p * x - q * x ^ 2) * ∑' n, horadam a b p q n * x ^ n = a + (b - p * a) * x`. -/
theorem mul_tsum_horadam_mul_pow {𝕜 : Type*} [NormedField 𝕜] {a b p q x : 𝕜}
    (hsum : Summable (fun n : ℕ ↦ horadam a b p q n * x ^ n)) :
    (1 - p * x - q * x ^ 2) * ∑' n : ℕ, horadam a b p q n * x ^ n =
      a + (b - p * a) * x := by
  have hsum1 : Summable (fun n : ℕ ↦ horadam a b p q (n + 1) * x ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hS0 :
      (∑' n : ℕ, horadam a b p q n * x ^ n) =
        a + (b * x + ∑' n : ℕ, horadam a b p q (n + 2) * x ^ (n + 2)) := by
    rw [hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
    simp
  have hpx :
      p * x * (∑' n : ℕ, horadam a b p q n * x ^ n) =
        p * a * x + ∑' n : ℕ, p * x * (horadam a b p q (n + 1) * x ^ (n + 1)) := by
    rw [← tsum_mul_left, (hsum.mul_left (p * x)).tsum_eq_zero_add]
    simp only [horadam_zero, pow_zero, mul_one]
    ring
  have hqx :
      q * x ^ 2 * (∑' n : ℕ, horadam a b p q n * x ^ n) =
        ∑' n : ℕ, q * x ^ 2 * (horadam a b p q n * x ^ n) :=
    (tsum_mul_left).symm
  have hrec :
      (∑' n : ℕ, horadam a b p q (n + 2) * x ^ (n + 2)) =
        (∑' n : ℕ, p * x * (horadam a b p q (n + 1) * x ^ (n + 1))) +
          (∑' n : ℕ, q * x ^ 2 * (horadam a b p q n * x ^ n)) := by
    rw [← (hsum1.mul_left (p * x)).tsum_add (hsum.mul_left (q * x ^ 2))]
    congr 1
    funext n
    rw [horadam_add_two]
    ring
  calc
    (1 - p * x - q * x ^ 2) * ∑' n : ℕ, horadam a b p q n * x ^ n
      = (∑' n : ℕ, horadam a b p q n * x ^ n) -
          p * x * (∑' n : ℕ, horadam a b p q n * x ^ n) -
          q * x ^ 2 * (∑' n : ℕ, horadam a b p q n * x ^ n) := by ring
    _ = a + (b - p * a) * x := by
        rw [hpx, hqx, hS0, hrec]
        ring

/-- **Rational analytic generating function for `horadam` under `Summable` and nonzero
denominator.** -/
theorem tsum_horadam_mul_pow_of_summable {𝕜 : Type*} [NormedField 𝕜] {a b p q x : 𝕜}
    (hsum : Summable (fun n : ℕ ↦ horadam a b p q n * x ^ n))
    (hden : 1 - p * x - q * x ^ 2 ≠ 0) :
    (∑' n : ℕ, horadam a b p q n * x ^ n) =
      (a + (b - p * a) * x) / (1 - p * x - q * x ^ 2) := by
  rw [eq_div_iff hden, mul_comm, mul_tsum_horadam_mul_pow hsum]

/-- **Convergent analytic generating function for `horadam` on
`‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 < 1`.** -/
theorem tsum_horadam_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (a b p q x : 𝕜)
    (hx : ‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 < 1) :
    (∑' n : ℕ, horadam a b p q n * x ^ n) =
      (a + (b - p * a) * x) / (1 - p * x - q * x ^ 2) :=
  tsum_horadam_mul_pow_of_summable (summable_horadam_mul_pow a b p q x hx)
    (one_sub_ne_zero_of_norm_mul_add_lt_one hx)

/-- **Cleared-denominator analytic generating function for shifted Horadam sequences under
`Summable`.** -/
theorem mul_tsum_horadam_add_mul_pow {𝕜 : Type*} [NormedField 𝕜] {a b p q x : 𝕜} {k : ℕ}
    (hsum : Summable (fun n : ℕ ↦ horadam a b p q (n + k) * x ^ n)) :
    (1 - p * x - q * x ^ 2) * ∑' n : ℕ, horadam a b p q (n + k) * x ^ n =
      horadam a b p q k + (horadam a b p q (k + 1) - p * horadam a b p q k) * x := by
  have hshift : (fun n : ℕ ↦ horadam a b p q (n + k) * x ^ n) =
      (fun n : ℕ ↦ horadam (horadam a b p q k) (horadam a b p q (k + 1)) p q n * x ^ n) := by
    funext n
    rw [horadam_add]
  rw [hshift] at hsum ⊢
  exact mul_tsum_horadam_mul_pow hsum

/-- **Convergent analytic generating function for shifted Horadam sequences on
`‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 < 1`.** -/
theorem tsum_horadam_add_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a b p q x : 𝕜) (k : ℕ) (hx : ‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 < 1) :
    (∑' n : ℕ, horadam a b p q (n + k) * x ^ n) =
      (horadam a b p q k + (horadam a b p q (k + 1) - p * horadam a b p q k) * x) /
        (1 - p * x - q * x ^ 2) := by
  have hshift : (fun n : ℕ ↦ horadam a b p q (n + k) * x ^ n) =
      (fun n : ℕ ↦ horadam (horadam a b p q k) (horadam a b p q (k + 1)) p q n * x ^ n) := by
    funext n
    rw [horadam_add]
  rw [hshift]
  exact tsum_horadam_mul_pow (horadam a b p q k) (horadam a b p q (k + 1)) p q x hx

end AnalyticGeneratingFunction

/-! ### Concrete non-vacuity and distinction witnesses -/

section Witnesses

/-- Non-vacuous convergent Pell generating function witness on `ℝ` at `x = 1 / 4`
(`|2| * |1 / 4| + |1| * |1 / 4| ^ 2 = 9 / 16 < 1`):
`∑' n, pellSeq ℝ n * (1 / 4) ^ n = 4 / 7`. -/
example : (∑' n : ℕ, pellSeq ℝ n * (1 / 4 : ℝ) ^ n) = 4 / 7 := by
  have hx : ‖(2 : ℝ)‖ * ‖(1 / 4 : ℝ)‖ + ‖(1 : ℝ)‖ * ‖(1 / 4 : ℝ)‖ ^ 2 < 1 := by norm_num
  have h := tsum_horadam_mul_pow (0 : ℝ) 1 2 1 (1 / 4) hx
  simp only [← pellSeq_def] at h
  rw [h]
  norm_num

/-- Non-vacuous complex Binet witness for companion Pell--Lucas numbers
(`p = 2, q = 1, s = 2 * √2`). -/
example (n : ℕ) :
    pellCompanionSeq ℂ n =
      (1 + (Real.sqrt 2 : ℂ)) ^ n + (1 - (Real.sqrt 2 : ℂ)) ^ n := by
  let s : ℂ := 2 * (Real.sqrt 2 : ℂ)
  have hs_sq : s ^ 2 = (2 : ℂ) ^ 2 + 4 * 1 := by
    dsimp [s]
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    linear_combination 4 * h2
  have hΔ : (2 : ℂ) ^ 2 + 4 * 1 ≠ 0 := by norm_num
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs_sq
    norm_num at hs_sq
  have hr1 : (2 + s) / 2 = 1 + (Real.sqrt 2 : ℂ) := by dsimp [s]; ring
  have hr2 : (2 - s) / 2 = 1 - (Real.sqrt 2 : ℂ) := by dsimp [s]; ring
  rw [pellCompanionSeq_def, horadam_complex_eq_binet 2 2 hΔ hs_sq n, hr1, hr2]
  field_simp [hs0]
  ring

/-- Benchmark witness distinguishing the three Pell-companion conventions at `n = 2`:
`pellLucasSeq ℤ 2 = 4`, `modifiedPellSeq ℤ 2 = 3`, and `pellCompanionSeq ℤ 2 = 6`. -/
example : pellLucasSeq ℤ 2 = 4 ∧ modifiedPellSeq ℤ 2 = 3 ∧ pellCompanionSeq ℤ 2 = 6 := by
  refine ⟨pellLucasSeq_two ℤ, modifiedPellSeq_two ℤ, ?_⟩
  rw [pellCompanionSeq_eq_two_mul_modifiedPellSeq, modifiedPellSeq_two]
  norm_num

end Witnesses

end Papers.arxiv_2512_07837

end
