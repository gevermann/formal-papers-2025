module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pablo Serra, "On the Number of Words of Length $N$ over a Three-Letter Alphabet",
arXiv:2512.22362 (v3), https://arxiv.org/abs/2512.22362v3. Original paper copyright (c) 2026
Pablo Serra, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2512_22362.GeneratingFunctions
public import Papers.arxiv_2512_22362.ModOneTwoCounts

/-!
# Generating Functions for `N ≡ 1, 2 (mod 3)` Word Counts

This module formalizes the remaining six generating functions `g_{100}, g_{211}, g_{220}, g_{200},`
`g_{110}, g_{221}` from Section 1, Corollary (lines 209–231, specifically lines 223–228 of
`SERRA-three_letters_alphabet.tex`) of Pablo Serra's paper *On the Number of Words of Length $N$
over a Three-Letter Alphabet* (`arXiv:2512.22362v3`), in both `ℚ⟦X⟧` (cleared-denominator and
partial-fraction forms) and convergent analytic `HasSum` / `tsum` forms on `‖z‖ < 1 / 27` (over
`ℂ`) and `|x| < 1 / 27` (over `ℝ`).

## Main declarations

* `Papers.arxiv_2512_22362.powerSeries_count100_mul_denom`,
  `Papers.arxiv_2512_22362.powerSeries_count211_mul_denom`,
  `Papers.arxiv_2512_22362.powerSeries_count220_mul_denom`,
  `Papers.arxiv_2512_22362.powerSeries_count200_mul_denom`,
  `Papers.arxiv_2512_22362.powerSeries_count110_mul_denom`,
  `Papers.arxiv_2512_22362.powerSeries_count221_mul_denom`:
  formal power series generating-function identities in cleared-denominator form over `ℚ⟦X⟧`.
* `Papers.arxiv_2512_22362.powerSeries_count100_eq`,
  `Papers.arxiv_2512_22362.powerSeries_count211_eq`,
  `Papers.arxiv_2512_22362.powerSeries_count220_eq`,
  `Papers.arxiv_2512_22362.powerSeries_count200_eq`,
  `Papers.arxiv_2512_22362.powerSeries_count110_eq`,
  `Papers.arxiv_2512_22362.powerSeries_count221_eq`:
  exact partial-fraction generating-function identities in `ℚ⟦X⟧`.
* `Papers.arxiv_2512_22362.hasSum_count100_generating_complex`–
  `Papers.arxiv_2512_22362.hasSum_count221_generating_complex`,
  `Papers.arxiv_2512_22362.hasSum_count100_generating`–
  `Papers.arxiv_2512_22362.hasSum_count221_generating`,
  `Papers.arxiv_2512_22362.tsum_count100_generating`–
  `Papers.arxiv_2512_22362.tsum_count221_generating`:
  analytic `HasSum` and `tsum` generating functions on `‖z‖ < 1 / 27` and `|x| < 1 / 27`.

## Source correspondence

* Section 1, Corollary (lines 223–228):
  `Papers.arxiv_2512_22362.powerSeries_count100_mul_denom`–`powerSeries_count221_mul_denom`,
  `Papers.arxiv_2512_22362.powerSeries_count100_eq`–`powerSeries_count221_eq`,
  `Papers.arxiv_2512_22362.hasSum_count100_generating_complex`–
  `hasSum_count221_generating_complex`,
  `Papers.arxiv_2512_22362.hasSum_count100_generating`–`hasSum_count221_generating`,
  `Papers.arxiv_2512_22362.tsum_count100_generating`–`tsum_count221_generating`.
-/

namespace Papers.arxiv_2512_22362

open scoped PowerSeries

public section

/-! ### Formal power series generating functions (Section 1, Corollary, lines 223–228) -/

private lemma powerSeries_mk_linear (u v w : ℕ → ℕ) (a b : ℚ)
    (h : ∀ n, (u n : ℚ) = a * (v n : ℚ) + b * (w n : ℚ)) :
    PowerSeries.mk (fun n ↦ (u n : ℚ)) =
      PowerSeries.C a * PowerSeries.mk (fun n ↦ (v n : ℚ)) +
        PowerSeries.C b * PowerSeries.mk (fun n ↦ (w n : ℚ)) := by
  ext k
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  exact h k

private lemma modOneTwo_partialFraction_of_cleared {g c₁ num cleared : ℚ⟦X⟧}
    (hg : (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) * g = cleared)
    (hid : cleared = c₁ * (1 + 27 * PowerSeries.X ^ 2) + num * (1 - 27 * PowerSeries.X)) :
    g = c₁ * (1 - 27 * PowerSeries.X)⁻¹ + num * (1 + 27 * PowerSeries.X ^ 2)⁻¹ := by
  have hd1 : PowerSeries.constantCoeff (1 - 27 * PowerSeries.X : ℚ⟦X⟧) ≠ 0 := by simp
  have hd2 : PowerSeries.constantCoeff (1 + 27 * PowerSeries.X ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    simp [pow_two]
  have hd12 : IsUnit ((1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) : ℚ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [pow_two]
  have hinv1 : (1 - 27 * PowerSeries.X : ℚ⟦X⟧) * (1 - 27 * PowerSeries.X)⁻¹ = 1 :=
    ((PowerSeries.eq_mul_inv_iff_mul_eq hd1).mpr (one_mul _)).symm
  have hinv2 : (1 + 27 * PowerSeries.X ^ 2 : ℚ⟦X⟧) * (1 + 27 * PowerSeries.X ^ 2)⁻¹ = 1 :=
    ((PowerSeries.eq_mul_inv_iff_mul_eq hd2).mpr (one_mul _)).symm
  refine hd12.mul_left_cancel ?_
  calc (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) * g
      = c₁ * (1 + 27 * PowerSeries.X ^ 2) + num * (1 - 27 * PowerSeries.X) := hg.trans hid
    _ = c₁ * ((1 - 27 * PowerSeries.X) * (1 - 27 * PowerSeries.X)⁻¹) *
          (1 + 27 * PowerSeries.X ^ 2) +
        num * ((1 + 27 * PowerSeries.X ^ 2) * (1 + 27 * PowerSeries.X ^ 2)⁻¹) *
          (1 - 27 * PowerSeries.X) := by
        rw [hinv1, hinv2]; ring
    _ = (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
          (c₁ * (1 - 27 * PowerSeries.X)⁻¹ + num * (1 + 27 * PowerSeries.X ^ 2)⁻¹) := by ring

/-- Formal power series identity for `g_{100}(x)` (Section 1, Corollary, line 223) in
cleared-denominator form over `ℚ⟦X⟧`:
`(1 - 27 X)(1 + 27 X^2) * g_{100}(X) = 3 - 54 X + 27 X^2`. -/
theorem powerSeries_count100_mul_denom :
    (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n ↦ (count100 n : ℚ)) =
      3 - 54 * PowerSeries.X + 27 * PowerSeries.X ^ 2 := by
  have hlin := powerSeries_mk_linear count100 countA countD 3 1
    (fun n ↦ by push_cast [count100_eq_three_mul_countA_add_countD]; ring)
  rw [hlin]
  calc (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
        (PowerSeries.C 3 * PowerSeries.mk (fun n ↦ (countA n : ℚ)) +
          PowerSeries.C 1 * PowerSeries.mk (fun n ↦ (countD n : ℚ)))
      = -3 * ((27 * PowerSeries.X - 1) * (27 * PowerSeries.X ^ 2 + 1) *
          PowerSeries.mk (fun n ↦ (countA n : ℚ))) +
        (1 + 27 * PowerSeries.X ^ 2) *
          ((1 - 27 * PowerSeries.X) * PowerSeries.mk (fun n ↦ (countD n : ℚ))) := by
        simp only [map_one, map_ofNat]; ring
    _ = -3 * (162 * PowerSeries.X ^ 3 - 9 * PowerSeries.X ^ 2 + 24 * PowerSeries.X - 1) +
        (1 + 27 * PowerSeries.X ^ 2) * (18 * PowerSeries.X) := by
        rw [powerSeries_countA_mul_denom, powerSeries_countD_mul_denom]
    _ = 3 - 54 * PowerSeries.X + 27 * PowerSeries.X ^ 2 := by ring

/-- Partial-fraction formal power series formula for `g_{100}(x)` (Section 1, Corollary, line 223)
in `ℚ⟦X⟧`. -/
theorem powerSeries_count100_eq :
    PowerSeries.mk (fun n ↦ (count100 n : ℚ)) =
      (1 - 27 * PowerSeries.X)⁻¹ + 2 * (1 + 27 * PowerSeries.X ^ 2)⁻¹ := by
  rw [modOneTwo_partialFraction_of_cleared powerSeries_count100_mul_denom
    (c₁ := 1) (num := 2) (by ring), one_mul]

/-- Formal power series identity for `g_{211}(x)` (Section 1, Corollary, line 224) in
cleared-denominator form over `ℚ⟦X⟧`:
`(1 - 27 X)(1 + 27 X^2) * g_{211}(X) = 36 X - 216 X^2`. -/
theorem powerSeries_count211_mul_denom :
    (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n ↦ (count211 n : ℚ)) =
      36 * PowerSeries.X - 216 * PowerSeries.X ^ 2 := by
  have hlin := powerSeries_mk_linear count211 countB countD 3 1
    (fun n ↦ by push_cast [count211_eq_three_mul_countB_add_countD]; ring)
  rw [hlin]
  calc (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
        (PowerSeries.C 3 * PowerSeries.mk (fun n ↦ (countB n : ℚ)) +
          PowerSeries.C 1 * PowerSeries.mk (fun n ↦ (countD n : ℚ)))
      = -3 * ((27 * PowerSeries.X - 1) * (27 * PowerSeries.X ^ 2 + 1) *
          PowerSeries.mk (fun n ↦ (countB n : ℚ))) +
        (1 + 27 * PowerSeries.X ^ 2) *
          ((1 - 27 * PowerSeries.X) * PowerSeries.mk (fun n ↦ (countD n : ℚ))) := by
        simp only [map_one, map_ofNat]; ring
    _ = -3 * (6 * PowerSeries.X * (27 * PowerSeries.X ^ 2 + 12 * PowerSeries.X - 1)) +
        (1 + 27 * PowerSeries.X ^ 2) * (18 * PowerSeries.X) := by
        rw [powerSeries_countB_mul_denom, powerSeries_countD_mul_denom]
    _ = 36 * PowerSeries.X - 216 * PowerSeries.X ^ 2 := by ring

/-- Partial-fraction formal power series formula for `g_{211}(x)` (Section 1, Corollary, line 224)
in `ℚ⟦X⟧`. -/
theorem powerSeries_count211_eq :
    PowerSeries.mk (fun n ↦ (count211 n : ℚ)) =
      (1 - 27 * PowerSeries.X)⁻¹ + (9 * PowerSeries.X - 1) * (1 + 27 * PowerSeries.X ^ 2)⁻¹ := by
  rw [modOneTwo_partialFraction_of_cleared powerSeries_count211_mul_denom
    (c₁ := 1) (num := 9 * PowerSeries.X - 1) (by ring), one_mul]

/-- Formal power series identity for `g_{220}(x)` (Section 1, Corollary, line 225) in
cleared-denominator form over `ℚ⟦X⟧`:
`(1 - 27 X)(1 + 27 X^2) * g_{220}(X) = 18 X + 270 X^2`. -/
theorem powerSeries_count220_mul_denom :
    (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n ↦ (count220 n : ℚ)) =
      18 * PowerSeries.X + 270 * PowerSeries.X ^ 2 := by
  have hlin := powerSeries_mk_linear count220 countC countD 3 1
    (fun n ↦ by push_cast [count220_eq_three_mul_countC_add_countD]; ring)
  rw [hlin]
  calc (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
        (PowerSeries.C 3 * PowerSeries.mk (fun n ↦ (countC n : ℚ)) +
          PowerSeries.C 1 * PowerSeries.mk (fun n ↦ (countD n : ℚ)))
      = 3 * ((1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun n ↦ (countC n : ℚ))) +
        (1 + 27 * PowerSeries.X ^ 2) *
          ((1 - 27 * PowerSeries.X) * PowerSeries.mk (fun n ↦ (countD n : ℚ))) := by
        simp only [map_one, map_ofNat]; ring
    _ = 3 * (18 * PowerSeries.X ^ 2 * (5 - 9 * PowerSeries.X)) +
        (1 + 27 * PowerSeries.X ^ 2) * (18 * PowerSeries.X) := by
        rw [powerSeries_countC_mul_denom, powerSeries_countD_mul_denom]
    _ = 18 * PowerSeries.X + 270 * PowerSeries.X ^ 2 := by ring

/-- Partial-fraction formal power series formula for `g_{220}(x)` (Section 1, Corollary, line 225)
in `ℚ⟦X⟧`. -/
theorem powerSeries_count220_eq :
    PowerSeries.mk (fun n ↦ (count220 n : ℚ)) =
      (1 - 27 * PowerSeries.X)⁻¹ - (9 * PowerSeries.X + 1) * (1 + 27 * PowerSeries.X ^ 2)⁻¹ := by
  rw [modOneTwo_partialFraction_of_cleared powerSeries_count220_mul_denom
    (c₁ := 1) (num := -(9 * PowerSeries.X + 1)) (by ring), one_mul, neg_mul, ← sub_eq_add_neg]

/-- Formal power series identity for `g_{200}(x)` (Section 1, Corollary, line 226) in
cleared-denominator form over `ℚ⟦X⟧`:
`(1 - 27 X)(1 + 27 X^2) * g_{200}(X) = 3 - 18 X + 567 X^2`. -/
theorem powerSeries_count200_mul_denom :
    (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n ↦ (count200 n : ℚ)) =
      3 - 18 * PowerSeries.X + 567 * PowerSeries.X ^ 2 := by
  have hlin := powerSeries_mk_linear count200 count100 count220 1 2
    (fun n ↦ by push_cast [count200_eq_count100_add_two_mul_count220]; ring)
  rw [hlin]
  calc (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
        (PowerSeries.C 1 * PowerSeries.mk (fun n ↦ (count100 n : ℚ)) +
          PowerSeries.C 2 * PowerSeries.mk (fun n ↦ (count220 n : ℚ)))
      = (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun n ↦ (count100 n : ℚ)) +
        2 * ((1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun n ↦ (count220 n : ℚ))) := by
        simp only [map_one, map_ofNat]; ring
    _ = (3 - 54 * PowerSeries.X + 27 * PowerSeries.X ^ 2) +
        2 * (18 * PowerSeries.X + 270 * PowerSeries.X ^ 2) := by
        rw [powerSeries_count100_mul_denom, powerSeries_count220_mul_denom]
    _ = 3 - 18 * PowerSeries.X + 567 * PowerSeries.X ^ 2 := by ring

/-- Partial-fraction formal power series formula for `g_{200}(x)` (Section 1, Corollary, line 226)
in `ℚ⟦X⟧`. -/
theorem powerSeries_count200_eq :
    PowerSeries.mk (fun n ↦ (count200 n : ℚ)) =
      3 * (1 - 27 * PowerSeries.X)⁻¹ - 18 * PowerSeries.X * (1 + 27 * PowerSeries.X ^ 2)⁻¹ := by
  rw [modOneTwo_partialFraction_of_cleared powerSeries_count200_mul_denom
    (c₁ := 3) (num := -(18 * PowerSeries.X)) (by ring), neg_mul, ← sub_eq_add_neg]

/-- Formal power series identity for `g_{110}(x)` (Section 1, Corollary, line 227) in
cleared-denominator form over `ℚ⟦X⟧`:
`(1 - 27 X)(1 + 27 X^2) * g_{110}(X) = 6 - 72 X - 162 X^2`. -/
theorem powerSeries_count110_mul_denom :
    (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n ↦ (count110 n : ℚ)) =
      6 - 72 * PowerSeries.X - 162 * PowerSeries.X ^ 2 := by
  have hlin := powerSeries_mk_linear count110 count100 count211 2 1
    (fun n ↦ by push_cast [count110_eq_two_mul_count100_add_count211]; ring)
  rw [hlin]
  calc (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
        (PowerSeries.C 2 * PowerSeries.mk (fun n ↦ (count100 n : ℚ)) +
          PowerSeries.C 1 * PowerSeries.mk (fun n ↦ (count211 n : ℚ)))
      = 2 * ((1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun n ↦ (count100 n : ℚ))) +
        (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun n ↦ (count211 n : ℚ)) := by
        simp only [map_one, map_ofNat]; ring
    _ = 2 * (3 - 54 * PowerSeries.X + 27 * PowerSeries.X ^ 2) +
        (36 * PowerSeries.X - 216 * PowerSeries.X ^ 2) := by
        rw [powerSeries_count100_mul_denom, powerSeries_count211_mul_denom]
    _ = 6 - 72 * PowerSeries.X - 162 * PowerSeries.X ^ 2 := by ring

/-- Partial-fraction formal power series formula for `g_{110}(x)` (Section 1, Corollary, line 227)
in `ℚ⟦X⟧`. -/
theorem powerSeries_count110_eq :
    PowerSeries.mk (fun n ↦ (count110 n : ℚ)) =
      3 * (1 - 27 * PowerSeries.X)⁻¹ +
        3 * (1 + 3 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2)⁻¹ :=
  modOneTwo_partialFraction_of_cleared powerSeries_count110_mul_denom (by ring)

/-- Formal power series identity for `g_{221}(x)` (Section 1, Corollary, line 228) in
cleared-denominator form over `ℚ⟦X⟧`:
`(1 - 27 X)(1 + 27 X^2) * g_{221}(X) = 90 X - 162 X^2`. -/
theorem powerSeries_count221_mul_denom :
    (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n ↦ (count221 n : ℚ)) =
      90 * PowerSeries.X - 162 * PowerSeries.X ^ 2 := by
  have hlin := powerSeries_mk_linear count221 count211 count220 2 1
    (fun n ↦ by push_cast [count221_eq_two_mul_count211_add_count220]; ring)
  rw [hlin]
  calc (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
        (PowerSeries.C 2 * PowerSeries.mk (fun n ↦ (count211 n : ℚ)) +
          PowerSeries.C 1 * PowerSeries.mk (fun n ↦ (count220 n : ℚ)))
      = 2 * ((1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun n ↦ (count211 n : ℚ))) +
        (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun n ↦ (count220 n : ℚ)) := by
        simp only [map_one, map_ofNat]; ring
    _ = 2 * (36 * PowerSeries.X - 216 * PowerSeries.X ^ 2) +
        (18 * PowerSeries.X + 270 * PowerSeries.X ^ 2) := by
        rw [powerSeries_count211_mul_denom, powerSeries_count220_mul_denom]
    _ = 90 * PowerSeries.X - 162 * PowerSeries.X ^ 2 := by ring

/-- Partial-fraction formal power series formula for `g_{221}(x)` (Section 1, Corollary, line 228)
in `ℚ⟦X⟧`. -/
theorem powerSeries_count221_eq :
    PowerSeries.mk (fun n ↦ (count221 n : ℚ)) =
      3 * (1 - 27 * PowerSeries.X)⁻¹ -
        3 * (1 - 3 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2)⁻¹ := by
  rw [modOneTwo_partialFraction_of_cleared powerSeries_count221_mul_denom
    (c₁ := 3) (num := -(3 * (1 - 3 * PowerSeries.X))) (by ring), neg_mul, ← sub_eq_add_neg]

/-! ### Analytic generating functions (`HasSum` / `tsum`) for `|x| < 1 / 27` -/

private lemma one_sub_27_ne_zero {z : ℂ} (hz : ‖z‖ < 1 / 27) : 1 - 27 * z ≠ 0 := by
  intro h
  have hnorm : ‖(27 : ℂ) * z‖ = 1 := by
    rw [show (27 : ℂ) * z = 1 from by linear_combination -h, norm_one]
  rw [norm_mul, Complex.norm_ofNat] at hnorm
  linarith

private lemma one_add_27_sq_ne_zero {z : ℂ} (hz : ‖z‖ < 1 / 27) : 1 + 27 * z ^ 2 ≠ 0 := by
  intro h
  have hnorm : ‖(27 : ℂ) * z ^ 2‖ = 1 := by
    rw [show (27 : ℂ) * z ^ 2 = -1 from by linear_combination h, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_ofNat, norm_pow] at hnorm
  nlinarith [norm_nonneg z]

private lemma hasSum_linear_comb {z : ℂ} {u v w : ℕ → ℕ} {a b : ℕ} {s t target : ℂ}
    (hrel : ∀ n, w n = a * u n + b * v n)
    (hu : HasSum (fun n : ℕ ↦ (u n : ℂ) * z ^ n) s)
    (hv : HasSum (fun n : ℕ ↦ (v n : ℂ) * z ^ n) t)
    (heq : (a : ℂ) * s + (b : ℂ) * t = target) :
    HasSum (fun n : ℕ ↦ (w n : ℂ) * z ^ n) target := by
  have hfun : (fun n : ℕ ↦ (w n : ℂ) * z ^ n) =
      (fun n : ℕ ↦ (a : ℂ) * ((u n : ℂ) * z ^ n) + (b : ℂ) * ((v n : ℂ) * z ^ n)) := by
    ext n
    have hn : (w n : ℂ) = (a : ℂ) * (u n : ℂ) + (b : ℂ) * (v n : ℂ) := by
      exact_mod_cast hrel n
    rw [hn]
    ring
  rw [hfun, ← heq]
  exact (hu.mul_left (a : ℂ)).add (hv.mul_left (b : ℂ))

private lemma modOne_frac_ident {d1 d2 A B C E F : ℂ} (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (hid : (A + 3 * C) * d2 + B * d1 = 3 * (E * d2 + F * d1)) :
    (3 : ℂ) * (A / (9 * d1) + B / (9 * d2)) + (1 : ℂ) * (C / d1) = E / d1 + F / d2 := by
  have h91 : (9 : ℂ) * d1 ≠ 0 := mul_ne_zero (by norm_num) hd1
  have h92 : (9 : ℂ) * d2 ≠ 0 := mul_ne_zero (by norm_num) hd2
  rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, one_mul, div_add_div _ _ h91 h92,
    div_add_div _ _ (mul_ne_zero h91 h92) hd1, div_add_div _ _ hd1 hd2,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero h91 h92) hd1) (mul_ne_zero hd1 hd2)]
  calc (((3 * A) * (9 * d2) + (9 * d1) * (3 * B)) * d1 + ((9 * d1) * (9 * d2)) * C) *
        (d1 * d2)
      = 27 * d1 ^ 2 * d2 * ((A + 3 * C) * d2 + B * d1) := by ring
    _ = 27 * d1 ^ 2 * d2 * (3 * (E * d2 + F * d1)) := by rw [hid]
    _ = (E * d2 + d1 * F) * (((9 * d1) * (9 * d2)) * d1) := by ring

private lemma modTwo_frac_ident {d1 d2 a b A₁ B₁ A₂ B₂ E F : ℂ}
    (hE : a * A₁ + b * A₂ = E) (hF : a * B₁ + b * B₂ = F) :
    a * (A₁ / d1 + B₁ / d2) + b * (A₂ / d1 + B₂ / d2) = E / d1 + F / d2 := by
  rw [mul_add, mul_add, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
    add_add_add_comm, ← add_div, ← add_div, hE, hF]

private lemma hasSum_ofReal_generating {u : ℕ → ℕ} {x s : ℝ}
    (hc : HasSum (fun n : ℕ ↦ (u n : ℂ) * (x : ℂ) ^ n) (s : ℂ)) :
    HasSum (fun n : ℕ ↦ (u n : ℝ) * x ^ n) s := by
  refine Complex.hasSum_ofReal.mp ?_
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow] using hc

/-- Analytic generating function for `C_{100}` (`g_{100}`, Section 1, Corollary, line 223) over
`ℂ` for `‖z‖ < 1 / 27`. -/
theorem hasSum_count100_generating_complex {z : ℂ} (hz : ‖z‖ < 1 / 27) :
    HasSum (fun n : ℕ ↦ (count100 n : ℂ) * z ^ n)
      (1 / (1 - 27 * z) + 2 / (1 + 27 * z ^ 2)) :=
  hasSum_linear_comb (a := 3) (b := 1)
    (fun n ↦ by rw [count100_eq_three_mul_countA_add_countD, one_mul])
    (hasSum_countA_generating_partialFraction_complex hz)
    (hasSum_countD_generating_complex hz)
    (by
      push_cast
      exact modOne_frac_ident (one_sub_27_ne_zero hz) (one_add_27_sq_ne_zero hz) (by ring))

/-- Analytic generating function for `C_{100}` (`g_{100}`, Section 1, Corollary, line 223) over
`ℝ` for `|x| < 1 / 27`. -/
theorem hasSum_count100_generating {x : ℝ} (hx : |x| < 1 / 27) :
    HasSum (fun n : ℕ ↦ (count100 n : ℝ) * x ^ n)
      (1 / (1 - 27 * x) + 2 / (1 + 27 * x ^ 2)) := by
  refine hasSum_ofReal_generating ?_
  simpa using hasSum_count100_generating_complex
    (z := (x : ℂ)) (by simpa [Complex.norm_real] using hx)

/-- `tsum` form of `g_{100}(x)` (Section 1, Corollary, line 223) for `|x| < 1 / 27`. -/
theorem tsum_count100_generating {x : ℝ} (hx : |x| < 1 / 27) :
    ∑' n : ℕ, (count100 n : ℝ) * x ^ n = 1 / (1 - 27 * x) + 2 / (1 + 27 * x ^ 2) :=
  (hasSum_count100_generating hx).tsum_eq

/-- Analytic generating function for `C_{211}` (`g_{211}`, Section 1, Corollary, line 224) over
`ℂ` for `‖z‖ < 1 / 27`. -/
theorem hasSum_count211_generating_complex {z : ℂ} (hz : ‖z‖ < 1 / 27) :
    HasSum (fun n : ℕ ↦ (count211 n : ℂ) * z ^ n)
      (1 / (1 - 27 * z) + (9 * z - 1) / (1 + 27 * z ^ 2)) :=
  hasSum_linear_comb (a := 3) (b := 1)
    (fun n ↦ by rw [count211_eq_three_mul_countB_add_countD, one_mul])
    (hasSum_countB_generating_partialFraction_complex hz)
    (hasSum_countD_generating_complex hz)
    (by
      push_cast
      exact modOne_frac_ident (one_sub_27_ne_zero hz) (one_add_27_sq_ne_zero hz) (by ring))

/-- Analytic generating function for `C_{211}` (`g_{211}`, Section 1, Corollary, line 224) over
`ℝ` for `|x| < 1 / 27`. -/
theorem hasSum_count211_generating {x : ℝ} (hx : |x| < 1 / 27) :
    HasSum (fun n : ℕ ↦ (count211 n : ℝ) * x ^ n)
      (1 / (1 - 27 * x) + (9 * x - 1) / (1 + 27 * x ^ 2)) := by
  refine hasSum_ofReal_generating ?_
  simpa using hasSum_count211_generating_complex
    (z := (x : ℂ)) (by simpa [Complex.norm_real] using hx)

/-- `tsum` form of `g_{211}(x)` (Section 1, Corollary, line 224) for `|x| < 1 / 27`. -/
theorem tsum_count211_generating {x : ℝ} (hx : |x| < 1 / 27) :
    ∑' n : ℕ, (count211 n : ℝ) * x ^ n = 1 / (1 - 27 * x) + (9 * x - 1) / (1 + 27 * x ^ 2) :=
  (hasSum_count211_generating hx).tsum_eq

/-- Analytic generating function for `C_{220}` (`g_{220}`, Section 1, Corollary, line 225) over
`ℂ` for `‖z‖ < 1 / 27`. -/
theorem hasSum_count220_generating_complex {z : ℂ} (hz : ‖z‖ < 1 / 27) :
    HasSum (fun n : ℕ ↦ (count220 n : ℂ) * z ^ n)
      (1 / (1 - 27 * z) - (9 * z + 1) / (1 + 27 * z ^ 2)) :=
  hasSum_linear_comb (a := 3) (b := 1)
    (fun n ↦ by rw [count220_eq_three_mul_countC_add_countD, one_mul])
    (hasSum_countC_generating_partialFraction_complex hz)
    (hasSum_countD_generating_complex hz)
    (by
      push_cast
      rw [sub_eq_add_neg (1 / _), ← neg_div]
      exact modOne_frac_ident (one_sub_27_ne_zero hz) (one_add_27_sq_ne_zero hz) (by ring))

/-- Analytic generating function for `C_{220}` (`g_{220}`, Section 1, Corollary, line 225) over
`ℝ` for `|x| < 1 / 27`. -/
theorem hasSum_count220_generating {x : ℝ} (hx : |x| < 1 / 27) :
    HasSum (fun n : ℕ ↦ (count220 n : ℝ) * x ^ n)
      (1 / (1 - 27 * x) - (9 * x + 1) / (1 + 27 * x ^ 2)) := by
  refine hasSum_ofReal_generating ?_
  simpa using hasSum_count220_generating_complex
    (z := (x : ℂ)) (by simpa [Complex.norm_real] using hx)

/-- `tsum` form of `g_{220}(x)` (Section 1, Corollary, line 225) for `|x| < 1 / 27`. -/
theorem tsum_count220_generating {x : ℝ} (hx : |x| < 1 / 27) :
    ∑' n : ℕ, (count220 n : ℝ) * x ^ n = 1 / (1 - 27 * x) - (9 * x + 1) / (1 + 27 * x ^ 2) :=
  (hasSum_count220_generating hx).tsum_eq

/-- Analytic generating function for `C_{200}` (`g_{200}`, Section 1, Corollary, line 226) over
`ℂ` for `‖z‖ < 1 / 27`. -/
theorem hasSum_count200_generating_complex {z : ℂ} (hz : ‖z‖ < 1 / 27) :
    HasSum (fun n : ℕ ↦ (count200 n : ℂ) * z ^ n)
      (3 / (1 - 27 * z) - 18 * z / (1 + 27 * z ^ 2)) :=
  hasSum_linear_comb (a := 1) (b := 2)
    (fun n ↦ by rw [count200_eq_count100_add_two_mul_count220, one_mul])
    (hasSum_count100_generating_complex hz)
    (hasSum_count220_generating_complex hz)
    (by
      push_cast
      simp_rw [sub_eq_add_neg _ (_ / _), ← neg_div]
      exact modTwo_frac_ident (by ring) (by ring))

/-- Analytic generating function for `C_{200}` (`g_{200}`, Section 1, Corollary, line 226) over
`ℝ` for `|x| < 1 / 27`. -/
theorem hasSum_count200_generating {x : ℝ} (hx : |x| < 1 / 27) :
    HasSum (fun n : ℕ ↦ (count200 n : ℝ) * x ^ n)
      (3 / (1 - 27 * x) - 18 * x / (1 + 27 * x ^ 2)) := by
  refine hasSum_ofReal_generating ?_
  simpa using hasSum_count200_generating_complex
    (z := (x : ℂ)) (by simpa [Complex.norm_real] using hx)

/-- `tsum` form of `g_{200}(x)` (Section 1, Corollary, line 226) for `|x| < 1 / 27`. -/
theorem tsum_count200_generating {x : ℝ} (hx : |x| < 1 / 27) :
    ∑' n : ℕ, (count200 n : ℝ) * x ^ n = 3 / (1 - 27 * x) - 18 * x / (1 + 27 * x ^ 2) :=
  (hasSum_count200_generating hx).tsum_eq

/-- Analytic generating function for `C_{110}` (`g_{110}`, Section 1, Corollary, line 227) over
`ℂ` for `‖z‖ < 1 / 27`. -/
theorem hasSum_count110_generating_complex {z : ℂ} (hz : ‖z‖ < 1 / 27) :
    HasSum (fun n : ℕ ↦ (count110 n : ℂ) * z ^ n)
      (3 / (1 - 27 * z) + 3 * (1 + 3 * z) / (1 + 27 * z ^ 2)) :=
  hasSum_linear_comb (a := 2) (b := 1)
    (fun n ↦ by rw [count110_eq_two_mul_count100_add_count211, one_mul])
    (hasSum_count100_generating_complex hz)
    (hasSum_count211_generating_complex hz)
    (by
      push_cast
      exact modTwo_frac_ident (by ring) (by ring))

/-- Analytic generating function for `C_{110}` (`g_{110}`, Section 1, Corollary, line 227) over
`ℝ` for `|x| < 1 / 27`. -/
theorem hasSum_count110_generating {x : ℝ} (hx : |x| < 1 / 27) :
    HasSum (fun n : ℕ ↦ (count110 n : ℝ) * x ^ n)
      (3 / (1 - 27 * x) + 3 * (1 + 3 * x) / (1 + 27 * x ^ 2)) := by
  refine hasSum_ofReal_generating ?_
  simpa using hasSum_count110_generating_complex
    (z := (x : ℂ)) (by simpa [Complex.norm_real] using hx)

/-- `tsum` form of `g_{110}(x)` (Section 1, Corollary, line 227) for `|x| < 1 / 27`. -/
theorem tsum_count110_generating {x : ℝ} (hx : |x| < 1 / 27) :
    ∑' n : ℕ, (count110 n : ℝ) * x ^ n =
      3 / (1 - 27 * x) + 3 * (1 + 3 * x) / (1 + 27 * x ^ 2) :=
  (hasSum_count110_generating hx).tsum_eq

/-- Analytic generating function for `C_{221}` (`g_{221}`, Section 1, Corollary, line 228) over
`ℂ` for `‖z‖ < 1 / 27`. -/
theorem hasSum_count221_generating_complex {z : ℂ} (hz : ‖z‖ < 1 / 27) :
    HasSum (fun n : ℕ ↦ (count221 n : ℂ) * z ^ n)
      (3 / (1 - 27 * z) - 3 * (1 - 3 * z) / (1 + 27 * z ^ 2)) :=
  hasSum_linear_comb (a := 2) (b := 1)
    (fun n ↦ by rw [count221_eq_two_mul_count211_add_count220, one_mul])
    (hasSum_count211_generating_complex hz)
    (hasSum_count220_generating_complex hz)
    (by
      push_cast
      simp_rw [sub_eq_add_neg _ (_ / _), ← neg_div]
      exact modTwo_frac_ident (by ring) (by ring))

/-- Analytic generating function for `C_{221}` (`g_{221}`, Section 1, Corollary, line 228) over
`ℝ` for `|x| < 1 / 27`. -/
theorem hasSum_count221_generating {x : ℝ} (hx : |x| < 1 / 27) :
    HasSum (fun n : ℕ ↦ (count221 n : ℝ) * x ^ n)
      (3 / (1 - 27 * x) - 3 * (1 - 3 * x) / (1 + 27 * x ^ 2)) := by
  refine hasSum_ofReal_generating ?_
  simpa using hasSum_count221_generating_complex
    (z := (x : ℂ)) (by simpa [Complex.norm_real] using hx)

/-- `tsum` form of `g_{221}(x)` (Section 1, Corollary, line 228) for `|x| < 1 / 27`. -/
theorem tsum_count221_generating {x : ℝ} (hx : |x| < 1 / 27) :
    ∑' n : ℕ, (count221 n : ℝ) * x ^ n =
      3 / (1 - 27 * x) - 3 * (1 - 3 * x) / (1 + 27 * x ^ 2) :=
  (hasSum_count221_generating hx).tsum_eq

end

end Papers.arxiv_2512_22362
