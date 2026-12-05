module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pablo Serra, "On the Number of Words of Length $N$ over a Three-Letter Alphabet",
arXiv:2512.22362 (v3), https://arxiv.org/abs/2512.22362v3. Original paper copyright (c) 2026
Pablo Serra, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2512_22362.ClosedForms
public import Papers.arxiv_2512_22362.ModOneTwoCounts

/-!
# Closed-Form Formulas for `N ≡ 1, 2 (mod 3)`

This module formalizes the six closed-form word-count formulas for lengths $N = 3n + 1$ and
$N = 3n + 2$ from the Main Theorem (`\label{ec1}`, `\label{ec100}`–`\label{ec221}`, lines 158–186)
of Pablo Serra's paper *On the Number of Words of Length $N$ over a Three-Letter Alphabet*
(`arXiv:2512.22362v3`), together with their derivations from Sections 3 and 4
(`\label{ss100}`–`\label{ss221}`, lines 594–705) and the two direct sum verifications
(lines 192–193). All statements hold for every `n : ℕ`, including `n = 0`.

## Main declarations

* `Papers.arxiv_2512_22362.count100_closedForm`, `Papers.arxiv_2512_22362.count211_closedForm`,
  `Papers.arxiv_2512_22362.count220_closedForm`: closed-form formulas for $N = 3n + 1$
  (`\label{ec100}`–`\label{ec220}`, derived via Section 3 `\label{ss100}`–`\label{ss220}`).
* `Papers.arxiv_2512_22362.count200_closedForm`, `Papers.arxiv_2512_22362.count110_closedForm`,
  `Papers.arxiv_2512_22362.count221_closedForm`: closed-form formulas for $N = 3n + 2$
  (`\label{ec200}`–`\label{ec221}`, derived via Section 4 `\label{ss200}`–`\label{ss221}`).
* `Papers.arxiv_2512_22362.count100_add_count211_add_count220_closedForm`: direct verification of
  $C_{100}(n) + C_{211}(n) + C_{220}(n) = 3^{3n+1}$ from the closed forms (line 192).
* `Papers.arxiv_2512_22362.count200_add_count110_add_count221_closedForm`: direct verification of
  $C_{200}(n) + C_{110}(n) + C_{221}(n) = 3^{3n+2}$ from the closed forms (line 193).

## Source correspondence

* Section 1, Main Theorem (`\label{ec1}`, `\label{ec100}`–`\label{ec221}`, lines 158–186) and
  Section 3 (`\label{ss100}`–`\label{ss220}`, lines 594–648):
  `Papers.arxiv_2512_22362.count100_closedForm`–`count220_closedForm`.
* Section 1, Main Theorem (`\label{ec200}`–`\label{ec221}`, lines 173–186) and
  Section 4 (`\label{ss200}`–`\label{ss221}`, lines 649–705):
  `Papers.arxiv_2512_22362.count200_closedForm`–`count221_closedForm`.
* Section 1, direct sum verifications (lines 192–193):
  `Papers.arxiv_2512_22362.count100_add_count211_add_count220_closedForm`,
  `Papers.arxiv_2512_22362.count200_add_count110_add_count221_closedForm`.
-/

namespace Papers.arxiv_2512_22362

public section

/-! ### Helper identities for complex fractional powers of `3` -/

private lemma three_cpow_sub_two_div_two (n : ℕ) :
    (3 : ℂ) ^ (((3 * (n : ℝ) - 2) / 2 : ℝ) : ℂ) =
      (3 : ℂ) ^ ((3 * (n : ℝ) / 2 : ℝ) : ℂ) / 3 := by
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have hreal : (3 : ℝ) * (3 : ℝ) ^ ((3 * (n : ℝ) - 2) / 2) = (3 : ℝ) ^ (3 * (n : ℝ) / 2) := by
    calc (3 : ℝ) * (3 : ℝ) ^ ((3 * (n : ℝ) - 2) / 2)
        = (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ ((3 * (n : ℝ) - 2) / 2) := by rw [Real.rpow_one]
      _ = (3 : ℝ) ^ (1 + (3 * (n : ℝ) - 2) / 2) := by rw [← Real.rpow_add h3pos]
      _ = (3 : ℝ) ^ (3 * (n : ℝ) / 2) := by congr 1; ring
  have hc := congrArg Complex.ofReal hreal
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cpow h3pos.le,
    Complex.ofReal_cpow h3pos.le, Complex.ofReal_ofNat] at hc
  linear_combination (1 / 3 : ℂ) * hc

private lemma three_cpow_add_one_div_two (n : ℕ) :
    (3 : ℂ) ^ (((3 * (n : ℝ) + 1) / 2 : ℝ) : ℂ) =
      (Real.sqrt 3 : ℂ) * (3 : ℂ) ^ ((3 * (n : ℝ) / 2 : ℝ) : ℂ) := by
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have hreal : (3 : ℝ) ^ ((3 * (n : ℝ) + 1) / 2) =
      Real.sqrt 3 * (3 : ℝ) ^ (3 * (n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add h3pos]
    congr 1
    ring
  have hc := congrArg Complex.ofReal hreal
  rw [Complex.ofReal_mul, Complex.ofReal_cpow h3pos.le, Complex.ofReal_cpow h3pos.le,
    Complex.ofReal_ofNat] at hc
  exact hc

private lemma sqrt3_sq_complex : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma three_pow_three_mul {n : ℕ} (hn : 1 ≤ n) :
    (3 : ℂ) ^ (3 * n : ℕ) = 9 * (3 : ℂ) ^ (3 * n - 2 : ℕ) := by
  have h1 : 3 * n = (3 * n - 2) + 2 := by omega
  rw [h1, pow_add]
  norm_num
  ring

private lemma three_pow_three_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (3 : ℂ) ^ (3 * n - 1 : ℕ) = 3 * (3 : ℂ) ^ (3 * n - 2 : ℕ) := by
  have h12 : 3 * n - 1 = (3 * n - 2) + 1 := by omega
  rw [h12, pow_add, pow_one]
  ring

/-! ### Closed forms for `N = 3n + 1` (Main Theorem and Section 3) -/

/-- Closed-form expression for `C_{100}(n)`, valid for all
`n : ℕ`: `C_{100}(n) = 3^{3n} + (1 + (-1)^n) i^n 3^{3n/2}`. -/
theorem count100_closedForm (n : ℕ) :
    (count100 n : ℂ) =
      (3 : ℂ) ^ (3 * n : ℕ) +
        (1 + (-1 : ℂ) ^ n) * Complex.I ^ n * (3 : ℂ) ^ ((3 * (n : ℝ) / 2 : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [count100_zero]
    simp
    norm_num
  · have hcomplex : (count100 n : ℂ) = 3 * (countA n : ℂ) + (countD n : ℂ) := by
      exact_mod_cast count100_eq_three_mul_countA_add_countD n
    rw [hcomplex, countA_closedForm hn, countD_closedForm hn, three_cpow_sub_two_div_two]
    push_cast
    rw [three_pow_three_mul hn, three_pow_three_mul_sub_one hn]
    ring

/-- Closed-form expression for `C_{211}(n)`, valid for all
`n : ℕ`: `C_{211}(n) = 3^{3n} - ((1 + (-1)^n) + (1 - (-1)^n) √3 i) (i^n 3^{3n/2} / 2)`. -/
theorem count211_closedForm (n : ℕ) :
    (count211 n : ℂ) =
      (3 : ℂ) ^ (3 * n : ℕ) -
        ((1 + (-1 : ℂ) ^ n) + (1 - (-1 : ℂ) ^ n) * (Real.sqrt 3 : ℂ) * Complex.I) *
          (Complex.I ^ n * (3 : ℂ) ^ ((3 * (n : ℝ) / 2 : ℝ) : ℂ) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [count211_zero]
    simp
    norm_num
  · have hcomplex : (count211 n : ℂ) = 3 * (countB n : ℂ) + (countD n : ℂ) := by
      exact_mod_cast count211_eq_three_mul_countB_add_countD n
    rw [hcomplex, countB_closedForm hn, countD_closedForm hn, three_cpow_sub_two_div_two]
    push_cast
    rw [three_pow_three_mul hn, three_pow_three_mul_sub_one hn]
    ring

/-- Closed-form expression for `C_{220}(n)`, valid for all
`n : ℕ`: `C_{220}(n) = 3^{3n} - ((1 + (-1)^n) - (1 - (-1)^n) √3 i) (i^n 3^{3n/2} / 2)`. -/
theorem count220_closedForm (n : ℕ) :
    (count220 n : ℂ) =
      (3 : ℂ) ^ (3 * n : ℕ) -
        ((1 + (-1 : ℂ) ^ n) - (1 - (-1 : ℂ) ^ n) * (Real.sqrt 3 : ℂ) * Complex.I) *
          (Complex.I ^ n * (3 : ℂ) ^ ((3 * (n : ℝ) / 2 : ℝ) : ℂ) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [count220_zero]
    simp
    norm_num
  · have hcomplex : (count220 n : ℂ) = 3 * (countC n : ℂ) + (countD n : ℂ) := by
      exact_mod_cast count220_eq_three_mul_countC_add_countD n
    rw [hcomplex, countC_closedForm hn, countD_closedForm hn, three_cpow_sub_two_div_two]
    push_cast
    rw [three_pow_three_mul hn, three_pow_three_mul_sub_one hn]
    ring

/-! ### Closed forms for `N = 3n + 2` (Main Theorem and Section 4) -/

/-- Closed-form expression for `C_{200}(n)`, valid for all
`n : ℕ`: `C_{200}(n) = 3^{3n+1} + (1 - (-1)^n) i^{n+1} 3^{(3n+1)/2}`. -/
theorem count200_closedForm (n : ℕ) :
    (count200 n : ℂ) =
      (3 : ℂ) ^ (3 * n + 1 : ℕ) +
        (1 - (-1 : ℂ) ^ n) * Complex.I ^ (n + 1) *
          (3 : ℂ) ^ (((3 * (n : ℝ) + 1) / 2 : ℝ) : ℂ) := by
  have hsum := count200_eq_count100_add_two_mul_count220 n
  have hcomplex : (count200 n : ℂ) = (count100 n : ℂ) + 2 * (count220 n : ℂ) := by
    exact_mod_cast hsum
  rw [hcomplex, count100_closedForm, count220_closedForm, three_cpow_add_one_div_two,
    pow_succ (3 : ℂ) (3 * n), pow_succ Complex.I n]
  ring

/-- Closed-form expression for `C_{110}(n)`, valid for all
`n : ℕ`: `C_{110}(n) = 3^{3n+1} + ((1 + (-1)^n) √3 - i (1 - (-1)^n)) (i^n 3^{(3n+1)/2} / 2)`. -/
theorem count110_closedForm (n : ℕ) :
    (count110 n : ℂ) =
      (3 : ℂ) ^ (3 * n + 1 : ℕ) +
        ((1 + (-1 : ℂ) ^ n) * (Real.sqrt 3 : ℂ) - Complex.I * (1 - (-1 : ℂ) ^ n)) *
          (Complex.I ^ n * (3 : ℂ) ^ (((3 * (n : ℝ) + 1) / 2 : ℝ) : ℂ) / 2) := by
  have hsum := count110_eq_two_mul_count100_add_count211 n
  have hcomplex : (count110 n : ℂ) = 2 * (count100 n : ℂ) + (count211 n : ℂ) := by
    exact_mod_cast hsum
  rw [hcomplex, count100_closedForm, count211_closedForm, three_cpow_add_one_div_two,
    pow_succ (3 : ℂ) (3 * n)]
  ring_nf
  rw [sqrt3_sq_complex]
  ring

/-- Closed-form expression for `C_{221}(n)`, valid for all
`n : ℕ`: `C_{221}(n) = 3^{3n+1} - ((1 + (-1)^n) √3 + i (1 - (-1)^n)) (i^n 3^{(3n+1)/2} / 2)`. -/
theorem count221_closedForm (n : ℕ) :
    (count221 n : ℂ) =
      (3 : ℂ) ^ (3 * n + 1 : ℕ) -
        ((1 + (-1 : ℂ) ^ n) * (Real.sqrt 3 : ℂ) + Complex.I * (1 - (-1 : ℂ) ^ n)) *
          (Complex.I ^ n * (3 : ℂ) ^ (((3 * (n : ℝ) + 1) / 2 : ℝ) : ℂ) / 2) := by
  have hsum := count221_eq_two_mul_count211_add_count220 n
  have hcomplex : (count221 n : ℂ) = 2 * (count211 n : ℂ) + (count220 n : ℂ) := by
    exact_mod_cast hsum
  rw [hcomplex, count211_closedForm, count220_closedForm, three_cpow_add_one_div_two,
    pow_succ (3 : ℂ) (3 * n)]
  ring_nf
  rw [sqrt3_sq_complex]
  ring

/-! ### Direct sum verifications from the closed forms -/

/-- Direct verification of `C_{100}(n) + C_{211}(n) + C_{220}(n) = 3^{3n+1}` from the closed
forms `count100_closedForm`–`count220_closedForm`. -/
theorem count100_add_count211_add_count220_closedForm (n : ℕ) :
    (count100 n : ℂ) + count211 n + count220 n = (3 : ℂ) ^ (3 * n + 1 : ℕ) := by
  rw [count100_closedForm, count211_closedForm, count220_closedForm, pow_succ (3 : ℂ) (3 * n)]
  ring

/-- Direct verification of `C_{200}(n) + C_{110}(n) + C_{221}(n) = 3^{3n+2}` from the closed
forms `count200_closedForm`–`count221_closedForm`. -/
theorem count200_add_count110_add_count221_closedForm (n : ℕ) :
    (count200 n : ℂ) + count110 n + count221 n = (3 : ℂ) ^ (3 * n + 2 : ℕ) := by
  rw [count200_closedForm, count110_closedForm, count221_closedForm,
    pow_succ (3 : ℂ) (3 * n + 1), pow_succ Complex.I n]
  ring

end

end Papers.arxiv_2512_22362
