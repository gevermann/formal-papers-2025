module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Sperling, Sandeep S. Kulkarni, "SONNI:
   Secure Oblivious Neural Network Inference", arXiv:2504.18974,
   https://arxiv.org/abs/2504.18974. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18974.Combinatorics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Quantitative Security Bounds and Table 1 Evaluations for SONNI

This module verifies the quantitative security claims in the Abstract (`main.tex:80`) and
Section 4.4 (`main.tex:537-576`) of Luke Sperling and Sandeep S. Kulkarni, *SONNI: Secure Oblivious
Neural Network Inference* (`arXiv:2504.18974`):

- For a 1024-slot ciphertext with `m = 2` verification slots (`d = 1022` client slots):
  - Batching capability reduction is `2 / 1024 = 1 / 512 ≈ 0.1953% < 0.2%`.
  - Stealing half of a 32,768-parameter model (`k = 16384`) has optimal multi-round probability
    `(1022 / 1024) ^ 16384 ∈ (1.227 × 10⁻¹⁴, 1.228 × 10⁻¹⁴)` (matching `$1.23 × 10⁻¹⁴$`).
  - Stealing all `k = 32768` parameters has optimal multi-round probability
    `(1022 / 1024) ^ 32768 ∈ (1.506 × 10⁻²⁸, 1.507 × 10⁻²⁸)` (matching `$1.51 × 10⁻²⁸$`).
- Exact single-round probabilities
  `oneRoundSuccessProb (1024 - m) m k = C(1024 - k, m) / C(1024, m)`
  for Table 1 (`tab:probs`, `main.tex:541-565`, `m = 4`, `k ∈ {10, 128, 256, 512}`), including the
  verified discrepancy at `m = 4, k = 512` where the exact single-round probability is
  `43265 / 696322 ≈ 0.06213` rather than `0.0311` (`main.tex:552`).

## Main results

- `Papers.arxiv_2504_18974.batching_reduction_1024_2`: exact batching reduction `1 / 512 < 0.002`.
- `Papers.arxiv_2504_18974.silverPlatter_16384_bounds`: verified bounds for
  `(1022 / 1024) ^ 16384`.
- `Papers.arxiv_2504_18974.silverPlatter_32768_bounds`: verified bounds for
  `(1022 / 1024) ^ 32768`.
- `Papers.arxiv_2504_18974.table1_m4_k10_exact`, `table1_m4_k128_exact`, `table1_m4_k256_exact`,
  `table1_m4_k512_exact`: exact rational single-round probabilities for the `m = 4` rows of Table 1.
- `Papers.arxiv_2504_18974.table1_m4_k512_discrepancy`: proves `0.0621 < oneRoundSuccessProb
  1020 4 512`, documenting the numerical discrepancy with the `0.0311` entry in `tab:probs`.
-/

public section

namespace Papers.arxiv_2504_18974

/-! ### Abstract and Section 4.4 Multi-Round Quantitative Bounds (`N = 1024, m = 2`) -/

/-- Helper for interval-squaring bounds: if `0 ≤ lo₁ ≤ x ≤ hi₁` and `lo₂ ≤ lo₁ ^ 2` and
`hi₁ ^ 2 ≤ hi₂`, then `lo₂ ≤ x ^ 2 ≤ hi₂`. -/
private lemma sq_bracket {x lo₁ hi₁ lo₂ hi₂ : ℝ} (hlo₁ : 0 ≤ lo₁)
    (hx_lo : lo₁ ≤ x) (hx_hi : x ≤ hi₁) (hlo₂ : lo₂ ≤ lo₁ ^ 2) (hhi₂ : hi₁ ^ 2 ≤ hi₂) :
    lo₂ ≤ x ^ 2 ∧ x ^ 2 ≤ hi₂ := by
  have hx0 : 0 ≤ x := le_trans hlo₁ hx_lo
  constructor
  · exact le_trans hlo₂ (pow_le_pow_left₀ hlo₁ hx_lo 2)
  · exact le_trans (pow_le_pow_left₀ hx0 hx_hi 2) hhi₂

/-- Batching capability reduction for `N = 1024` slots with `m = 2` verification slots
(`main.tex:80, 574`): `2 / 1024 = 1 / 512 = 0.1953125% < 0.2%`. -/
theorem batching_reduction_1024_2 :
    (2 : ℝ) / 1024 = 1 / 512 ∧ (2 : ℝ) / 1024 < 2 / 1000 := by
  norm_num

/-- Repeated-squaring bracket at `2 ^ 14 = 16384`:
`12272702 / 10 ^ 21 ≤ (1022 / 1024) ^ 16384 ≤ 12274806 / 10 ^ 21`. -/
private lemma pow_16384_tight_bracket :
    (12272702 : ℝ) / 10 ^ 21 ≤ ((1022 : ℝ) / 1024) ^ 16384 ∧
      ((1022 : ℝ) / 1024) ^ 16384 ≤ (12274806 : ℝ) / 10 ^ 21 := by
  have h1 : (99609756 : ℝ) / 10 ^ 8 ≤ ((1022 : ℝ) / 1024) ^ 2 ∧
      ((1022 : ℝ) / 1024) ^ 2 ≤ (99609757 : ℝ) / 10 ^ 8 := by norm_num
  have h2 : (99221034 : ℝ) / 10 ^ 8 ≤ (((1022 : ℝ) / 1024) ^ 2) ^ 2 ∧
      (((1022 : ℝ) / 1024) ^ 2) ^ 2 ≤ (99221037 : ℝ) / 10 ^ 8 :=
    sq_bracket (by norm_num) h1.1 h1.2 (by norm_num) (by norm_num)
  have h3 : (98448135 : ℝ) / 10 ^ 8 ≤ ((((1022 : ℝ) / 1024) ^ 2) ^ 2) ^ 2 ∧
      ((((1022 : ℝ) / 1024) ^ 2) ^ 2) ^ 2 ≤ (98448142 : ℝ) / 10 ^ 8 :=
    sq_bracket (by norm_num) h2.1 h2.2 (by norm_num) (by norm_num)
  have h4 : (96920352 : ℝ) / 10 ^ 8 ≤ (((((1022 : ℝ) / 1024) ^ 2) ^ 2) ^ 2) ^ 2 ∧
      (((((1022 : ℝ) / 1024) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (96920367 : ℝ) / 10 ^ 8 :=
    sq_bracket (by norm_num) h3.1 h3.2 (by norm_num) (by norm_num)
  have h4' : (96920352 : ℝ) / 10 ^ 8 ≤ ((1022 : ℝ) / 1024) ^ 16 ∧
      ((1022 : ℝ) / 1024) ^ 16 ≤ (96920367 : ℝ) / 10 ^ 8 := by
    have heq : (((((1022 : ℝ) / 1024) ^ 2) ^ 2) ^ 2) ^ 2 = ((1022 : ℝ) / 1024) ^ 16 := by
      simp only [← pow_mul]
    rwa [heq] at h4
  have h5 : (93935546 : ℝ) / 10 ^ 8 ≤ (((1022 : ℝ) / 1024) ^ 16) ^ 2 ∧
      (((1022 : ℝ) / 1024) ^ 16) ^ 2 ≤ (93935576 : ℝ) / 10 ^ 8 :=
    sq_bracket (by norm_num) h4'.1 h4'.2 (by norm_num) (by norm_num)
  have h6 : (88238868 : ℝ) / 10 ^ 8 ≤ ((((1022 : ℝ) / 1024) ^ 16) ^ 2) ^ 2 ∧
      ((((1022 : ℝ) / 1024) ^ 16) ^ 2) ^ 2 ≤ (88238925 : ℝ) / 10 ^ 8 :=
    sq_bracket (by norm_num) h5.1 h5.2 (by norm_num) (by norm_num)
  have h7 : (77860978 : ℝ) / 10 ^ 8 ≤ (((((1022 : ℝ) / 1024) ^ 16) ^ 2) ^ 2) ^ 2 ∧
      (((((1022 : ℝ) / 1024) ^ 16) ^ 2) ^ 2) ^ 2 ≤ (77861079 : ℝ) / 10 ^ 8 :=
    sq_bracket (by norm_num) h6.1 h6.2 (by norm_num) (by norm_num)
  have h8 : (60623318 : ℝ) / 10 ^ 8 ≤ ((((((1022 : ℝ) / 1024) ^ 16) ^ 2) ^ 2) ^ 2) ^ 2 ∧
      ((((((1022 : ℝ) / 1024) ^ 16) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (60623477 : ℝ) / 10 ^ 8 :=
    sq_bracket (by norm_num) h7.1 h7.2 (by norm_num) (by norm_num)
  have h8' : (60623318 : ℝ) / 10 ^ 8 ≤ ((1022 : ℝ) / 1024) ^ 256 ∧
      ((1022 : ℝ) / 1024) ^ 256 ≤ (60623477 : ℝ) / 10 ^ 8 := by
    have heq : ((((((1022 : ℝ) / 1024) ^ 16) ^ 2) ^ 2) ^ 2) ^ 2 = ((1022 : ℝ) / 1024) ^ 256 := by
      simp only [← pow_mul]
    rwa [heq] at h8
  have h9 : (36751866 : ℝ) / 10 ^ 8 ≤ (((1022 : ℝ) / 1024) ^ 256) ^ 2 ∧
      (((1022 : ℝ) / 1024) ^ 256) ^ 2 ≤ (36752060 : ℝ) / 10 ^ 8 :=
    sq_bracket (by norm_num) h8'.1 h8'.2 (by norm_num) (by norm_num)
  have h10 : (13506996 : ℝ) / 10 ^ 8 ≤ ((((1022 : ℝ) / 1024) ^ 256) ^ 2) ^ 2 ∧
      ((((1022 : ℝ) / 1024) ^ 256) ^ 2) ^ 2 ≤ (13507140 : ℝ) / 10 ^ 8 :=
    sq_bracket (by norm_num) h9.1 h9.2 (by norm_num) (by norm_num)
  have h11 : (18243894 : ℝ) / 10 ^ 9 ≤ (((((1022 : ℝ) / 1024) ^ 256) ^ 2) ^ 2) ^ 2 ∧
      (((((1022 : ℝ) / 1024) ^ 256) ^ 2) ^ 2) ^ 2 ≤ (18244284 : ℝ) / 10 ^ 9 :=
    sq_bracket (by norm_num) h10.1 h10.2 (by norm_num) (by norm_num)
  have h12 : (33283966 : ℝ) / 10 ^ 11 ≤ ((((((1022 : ℝ) / 1024) ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 ∧
      ((((((1022 : ℝ) / 1024) ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (33285390 : ℝ) / 10 ^ 11 :=
    sq_bracket (by norm_num) h11.1 h11.2 (by norm_num) (by norm_num)
  have h12' : (33283966 : ℝ) / 10 ^ 11 ≤ ((1022 : ℝ) / 1024) ^ 4096 ∧
      ((1022 : ℝ) / 1024) ^ 4096 ≤ (33285390 : ℝ) / 10 ^ 11 := by
    have heq :
        ((((((1022 : ℝ) / 1024) ^ 256) ^ 2) ^ 2) ^ 2) ^ 2 = ((1022 : ℝ) / 1024) ^ 4096 := by
      simp only [← pow_mul]
    rwa [heq] at h12
  have h13 : (11078223 : ℝ) / 10 ^ 14 ≤ (((1022 : ℝ) / 1024) ^ 4096) ^ 2 ∧
      (((1022 : ℝ) / 1024) ^ 4096) ^ 2 ≤ (11079172 : ℝ) / 10 ^ 14 :=
    sq_bracket (by norm_num) h12'.1 h12'.2 (by norm_num) (by norm_num)
  have h14 : (12272702 : ℝ) / 10 ^ 21 ≤ ((((1022 : ℝ) / 1024) ^ 4096) ^ 2) ^ 2 ∧
      ((((1022 : ℝ) / 1024) ^ 4096) ^ 2) ^ 2 ≤ (12274806 : ℝ) / 10 ^ 21 :=
    sq_bracket (by norm_num) h13.1 h13.2 (by norm_num) (by norm_num)
  have heq : ((((1022 : ℝ) / 1024) ^ 4096) ^ 2) ^ 2 = ((1022 : ℝ) / 1024) ^ 16384 := by
    simp only [← pow_mul]
  rwa [heq] at h14

/-- **Section 4.4 Half-Model Bound (`main.tex:574`)**: With `d = 1022` and `m = 2`, stealing half
of the 32,768 parameters (`k = 16384`) has optimal multi-round probability strictly between
`1.22 × 10⁻¹⁴` and `1.23 × 10⁻¹⁴` (reported as `1.23 × 10⁻¹⁴`). -/
theorem silverPlatter_16384_bounds :
    (122 : ℝ) / 10 ^ 16 < ((1022 : ℝ) / 1024) ^ 16384 ∧
      ((1022 : ℝ) / 1024) ^ 16384 < (123 : ℝ) / 10 ^ 16 := by
  have h := pow_16384_tight_bracket
  have hlo : (122 : ℝ) / 10 ^ 16 < (12272702 : ℝ) / 10 ^ 21 := by norm_num
  have hhi : (12274806 : ℝ) / 10 ^ 21 < (123 : ℝ) / 10 ^ 16 := by norm_num
  exact ⟨lt_of_lt_of_le hlo h.1, lt_of_le_of_lt h.2 hhi⟩

/-- **Abstract & Section 4.4 Full-Model Bound (`main.tex:80, 574`)**: With `d = 1022` and `m = 2`,
stealing all `k = 32768` parameters has optimal multi-round probability strictly between
`1.50 × 10⁻²⁸` and `1.51 × 10⁻²⁸` (reported as `1.51 × 10⁻²⁸`). -/
theorem silverPlatter_32768_bounds :
    (150 : ℝ) / 10 ^ 30 < ((1022 : ℝ) / 1024) ^ 32768 ∧
      ((1022 : ℝ) / 1024) ^ 32768 < (151 : ℝ) / 10 ^ 30 := by
  have h14 := pow_16384_tight_bracket
  have h15 : (15061921 : ℝ) / 10 ^ 35 ≤ (((1022 : ℝ) / 1024) ^ 16384) ^ 2 ∧
      (((1022 : ℝ) / 1024) ^ 16384) ^ 2 ≤ (15067087 : ℝ) / 10 ^ 35 :=
    sq_bracket (by norm_num) h14.1 h14.2 (by norm_num) (by norm_num)
  have heq : (((1022 : ℝ) / 1024) ^ 16384) ^ 2 = ((1022 : ℝ) / 1024) ^ 32768 := by
    simp only [← pow_mul]
  rw [heq] at h15
  have hlo : (150 : ℝ) / 10 ^ 30 < (15061921 : ℝ) / 10 ^ 35 := by norm_num
  have hhi : (15067087 : ℝ) / 10 ^ 35 < (151 : ℝ) / 10 ^ 30 := by norm_num
  exact ⟨lt_of_lt_of_le hlo h15.1, lt_of_le_of_lt h15.2 hhi⟩

/-! ### Exact Single-Round Evaluations for Table 1 (`tab:probs`, `main.tex:541-565`) -/

/-- Closed-form formula for `n.choose 4` in `ℝ` to evaluate the `m = 4` rows of Table 1 without
large binomial expansions. -/
private lemma nat_choose_four_real (n : ℕ) (hn : 4 ≤ n) :
    (n.choose 4 : ℝ) = (n : ℝ) * (n - 1) * (n - 2) * (n - 3) / 24 := by
  have h4 : n.choose 4 * 24 = n * (n - 1) * (n - 2) * (n - 3) := by
    have hdesc : n.descFactorial 4 = n * (n - 1) * (n - 2) * (n - 3) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    have hfac : Nat.factorial 4 = 24 := by decide
    rw [← hdesc, ← hfac, mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  have hcast : (n.choose 4 : ℝ) * 24 = (n : ℝ) * (n - 1) * (n - 2) * (n - 3) := by
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
    have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      simpa using Nat.cast_sub (R := ℝ) (show 2 ≤ n by omega)
    have h3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      simpa using Nat.cast_sub (R := ℝ) (show 3 ≤ n by omega)
    have hr : ((n.choose 4 * 24 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) * (n - 3) : ℕ) : ℝ) := by
      exact_mod_cast h4
    push_cast at hr
    rw [h1, h2, h3] at hr
    exact hr
  linarith

/-- Exact single-round probability for Table 1 (`m = 4`, `k = 10`, `N = 1024`):
`C(1014, 4) / C(1024, 4) = 3980843841 / 4140457216 ≈ 0.96145`. -/
theorem table1_m4_k10_exact :
    oneRoundSuccessProb 1020 4 10 = 3980843841 / 4140457216 := by
  rw [← choose_sub_div_choose_eq (by omega)]
  have hnum := nat_choose_four_real 1014 (by omega)
  have hden := nat_choose_four_real 1024 (by omega)
  have hsub : 1020 + 4 - 10 = 1014 := by omega
  have hadd : 1020 + 4 = 1024 := by omega
  rw [hsub, hadd, hnum, hden]
  norm_num

/-- Exact single-round probability for Table 1 (`m = 4`, `k = 128`, `N = 1024`):
`C(896, 4) / C(1024, 4) = 119086015 / 203326024 ≈ 0.58569`. -/
theorem table1_m4_k128_exact :
    oneRoundSuccessProb 1020 4 128 = 119086015 / 203326024 := by
  rw [← choose_sub_div_choose_eq (by omega)]
  have hnum := nat_choose_four_real 896 (by omega)
  have hden := nat_choose_four_real 1024 (by omega)
  have hsub : 1020 + 4 - 128 = 896 := by omega
  have hadd : 1020 + 4 = 1024 := by omega
  rw [hsub, hadd, hnum, hden]
  norm_num

/-- Exact single-round probability for Table 1 (`m = 4`, `k = 256`, `N = 1024`):
`C(768, 4) / C(1024, 4) = 224727165 / 711641084 ≈ 0.31579`. -/
theorem table1_m4_k256_exact :
    oneRoundSuccessProb 1020 4 256 = 224727165 / 711641084 := by
  rw [← choose_sub_div_choose_eq (by omega)]
  have hnum := nat_choose_four_real 768 (by omega)
  have hden := nat_choose_four_real 1024 (by omega)
  have hsub : 1020 + 4 - 256 = 768 := by omega
  have hadd : 1020 + 4 = 1024 := by omega
  rw [hsub, hadd, hnum, hden]
  norm_num

/-- Exact single-round probability for Table 1 (`m = 4`, `k = 512`, `N = 1024`):
`C(512, 4) / C(1024, 4) = 43265 / 696322 ≈ 0.062134`. -/
theorem table1_m4_k512_exact :
    oneRoundSuccessProb 1020 4 512 = 43265 / 696322 := by
  rw [← choose_sub_div_choose_eq (by omega)]
  have hnum := nat_choose_four_real 512 (by omega)
  have hden := nat_choose_four_real 1024 (by omega)
  have hsub : 1020 + 4 - 512 = 512 := by omega
  have hadd : 1020 + 4 = 1024 := by omega
  rw [hsub, hadd, hnum, hden]
  norm_num

/-- **Verified Discrepancy for Table 1 (`tab:probs`, `main.tex:552`)**: Under the exact single-round
without-replacement model (`N = 1024`, `m = 4`, `k = 512`), the undetected success probability is
`43265 / 696322 > 0.0621` (nearly double the value `0.0311` printed in Table 1). -/
theorem table1_m4_k512_discrepancy :
    (621 : ℝ) / 10000 < oneRoundSuccessProb 1020 4 512 ∧
      oneRoundSuccessProb 1020 4 512 ≠ 311 / 10000 := by
  rw [table1_m4_k512_exact]
  norm_num

end Papers.arxiv_2504_18974
