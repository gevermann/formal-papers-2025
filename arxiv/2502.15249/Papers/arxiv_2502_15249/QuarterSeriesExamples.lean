module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Three-parameter
   generalizations of formulas due to Guillera", arXiv:2502.15249,
   https://arxiv.org/abs/2502.15249, DOI: https://doi.org/10.1007/s11139-026-01417-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15249.MainTheorem
public import Papers.arxiv_2502_15249.SeedEvaluations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Quarter-Convergence Series Examples via Theorem 1

This module derives Guillera's 2006 `1 / π²` identity and all eight `-1 / 4` convergence-rate
examples in Section 3 of Campbell (`arXiv:2502.15249`) from `hasSum_thm1Term`, `f_b_succ`,
`f_b_sub_one`, `f_shift_a_b_n`, and the seed evaluations in `SeedEvaluations`.

## Main declarations

* `Papers.arxiv_2502_15249.guillera_2006_pi_sq`
* `Papers.arxiv_2502_15249.example1_chuZhang`
* `Papers.arxiv_2502_15249.example2_campbellLevrie`
* `Papers.arxiv_2502_15249.example3`
* `Papers.arxiv_2502_15249.example4`
* `Papers.arxiv_2502_15249.example5_motivating`
* `Papers.arxiv_2502_15249.example6`
* `Papers.arxiv_2502_15249.example7_termwise`, `Papers.arxiv_2502_15249.example7`
* `Papers.arxiv_2502_15249.example8`

## Source correspondence

* `main.tex` (`arXiv:2502.15249`):
  - Section 1 (`L140-148`) and Section 3 (`L457-487`):
    `guillera_2006_pi_sq`.
  - Section 2 (`L207-214`) and Section 3 Example 1 (`L490-493`):
    `example1_chuZhang`.
  - Section 2 (`L373-381`) and Section 3 Example 2 (`L495-499`):
    `example2_campbellLevrie`.
  - Section 3 Example 3 (`L501-513`): `example3`.
  - Section 3 Example 4 (`L515-527`): `example4`.
  - Section 1 (`L154-161`) and Section 3 Example 5 (`L529-532`):
    `example5_motivating`.
  - Section 3 Example 6 (`L534-546`): `example6`.
  - Section 3 Example 7 (`L548-560`): `example7_termwise`, `example7`.
  - Section 3 Example 8 (`L562-573`): `example8`.

## Formalization Notes

* In Section 3 Example 7 (`main.tex:548-560`), the stated parameter triple `(-1/2, -3, 3/2)`
  has `F (-1/2) (-3) (3/2) 0 = 0`, so `f (-1/2) (-3) (3/2) = f (-1/2) (-2) (3/2)`, while
  `(-1/2, -2, 3/2)` matches the displayed `1 / π²` series termwise via `thm1Term`
  (`example7_termwise`, `example7`).
-/

public section

namespace Papers.arxiv_2502_15249

/-! ### Shared Reindexing and Algebraic Helpers -/

private lemma quarter_series_of_thm1 {a b n : ℝ} (ha : a < (2 * n + 1) / 4)
    (hGab : Real.Gamma (a + b) ≠ 0) (hGna : Real.Gamma (1 + n - a) ≠ 0)
    (g : ℕ → ℝ) (s : ℕ) (c target : ℝ) (hc : c ≠ 0)
    (hmatch : ∀ j : ℕ, thm1Term a b n j = c * g (j + s))
    (hsum : f a b n / c + ∑ k ∈ Finset.range s, g k = target) :
    target = ∑' k : ℕ, g k := by
  have hs : HasSum (thm1Term a b n) (f a b n) := hasSum_thm1Term ha hGab hGna
  have hs_shift : HasSum (fun j : ℕ ↦ g (j + s)) (f a b n / c) := by
    have hmul : HasSum (fun j : ℕ ↦ c⁻¹ * thm1Term a b n j) (c⁻¹ * f a b n) :=
      hs.mul_left c⁻¹
    have hfun : (fun j : ℕ ↦ c⁻¹ * thm1Term a b n j) = fun j : ℕ ↦ g (j + s) := by
      ext j
      rw [hmatch j, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [hfun, inv_mul_eq_div] at hmul
    exact hmul
  have hfull : HasSum g target := by
    rw [← hsum]
    exact (hasSum_nat_add_iff s).mp hs_shift
  exact hfull.tsum_eq.symm

private lemma match_five_one_four_alg
    (w P D₁ D_mid D_b D₂ r Q_lhs Q_rhs B_num m_D2 K_rcal c s_pow kP kD1 kD2 : ℝ)
    (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0) (hr : r ≠ 0)
    (hkD1 : kD1 ≠ 0) (hkD2 : kD2 ≠ 0) (hmD2 : m_D2 ≠ 0)
    (hD_eq : D_mid * D_b = m_D2 * D₂)
    (hQ : kD1 * kD2 ^ 4 * (B_num ^ 4 * K_rcal) * Q_lhs =
      m_D2 ^ 4 * (c * s_pow * kP ^ 5) * Q_rhs) :
    w * (P ^ 5 / (D₁ * D_mid ^ 4)) * (B_num ^ 4 / D_b ^ 4) * (K_rcal / r * Q_lhs) =
      c * ((s_pow * w) * ((kP * P) ^ 5 / ((kD1 * r * D₁) * (kD2 * D₂) ^ 4)) * Q_rhs) := by
  have hD_mid_b : D_mid ^ 4 * D_b ^ 4 = m_D2 ^ 4 * D₂ ^ 4 := by
    rw [← mul_pow, hD_eq, mul_pow]
  have hD_mb_ne : D_mid ^ 4 * D_b ^ 4 ≠ 0 := by
    rw [hD_mid_b]
    exact mul_ne_zero (pow_ne_zero 4 hmD2) (pow_ne_zero 4 hD₂)
  have hD_mid_ne : D_mid ≠ 0 := by
    intro h0; apply hD_mb_ne; rw [h0, zero_pow (by decide : 4 ≠ 0), zero_mul]
  have hD_b_ne : D_b ≠ 0 := by
    intro h0; apply hD_mb_ne; rw [h0, zero_pow (by decide : 4 ≠ 0), mul_zero]
  field_simp
  calc w * P ^ 5 * B_num ^ 4 * K_rcal * Q_lhs * kD1 * kD2 ^ 4 * D₂ ^ 4
      = w * P ^ 5 * D₂ ^ 4 * (kD1 * kD2 ^ 4 * (B_num ^ 4 * K_rcal) * Q_lhs) := by ring
    _ = w * P ^ 5 * D₂ ^ 4 * (m_D2 ^ 4 * (c * s_pow * kP ^ 5) * Q_rhs) := by rw [hQ]
    _ = w * P ^ 5 * (m_D2 ^ 4 * D₂ ^ 4) * c * s_pow * kP ^ 5 * Q_rhs := by ring
    _ = w * P ^ 5 * (D_mid ^ 4 * D_b ^ 4) * c * s_pow * kP ^ 5 * Q_rhs := by rw [← hD_mid_b]
    _ = w * P ^ 5 * D_mid ^ 4 * D_b ^ 4 * c * s_pow * kP ^ 5 * Q_rhs := by ring

private lemma match_five_four_one_alg
    (w P D₁ D_mid D_b D₂ r Q_lhs Q_rhs B_num m_D2 K_rcal c s_pow kP kD1 kD2 : ℝ)
    (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0) (hr : r ≠ 0)
    (hkD1 : kD1 ≠ 0) (hkD2 : kD2 ≠ 0) (hmD2 : m_D2 ≠ 0)
    (hD_eq : D_mid * D_b = m_D2 * D₂)
    (hQ : kD1 * kD2 ^ 4 * (B_num ^ 4 * K_rcal) * Q_lhs =
      m_D2 ^ 4 * (c * s_pow * kP ^ 5) * Q_rhs) :
    w * (P ^ 5 / (D₁ * D_mid ^ 4)) * (B_num ^ 4 / D_b ^ 4) * (K_rcal / r * Q_lhs) =
      c * ((s_pow * w) * ((kP * P) ^ 5 / ((kD2 * D₂) ^ 4 * (kD1 * r * D₁))) * Q_rhs) := by
  rw [mul_comm ((kD2 * D₂) ^ 4) (kD1 * r * D₁)]
  exact match_five_one_four_alg w P D₁ D_mid D_b D₂ r Q_lhs Q_rhs B_num m_D2 K_rcal
    c s_pow kP kD1 kD2 hD₁ hD₂ hr hkD1 hkD2 hmD2 hD_eq hQ

/-! ### Pochhammer Shift and Evaluation Helpers -/

private lemma gamma_neg_half_sub_ne_zero (k : ℕ) : Real.Gamma (-1 / 2 - (k : ℝ)) ≠ 0 := by
  refine Real.Gamma_ne_zero fun m hm ↦ ?_
  have heq : (1 : ℤ) + 2 * (k : ℤ) = 2 * (m : ℤ) := by
    exact_mod_cast (by linarith : (1 : ℝ) + 2 * (k : ℝ) = 2 * (m : ℝ))
  omega

private lemma pochhammer_add_two_left (a x : ℝ) :
    pochhammer a (x + 2) = a * (a + 1) * pochhammer (a + 2) x := by
  rw [show x + 2 = (x + 1) + 1 by ring, pochhammer_add_one_left,
    pochhammer_add_one_left, add_assoc, one_add_one_eq_two, mul_assoc]

private lemma pochhammer_add_three_left (a x : ℝ) :
    pochhammer a (x + 3) = a * (a + 1) * (a + 2) * pochhammer (a + 3) x := by
  rw [show x + 3 = (x + 1) + 2 by ring, pochhammer_add_two_left,
    pochhammer_add_one_left, show a + 2 + 1 = a + 3 by ring]
  ring

private lemma pochhammer_add_four_left (a x : ℝ) :
    pochhammer a (x + 4) = a * (a + 1) * (a + 2) * (a + 3) * pochhammer (a + 4) x := by
  rw [show x + 4 = (x + 1) + 3 by ring, pochhammer_add_three_left,
    pochhammer_add_one_left, show a + 3 + 1 = a + 4 by ring]
  ring

private lemma pochhammer_add_five_left (a x : ℝ) :
    pochhammer a (x + 5) =
      a * (a + 1) * (a + 2) * (a + 3) * (a + 4) * pochhammer (a + 5) x := by
  rw [show x + 5 = (x + 1) + 4 by ring, pochhammer_add_four_left,
    pochhammer_add_one_left, show a + 4 + 1 = a + 5 by ring]
  ring

private lemma pochhammer_sub_one_eq {a x : ℝ} (hax : a + (x - 1) ≠ 0) :
    pochhammer a (x - 1) = pochhammer a x / (a + (x - 1)) := by
  have h := pochhammer_add_one_right a (x - 1) hax
  rw [sub_add_cancel] at h
  exact eq_div_of_mul_eq hax (by rw [mul_comm, h])

private lemma pochhammer_neg_two {a : ℝ} (ha : Real.Gamma a ≠ 0) (ha2 : a - 2 ≠ 0) :
    pochhammer a (-2) = ((a - 1) * (a - 2))⁻¹ := by
  have hax : a + ((-1 : ℝ) - 1) ≠ 0 := by rw [show a + ((-1 : ℝ) - 1) = a - 2 by ring]; exact ha2
  rw [show (-2 : ℝ) = (-1 : ℝ) - 1 by norm_num, pochhammer_sub_one_eq hax,
    pochhammer_neg_one ha, show a + ((-1 : ℝ) - 1) = a - 2 by ring, div_eq_mul_inv, ← mul_inv]

private lemma pochhammer_neg_three {a : ℝ} (ha : Real.Gamma a ≠ 0)
    (ha2 : a - 2 ≠ 0) (ha3 : a - 3 ≠ 0) :
    pochhammer a (-3) = ((a - 1) * (a - 2) * (a - 3))⁻¹ := by
  have hax : a + ((-2 : ℝ) - 1) ≠ 0 := by rw [show a + ((-2 : ℝ) - 1) = a - 3 by ring]; exact ha3
  rw [show (-3 : ℝ) = (-2 : ℝ) - 1 by norm_num, pochhammer_sub_one_eq hax,
    pochhammer_neg_two ha ha2, show a + ((-2 : ℝ) - 1) = a - 3 by ring, div_eq_mul_inv, ← mul_inv]

private lemma pochhammer_neg_four {a : ℝ} (ha : Real.Gamma a ≠ 0)
    (ha2 : a - 2 ≠ 0) (ha3 : a - 3 ≠ 0) (ha4 : a - 4 ≠ 0) :
    pochhammer a (-4) = ((a - 1) * (a - 2) * (a - 3) * (a - 4))⁻¹ := by
  have hax : a + ((-3 : ℝ) - 1) ≠ 0 := by rw [show a + ((-3 : ℝ) - 1) = a - 4 by ring]; exact ha4
  rw [show (-4 : ℝ) = (-3 : ℝ) - 1 by norm_num, pochhammer_sub_one_eq hax,
    pochhammer_neg_three ha ha2 ha3, show a + ((-3 : ℝ) - 1) = a - 4 by ring,
    div_eq_mul_inv, ← mul_inv]

private lemma pochhammer_at_zero {a : ℝ} (ha : 0 < a) : pochhammer a 0 = 1 :=
  pochhammer_zero_of_ne_zero (Real.Gamma_pos_of_pos ha).ne'

private lemma pochhammer_at_one {a : ℝ} (ha : 0 < a) : pochhammer a 1 = a :=
  pochhammer_one ha.ne' (Real.Gamma_pos_of_pos ha).ne'

private lemma pochhammer_at_two {a : ℝ} (ha : 0 < a) : pochhammer a 2 = a * (a + 1) := by
  rw [show (2 : ℝ) = 0 + 2 by norm_num, pochhammer_add_two_left, pochhammer_at_zero (by linarith)]
  ring

private lemma pochhammer_at_three {a : ℝ} (ha : 0 < a) :
    pochhammer a 3 = a * (a + 1) * (a + 2) := by
  rw [show (3 : ℝ) = 0 + 3 by norm_num, pochhammer_add_three_left,
    pochhammer_at_zero (by linarith)]
  ring

private lemma pochhammer_nat_sub_ne_zero {a s : ℝ} (ha : 0 < a) (hs : s < a) (j : ℕ) :
    pochhammer a ((j : ℝ) - s) ≠ 0 := by
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  exact (pochhammer_pos ha (by linarith)).ne'

private lemma pochhammer_nat_add_pos {c : ℝ} (hc : 0 < c) (j : ℕ) : 0 < (j : ℝ) + c := by
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith

private lemma pochhammer_sub_one_add_ne_zero {c : ℝ} (hc : 1 < c) (j : ℕ) :
    c + ((j : ℝ) - 1) ≠ 0 := by
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith

private lemma pochhammer_split_tail {c : ℝ} (hc : 1 < c) (j : ℕ) :
    pochhammer c (j : ℝ) = ((j : ℝ) + (c - 1)) * pochhammer c ((j : ℝ) - 1) := by
  conv_lhs => rw [show (j : ℝ) = ((j : ℝ) - 1) + 1 by ring]
  rw [pochhammer_add_one_right c ((j : ℝ) - 1) (pochhammer_sub_one_add_ne_zero hc j)]
  ring

private lemma gamma_pos_ne {a : ℝ} (ha : 0 < a) : Real.Gamma a ≠ 0 :=
  (Real.Gamma_pos_of_pos ha).ne'

private lemma gamma_neg_half_sub_of_eq {x : ℝ} (k : ℕ) (hx : x = -1 / 2 - (k : ℝ)) :
    Real.Gamma x ≠ 0 :=
  hx ▸ gamma_neg_half_sub_ne_zero k

private lemma hypergeomBracket_five_one_four_zero {a d₁ d₂ : ℝ}
    (ha : 0 < a) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    hypergeomBracket [a, a, a, a, a] [d₁, d₂, d₂, d₂, d₂] 0 = 1 := by
  rw [hypergeomBracket_five_one_four, pochhammer_at_zero ha, pochhammer_at_zero hd₁,
    pochhammer_at_zero hd₂]
  norm_num

private lemma hypergeomBracket_five_one_four_one {a d₁ d₂ : ℝ}
    (ha : 0 < a) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    hypergeomBracket [a, a, a, a, a] [d₁, d₂, d₂, d₂, d₂] 1 = a ^ 5 / (d₁ * d₂ ^ 4) := by
  rw [hypergeomBracket_five_one_four, pochhammer_at_one ha, pochhammer_at_one hd₁,
    pochhammer_at_one hd₂]

private lemma F_zero_eq_zero_of_pole {a b n : ℝ} (h : 1 + n - a + b = 0) :
    F a b n 0 = 0 := by
  rw [F_eq, Nat.cast_zero, zero_add, pochhammer_def (1 + n - a) b, h, Real.Gamma_zero,
    zero_div, zero_pow (by decide : 4 ≠ 0), div_zero, zero_mul]

private lemma F_at_zero_half (b n : ℝ) :
    F (1 / 2) b n 0 = pochhammer (1 / 2) b ^ 4 / pochhammer (1 / 2 + n) b ^ 4 * (n + 2 * b) := by
  rw [F_eq, Nat.cast_zero, zero_add, mul_zero, add_zero,
    show (1 : ℝ) + n - 1 / 2 = 1 / 2 + n by ring]

/-! ### Shifted Seed Evaluations -/

private lemma f_half_one_three_halves : f (1 / 2) 1 (3 / 2) = 13 / 2 - 64 / Real.pi ^ 2 := by
  rw [show f (1 / 2) 1 (3 / 2) = f (1 / 2) (0 + 1) (3 / 2) by norm_num, f_b_succ (by norm_num),
    f_half_zero_three_halves, F_at_zero_half, pochhammer_at_zero (by norm_num),
    pochhammer_at_zero (by norm_num)]
  norm_num; ring

private lemma f_half_one_five_halves :
    f (1 / 2) 1 (5 / 2) = 131072 / (243 * Real.pi ^ 2) - 2951 / 54 := by
  rw [show f (1 / 2) 1 (5 / 2) = f (1 / 2) (0 + 1) (5 / 2) by norm_num, f_b_succ (by norm_num),
    f_half_zero_five_halves, F_at_zero_half, pochhammer_at_zero (by norm_num),
    pochhammer_at_zero (by norm_num)]
  norm_num; ring

private lemma f_half_two_five_halves :
    f (1 / 2) 2 (5 / 2) = 131072 / (243 * Real.pi ^ 2) - 47219 / 864 := by
  rw [show f (1 / 2) 2 (5 / 2) = f (1 / 2) (1 + 1) (5 / 2) by norm_num, f_b_succ (by norm_num),
    f_half_one_five_halves, F_at_zero_half, pochhammer_at_one (by norm_num),
    pochhammer_at_one (by norm_num)]
  norm_num; ring

private lemma f_half_three_five_halves :
    f (1 / 2) 3 (5 / 2) = 131072 / (243 * Real.pi ^ 2) - 193409375 / 3538944 := by
  rw [show f (1 / 2) 3 (5 / 2) = f (1 / 2) (2 + 1) (5 / 2) by norm_num, f_b_succ (by norm_num),
    f_half_two_five_halves, F_at_zero_half, pochhammer_at_two (by norm_num),
    pochhammer_at_two (by norm_num)]
  norm_num; ring

private lemma f_half_four_five_halves :
    f (1 / 2) 4 (5 / 2) = 131072 / (243 * Real.pi ^ 2) - 3094550459 / 56623104 := by
  rw [show f (1 / 2) 4 (5 / 2) = f (1 / 2) (3 + 1) (5 / 2) by norm_num, f_b_succ (by norm_num),
    f_half_three_five_halves, F_at_zero_half, pochhammer_at_three (by norm_num),
    pochhammer_at_three (by norm_num)]
  norm_num; ring

private lemma f_half_neg_one_eleven_halves :
    f (1 / 2) (-1) (11 / 2) =
      11627233280 / 250047 - 562949953421312 / (4962182715 * Real.pi ^ 2) := by
  rw [show f (1 / 2) (-1) (11 / 2) = f (1 / 2) (0 - 1) (11 / 2) by norm_num,
    f_b_sub_one (by norm_num), zero_sub, f_half_zero_eleven_halves, F_at_zero_half,
    pochhammer_neg_one (gamma_pos_ne (by norm_num)),
    pochhammer_neg_one (gamma_pos_ne (by norm_num))]
  norm_num; ring

private lemma f_half_neg_one_nine_halves :
    f (1 / 2) (-1) (9 / 2) =
      1099511627776 / (52521875 * Real.pi ^ 2) + 348291072 / 42875 := by
  rw [show f (1 / 2) (-1) (9 / 2) = f (1 / 2) (0 - 1) (9 / 2) by norm_num,
    f_b_sub_one (by norm_num), zero_sub, f_half_zero_nine_halves, F_at_zero_half,
    pochhammer_neg_one (gamma_pos_ne (by norm_num)),
    pochhammer_neg_one (gamma_pos_ne (by norm_num))]
  norm_num; ring

private lemma f_half_neg_two_nine_halves :
    f (1 / 2) (-2) (9 / 2) =
      1099511627776 / (52521875 * Real.pi ^ 2) + 1753219072 / 42875 := by
  rw [show f (1 / 2) (-2) (9 / 2) = f (1 / 2) (-1 - 1) (9 / 2) by norm_num,
    f_b_sub_one (by norm_num), show (-1 : ℝ) - 1 = -2 by norm_num, f_half_neg_one_nine_halves,
    F_at_zero_half, pochhammer_neg_two (gamma_pos_ne (by norm_num)) (by norm_num),
    pochhammer_neg_two (gamma_pos_ne (by norm_num)) (by norm_num)]
  norm_num; ring

private lemma f_half_neg_three_nine_halves :
    f (1 / 2) (-3) (9 / 2) =
      1099511627776 / (52521875 * Real.pi ^ 2) + 134217728 / 214375 := by
  rw [show f (1 / 2) (-3) (9 / 2) = f (1 / 2) (-2 - 1) (9 / 2) by norm_num,
    f_b_sub_one (by norm_num), show (-2 : ℝ) - 1 = -3 by norm_num, f_half_neg_two_nine_halves,
    F_at_zero_half, pochhammer_neg_three (gamma_pos_ne (by norm_num)) (by norm_num) (by norm_num),
    pochhammer_neg_three (gamma_pos_ne (by norm_num)) (by norm_num) (by norm_num)]
  norm_num; ring

private lemma f_half_neg_four_nine_halves :
    f (1 / 2) (-4) (9 / 2) = 1099511627776 / (52521875 * Real.pi ^ 2) := by
  rw [show f (1 / 2) (-4) (9 / 2) = f (1 / 2) (-3 - 1) (9 / 2) by norm_num,
    f_b_sub_one (by norm_num), show (-3 : ℝ) - 1 = -4 by norm_num, f_half_neg_three_nine_halves,
    F_at_zero_half,
    pochhammer_neg_four (gamma_pos_ne (by norm_num)) (by norm_num) (by norm_num) (by norm_num),
    pochhammer_neg_four (gamma_pos_ne (by norm_num)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

private lemma f_half_neg_one_seven_halves :
    f (1 / 2) (-1) (7 / 2) = 288768 / 125 - 33554432 / (9375 * Real.pi ^ 2) := by
  rw [show f (1 / 2) (-1) (7 / 2) = f (1 / 2) (0 - 1) (7 / 2) by norm_num,
    f_b_sub_one (by norm_num), zero_sub, f_half_zero_seven_halves, F_at_zero_half,
    pochhammer_neg_one (gamma_pos_ne (by norm_num)),
    pochhammer_neg_one (gamma_pos_ne (by norm_num))]
  norm_num; ring

private lemma f_half_neg_two_seven_halves :
    f (1 / 2) (-2) (7 / 2) = 32768 / 125 - 33554432 / (9375 * Real.pi ^ 2) := by
  rw [show f (1 / 2) (-2) (7 / 2) = f (1 / 2) (-1 - 1) (7 / 2) by norm_num,
    f_b_sub_one (by norm_num), show (-1 : ℝ) - 1 = -2 by norm_num, f_half_neg_one_seven_halves,
    F_at_zero_half, pochhammer_neg_two (gamma_pos_ne (by norm_num)) (by norm_num),
    pochhammer_neg_two (gamma_pos_ne (by norm_num)) (by norm_num)]
  norm_num; ring

private lemma f_half_neg_three_seven_halves :
    f (1 / 2) (-3) (7 / 2) = -33554432 / (9375 * Real.pi ^ 2) := by
  rw [show f (1 / 2) (-3) (7 / 2) = f (1 / 2) (-2 - 1) (7 / 2) by norm_num,
    f_b_sub_one (by norm_num), show (-2 : ℝ) - 1 = -3 by norm_num, f_half_neg_two_seven_halves,
    F_at_zero_half, pochhammer_neg_three (gamma_pos_ne (by norm_num)) (by norm_num) (by norm_num),
    pochhammer_neg_three (gamma_pos_ne (by norm_num)) (by norm_num) (by norm_num)]
  norm_num; ring

private lemma f_half_neg_four_seven_halves :
    f (1 / 2) (-4) (7 / 2) = -33554432 / (9375 * Real.pi ^ 2) := by
  rw [show f (1 / 2) (-4) (7 / 2) = f (1 / 2) (-3 - 1) (7 / 2) by norm_num,
    f_b_sub_one (by norm_num), show (-3 : ℝ) - 1 = -4 by norm_num, f_half_neg_three_seven_halves,
    F_zero_eq_zero_of_pole (by norm_num), add_zero]

/-! ### Guillera (2006) and Examples 1–4 (`[1/2⁵ ; 1, d⁴]_k`) -/

private lemma pochhammer_half_add_one (j : ℕ) :
    pochhammer (1 / 2) (((j + 1 : ℕ) : ℝ)) =
      (3 / 4 : ℝ) * pochhammer (3 / 2 - 2 * (1 / 2) + 2) ((j : ℝ) - 1) := by
  rw [Nat.cast_succ, show (j : ℝ) + 1 = ((j : ℝ) - 1) + 2 by ring, pochhammer_add_two_left]
  norm_num

private lemma pochhammer_one_add_one_split (j : ℕ) :
    pochhammer 1 (((j + 1 : ℕ) : ℝ)) =
      (1 : ℝ) * ((j : ℝ) + 1) * pochhammer (3 / 2 - 2 * (1 / 2) + 3 / 2) ((j : ℝ) - 1) := by
  rw [Nat.cast_succ, pochhammer_add_one_left, show (1 : ℝ) + 1 = 2 by norm_num,
    pochhammer_split_tail (by norm_num), show (3 / 2 : ℝ) - 2 * (1 / 2) + 3 / 2 = 2 by norm_num]
  ring

private lemma pochhammer_shift_mul {a n b : ℝ} (c : ℝ) (hc : 1 < c) (hnc : n - a + 2 = c)
    (j : ℕ) :
    pochhammer (n - a + 2) ((j : ℝ) - 1) * pochhammer (n - a + (j : ℝ) + 1) b =
      pochhammer c ((j : ℝ) - 1 + b) := by
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hG : Real.Gamma (n - a + 2 + ((j : ℝ) - 1)) ≠ 0 := by
    rw [hnc, show c + ((j : ℝ) - 1) = (j : ℝ) + (c - 1) by ring]
    exact gamma_pos_ne (by linarith)
  rw [show n - a + (j : ℝ) + 1 = (n - a + 2) + ((j : ℝ) - 1) by ring,
    ← pochhammer_add _ _ _ hG, hnc]

private lemma rcal_pref_half_three_halves (j : ℕ) :
    (3 / 2 - 2 * (1 / 2) + 1) ^ 5 /
        ((2 * (3 / 2) - 4 * (1 / 2) + 1) * (2 * (3 / 2) - 4 * (1 / 2) + 2 * (j : ℝ) + 1) *
          (3 / 2 - 1 / 2 + 1) ^ 4) = (243 / 2048 : ℝ) / ((j : ℝ) + 1) := by
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [show 2 * (3 / 2 : ℝ) - 4 * (1 / 2) + 2 * (j : ℝ) + 1 = 2 * ((j : ℝ) + 1) by ring]
  field_simp; ring

private lemma rcal_pref_neg_half {n d_j K : ℝ} (hn : 0 < n + 3 / 2) (hd : n + 3 / 2 = d_j)
    (hK : (n + 2) ^ 5 / (2 * (2 * n + 3) * (n + 3 / 2) ^ 4) = K) (j : ℕ) :
    (n - 2 * (-1 / 2) + 1) ^ 5 /
        ((2 * n - 4 * (-1 / 2) + 1) *
          (2 * n - 4 * (-1 / 2) + 2 * (j : ℝ) + 1) * (n - (-1 / 2) + 1) ^ 4) =
      K / ((j : ℝ) + d_j) := by
  have hj : (j : ℝ) + d_j ≠ 0 := by rw [← hd]; positivity
  have hn3 : (2 : ℝ) * n + 3 ≠ 0 := by linarith
  have hn32 : n + 3 / 2 ≠ 0 := hn.ne'
  rw [← hd, ← hK, show n - 2 * (-1 / 2) + 1 = n + 2 by ring,
    show 2 * n - 4 * (-1 / 2) + 1 = 2 * n + 3 by ring,
    show 2 * n - 4 * (-1 / 2) + 2 * (j : ℝ) + 1 = 2 * ((j : ℝ) + (n + 3 / 2)) by ring,
    show n - (-1 / 2) + 1 = n + 3 / 2 by ring]
  field_simp

/-- Guillera's 2006 `1 / π²` series (`main.tex:140-148`, derived at
`main.tex:457-487` from `(a, b, n) = (1 / 2, 0, 3 / 2)` via `k = j + 1`). -/
theorem guillera_2006_pi_sq :
    (8 : ℝ) / Real.pi ^ 2 =
      ∑' k : ℕ, (-1 / 4 : ℝ) ^ k *
        hypergeomBracket [1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2] [1, 1, 1, 1, 1] (k : ℝ) *
        (20 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 1) := by
  refine quarter_series_of_thm1 (a := 1 / 2) (b := 0) (n := 3 / 2) (by norm_num)
    (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num)) _ 1 (-8) _ (by norm_num)
    (fun j ↦ ?_) ?_
  · rw [thm1Term_eq, Rcal_def, hypergeomBracket_five_five]
    have hD2 : pochhammer 1 (((j + 1 : ℕ) : ℝ)) =
        (2 : ℝ) * pochhammer (3 / 2 - 1 / 2 + 2) ((j : ℝ) - 1) := by
      rw [Nat.cast_succ, show (j : ℝ) + 1 = ((j : ℝ) - 1) + 2 by ring, pochhammer_add_two_left]
      norm_num
    have hDen : pochhammer 1 (((j + 1 : ℕ) : ℝ)) ^ 5 =
        ((1 : ℝ) * ((j : ℝ) + 1) * pochhammer (3 / 2 - 2 * (1 / 2) + 3 / 2) ((j : ℝ) - 1)) *
          ((2 : ℝ) * pochhammer (3 / 2 - 1 / 2 + 2) ((j : ℝ) - 1)) ^ 4 := by
      rw [show pochhammer 1 (((j + 1 : ℕ) : ℝ)) ^ 5 =
        pochhammer 1 (((j + 1 : ℕ) : ℝ)) * pochhammer 1 (((j + 1 : ℕ) : ℝ)) ^ 4 by ring]
      exact congrArg₂ (· * · ^ 4) (pochhammer_one_add_one_split j) hD2
    have hB_den : pochhammer (3 / 2 - 1 / 2 + (j : ℝ) + 1) 0 = 1 := by
      rw [show 3 / 2 - 1 / 2 + (j : ℝ) + 1 = (j : ℝ) + 2 by ring]
      exact pochhammer_at_zero (pochhammer_nat_add_pos (by norm_num) j)
    rw [rcal_pref_half_three_halves, pochhammer_at_zero (by norm_num), hB_den,
      pow_succ' (-1 / 4 : ℝ) j, hDen, pochhammer_half_add_one]
    refine match_five_one_four_alg ((-1 / 4 : ℝ) ^ j)
      (pochhammer (3 / 2 - 2 * (1 / 2) + 2) ((j : ℝ) - 1))
      (pochhammer (3 / 2 - 2 * (1 / 2) + 3 / 2) ((j : ℝ) - 1))
      (pochhammer (3 / 2 - 1 / 2 + 2) ((j : ℝ) - 1)) 1
      (pochhammer (3 / 2 - 1 / 2 + 2) ((j : ℝ) - 1)) ((j : ℝ) + 1)
      _ _ 1 1 (243 / 2048) (-8) (-1 / 4) (3 / 4) 1 2
      (pochhammer_nat_sub_ne_zero (by norm_num) (by norm_num) j)
      (pochhammer_nat_sub_ne_zero (by norm_num) (by norm_num) j)
      (by positivity) (by norm_num) (by norm_num) (by norm_num) (by ring) ?_
    push_cast; ring
  · simp only [Finset.sum_range_one, Nat.cast_zero, pow_zero, one_mul, mul_zero]
    rw [hypergeomBracket_five_five, pochhammer_at_zero (by norm_num),
      pochhammer_at_zero (by norm_num), f_half_zero_three_halves]
    norm_num; ring

/-- Example 1 / Chu--Zhang series (`main.tex:207-214`,
`main.tex:490-493`, derived from `(a, b, n) = (1 / 2, 1, 3 / 2)` via `k = j + 1`). -/
theorem example1_chuZhang :
    (128 : ℝ) / Real.pi ^ 2 =
      ∑' k : ℕ, (-1 / 4 : ℝ) ^ k *
        hypergeomBracket [1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2] [1, 2, 2, 2, 2] (k : ℝ) *
        (20 * (k : ℝ) ^ 2 + 32 * (k : ℝ) + 13) := by
  refine quarter_series_of_thm1 (a := 1 / 2) (b := 1) (n := 3 / 2) (by norm_num)
    (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num)) _ 1 (-1 / 2) _ (by norm_num)
    (fun j ↦ ?_) ?_
  · rw [thm1Term_eq, Rcal_def, hypergeomBracket_five_one_four]
    have hD_add : pochhammer (3 / 2 - 1 / 2 + 2) ((j : ℝ) - 1) *
        pochhammer (3 / 2 - 1 / 2 + (j : ℝ) + 1) 1 = 1 * pochhammer 3 (j : ℝ) := by
      rw [pochhammer_shift_mul 3 (by norm_num) (by norm_num),
        show (j : ℝ) - 1 + 1 = (j : ℝ) by ring, one_mul]
    have hD2 : pochhammer 2 (((j + 1 : ℕ) : ℝ)) = (2 : ℝ) * pochhammer 3 (j : ℝ) := by
      rw [Nat.cast_succ, pochhammer_add_one_left]; norm_num
    rw [rcal_pref_half_three_halves, pochhammer_at_one (by norm_num), pow_succ' (-1 / 4 : ℝ) j,
      pochhammer_one_add_one_split, hD2, pochhammer_half_add_one]
    refine match_five_one_four_alg ((-1 / 4 : ℝ) ^ j)
      (pochhammer (3 / 2 - 2 * (1 / 2) + 2) ((j : ℝ) - 1))
      (pochhammer (3 / 2 - 2 * (1 / 2) + 3 / 2) ((j : ℝ) - 1))
      (pochhammer (3 / 2 - 1 / 2 + 2) ((j : ℝ) - 1))
      (pochhammer (3 / 2 - 1 / 2 + (j : ℝ) + 1) 1)
      (pochhammer 3 (j : ℝ)) ((j : ℝ) + 1)
      _ _ (1 / 2) 1 (243 / 2048) (-1 / 2) (-1 / 4) (3 / 4) 1 2
      (pochhammer_nat_sub_ne_zero (by norm_num) (by norm_num) j)
      (pochhammer_pos (by norm_num) (by positivity)).ne'
      (by positivity) (by norm_num) (by norm_num) (by norm_num) hD_add ?_
    push_cast; ring
  · simp only [Finset.sum_range_one, Nat.cast_zero, pow_zero, one_mul, mul_zero]
    rw [hypergeomBracket_five_one_four_zero (by norm_num) (by norm_num) (by norm_num),
      f_half_one_three_halves]
    norm_num; ring

private lemma match_neg_half_half {b d m_D2 B_num c : ℝ} {Q_rhs : ℕ → ℝ}
    (hmD2 : m_D2 ≠ 0) (hd : 0 < d) (hB : pochhammer (-1 / 2 : ℝ) b = B_num)
    (hD_add : ∀ j : ℕ, pochhammer (1 / 2 - (-1 / 2) + 2) ((j : ℝ) - 1) *
      pochhammer (1 / 2 - (-1 / 2) + (j : ℝ) + 1) b =
      m_D2 * pochhammer d (((j + 2 : ℕ) : ℝ)))
    (hQ : ∀ j : ℕ, 2 * 1 ^ 4 * (B_num ^ 4 * (3125 / 4096)) *
      (10 * (-1 / 2 : ℝ) ^ 2 - 8 * (-1 / 2) * b - 14 * (-1 / 2) * (j : ℝ) -
        14 * (-1 / 2) * (1 / 2) - 6 * (-1 / 2) + 2 * b ^ 2 + 6 * b * (j : ℝ) +
        6 * b * (1 / 2) + 2 * b + 5 * (j : ℝ) ^ 2 + 10 * (j : ℝ) * (1 / 2) + 4 * (j : ℝ) +
        5 * (1 / 2) ^ 2 + 4 * (1 / 2) + 1) =
      m_D2 ^ 4 * (c * (1 / 16) * (15 / 8) ^ 5) * Q_rhs j) :
    ∀ j : ℕ, thm1Term (-1 / 2) b (1 / 2) j =
      c * ((-1 / 4 : ℝ) ^ (j + 2) *
        hypergeomBracket [1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2] [1, d, d, d, d]
          (((j + 2 : ℕ) : ℝ)) * Q_rhs j) := by
  intro j
  rw [thm1Term_eq, Rcal_def, hypergeomBracket_five_one_four]
  have hP : pochhammer (1 / 2) (((j + 2 : ℕ) : ℝ)) =
      (15 / 8 : ℝ) * pochhammer (1 / 2 - 2 * (-1 / 2) + 2) ((j : ℝ) - 1) := by
    rw [Nat.cast_add, Nat.cast_ofNat, show (j : ℝ) + 2 = ((j : ℝ) - 1) + 3 by ring,
      pochhammer_add_three_left]
    norm_num
  have hD1 : pochhammer 1 (((j + 2 : ℕ) : ℝ)) =
      (2 : ℝ) * ((j : ℝ) + 2) * pochhammer (1 / 2 - 2 * (-1 / 2) + 3 / 2) ((j : ℝ) - 1) := by
    rw [Nat.cast_add, Nat.cast_ofNat, pochhammer_add_two_left, show (1 : ℝ) + 2 = 3 by norm_num,
      pochhammer_split_tail (by norm_num), show (1 / 2 : ℝ) - 2 * (-1 / 2) + 3 / 2 = 3 by norm_num]
    ring
  have hpow : (-1 / 4 : ℝ) ^ (j + 2) = (1 / 16 : ℝ) * (-1 / 4 : ℝ) ^ j := by
    rw [add_comm j 2, pow_add]; norm_num
  rw [rcal_pref_neg_half (by norm_num) (by norm_num : (1 / 2 : ℝ) + 3 / 2 = 2)
      (by norm_num : ((1 / 2 : ℝ) + 2) ^ 5 / (2 * (2 * (1 / 2) + 3) * (1 / 2 + 3 / 2) ^ 4) =
        3125 / 4096),
    hB, hpow, hD1, hP]
  conv_rhs => rw [show pochhammer d (((j + 2 : ℕ) : ℝ)) =
    1 * pochhammer d (((j + 2 : ℕ) : ℝ)) by ring]
  exact match_five_one_four_alg ((-1 / 4 : ℝ) ^ j)
    (pochhammer (1 / 2 - 2 * (-1 / 2) + 2) ((j : ℝ) - 1))
    (pochhammer (1 / 2 - 2 * (-1 / 2) + 3 / 2) ((j : ℝ) - 1))
    (pochhammer (1 / 2 - (-1 / 2) + 2) ((j : ℝ) - 1))
    (pochhammer (1 / 2 - (-1 / 2) + (j : ℝ) + 1) b)
    (pochhammer d (((j + 2 : ℕ) : ℝ))) ((j : ℝ) + 2)
    _ (Q_rhs j) B_num m_D2 (3125 / 4096) c (1 / 16) (15 / 8) 2 1
    (pochhammer_nat_sub_ne_zero (by norm_num) (by norm_num) j)
    (pochhammer_pos hd (by positivity)).ne'
    (by positivity) (by norm_num) (by norm_num) hmD2 (hD_add j) (hQ j)

/-- Example 2 / Campbell--Levrie series (`main.tex:373-381`,
`main.tex:495-499`, derived from `(a, b, n) = (-1 / 2, 3, 1 / 2)` via `k = j + 2`). -/
theorem example2_campbellLevrie :
    (2 : ℝ) ^ 15 / ((3 : ℝ) ^ 4 * Real.pi ^ 2) =
      ∑' k : ℕ, (-1 / 4 : ℝ) ^ k *
        hypergeomBracket [1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2] [1, 3, 3, 3, 3] (k : ℝ) *
        (20 * (k : ℝ) ^ 2 + 56 * (k : ℝ) + 41) := by
  refine quarter_series_of_thm1 (a := -1 / 2) (b := 3) (n := 1 / 2) (by norm_num)
    (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num)) _ 2 (1 / 192) _ (by norm_num) ?_ ?_
  · refine match_neg_half_half (b := 3) (d := 3) (m_D2 := 1) (B_num := -3 / 8)
      (c := 1 / 192) (by norm_num) (by norm_num) ?_ (fun j ↦ ?_) (fun j ↦ by push_cast; ring)
    · rw [show (3 : ℝ) = 0 + 3 by norm_num, pochhammer_add_three_left,
        pochhammer_at_zero (by norm_num)]
      norm_num
    · rw [pochhammer_shift_mul 3 (by norm_num) (by norm_num), Nat.cast_add, Nat.cast_ofNat,
        show (j : ℝ) - 1 + 3 = (j : ℝ) + 2 by ring, one_mul]
  · have hf : f (-1 / 2) 3 (1 / 2) = 512 / (243 * Real.pi ^ 2) - 47219 / 221184 := by
      rw [f_shift_a_b_n (by norm_num) (by norm_num), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        show (3 : ℝ) - 1 = 2 by norm_num, show (1 / 2 : ℝ) + 2 = 5 / 2 by norm_num,
        f_half_two_five_halves]
      ring
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one]
    rw [hypergeomBracket_five_one_four_zero (by norm_num) (by norm_num) (by norm_num),
      hypergeomBracket_five_one_four_one (by norm_num) (by norm_num) (by norm_num), hf]
    norm_num; ring

/-- Example 3 (`main.tex:501-513`, derived from `(a, b, n) = (-1 / 2, 4, 1 / 2)`
via `k = j + 2`). -/
theorem example3 :
    (2 : ℝ) ^ 19 / ((5 : ℝ) ^ 5 * Real.pi ^ 2) =
      ∑' k : ℕ, (-1 / 4 : ℝ) ^ k *
        hypergeomBracket [1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2] [1, 4, 4, 4, 4] (k : ℝ) *
        (4 * (k : ℝ) ^ 2 + 16 * (k : ℝ) + 17) := by
  refine quarter_series_of_thm1 (a := -1 / 2) (b := 4) (n := 1 / 2) (by norm_num)
    (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num)) _ 2 (3125 / 248832) _
    (by norm_num) ?_ ?_
  · refine match_neg_half_half (b := 4) (d := 4) (m_D2 := 3) (B_num := -15 / 16)
      (c := 3125 / 248832) (by norm_num) (by norm_num) ?_ (fun j ↦ ?_)
      (fun j ↦ by push_cast; ring)
    · rw [show (4 : ℝ) = 0 + 4 by norm_num, pochhammer_add_four_left,
        pochhammer_at_zero (by norm_num)]
      norm_num
    · rw [pochhammer_shift_mul 3 (by norm_num) (by norm_num), Nat.cast_add, Nat.cast_ofNat,
        show (j : ℝ) - 1 + 4 = (j : ℝ) + 2 + 1 by ring,
        pochhammer_add_one_left, show (3 : ℝ) + 1 = 4 by norm_num]
  · have hf : f (-1 / 2) 4 (1 / 2) = 512 / (243 * Real.pi ^ 2) - 193409375 / 905969664 := by
      rw [f_shift_a_b_n (by norm_num) (by norm_num), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        show (4 : ℝ) - 1 = 3 by norm_num, show (1 / 2 : ℝ) + 2 = 5 / 2 by norm_num,
        f_half_three_five_halves]
      ring
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one]
    rw [hypergeomBracket_five_one_four_zero (by norm_num) (by norm_num) (by norm_num),
      hypergeomBracket_five_one_four_one (by norm_num) (by norm_num) (by norm_num), hf]
    norm_num; ring

/-- Example 4 (`main.tex:515-527`, derived from `(a, b, n) = (-1 / 2, 5, 1 / 2)`
via `k = j + 2`). -/
theorem example4 :
    (2 : ℝ) ^ 31 / ((5 : ℝ) ^ 4 * (7 : ℝ) ^ 4 * Real.pi ^ 2) =
      ∑' k : ℕ, (-1 / 4 : ℝ) ^ k *
        hypergeomBracket [1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2] [1, 5, 5, 5, 5] (k : ℝ) *
        (20 * (k : ℝ) ^ 2 + 104 * (k : ℝ) + 145) := by
  refine quarter_series_of_thm1 (a := -1 / 2) (b := 5) (n := 1 / 2) (by norm_num)
    (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num)) _ 2 (1500625 / 1019215872) _
    (by norm_num) ?_ ?_
  · refine match_neg_half_half (b := 5) (d := 5) (m_D2 := 12) (B_num := -105 / 32)
      (c := 1500625 / 1019215872) (by norm_num) (by norm_num) ?_ (fun j ↦ ?_)
      (fun j ↦ by push_cast; ring)
    · rw [show (5 : ℝ) = 0 + 5 by norm_num, pochhammer_add_five_left,
        pochhammer_at_zero (by norm_num)]
      norm_num
    · rw [pochhammer_shift_mul 3 (by norm_num) (by norm_num), Nat.cast_add, Nat.cast_ofNat,
        show (j : ℝ) - 1 + 5 = (j : ℝ) + 2 + 2 by ring,
        pochhammer_add_two_left, show (3 : ℝ) + 2 = 5 by norm_num]
      norm_num
  · have hf :
        f (-1 / 2) 5 (1 / 2) = 512 / (243 * Real.pi ^ 2) - 3094550459 / 14495514624 := by
      rw [f_shift_a_b_n (by norm_num) (by norm_num), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        show (5 : ℝ) - 1 = 4 by norm_num, show (1 / 2 : ℝ) + 2 = 5 / 2 by norm_num,
        f_half_four_five_halves]
      ring
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one]
    rw [hypergeomBracket_five_one_four_zero (by norm_num) (by norm_num) (by norm_num),
      hypergeomBracket_five_one_four_one (by norm_num) (by norm_num) (by norm_num), hf]
    norm_num; ring

/-! ### Examples 5–8 (`[α⁵ ; 1⁴, d]_k`) -/

/-- Example 5 / motivating `1 / π²` series (`main.tex:154-161`,
`main.tex:529-532`, derived from `(a, b, n) = (-1 / 2, 0, 7 / 2)` via `k = j + 4`). -/
theorem example5_motivating :
    -(64 : ℝ) / Real.pi ^ 2 =
      ∑' k : ℕ, (-1 / 4 : ℝ) ^ k *
        hypergeomBracket [3 / 2, 3 / 2, 3 / 2, 3 / 2, 3 / 2] [1, 1, 1, 1, 2] (k : ℝ) *
        (20 * (k : ℝ) ^ 2 + 24 * (k : ℝ) + 9) := by
  refine quarter_series_of_thm1 (a := -1 / 2) (b := 0) (n := 7 / 2) (by norm_num)
    (gamma_neg_half_sub_of_eq 0 (by norm_num)) (gamma_pos_ne (by norm_num))
    _ 4 (549755813888 / 3101364196875) _ (by norm_num) (fun j ↦ ?_) ?_
  · rw [thm1Term_eq, Rcal_def, hypergeomBracket_five_four_one]
    have hP : pochhammer (3 / 2) (((j + 4 : ℕ) : ℝ)) =
        (10395 / 32 : ℝ) * pochhammer (7 / 2 - 2 * (-1 / 2) + 2) ((j : ℝ) - 1) := by
      rw [Nat.cast_add, Nat.cast_ofNat, show (j : ℝ) + 4 = ((j : ℝ) - 1) + 5 by ring,
        pochhammer_add_five_left]
      norm_num
    have hD1 : pochhammer 2 (((j + 4 : ℕ) : ℝ)) =
        (120 : ℝ) * ((j : ℝ) + 5) * pochhammer (7 / 2 - 2 * (-1 / 2) + 3 / 2) ((j : ℝ) - 1) := by
      rw [Nat.cast_add, Nat.cast_ofNat, pochhammer_add_four_left, show (2 : ℝ) + 4 = 6 by norm_num,
        pochhammer_split_tail (by norm_num),
        show (7 / 2 : ℝ) - 2 * (-1 / 2) + 3 / 2 = 6 by norm_num]
      ring
    have hD2 : pochhammer 1 (((j + 4 : ℕ) : ℝ)) =
        (120 : ℝ) * pochhammer (7 / 2 - (-1 / 2) + 2) ((j : ℝ) - 1) := by
      rw [Nat.cast_add, Nat.cast_ofNat, show (j : ℝ) + 4 = ((j : ℝ) - 1) + 5 by ring,
        pochhammer_add_five_left]
      norm_num
    have hB_num : pochhammer (-1 / 2 : ℝ) 0 = 1 :=
      pochhammer_zero_of_ne_zero (gamma_neg_half_sub_of_eq 0 (by norm_num))
    have hB_den : pochhammer (7 / 2 - (-1 / 2) + (j : ℝ) + 1) 0 = 1 := by
      rw [show 7 / 2 - (-1 / 2 : ℝ) + (j : ℝ) + 1 = (j : ℝ) + 5 by ring]
      exact pochhammer_at_zero (pochhammer_nat_add_pos (by norm_num) j)
    have hpow : (-1 / 4 : ℝ) ^ (j + 4) = (1 / 256 : ℝ) * (-1 / 4 : ℝ) ^ j := by
      rw [add_comm j 4, pow_add]; norm_num
    rw [rcal_pref_neg_half (by norm_num) (by norm_num : (7 / 2 : ℝ) + 3 / 2 = 5)
        (by norm_num : ((7 / 2 : ℝ) + 2) ^ 5 / (2 * (2 * (7 / 2) + 3) * (7 / 2 + 3 / 2) ^ 4) =
          161051 / 400000),
      hB_num, hB_den, hpow, hD1, hD2, hP]
    refine match_five_four_one_alg ((-1 / 4 : ℝ) ^ j)
      (pochhammer (7 / 2 - 2 * (-1 / 2) + 2) ((j : ℝ) - 1))
      (pochhammer (7 / 2 - 2 * (-1 / 2) + 3 / 2) ((j : ℝ) - 1))
      (pochhammer (7 / 2 - (-1 / 2) + 2) ((j : ℝ) - 1)) 1
      (pochhammer (7 / 2 - (-1 / 2) + 2) ((j : ℝ) - 1)) ((j : ℝ) + 5)
      _ _ 1 1 (161051 / 400000) (549755813888 / 3101364196875) (1 / 256) (10395 / 32) 120 120
      (pochhammer_nat_sub_ne_zero (by norm_num) (by norm_num) j)
      (pochhammer_nat_sub_ne_zero (by norm_num) (by norm_num) j)
      (by positivity) (by norm_num) (by norm_num) (by norm_num) (by ring) ?_
    push_cast; ring
  · have hf :
        f (-1 / 2) 0 (7 / 2) =
          145340416 / 31255875 - 35184372088832 / (3101364196875 * Real.pi ^ 2) := by
      rw [f_shift_a_b_n (by norm_num) (by norm_num), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        show (0 : ℝ) - 1 = -1 by norm_num, show (7 / 2 : ℝ) + 2 = 11 / 2 by norm_num,
        f_half_neg_one_eleven_halves]
      ring
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hypergeomBracket_five_four_one]
    rw [pochhammer_at_zero (by norm_num), pochhammer_at_zero (by norm_num),
      pochhammer_at_zero (by norm_num), pochhammer_at_one (by norm_num),
      pochhammer_at_one (by norm_num), pochhammer_at_one (by norm_num),
      pochhammer_at_two (by norm_num), pochhammer_at_two (by norm_num),
      pochhammer_at_two (by norm_num), pochhammer_at_three (by norm_num),
      pochhammer_at_three (by norm_num), pochhammer_at_three (by norm_num), hf]
    norm_num; ring

/-- Example 6 (`main.tex:534-546`, derived from `(a, b, n) = (-1 / 2, -1, 5 / 2)` via
`k = j + 2`). -/
theorem example6 :
    (1024 : ℝ) / (15 * Real.pi ^ 2) =
      ∑' k : ℕ, (-1 / 4 : ℝ) ^ k *
        hypergeomBracket [5 / 2, 5 / 2, 5 / 2, 5 / 2, 5 / 2] [1, 1, 1, 1, 3] (k : ℝ) *
        (4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 5) := by
  refine quarter_series_of_thm1 (a := -1 / 2) (b := -1) (n := 5 / 2) (by norm_num)
    (gamma_neg_half_sub_of_eq 1 (by norm_num)) (gamma_pos_ne (by norm_num))
    _ 2 (786432 / 10504375) _ (by norm_num) (fun j ↦ ?_) ?_
  · rw [thm1Term_eq, Rcal_def, hypergeomBracket_five_four_one]
    have hP : pochhammer (5 / 2) (((j + 2 : ℕ) : ℝ)) =
        (315 / 8 : ℝ) * pochhammer (5 / 2 - 2 * (-1 / 2) + 2) ((j : ℝ) - 1) := by
      rw [Nat.cast_add, Nat.cast_ofNat, show (j : ℝ) + 2 = ((j : ℝ) - 1) + 3 by ring,
        pochhammer_add_three_left]
      norm_num
    have hD1 : pochhammer 3 (((j + 2 : ℕ) : ℝ)) =
        (12 : ℝ) * ((j : ℝ) + 4) * pochhammer (5 / 2 - 2 * (-1 / 2) + 3 / 2) ((j : ℝ) - 1) := by
      rw [Nat.cast_add, Nat.cast_ofNat, pochhammer_add_two_left, show (3 : ℝ) + 2 = 5 by norm_num,
        pochhammer_split_tail (by norm_num),
        show (5 / 2 : ℝ) - 2 * (-1 / 2) + 3 / 2 = 5 by norm_num]
      ring
    have hD_add : pochhammer (5 / 2 - (-1 / 2) + 2) ((j : ℝ) - 1) *
        pochhammer (5 / 2 - (-1 / 2) + (j : ℝ) + 1) (-1) = 1 * pochhammer 5 ((j : ℝ) - 2) := by
      rw [pochhammer_shift_mul 5 (by norm_num) (by norm_num),
        show (j : ℝ) - 1 + (-1) = (j : ℝ) - 2 by ring, one_mul]
    have hD2 : pochhammer 1 (((j + 2 : ℕ) : ℝ)) = (24 : ℝ) * pochhammer 5 ((j : ℝ) - 2) := by
      rw [Nat.cast_add, Nat.cast_ofNat, show (j : ℝ) + 2 = ((j : ℝ) - 2) + 4 by ring,
        pochhammer_add_four_left]
      norm_num
    have hB_num : pochhammer (-1 / 2 : ℝ) (-1) = -2 / 3 := by
      rw [pochhammer_neg_one (gamma_neg_half_sub_of_eq 0 (by norm_num))]; norm_num
    have hpow : (-1 / 4 : ℝ) ^ (j + 2) = (1 / 16 : ℝ) * (-1 / 4 : ℝ) ^ j := by
      rw [add_comm j 2, pow_add]; norm_num
    rw [rcal_pref_neg_half (by norm_num) (by norm_num : (5 / 2 : ℝ) + 3 / 2 = 4)
        (by norm_num : ((5 / 2 : ℝ) + 2) ^ 5 / (2 * (2 * (5 / 2) + 3) * (5 / 2 + 3 / 2) ^ 4) =
          59049 / 131072),
      hB_num, hpow, hD1, hD2, hP]
    refine match_five_four_one_alg ((-1 / 4 : ℝ) ^ j)
      (pochhammer (5 / 2 - 2 * (-1 / 2) + 2) ((j : ℝ) - 1))
      (pochhammer (5 / 2 - 2 * (-1 / 2) + 3 / 2) ((j : ℝ) - 1))
      (pochhammer (5 / 2 - (-1 / 2) + 2) ((j : ℝ) - 1))
      (pochhammer (5 / 2 - (-1 / 2) + (j : ℝ) + 1) (-1))
      (pochhammer 5 ((j : ℝ) - 2)) ((j : ℝ) + 4)
      _ _ (-2 / 3) 1 (59049 / 131072) (786432 / 10504375) (1 / 16) (315 / 8) 12 24
      (pochhammer_nat_sub_ne_zero (by norm_num) (by norm_num) j)
      (pochhammer_nat_sub_ne_zero (by norm_num) (by norm_num) j)
      (by positivity) (by norm_num) (by norm_num) (by norm_num) hD_add ?_
    push_cast; ring
  · have hf :
        f (-1 / 2) (-1) (5 / 2) = 428032 / 42875 + 268435456 / (52521875 * Real.pi ^ 2) := by
      rw [f_shift_a_b_n (by norm_num) (by norm_num), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        show (-1 : ℝ) - 1 = -2 by norm_num, show (5 / 2 : ℝ) + 2 = 9 / 2 by norm_num,
        f_half_neg_two_nine_halves]
      ring
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
      hypergeomBracket_five_four_one]
    rw [pochhammer_at_zero (by norm_num), pochhammer_at_zero (by norm_num),
      pochhammer_at_zero (by norm_num), pochhammer_at_one (by norm_num),
      pochhammer_at_one (by norm_num), pochhammer_at_one (by norm_num), hf]
    norm_num; ring

private lemma thm1Term_neg_half_neg_two_three_halves (j : ℕ) :
    thm1Term (-1 / 2) (-2) (3 / 2) j =
      (256 / 151875 : ℝ) *
        ((-1 / 4 : ℝ) ^ j *
          hypergeomBracket [7 / 2, 7 / 2, 7 / 2, 7 / 2, 7 / 2] [1, 1, 1, 1, 4] (j : ℝ) *
          (20 * (j : ℝ) ^ 2 + 56 * (j : ℝ) + 49)) := by
  rw [thm1Term_eq, Rcal_def, hypergeomBracket_five_four_one]
  have hP : pochhammer (7 / 2) (j : ℝ) =
      (7 / 2 : ℝ) * pochhammer (3 / 2 - 2 * (-1 / 2) + 2) ((j : ℝ) - 1) := by
    conv_lhs => rw [show (j : ℝ) = ((j : ℝ) - 1) + 1 by ring]
    rw [pochhammer_add_one_left]; norm_num
  have hD1 : pochhammer 4 (j : ℝ) =
      (1 : ℝ) * ((j : ℝ) + 3) * pochhammer (3 / 2 - 2 * (-1 / 2) + 3 / 2) ((j : ℝ) - 1) := by
    rw [pochhammer_split_tail (by norm_num),
      show (3 / 2 : ℝ) - 2 * (-1 / 2) + 3 / 2 = 4 by norm_num]
    ring
  have hD_add : pochhammer (3 / 2 - (-1 / 2) + 2) ((j : ℝ) - 1) *
      pochhammer (3 / 2 - (-1 / 2) + (j : ℝ) + 1) (-2) = 1 * pochhammer 4 ((j : ℝ) - 3) := by
    rw [pochhammer_shift_mul 4 (by norm_num) (by norm_num),
      show (j : ℝ) - 1 + (-2) = (j : ℝ) - 3 by ring, one_mul]
  have hD2 : pochhammer 1 (j : ℝ) = (6 : ℝ) * pochhammer 4 ((j : ℝ) - 3) := by
    conv_lhs => rw [show (j : ℝ) = ((j : ℝ) - 3) + 3 by ring]
    rw [pochhammer_add_three_left]; norm_num
  have hB_num : pochhammer (-1 / 2 : ℝ) (-2) = 4 / 15 := by
    rw [pochhammer_neg_two (gamma_neg_half_sub_of_eq 0 (by norm_num)) (by norm_num)]; norm_num
  rw [rcal_pref_neg_half (by norm_num) (by norm_num : (3 / 2 : ℝ) + 3 / 2 = 3)
      (by norm_num : ((3 / 2 : ℝ) + 2) ^ 5 / (2 * (2 * (3 / 2) + 3) * (3 / 2 + 3 / 2) ^ 4) =
        16807 / 31104),
    hB_num, hD1, hD2, hP]
  conv_rhs => rw [← one_mul ((-1 / 4 : ℝ) ^ j)]
  refine match_five_four_one_alg ((-1 / 4 : ℝ) ^ j)
    (pochhammer (3 / 2 - 2 * (-1 / 2) + 2) ((j : ℝ) - 1))
    (pochhammer (3 / 2 - 2 * (-1 / 2) + 3 / 2) ((j : ℝ) - 1))
    (pochhammer (3 / 2 - (-1 / 2) + 2) ((j : ℝ) - 1))
    (pochhammer (3 / 2 - (-1 / 2) + (j : ℝ) + 1) (-2))
    (pochhammer 4 ((j : ℝ) - 3)) ((j : ℝ) + 3)
    _ _ (4 / 15) 1 (16807 / 31104) (256 / 151875) 1 (7 / 2) 1 6
    (pochhammer_nat_sub_ne_zero (by norm_num) (by norm_num) j)
    (pochhammer_nat_sub_ne_zero (by norm_num) (by norm_num) j)
    (by positivity) (by norm_num) (by norm_num) (by norm_num) hD_add ?_
  ring

/-- Termwise Theorem 1 derivation of Example 7 (`main.tex:548-560`) from the parameter triple
`(a, b, n) = (-1 / 2, -2, 3 / 2)` via `k = j`. -/
theorem example7_termwise :
    -(8192 : ℝ) / (5 * Real.pi ^ 2) =
      ∑' k : ℕ, (-1 / 4 : ℝ) ^ k *
        hypergeomBracket [7 / 2, 7 / 2, 7 / 2, 7 / 2, 7 / 2] [1, 1, 1, 1, 4] (k : ℝ) *
        (20 * (k : ℝ) ^ 2 + 56 * (k : ℝ) + 49) := by
  have hf : f (-1 / 2) (-2) (3 / 2) = -(2097152 : ℝ) / (759375 * Real.pi ^ 2) := by
    rw [f_shift_a_b_n (by norm_num) (by norm_num), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      show (-2 : ℝ) - 1 = -3 by norm_num, show (3 / 2 : ℝ) + 2 = 7 / 2 by norm_num,
      f_half_neg_three_seven_halves]
    ring
  refine quarter_series_of_thm1 (a := -1 / 2) (b := -2) (n := 3 / 2) (by norm_num)
    (gamma_neg_half_sub_of_eq 2 (by norm_num)) (gamma_pos_ne (by norm_num))
    _ 0 (256 / 151875) _ (by norm_num)
    (fun j ↦ by simpa only [add_zero] using thm1Term_neg_half_neg_two_three_halves j) ?_
  rw [Finset.sum_range_zero, add_zero, hf]; ring

/-- Example 7 (`main.tex:548-560`), explicitly connecting Campbell's literal parameter triple
`(-1 / 2, -3, 3 / 2)` to `(-1 / 2, -2, 3 / 2)` via
`f (-1 / 2) (-3) (3 / 2) = f (-1 / 2) (-2) (3 / 2)` since `F (-1 / 2) (-3) (3 / 2) 0 = 0`. -/
theorem example7 :
    -(8192 : ℝ) / (5 * Real.pi ^ 2) =
      ∑' k : ℕ, (-1 / 4 : ℝ) ^ k *
        hypergeomBracket [7 / 2, 7 / 2, 7 / 2, 7 / 2, 7 / 2] [1, 1, 1, 1, 4] (k : ℝ) *
        (20 * (k : ℝ) ^ 2 + 56 * (k : ℝ) + 49) := by
  have hf_lit : f (-1 / 2) (-3) (3 / 2) = -(2097152 : ℝ) / (759375 * Real.pi ^ 2) := by
    rw [f_shift_a_b_n (by norm_num) (by norm_num), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      show (-3 : ℝ) - 1 = -4 by norm_num, show (3 / 2 : ℝ) + 2 = 7 / 2 by norm_num,
      f_half_neg_four_seven_halves]
    ring
  have hF0 : F (-1 / 2) (-3) (3 / 2) 0 = 0 := F_zero_eq_zero_of_pole (by norm_num)
  have hstep := f_b_succ (a := -1 / 2) (b := -3) (n := 3 / 2) (by norm_num)
  rw [show (-3 : ℝ) + 1 = -2 by norm_num, hF0, sub_zero, hf_lit] at hstep
  refine quarter_series_of_thm1 (a := -1 / 2) (b := -2) (n := 3 / 2) (by norm_num)
    (gamma_neg_half_sub_of_eq 2 (by norm_num)) (gamma_pos_ne (by norm_num))
    _ 0 (256 / 151875) _ (by norm_num)
    (fun j ↦ by simpa only [add_zero] using thm1Term_neg_half_neg_two_three_halves j) ?_
  rw [Finset.sum_range_zero, add_zero, hstep]; ring

/-- Example 8 (`main.tex:562-573`, derived from `(a, b, n) = (-1 / 2, -3, 5 / 2)` via `k = j`). -/
theorem example8 :
    (2 : ℝ) ^ 18 / (35 * Real.pi ^ 2) =
      ∑' k : ℕ, (-1 / 4 : ℝ) ^ k *
        hypergeomBracket [9 / 2, 9 / 2, 9 / 2, 9 / 2, 9 / 2] [1, 1, 1, 1, 5] (k : ℝ) *
        (20 * (k : ℝ) ^ 2 + 72 * (k : ℝ) + 81) := by
  refine quarter_series_of_thm1 (a := -1 / 2) (b := -3) (n := 5 / 2) (by norm_num)
    (gamma_neg_half_sub_of_eq 3 (by norm_num)) (gamma_pos_ne (by norm_num))
    _ 0 (1024 / 1500625) _ (by norm_num) (fun j ↦ ?_) ?_
  · rw [add_zero, thm1Term_eq, Rcal_def, hypergeomBracket_five_four_one]
    have hP : pochhammer (9 / 2) (j : ℝ) =
        (9 / 2 : ℝ) * pochhammer (5 / 2 - 2 * (-1 / 2) + 2) ((j : ℝ) - 1) := by
      conv_lhs => rw [show (j : ℝ) = ((j : ℝ) - 1) + 1 by ring]
      rw [pochhammer_add_one_left]; norm_num
    have hD1 : pochhammer 5 (j : ℝ) =
        (1 : ℝ) * ((j : ℝ) + 4) * pochhammer (5 / 2 - 2 * (-1 / 2) + 3 / 2) ((j : ℝ) - 1) := by
      rw [pochhammer_split_tail (by norm_num),
        show (5 / 2 : ℝ) - 2 * (-1 / 2) + 3 / 2 = 5 by norm_num]
      ring
    have hD_add : pochhammer (5 / 2 - (-1 / 2) + 2) ((j : ℝ) - 1) *
        pochhammer (5 / 2 - (-1 / 2) + (j : ℝ) + 1) (-3) = 1 * pochhammer 5 ((j : ℝ) - 4) := by
      rw [pochhammer_shift_mul 5 (by norm_num) (by norm_num),
        show (j : ℝ) - 1 + (-3) = (j : ℝ) - 4 by ring, one_mul]
    have hD2 : pochhammer 1 (j : ℝ) = (24 : ℝ) * pochhammer 5 ((j : ℝ) - 4) := by
      conv_lhs => rw [show (j : ℝ) = ((j : ℝ) - 4) + 4 by ring]
      rw [pochhammer_add_four_left]; norm_num
    have hB_num : pochhammer (-1 / 2 : ℝ) (-3) = -8 / 105 := by
      rw [pochhammer_neg_three (gamma_neg_half_sub_of_eq 0 (by norm_num))
        (by norm_num) (by norm_num)]
      norm_num
    rw [rcal_pref_neg_half (by norm_num) (by norm_num : (5 / 2 : ℝ) + 3 / 2 = 4)
        (by norm_num : ((5 / 2 : ℝ) + 2) ^ 5 / (2 * (2 * (5 / 2) + 3) * (5 / 2 + 3 / 2) ^ 4) =
          59049 / 131072),
      hB_num, hD1, hD2, hP]
    conv_rhs => rw [← one_mul ((-1 / 4 : ℝ) ^ j)]
    refine match_five_four_one_alg ((-1 / 4 : ℝ) ^ j)
      (pochhammer (5 / 2 - 2 * (-1 / 2) + 2) ((j : ℝ) - 1))
      (pochhammer (5 / 2 - 2 * (-1 / 2) + 3 / 2) ((j : ℝ) - 1))
      (pochhammer (5 / 2 - (-1 / 2) + 2) ((j : ℝ) - 1))
      (pochhammer (5 / 2 - (-1 / 2) + (j : ℝ) + 1) (-3))
      (pochhammer 5 ((j : ℝ) - 4)) ((j : ℝ) + 4)
      _ _ (-8 / 105) 1 (59049 / 131072) (1024 / 1500625) 1 (9 / 2) 1 24
      (pochhammer_nat_sub_ne_zero (by norm_num) (by norm_num) j)
      (pochhammer_nat_sub_ne_zero (by norm_num) (by norm_num) j)
      (by positivity) (by norm_num) (by norm_num) (by norm_num) hD_add ?_
    ring
  · have hf : f (-1 / 2) (-3) (5 / 2) = 268435456 / (52521875 * Real.pi ^ 2) := by
      rw [f_shift_a_b_n (by norm_num) (by norm_num), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        show (-3 : ℝ) - 1 = -4 by norm_num, show (5 / 2 : ℝ) + 2 = 9 / 2 by norm_num,
        f_half_neg_four_nine_halves]
      ring
    rw [Finset.sum_range_zero, add_zero, hf]; ring

end Papers.arxiv_2502_15249
