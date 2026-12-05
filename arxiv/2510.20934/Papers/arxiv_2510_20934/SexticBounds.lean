module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, João Paulo Ferreira,
   "On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum",
   arXiv:2510.20934, https://arxiv.org/abs/2510.20934v1, DOI: https://doi.org/10.1112/mtk.70139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20934.MainDecomp

import PaperLib.Analysis.SpecialFunctions.BesselSextic.AsymptoticBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2510_20934.QuadCert

/-!
# Global Quantitative Lower Bounds on the Normalized Sextic Bessel Ratio $F$

This module combines the certified Grozev–Rahman quadrature bounds (`QuadCert`) with the explicit
WKB, Riccati, and Virial asymptotic bounds (`BesselSextic.AsymptoticBounds`) to prove all parts
(a)–(e) of Lemma 7 and discharge `SexticFRequiredBounds` for every lacunary
sequence with constant $> 3$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_20934.sexticF_one_zero_zero`,
  `Papers.arxiv_2510_20934.sexticF_zero_zero_gt_five`,
  `Papers.arxiv_2510_20934.sexticF_zero_zero_ge_five`,
  `Papers.arxiv_2510_20934.sexticF_zero_zero_eq_five_iff`.
- `Papers.arxiv_2510_20934.sexticF_self_zero_gt_794`,
  `Papers.arxiv_2510_20934.sexticF_self_zero_gt_108`.
- `Papers.arxiv_2510_20934.sexticF_self_gt_32`.
- `Papers.arxiv_2510_20934.sexticF_pair_gt_10`,
  `Papers.arxiv_2510_20934.sexticF_pair_lacunary_gt_132`.
- `Papers.arxiv_2510_20934.sexticF_distinct_gt_18`,
  `Papers.arxiv_2510_20934.sexticF_distinct_lacunary_gt_21`.
- `Papers.arxiv_2510_20934.sexticFRequiredBounds_of_isLacunaryThree`.

## Source correspondence

Formalizes `SFE.tex` (`arXiv:2510.20934v1`), `\label{BoundsforF}`
(parts (a)–(e)) and the Section 3 numerical bounds $F(1, 1, 4) > 17.3$ and $F(2, 2, 8) > 17.3$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_20934

open scoped Real

/-! ### 1. Asymptotic tail helpers for large orders -/

private lemma log_le_four_div_exp_mul_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ (4 / Real.exp 1) * x ^ ((1 : ℝ) / 4) := by
  set y : ℝ := x ^ ((1 : ℝ) / 4)
  have hy : 0 < y := Real.rpow_pos_of_pos hx _
  have hy4 : y ^ 4 = x := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hlog_y : Real.log y ≤ y / Real.exp 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy (Real.exp_pos 1))
    rw [Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
    linarith
  rw [← hy4, Real.log_pow, Nat.cast_ofNat]
  linarith [show (4 : ℝ) * (y / Real.exp 1) = (4 / Real.exp 1) * y by ring]

private lemma besselSexticDiag_self_zero_le_187 (n : ℕ) (hn : 19 ≤ n) :
    Real.besselSexticDiag (n : ℤ) (n : ℤ) 0 ≤ 187 / 10000 := by
  by_cases hn47 : n ≤ 47
  · exact (besselSexticDiag_self_zero_le_of_19_le_47 hn hn47).trans (by norm_num)
  · have hn48 : 48 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn48R : (48 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn48
    have hasym := Real.besselSexticDiag_nat_nat_zero_le (by omega : 20 ≤ n)
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
      calc (1 : ℝ) = (1 : ℝ) ^ ((2 : ℝ) / 3) := by norm_num
        _ ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow zero_le_one (by linarith) (by norm_num)
    have harg_le : 1 + 4 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ 5 * (n : ℝ) ^ ((2 : ℝ) / 3) := by linarith
    have hlog1 : Real.log (1 + 4 * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤
        Real.log (5 * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
      Real.log_le_log (by positivity) harg_le
    have hlog2 := log_le_four_div_exp_mul_rpow_quarter
      (by positivity : 0 < 5 * (n : ℝ) ^ ((2 : ℝ) / 3))
    have hrpow_split : (5 * (n : ℝ) ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 4) =
        (5 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn_pos.le]; norm_num
    have h5_ub : (5 : ℝ) ^ ((1 : ℝ) / 4) ≤ 3 / 2 := by
      by_contra! hgt
      have h4 : (3 / 2 : ℝ) ^ 4 < ((5 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by decide)
      have hp : ((5 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 5 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hp] at h4
      norm_num at h4
    have hn_ratio : (n : ℝ) ^ ((1 : ℝ) / 6) / (n : ℝ) ≤ 1 / 25 := by
      have hsub : (n : ℝ) ^ ((1 : ℝ) / 6) / (n : ℝ) = ((n : ℝ) ^ ((5 : ℝ) / 6))⁻¹ := by
        nth_rw 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos, show (1 : ℝ) / 6 - 1 = -((5 : ℝ) / 6) by norm_num,
          Real.rpow_neg hn_pos.le]
      rw [hsub, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have h48_ge : (25 : ℝ) ≤ (48 : ℝ) ^ ((5 : ℝ) / 6) := by
        by_contra! hlt
        have h6 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 6 ≠ 0)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h6
        norm_num at h6
      exact h48_ge.trans (Real.rpow_le_rpow (by norm_num) hn48R (by norm_num))
    have hexp_lb : (21 / 20 : ℝ) ^ 20 ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 / 20 : ℝ)
      have hp := pow_le_pow_left₀ (by norm_num) (by linarith : (21 / 20 : ℝ) ≤ Real.exp (1 / 20)) 20
      rwa [← Real.exp_nat_mul, show (20 : ℕ) * (1 / 20 : ℝ) = 1 by norm_num] at hp
    have hpi3 : (3.1415 : ℝ) ^ 3 ≤ π ^ 3 :=
      pow_le_pow_left₀ (by norm_num) Real.pi_gt_d4.le 3
    have hterm1 : (4 / (π ^ 3 * (n : ℝ))) * Real.log (1 + 4 * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤
        (16 / ((3.1415 : ℝ) ^ 3 * (21 / 20 : ℝ) ^ 20)) * (3 / 2) * (1 / 25) := by
      have hlog_ub : Real.log (1 + 4 * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤
          (4 / Real.exp 1) * ((3 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 6)) := by
        rw [hrpow_split] at hlog2
        exact hlog1.trans (hlog2.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h5_ub (by positivity)) (by positivity)))
      calc (4 / (π ^ 3 * (n : ℝ))) * Real.log (1 + 4 * (n : ℝ) ^ ((2 : ℝ) / 3))
          ≤ (4 / (π ^ 3 * (n : ℝ))) *
              ((4 / Real.exp 1) * ((3 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 6))) :=
            mul_le_mul_of_nonneg_left hlog_ub (by positivity)
        _ = (16 / (π ^ 3 * Real.exp 1)) * (3 / 2) * ((n : ℝ) ^ ((1 : ℝ) / 6) / (n : ℝ)) := by ring
        _ ≤ (16 / ((3.1415 : ℝ) ^ 3 * (21 / 20 : ℝ) ^ 20)) * (3 / 2) * (1 / 25) := by
            have hden : (3.1415 : ℝ) ^ 3 * (21 / 20 : ℝ) ^ 20 ≤ π ^ 3 * Real.exp 1 :=
              mul_le_mul hpi3 hexp_lb (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden) (by norm_num))
              hn_ratio (by positivity) (by positivity)
    have hterm2 : 1 / (3 * (n : ℝ)) ≤ 1 / (3 * 48 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    refine hasym.trans ((add_le_add hterm1 hterm2).trans ?_)
    norm_num

private lemma besselSexticDiag_self_le_184 (n : ℕ) (hn : 19 ≤ n) :
    Real.besselSexticDiag (n : ℤ) (n : ℤ) (n : ℤ) ≤ 184 / 10000 := by
  by_cases hn64 : n ≤ 64
  · exact besselSexticDiag_self_le_of_19_le_64 hn hn64
  · have hn65 : (65 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 65 ≤ n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hasym := Real.besselSexticDiag_self_le (by omega : 20 ≤ n)
    have hrpow : (n : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 / 16 := by
      rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hn_pos.le, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have h65 : (16 : ℝ) ≤ (65 : ℝ) ^ ((2 : ℝ) / 3) := by
        by_contra! hlt
        have h3 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h3
        norm_num at h3
      exact h65.trans (Real.rpow_le_rpow (by norm_num) hn65 (by norm_num))
    exact hasym.trans ((mul_le_mul_of_nonneg_left hrpow (by norm_num)).trans (by norm_num))

private lemma besselSexticDiag_nat_nat_le_7_div_380 (n k : ℕ) (hn : 36 ≤ n) (hk : 2 * k ≤ n) :
    Real.besselSexticDiag (n : ℤ) (n : ℤ) (k : ℤ) ≤ 7 / 380 := by
  have hn36 : (36 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hasym := Real.besselSexticDiag_nat_nat_le_of_two_mul_le (by omega : 20 ≤ n) hk
  have hrpow : (n : ℝ) ^ (-(5 : ℝ) / 6) ≤ 1 / 19 := by
    rw [show -(5 : ℝ) / 6 = -((5 : ℝ) / 6) by ring, Real.rpow_neg hn_pos.le, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have h36 : (19 : ℝ) ≤ (36 : ℝ) ^ ((5 : ℝ) / 6) := by
      by_contra! hlt
      have h6 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 6 ≠ 0)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h6
      norm_num at h6
    exact h36.trans (Real.rpow_le_rpow (by norm_num) hn36 (by norm_num))
  exact hasym.trans ((mul_le_mul_of_nonneg_left hrpow (by norm_num)).trans_eq (by norm_num))

private lemma besselSexticDiag_le_41_div_3600 (n m k : ℕ) (hn : 36 ≤ n) (hm : 2 * m ≤ n)
    (hk : 2 * k ≤ n) :
    Real.besselSexticDiag (n : ℤ) (m : ℤ) (k : ℤ) ≤ 41 / 3600 := by
  have hn36 : (36 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (Real.besselSexticDiag_le_of_two_mul_le (by omega : 20 ≤ n) hm hk).trans
    ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn36).trans_eq (by norm_num))

private lemma three_mul_lt_or_of_mem_range_lacunary {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {n m : ℕ} (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) (hne : n ≠ m)
    (hn : n ∈ Set.range lam) (hm : m ∈ Set.range lam) :
    3 * m < n ∨ 3 * n < m := by
  rcases hn with ⟨i, rfl⟩
  rcases hm with ⟨j, rfl⟩
  have hij : i ≠ j := fun h ↦ hne (congrArg lam h)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · right; exact three_mul_lt_of_lt hlam hlt
  · left; exact three_mul_lt_of_lt hlam hgt

/-! ### 2. Part (a): `sexticF n 0 0 ≥ 5` with equality iff `n = 1` -/

/-- Exact value `sexticF 1 0 0 = 5` (`\label{BoundsforF}`(a)). -/
theorem sexticF_one_zero_zero : sexticF 1 0 0 = 5 := by
  rw [sexticF_def, Real.besselSexticDiag_zero_eq_five_mul,
    mul_div_cancel_right₀ _ (Real.besselSexticDiag_pos 1 0 0).ne']

/-- Strict lower bound `5 < sexticF n 0 0` for all `2 ≤ n` (`\label{BoundsforF}`(a)). -/
theorem sexticF_zero_zero_gt_five {n : ℕ} (hn : 2 ≤ n) :
    (5 : ℝ) < sexticF n 0 0 := by
  by_cases hn2 : n = 2
  · subst hn2; exact sexticF_2_0_0_gt_5
  · by_cases hn3 : n = 3
    · subst hn3; exact sexticF_3_0_0_gt_5
    · have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
      rw [lt_sexticF_iff_diag_lt (by norm_num)]
      have hasym := Real.besselSexticDiag_nat_zero_zero_le (by omega : 1 ≤ n)
      have hpi2 : (3.1415 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d4.le 2
      have hden : (3.1415 : ℝ) ^ 2 * 4 ≤ π ^ 2 * (n : ℝ) :=
        mul_le_mul hpi2 hn4 (by norm_num) (by positivity)
      have hub : Real.besselSexticDiag (n : ℤ) 0 0 ≤ 2 / ((3.1415 : ℝ) ^ 2 * 4) :=
        hasym.trans (div_le_div_of_nonneg_left zero_le_two (by positivity) hden)
      have hI0 := besselSexticDiag_zero_gt
      norm_num at hub ⊢
      linarith

/-- Lower bound `5 ≤ sexticF n 0 0` for all `1 ≤ n` (`\label{BoundsforF}`(a)). -/
theorem sexticF_zero_zero_ge_five {n : ℕ} (hn : 1 ≤ n) :
    (5 : ℝ) ≤ sexticF n 0 0 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [sexticF_one_zero_zero]
  · exact (sexticF_zero_zero_gt_five hgt).le

/-- Equality `sexticF n 0 0 = 5` for `1 ≤ n` holds if and only if `n = 1`
(`\label{BoundsforF}`(a)). -/
theorem sexticF_zero_zero_eq_five_iff {n : ℕ} (hn : 1 ≤ n) :
    sexticF n 0 0 = 5 ↔ n = 1 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; exact sexticF_one_zero_zero⟩
  by_contra hne
  have hgt := sexticF_zero_zero_gt_five (show 2 ≤ n by omega)
  linarith

/-! ### 3. Part (b): `sexticF n n 0 > 7.94` (`n ≥ 1`) and `> 10.8` (`n ≥ 3`) -/

/-- Lower bound `10.8 < sexticF n n 0` for all `3 ≤ n` (`\label{BoundsforF}`(b)). -/
theorem sexticF_self_zero_gt_108 {n : ℕ} (hn : 3 ≤ n) :
    (108 / 10 : ℝ) < sexticF n n 0 := by
  by_cases hn3 : n = 3
  · subst hn3; exact sexticF_3_3_0_gt_108
  · by_cases hn47 : n ≤ 47
    · exact sexticF_self_zero_gt_108_of_le_47 (by omega) hn47
    · rw [lt_sexticF_iff_diag_lt (by norm_num)]
      have hub := besselSexticDiag_self_zero_le_187 n (by omega)
      have hI0 := besselSexticDiag_zero_gt
      linarith

/-- Lower bound `7.94 < sexticF n n 0` for all `1 ≤ n` (`\label{BoundsforF}`(b)). -/
theorem sexticF_self_zero_gt_794 {n : ℕ} (hn : 1 ≤ n) :
    (794 / 100 : ℝ) < sexticF n n 0 := by
  by_cases hn1 : n = 1
  · subst hn1; exact sexticF_1_1_0_gt_794
  · by_cases hn2 : n = 2
    · subst hn2; exact sexticF_2_2_0_gt_794
    · linarith [sexticF_self_zero_gt_108 (show 3 ≤ n by omega)]

/-! ### 4. Part (c): `sexticF n n n > 3.2` (`n ≥ 1`) -/

/-- Lower bound `3.2 < sexticF n n n` for all `1 ≤ n` (`\label{BoundsforF}`(c)). -/
theorem sexticF_self_gt_32 {n : ℕ} (hn : 1 ≤ n) :
    (32 / 10 : ℝ) < sexticF n n n := by
  by_cases hn1 : n = 1
  · subst hn1; exact sexticF_1_1_1_gt_32
  · by_cases hn64 : n ≤ 64
    · exact sexticF_self_gt_32_of_le_64 (by omega) hn64
    · rw [lt_sexticF_iff_diag_lt (by norm_num)]
      have hub := besselSexticDiag_self_le_184 n (by omega)
      have hI0 := besselSexticDiag_zero_gt
      linarith

/-! ### 5. Part (d): `sexticF n n m > 10` and `> 13.2` on lacunary spectra -/

/-- General two-distinct-order bound `10 < sexticF n n m` for `1 ≤ n, m`, `n ≠ m`, and
`(n, m) ≠ (1, 2)` (`\label{BoundsforF}`(d)). -/
theorem sexticF_pair_gt_10 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m)
    (h12 : (n, m) ≠ (1, 2)) :
    (10 : ℝ) < sexticF n n m := by
  by_cases hle35 : n ≤ 35 ∧ m ≤ 35
  · by_cases h21 : (n, m) = (2, 1)
    · rcases Prod.mk.inj h21 with ⟨rfl, rfl⟩; exact sexticF_2_2_1_gt_10
    · by_cases h23 : (n, m) = (2, 3)
      · rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
        have heq : sexticF 2 2 3 = sexticF 2 2 1 := by
          rw [sexticF_def, sexticF_def]
          have h := Real.besselSexticDiag_sub_one_eq_add_one (n := 2) (by omega)
          norm_num at h ⊢
          rw [h]
        change (10 : ℝ) < sexticF 2 2 3
        rw [heq]
        exact sexticF_2_2_1_gt_10
      · exact sexticF_2d_le_35_gt_10 hn hle35.1 hm hle35.2 hne h12 h21 h23
  · rw [lt_sexticF_iff_diag_lt (by norm_num)]
    have hI0 := besselSexticDiag_zero_gt
    by_cases hn_sep : 36 ≤ n ∧ 2 * m ≤ n
    · have hub := besselSexticDiag_nat_nat_le_7_div_380 n m hn_sep.1 hn_sep.2
      linarith
    · by_cases hm_sep : 36 ≤ m ∧ 2 * n ≤ m
      · have hub : Real.besselSexticDiag (n : ℤ) (n : ℤ) (m : ℤ) ≤ 41 / 3600 := by
          rw [Real.besselSexticDiag_comm_left_right]
          exact besselSexticDiag_le_41_div_3600 m n n hm_sep.1 hm_sep.2 hm_sep.2
        linarith
      · have hn19 : 19 ≤ n := by omega
        have hm19 : 19 ≤ m := by omega
        have hcube := Real.besselSexticDiag_cube_le n n m
        have hn_ub := besselSexticDiag_self_le_184 n hn19
        have hm_ub := besselSexticDiag_self_le_184 m hm19
        have hprod : Real.besselSexticDiag (n : ℤ) (n : ℤ) (m : ℤ) ^ 3 ≤ (184 / 10000 : ℝ) ^ 3 :=
          hcube.trans ((mul_le_mul (mul_le_mul hn_ub hn_ub (Real.besselSexticDiag_nonneg _ _ _)
            (by norm_num)) hm_ub (Real.besselSexticDiag_nonneg _ _ _) (by positivity)).trans_eq
            (by ring))
        have hlt_ub : Real.besselSexticDiag (n : ℤ) (n : ℤ) (m : ℤ) ≤ 184 / 10000 := by
          by_contra! hgt
          linarith [pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 3 ≠ 0)]
        linarith

/-- Lacunary two-distinct-order bound `13.2 < sexticF n n m` when `n, m ∈ Set.range lam` for a
lacunary sequence with constant `> 3` (`\label{BoundsforF}`(d)). -/
theorem sexticF_pair_lacunary_gt_132 {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {n m : ℕ} (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) (hne : n ≠ m)
    (hn : n ∈ Set.range lam) (hm : m ∈ Set.range lam) :
    (132 / 10 : ℝ) < sexticF n n m := by
  have hlac := three_mul_lt_or_of_mem_range_lacunary hlam hn1 hm1 hne hn hm
  by_cases hle35 : n ≤ 35 ∧ m ≤ 35
  · by_cases h41 : (n, m) = (4, 1)
    · rcases Prod.mk.inj h41 with ⟨rfl, rfl⟩; exact sexticF_4_4_1_gt_132
    · exact sexticF_2d_le_35_lac_gt_132 hn1 hle35.1 hm1 hle35.2 hlac h41
  · rw [lt_sexticF_iff_diag_lt (by norm_num)]
    have hI0 := besselSexticDiag_zero_gt
    rcases hlac with hm_lt | hn_lt
    · have hn36 : 36 ≤ n := by omega
      have hub := besselSexticDiag_nat_nat_le_7_div_380 n m hn36 (by omega)
      linarith
    · have hm36 : 36 ≤ m := by omega
      have hub : Real.besselSexticDiag (n : ℤ) (n : ℤ) (m : ℤ) ≤ 41 / 3600 := by
        rw [Real.besselSexticDiag_comm_left_right]
        exact besselSexticDiag_le_41_div_3600 m n n hm36 (by omega) (by omega)
      linarith

/-! ### 6. Part (e): `sexticF n m k > 18` and `> 21` on lacunary spectra -/

private lemma besselSexticDiag_pair_le_7_div_380 {m k : ℕ} (hm19 : 19 ≤ m) (hk1 : 1 ≤ k)
    (hkm : k < m) :
    Real.besselSexticDiag (m : ℤ) (m : ℤ) (k : ℤ) ≤ 7 / 380 := by
  by_cases hm35 : m ≤ 35
  · exact (besselSexticDiag_pair_le_of_19_le_35 hm19 hm35 hk1 hkm).trans (by norm_num)
  · by_cases h2k : 2 * k ≤ m
    · exact besselSexticDiag_nat_nat_le_7_div_380 m k (by omega) h2k
    · have hk19 : 19 ≤ k := by omega
      have hcube := Real.besselSexticDiag_cube_le m m k
      have hm_ub := besselSexticDiag_self_le_184 m hm19
      have hk_ub := besselSexticDiag_self_le_184 k hk19
      have hprod : Real.besselSexticDiag (m : ℤ) (m : ℤ) (k : ℤ) ^ 3 ≤ (184 / 10000 : ℝ) ^ 3 :=
        hcube.trans ((mul_le_mul (mul_le_mul hm_ub hm_ub (Real.besselSexticDiag_nonneg _ _ _)
          (by norm_num)) hk_ub (Real.besselSexticDiag_nonneg _ _ _) (by positivity)).trans_eq
          (by ring))
      have hlt_ub : Real.besselSexticDiag (m : ℤ) (m : ℤ) (k : ℤ) ≤ 184 / 10000 := by
        by_contra! hgt
        linarith [pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 3 ≠ 0)]
      exact hlt_ub.trans (by norm_num)

/-- General three-distinct-order bound `18 < sexticF n m k` for `0 ≤ k < m < n` with
`(n, m, k) ≠ (3, 2, 0)` (`\label{BoundsforF}`(e)). -/
theorem sexticF_distinct_gt_18 {n m k : ℕ} (hk : k < m) (hm : m < n)
    (hne : (n, m, k) ≠ (3, 2, 0)) :
    (18 : ℝ) < sexticF n m k := by
  by_cases hn35 : n ≤ 35
  · exact sexticF_3d_le_35_gt_18 hk hm hn35 hne
  · have hn36 : 36 ≤ n := by omega
    rw [lt_sexticF_iff_diag_lt (by norm_num)]
    have hI0 := besselSexticDiag_zero_gt
    by_cases h2m : 2 * m ≤ n
    · have hub := besselSexticDiag_le_41_div_3600 n m k hn36 h2m (by omega)
      linarith
    · have hm19 : 19 ≤ m := by omega
      by_cases hk0 : k = 0
      · subst hk0
        have hsq := Real.besselSexticDiag_sq_le n m 0
        have hn_ub := besselSexticDiag_self_zero_le_187 n (by omega)
        have hm_ub := besselSexticDiag_self_zero_le_187 m hm19
        have hprod : Real.besselSexticDiag (n : ℤ) (m : ℤ) 0 ^ 2 ≤ (187 / 10000 : ℝ) ^ 2 :=
          hsq.trans ((mul_le_mul hn_ub hm_ub (Real.besselSexticDiag_nonneg _ _ _)
            (by norm_num)).trans_eq (by ring))
        have hub : Real.besselSexticDiag (n : ℤ) (m : ℤ) 0 ≤ 187 / 10000 := by
          by_contra! hgt
          linarith [pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 2 ≠ 0)]
        linarith
      · have hk1 : 1 ≤ k := by omega
        by_cases h2k : 2 * k ≤ n
        · have hsq := Real.besselSexticDiag_sq_le n m k
          have hn_ub := besselSexticDiag_nat_nat_le_7_div_380 n k hn36 h2k
          have hm_ub := besselSexticDiag_pair_le_7_div_380 hm19 hk1 hk
          have hprod : Real.besselSexticDiag (n : ℤ) (m : ℤ) (k : ℤ) ^ 2 ≤ (7 / 380 : ℝ) ^ 2 :=
            hsq.trans ((mul_le_mul hn_ub hm_ub (Real.besselSexticDiag_nonneg _ _ _)
              (by norm_num)).trans_eq (by ring))
          have hub : Real.besselSexticDiag (n : ℤ) (m : ℤ) (k : ℤ) ≤ 7 / 380 := by
            by_contra! hgt
            linarith [pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 2 ≠ 0)]
          linarith
        · have hk19 : 19 ≤ k := by omega
          have hcube := Real.besselSexticDiag_cube_le n m k
          have hn_ub := besselSexticDiag_self_le_184 n (by omega)
          have hm_ub := besselSexticDiag_self_le_184 m hm19
          have hk_ub := besselSexticDiag_self_le_184 k hk19
          have hprod :
              Real.besselSexticDiag (n : ℤ) (m : ℤ) (k : ℤ) ^ 3 ≤ (184 / 10000 : ℝ) ^ 3 :=
            hcube.trans ((mul_le_mul (mul_le_mul hn_ub hm_ub (Real.besselSexticDiag_nonneg _ _ _)
              (by norm_num)) hk_ub (Real.besselSexticDiag_nonneg _ _ _) (by positivity)).trans_eq
              (by ring))
          have hub : Real.besselSexticDiag (n : ℤ) (m : ℤ) (k : ℤ) ≤ 184 / 10000 := by
            by_contra! hgt
            linarith [pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 3 ≠ 0)]
          linarith

/-- Lacunary three-distinct-order bound `21 < sexticF n m k` when `0 ≤ k < m < n` all belong to
`Set.range lam` for a lacunary sequence with constant `> 3` (`\label{BoundsforF}`(e)). -/
theorem sexticF_distinct_lacunary_gt_21 {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {n m k : ℕ} (hk : k < m) (hm : m < n)
    (hn_mem : n ∈ Set.range lam) (hm_mem : m ∈ Set.range lam) (hk_mem : k ∈ Set.range lam) :
    (21 : ℝ) < sexticF n m k := by
  have hm3 : 3 * m < n := by
    rcases three_mul_lt_or_of_mem_range_lacunary hlam (by omega) (by omega) (by omega)
      hn_mem hm_mem with h | h
    · exact h
    · omega
  have hkm : k = 0 ∨ 3 * k < m := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact Or.inl rfl
    · right
      rcases three_mul_lt_or_of_mem_range_lacunary hlam (by omega) hk_pos (by omega)
        hm_mem hk_mem with h | h
      · exact h
      · omega
  by_cases hn35 : n ≤ 35
  · exact sexticF_3d_le_35_lac_gt_21 hk hm3 hn35 hkm
  · rw [lt_sexticF_iff_diag_lt (by norm_num)]
    have hub := besselSexticDiag_le_41_div_3600 n m k (by omega) (by omega) (by omega)
    have hI0 := besselSexticDiag_zero_gt
    linarith

/-! ### 7. Unconditional discharge of `SexticFRequiredBounds` -/

/-- Discharges all required `sexticF` inequalities (`SexticFRequiredBounds lam`) for every
lacunary sequence `lam` with constant `> 3`. -/
theorem sexticFRequiredBounds_of_isLacunaryThree {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam) :
    SexticFRequiredBounds lam :=
  (sexticFRequiredBounds_iff lam).mpr
    ⟨fun _ hn ↦ sexticF_zero_zero_ge_five hn,
     fun _ hn ↦ sexticF_self_zero_gt_794 hn,
     fun _ hn ↦ sexticF_self_zero_gt_108 hn,
     fun _ hn ↦ sexticF_self_gt_32 hn,
     fun _ _ hn hm hne h12 ↦ sexticF_pair_gt_10 hn hm hne h12,
     fun _ _ hn hm hne hnL hmL ↦ sexticF_pair_lacunary_gt_132 hlam hn hm hne hnL hmL,
     fun _ _ _ hk hm hne ↦ sexticF_distinct_gt_18 hk hm hne,
     fun _ _ _ hk hm hnL hmL hkL ↦ sexticF_distinct_lacunary_gt_21 hlam hk hm hnL hmL hkL,
     ⟨sexticF_1_1_4_gt_173, sexticF_2_2_8_gt_173⟩⟩

end Papers.arxiv_2510_20934
