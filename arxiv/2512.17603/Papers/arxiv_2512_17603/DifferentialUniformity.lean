module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namhun Koo, Soonhak Kwon, Minwoo Ko,
   Byunguk Kim, "Locally-APN Binomials with Low Boomerang Uniformity in Odd Characteristic",
   arXiv:2512.17603 (v2), https://arxiv.org/abs/2512.17603v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17603.TableThreeBounds

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Differential Uniformity and Locally-APN Property of `F_{r,u}` and `F_r`

This module formalizes Section 3.1 and Table 1 Rows 11–16 of Koo, Kwon, Ko, and Kim
(`arXiv:2512.17603v2`) for
`F_{r,u}(x) = x ^ r * (1 + u * χ(x))` (`u = ±1`) and `F_r = F_{r,1}` over `𝔽_q` with
`q ≡ 3 (mod 4)`:

1. Exact formula for `D_{11}(b)` (`diffCharCount_one_one_eq`, Lemma 3.2).
2. Upper bound `D_{00}(b) ≤ 1` and `D_{00}(0) = 0` (`diffCharCount_zero_zero_le_one`,
   `diffCharCount_zero_zero_zero`, Lemma 3.3).
3. Mutual exclusion `D_{01}(b) = 0 ∨ D_{10}(b) = 0`, upper bounds `≤ 1`, and vanishing at
   `b ∈ {0, 2}` (`diffCharCount_zero_one_eq_zero_or_one_zero`, `diffCharCount_zero_one_le_one`,
   `diffCharCount_one_zero_le_one`, `diffCharCount_zero_one_of_mem_zero_two`,
   `diffCharCount_one_zero_of_mem_zero_two`, Lemmas 3.4–3.5).
4. Reduced formula and bound for `δ_{F_r}(1, b)` (`diffTableCount_fBinomial_one_eq_of_ne_zero`,
   `diffTableCount_fBinomial_one_le_diffCharCount_zero_zero_add_one`).
5. Main differential uniformity and locally-APN theorem (`du_theorem`, Theorem 3.1) for `F_r`
   and `F_{r,-1}` (`du_theorem_fParamBinomial_neg_one`), together with explicit specializations to
   all six exponent families in Table 3 (`du_theorem_table3_row1`–`du_theorem_table3_row6`) and
   Table 1 Rows 11–16 for `u = ±1` (`du_theorem_table1_row11`–`du_theorem_table1_row16`).

## Main declarations

- `Papers.arxiv_2512_17603.diffCharCount_one_one_eq`
- `Papers.arxiv_2512_17603.diffCharCount_zero_zero_zero`
- `Papers.arxiv_2512_17603.diffCharCount_zero_zero_le_one`
- `Papers.arxiv_2512_17603.diffCharCount_zero_one_eq_zero_or_one_zero`
- `Papers.arxiv_2512_17603.diffCharCount_zero_one_le_one`
- `Papers.arxiv_2512_17603.diffCharCount_one_zero_le_one`
- `Papers.arxiv_2512_17603.diffCharCount_zero_one_of_mem_zero_two`
- `Papers.arxiv_2512_17603.diffCharCount_one_zero_of_mem_zero_two`
- `Papers.arxiv_2512_17603.diffTableCount_fBinomial_one_eq_of_ne_zero`
- `Papers.arxiv_2512_17603.diffTableCount_fBinomial_one_le_diffCharCount_zero_zero_add_one`
- `Papers.arxiv_2512_17603.du_theorem`
- `Papers.arxiv_2512_17603.du_theorem_fParamBinomial_neg_one`
- `Papers.arxiv_2512_17603.du_theorem_table3_row1`
- `Papers.arxiv_2512_17603.du_theorem_table3_row2`
- `Papers.arxiv_2512_17603.du_theorem_table3_row3`
- `Papers.arxiv_2512_17603.du_theorem_table3_row4`
- `Papers.arxiv_2512_17603.du_theorem_table3_row5`
- `Papers.arxiv_2512_17603.du_theorem_table3_row6`
- `Papers.arxiv_2512_17603.du_theorem_table1_row11`
- `Papers.arxiv_2512_17603.du_theorem_table1_row12`
- `Papers.arxiv_2512_17603.du_theorem_table1_row13`
- `Papers.arxiv_2512_17603.du_theorem_table1_row14`
- `Papers.arxiv_2512_17603.du_theorem_table1_row15`
- `Papers.arxiv_2512_17603.du_theorem_table1_row16`

## Source correspondence

- `Locally-APNBinomialsR.tex`: Table 1 (`\label{table_DU_Fru}`, Rows 11–16 lines 162–167),
  Section 3.1, Lemma 3.2, Lemma 3.3, Lemma 3.4, Lemma 3.5, eq. (8), eq. (10), Theorem 3.1, and
  Table 3 (`\label{table_r}`,
  lines 398–412); Table 1 Row 12 and Table 3 Row 2 include `gcd(k, n) = 1` (witnessed sharp by
  `coulterMatthews_coprime_sharpness_gf3pow9` in `ErrataWitnesses.lean`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_17603

open Finset

section DifferentialUniformity

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Lemma 3.2**: `D_{11}(b) = (q - 3) / 4` if `b = 0` and `0`
otherwise, when `|F| ≡ 3 (mod 4)`. -/
theorem diffCharCount_one_one_eq (hq : Fintype.card F % 4 = 3) (r : ℕ) (b : F) :
    diffCharCount F r 1 1 b = if b = 0 then (Fintype.card F - 3) / 4 else 0 := by
  rw [diffCharCount_def]
  split_ifs with hb
  · subst hb
    have hfilt :
        ((charSet F 1 1).filter fun x : F ↦ fBinomial F r (x + 1) - fBinomial F r x = 0) =
          charSet F 1 1 :=
      Finset.filter_true_of_mem fun x hx ↦ fBinomial_diff_on_charSet_11 hx
    rw [hfilt]
    exact (card_charSet_of_mod_four_eq_three hq).2.2.2
  · have hfilt :
        ((charSet F 1 1).filter fun x : F ↦ fBinomial F r (x + 1) - fBinomial F r x = b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hxb
      exact hb ((fBinomial_diff_on_charSet_11 hx).symm.trans hxb).symm
    rw [hfilt, Finset.card_empty]

/-- **Lemma 3.3** (`\label{DU_lemma 00}`, vanishing at `0`): `D_{00}(0) = 0` when
`|F| ≡ 3 (mod 4)` and `gcd(r, |F| - 1) ∣ 2`. -/
theorem diffCharCount_zero_zero_zero (hq : Fintype.card F % 4 = 3) {r : ℕ}
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) :
    diffCharCount F r 0 0 0 = 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (char_ne_two hq)
  rw [diffCharCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hxb
  obtain ⟨hx0, hx1⟩ := mem_charSet_zero_zero.mp hx
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx0
  have hx1_ne : x + 1 ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  rw [fBinomial_diff_on_charSet_00 hx] at hxb
  have hpow : (x + 1) ^ r = x ^ r :=
    sub_eq_zero.mp ((mul_eq_zero.mp hxb).resolve_left h2)
  have hsq : (x + 1) ^ 2 = x ^ 2 :=
    sq_eq_sq_of_pow_eq_of_gcd_dvd_two hgcd hx1_ne hx_ne hpow
  have hx_neg : x = -1 * (x + 1) := by
    have hlin : (2 : F) * x + 1 = 0 := by linear_combination hsq
    linear_combination hlin
  rw [hx_neg, map_mul, chi_neg_one hq, hx1] at hx0
  norm_num at hx0

/-- **Lemma 3.3**: `D_{00}(b) ≤ 1` for all `b ∈ F` when
`|F| ≡ 3 (mod 4)`, `gcd(r, |F| - 1) ∣ 2`, and `(x + 1)^r - x^r = b'` has at most one solution in
`S_{00}` for every `b' ≠ 0`. -/
theorem diffCharCount_zero_zero_le_one (hq : Fintype.card F % 4 = 3) {r : ℕ}
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hsub : ∀ b' : F, b' ≠ 0 →
      ((charSet F 0 0).filter fun x : F ↦ (x + 1) ^ r - x ^ r = b').card ≤ 1)
    (b : F) : diffCharCount F r 0 0 b ≤ 1 := by
  by_cases hb : b = 0
  · subst hb
    rw [diffCharCount_zero_zero_zero hq hgcd]
    exact Nat.zero_le 1
  · exact diffCharCount_zero_zero_le_one_of_sub_pow_le_one (char_ne_two hq) hsub hb

/-- **Lemma 3.4**: `D_{01}(b) = 0 ∨ D_{10}(b) = 0` when
`|F| ≡ 3 (mod 4)`. -/
theorem diffCharCount_zero_one_eq_zero_or_one_zero (hq : Fintype.card F % 4 = 3) (r : ℕ) (b : F) :
    diffCharCount F r 0 1 b = 0 ∨ diffCharCount F r 1 0 b = 0 := by
  by_cases h01 : diffCharCount F r 0 1 b = 0
  · exact Or.inl h01
  by_cases h10 : diffCharCount F r 1 0 b = 0
  · exact Or.inr h10
  exfalso
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (char_ne_two hq)
  rw [diffCharCount_def, ← ne_eq, ← Nat.pos_iff_ne_zero, Finset.card_pos] at h01 h10
  obtain ⟨x, hx⟩ := h01
  obtain ⟨x', hx'⟩ := h10
  rw [mem_filter] at hx hx'
  have hx_chi : quadraticChar F x = 1 := (mem_charSet_zero_one.mp hx.1).1
  have hx'_chi : quadraticChar F (x' + 1) = 1 := (mem_charSet_one_zero.mp hx'.1).2
  have hb1 : b / 2 = -1 * x ^ r := by
    have hdiff := fBinomial_diff_on_charSet_01 (r := r) hx.1
    rw [hx.2] at hdiff
    rw [div_eq_iff h2]
    linear_combination hdiff
  have hb2 : b / 2 = (x' + 1) ^ r := by
    have hdiff := fBinomial_diff_on_charSet_10 (r := r) hx'.1
    rw [hx'.2] at hdiff
    rw [div_eq_iff h2]
    linear_combination hdiff
  have hchi_neg : quadraticChar F (b / 2) = -1 := by
    rw [hb1, map_mul, chi_neg_one hq, map_pow, hx_chi, one_pow, mul_one]
  have hchi_pos : quadraticChar F (b / 2) = 1 := by
    rw [hb2, map_pow, hx'_chi, one_pow]
  rw [hchi_neg] at hchi_pos
  norm_num at hchi_pos

/-- **Lemma 3.5** (`\label{DU_lemma 01 le1}`, `D_{01}` bound): `D_{01}(b) ≤ 1` when
`|F| ≡ 3 (mod 4)` and `gcd(r, |F| - 1) ∣ 2`. -/
theorem diffCharCount_zero_one_le_one (hq : Fintype.card F % 4 = 3) {r : ℕ}
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) (b : F) :
    diffCharCount F r 0 1 b ≤ 1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (char_ne_two hq)
  rw [diffCharCount_def, Finset.card_le_one]
  intro x₁ hx₁ x₂ hx₂
  rw [mem_filter] at hx₁ hx₂
  have hdiff1 := (fBinomial_diff_on_charSet_01 hx₁.1).symm.trans hx₁.2
  have hdiff2 := (fBinomial_diff_on_charSet_01 hx₂.1).symm.trans hx₂.2
  have hpow : x₁ ^ r = x₂ ^ r := by
    have hsub : (2 : F) * (x₁ ^ r - x₂ ^ r) = 0 := by linear_combination hdiff2 - hdiff1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h2)
  exact eq_of_char_eq_one_of_pow_eq hq hgcd
    (mem_charSet_zero_one.mp hx₁.1).1 (mem_charSet_zero_one.mp hx₂.1).1 hpow

/-- **Lemma 3.5** (`\label{DU_lemma 01 le1}`, `D_{10}` bound): `D_{10}(b) ≤ 1` when
`|F| ≡ 3 (mod 4)` and `gcd(r, |F| - 1) ∣ 2`. -/
theorem diffCharCount_one_zero_le_one (hq : Fintype.card F % 4 = 3) {r : ℕ}
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) (b : F) :
    diffCharCount F r 1 0 b ≤ 1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (char_ne_two hq)
  rw [diffCharCount_def, Finset.card_le_one]
  intro x₁ hx₁ x₂ hx₂
  rw [mem_filter] at hx₁ hx₂
  have hdiff1 := (fBinomial_diff_on_charSet_10 hx₁.1).symm.trans hx₁.2
  have hdiff2 := (fBinomial_diff_on_charSet_10 hx₂.1).symm.trans hx₂.2
  have hpow : (x₁ + 1) ^ r = (x₂ + 1) ^ r := by
    have hsub : (2 : F) * ((x₁ + 1) ^ r - (x₂ + 1) ^ r) = 0 := by linear_combination hdiff1 - hdiff2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h2)
  have hadd := eq_of_char_eq_one_of_pow_eq hq hgcd
    (mem_charSet_one_zero.mp hx₁.1).2 (mem_charSet_one_zero.mp hx₂.1).2 hpow
  exact add_right_cancel hadd

/-- **Lemma 3.5** (`\label{DU_lemma 01 le1}`, `D_{01}` vanishing): `D_{01}(b) = 0` for
`b ∈ {0, 2}` when `|F| ≡ 3 (mod 4)` and `0 < r`. -/
theorem diffCharCount_zero_one_of_mem_zero_two (hq : Fintype.card F % 4 = 3) {r : ℕ} (hr : 0 < r)
    {b : F} (hb : b = 0 ∨ b = 2) : diffCharCount F r 0 1 b = 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (char_ne_two hq)
  rw [diffCharCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hxb
  have hx_chi : quadraticChar F x = 1 := (mem_charSet_zero_one.mp hx).1
  have hdiff := (fBinomial_diff_on_charSet_01 hx).symm.trans hxb
  rcases hb with rfl | rfl
  · have hxr0 : x ^ r = 0 :=
      (mul_eq_zero.mp (show (2 : F) * x ^ r = 0 by linear_combination -hdiff)).resolve_left h2
    have hx0 : x = 0 := pow_eq_zero_iff hr.ne' |>.mp hxr0
    simp [hx0] at hx_chi
  · have hxr1 : x ^ r = -1 := by
      have hmul : (2 : F) * (x ^ r + 1) = 0 := by linear_combination -hdiff
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left h2)
    have hchi_eq := congrArg (quadraticChar F) hxr1
    rw [map_pow, hx_chi, one_pow, chi_neg_one hq] at hchi_eq
    norm_num at hchi_eq

/-- **Lemma 3.5** (`\label{DU_lemma 01 le1}`, `D_{10}` vanishing): `D_{10}(b) = 0` for
`b ∈ {0, 2}` when `|F| ≡ 3 (mod 4)`, `0 < r`, and `gcd(r, |F| - 1) ∣ 2`. -/
theorem diffCharCount_one_zero_of_mem_zero_two (hq : Fintype.card F % 4 = 3) {r : ℕ} (hr : 0 < r)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) {b : F} (hb : b = 0 ∨ b = 2) :
    diffCharCount F r 1 0 b = 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (char_ne_two hq)
  rw [diffCharCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hxb
  obtain ⟨hx0_chi, hx1_chi⟩ := mem_charSet_one_zero.mp hx
  have hdiff := (fBinomial_diff_on_charSet_10 hx).symm.trans hxb
  rcases hb with rfl | rfl
  · have hxr0 : (x + 1) ^ r = 0 :=
      (mul_eq_zero.mp (show (2 : F) * (x + 1) ^ r = 0 by linear_combination hdiff)).resolve_left h2
    have hx10 : x + 1 = 0 := pow_eq_zero_iff hr.ne' |>.mp hxr0
    simp [hx10] at hx1_chi
  · have hxr1 : (x + 1) ^ r = 1 := by
      have hmul : (2 : F) * ((x + 1) ^ r - 1) = 0 := by linear_combination hdiff
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2)
    have hx1_ne : x + 1 ≠ 0 := fun h0 ↦ by simp [h0] at hx1_chi
    have hsq : (x + 1) ^ 2 = (1 : F) ^ 2 :=
      sq_eq_sq_of_pow_eq_of_gcd_dvd_two hgcd hx1_ne one_ne_zero (hxr1.trans (one_pow r).symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
    · have hx0 : x = 0 := add_right_cancel (h1.trans (zero_add 1).symm)
      simp [hx0] at hx0_chi
    · rw [h1, chi_neg_one hq] at hx1_chi
      norm_num at hx1_chi

/-- Exact formula for `δ_{F_r}(1, b)` when `b ≠ 0` (`\label{delta1b_eqn}`, eq. 10). -/
theorem diffTableCount_fBinomial_one_eq_of_ne_zero (hq : Fintype.card F % 4 = 3) {r : ℕ}
    (hr : 0 < r) (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) {b : F} (hb : b ≠ 0) :
    Function.diffTableCount (fBinomial F r) 1 b =
      diffCharCount F r 0 0 b +
        (if b = 2 then 1 else diffCharCount F r 0 1 b + diffCharCount F r 1 0 b) := by
  rw [diffTableCount_fBinomial_one_eq_sum_diffCharCount hq hr b,
    diffCharCount_one_one_eq hq r b]
  simp only [hb, ↓reduceIte, add_zero]
  split_ifs with hb2
  · rw [diffCharCount_zero_one_of_mem_zero_two hq hr (Or.inr hb2),
      diffCharCount_one_zero_of_mem_zero_two hq hr hgcd (Or.inr hb2)]
  · ring

/-- Upper bound `δ_{F_r}(1, b) ≤ D_{00}(b) + 1` for `b ≠ 0` (`\label{delta1b_inequal}`, eq. 8).
-/
theorem diffTableCount_fBinomial_one_le_diffCharCount_zero_zero_add_one
    (hq : Fintype.card F % 4 = 3) {r : ℕ} (hr : 0 < r)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) {b : F} (hb : b ≠ 0) :
    Function.diffTableCount (fBinomial F r) 1 b ≤ diffCharCount F r 0 0 b + 1 := by
  rw [diffTableCount_fBinomial_one_eq_of_ne_zero hq hr hgcd hb]
  split_ifs with hb2
  · exact le_rfl
  · have h01 := diffCharCount_zero_one_le_one hq hgcd b
    have h10 := diffCharCount_one_zero_le_one hq hgcd b
    rcases diffCharCount_zero_one_eq_zero_or_one_zero hq r b with h | h <;> omega

private lemma du_theorem_of_pos (hq : Fintype.card F % 4 = 3) {r : ℕ} (hr0 : 0 < r)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hsub : ∀ b : F, b ≠ 0 →
      ((charSet F 0 0).filter fun x : F ↦ (x + 1) ^ r - x ^ r = b).card ≤ 1) :
    (∀ b : F, b ≠ 0 → Function.diffTableCount (fBinomial F r) 1 b ≤ 2) ∧
      Function.differentialUniformity (fBinomial F r) = (Fintype.card F + 1) / 4 ∧
      Function.diffTableCount (fBinomial F r) 1 0 = (Fintype.card F + 1) / 4 ∧
      IsLocallyAPN (fBinomial F r) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (char_ne_two hq)
  have h_ne0 : ∀ b : F, b ≠ 0 → Function.diffTableCount (fBinomial F r) 1 b ≤ 2 := by
    intro b hb
    have h1 := diffTableCount_fBinomial_one_le_diffCharCount_zero_zero_add_one hq hr0 hgcd hb
    have h0 := diffCharCount_zero_zero_le_one hq hgcd hsub b
    omega
  have h_zero : Function.diffTableCount (fBinomial F r) 1 0 = (Fintype.card F + 1) / 4 := by
    rw [diffTableCount_fBinomial_one_eq_sum_diffCharCount hq hr0 0,
      diffCharCount_zero_zero_zero hq hgcd,
      diffCharCount_zero_one_of_mem_zero_two hq hr0 (Or.inl rfl),
      diffCharCount_one_zero_of_mem_zero_two hq hr0 hgcd (Or.inl rfl),
      diffCharCount_one_one_eq hq r 0]
    simp only [↓reduceIte, h2.symm]
    omega
  have h_du : Function.differentialUniformity (fBinomial F r) = (Fintype.card F + 1) / 4 := by
    refine le_antisymm ?_ ?_
    · rw [diffUniformity_eq_sup_one (fun a ha ↦ diffTableCount_fBinomial_eq_one_of_ne_zero hq r ha)]
      refine Finset.sup_le fun b _ ↦ ?_
      by_cases hb : b = 0
      · rw [hb, h_zero]
      · have h1 := diffTableCount_fBinomial_one_le_diffCharCount_zero_zero_add_one hq hr0 hgcd hb
        have h00_card : diffCharCount F r 0 0 b ≤ (Fintype.card F - 3) / 4 := by
          rw [diffCharCount_def, ← (card_charSet_of_mod_four_eq_three hq).1]
          exact Finset.card_filter_le _ _
        omega
    · rw [← h_zero]
      exact Function.le_differentialUniformity (fBinomial F r) one_ne_zero 0
  exact ⟨h_ne0, h_du, h_zero,
    isLocallyAPN_of_diffTableCount_one_le_two
      (fun a ha ↦ diffTableCount_fBinomial_eq_one_of_ne_zero hq r ha) h_ne0⟩

/-- **Theorem 3.1**: differential uniformity `(q + 1) / 4` and locally-APN
property of `F_r` over `F` with `|F| ≡ 3 (mod 4)`, `1 < r`, `gcd(r, |F| - 1) ∣ 2`, and at most
one solution in `S_{00}` to `(x + 1)^r - x^r = b` for every `b ≠ 0`. -/
theorem du_theorem (hq : Fintype.card F % 4 = 3) {r : ℕ} (hr : 1 < r)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hsub : ∀ b : F, b ≠ 0 →
      ((charSet F 0 0).filter fun x : F ↦ (x + 1) ^ r - x ^ r = b).card ≤ 1) :
    (∀ b : F, b ≠ 0 → Function.diffTableCount (fBinomial F r) 1 b ≤ 2) ∧
      Function.differentialUniformity (fBinomial F r) = (Fintype.card F + 1) / 4 ∧
      Function.diffTableCount (fBinomial F r) 1 0 = (Fintype.card F + 1) / 4 ∧
      IsLocallyAPN (fBinomial F r) :=
  du_theorem_of_pos hq (Nat.zero_lt_of_lt hr) hgcd hsub

/-- **Theorem 3.1** (Table 3, Row 1): `r = p^k + 1` with `|F| = p^n ≡ 3 (mod 4)` and `n` odd. -/
theorem du_theorem_table3_row1 (hq : Fintype.card F % 4 = 3) {p n : ℕ}
    (hp : ringChar F = p) (hcard : Fintype.card F = p ^ n) (hn : Odd n) (k : ℕ) :
    (∀ b : F, b ≠ 0 → Function.diffTableCount (fBinomial F (p ^ k + 1)) 1 b ≤ 2) ∧
      Function.differentialUniformity (fBinomial F (p ^ k + 1)) = (Fintype.card F + 1) / 4 ∧
      Function.diffTableCount (fBinomial F (p ^ k + 1)) 1 0 = (Fintype.card F + 1) / 4 ∧
      IsLocallyAPN (fBinomial F (p ^ k + 1)) := by
  have hchar_ne : ringChar F ≠ 2 := char_ne_two hq
  have : CharP F p := ringChar.of_eq hp
  have hp_pos : 0 < p := (CharP.char_is_prime F p).pos
  have hr : 1 < p ^ k + 1 := Nat.lt_add_of_pos_left (Nat.one_le_pow k p hp_pos)
  exact du_theorem hq hr (gcd_pow_add_one_card_sub_one_dvd_two hcard hn).2
    (fun b _ ↦ card_filter_charSet_00_pow_add_one_le_one hchar_ne hp hcard hn b)

/-- **Theorem 3.1** (Table 3, Row 2): `r = (3^k + 1) / 2` in characteristic `3` with `|F| = 3^n`,
`n` odd, and `gcd(k, n) = 1`. -/
theorem du_theorem_table3_row2 (hchar : ringChar F = 3) {n k : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) (hcop : Nat.gcd k n = 1) :
    (∀ b : F, b ≠ 0 → Function.diffTableCount (fBinomial F ((3 ^ k + 1) / 2)) 1 b ≤ 2) ∧
      Function.differentialUniformity (fBinomial F ((3 ^ k + 1) / 2)) =
        (Fintype.card F + 1) / 4 ∧
      Function.diffTableCount (fBinomial F ((3 ^ k + 1) / 2)) 1 0 = (Fintype.card F + 1) / 4 ∧
      IsLocallyAPN (fBinomial F ((3 ^ k + 1) / 2)) := by
  obtain ⟨hr, hgcd⟩ := gcd_coulterMatthews_card_sub_one_dvd_two hcard hn hcop
  exact du_theorem_of_pos (card_mod4_eq_three hcard hn) hr hgcd
    (fun b _ ↦ card_filter_charSet_00_coulterMatthews_le_one hchar hcard hcop b)

/-- **Theorem 3.1** (Table 3, Row 3): `r = 3` when `|F| ≡ 11 (mod 12)`. -/
theorem du_theorem_table3_row3 (hq : Fintype.card F % 12 = 11) :
    (∀ b : F, b ≠ 0 → Function.diffTableCount (fBinomial F 3) 1 b ≤ 2) ∧
      Function.differentialUniformity (fBinomial F 3) = (Fintype.card F + 1) / 4 ∧
      Function.diffTableCount (fBinomial F 3) 1 0 = (Fintype.card F + 1) / 4 ∧
      IsLocallyAPN (fBinomial F 3) :=
  du_theorem (by omega) (by decide) (gcd_three_card_sub_one_dvd_two hq).2
    (fun b _ ↦ card_filter_charSet_00_three_le_one hq b)

/-- **Theorem 3.1** (Table 3, Row 4): `r = (2 * |F| - 1) / 3` when `|F| ≡ 11 (mod 12)`. -/
theorem du_theorem_table3_row4 (hq : Fintype.card F % 12 = 11) :
    (∀ b : F, b ≠ 0 →
        Function.diffTableCount (fBinomial F ((2 * Fintype.card F - 1) / 3)) 1 b ≤ 2) ∧
      Function.differentialUniformity (fBinomial F ((2 * Fintype.card F - 1) / 3)) =
        (Fintype.card F + 1) / 4 ∧
      Function.diffTableCount (fBinomial F ((2 * Fintype.card F - 1) / 3)) 1 0 =
        (Fintype.card F + 1) / 4 ∧
      IsLocallyAPN (fBinomial F ((2 * Fintype.card F - 1) / 3)) :=
  du_theorem (by omega) (by omega) (gcd_invThree_card_sub_one_dvd_two hq).2
    (fun _ hb ↦ card_filter_charSet_00_invThree_le_one hq hb)

/-- **Theorem 3.1** (Table 3, Row 5): `r = (3^{(n + 1) / 2} - 1) / 2` in characteristic `3` with
`|F| = 3^n` and `n` odd. -/
theorem du_theorem_table3_row5 (hchar : ringChar F = 3) {n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) :
    (∀ b : F, b ≠ 0 →
        Function.diffTableCount (fBinomial F ((3 ^ ((n + 1) / 2) - 1) / 2)) 1 b ≤ 2) ∧
      Function.differentialUniformity (fBinomial F ((3 ^ ((n + 1) / 2) - 1) / 2)) =
        (Fintype.card F + 1) / 4 ∧
      Function.diffTableCount (fBinomial F ((3 ^ ((n + 1) / 2) - 1) / 2)) 1 0 =
        (Fintype.card F + 1) / 4 ∧
      IsLocallyAPN (fBinomial F ((3 ^ ((n + 1) / 2) - 1) / 2)) := by
  obtain ⟨hr, hgcd⟩ := gcd_dmmwHalf_card_sub_one_dvd_two hcard hn
  exact du_theorem_of_pos (card_mod4_eq_three hcard hn) hr hgcd
    (fun _ hb ↦ card_filter_charSet_00_dmmwHalf_le_one hchar hcard hn hb)

/-- **Theorem 3.1** (Table 3, Row 6): `r = (3^{n + 1} - 1) / 8` in characteristic `3` with
`|F| = 3^n` and `n` odd. -/
theorem du_theorem_table3_row6 (hchar : ringChar F = 3) {n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) :
    (∀ b : F, b ≠ 0 →
        Function.diffTableCount (fBinomial F ((3 ^ (n + 1) - 1) / 8)) 1 b ≤ 2) ∧
      Function.differentialUniformity (fBinomial F ((3 ^ (n + 1) - 1) / 8)) =
        (Fintype.card F + 1) / 4 ∧
      Function.diffTableCount (fBinomial F ((3 ^ (n + 1) - 1) / 8)) 1 0 =
        (Fintype.card F + 1) / 4 ∧
      IsLocallyAPN (fBinomial F ((3 ^ (n + 1) - 1) / 8)) := by
  obtain ⟨hr, hgcd⟩ := gcd_dmmwEighth_card_sub_one_dvd_two hcard hn
  exact du_theorem_of_pos (card_mod4_eq_three hcard hn) hr hgcd
    (fun _ hb ↦ card_filter_charSet_00_dmmwEighth_le_one hchar hcard hn hb)

private lemma du_theorem_of_fBinomial (hq : Fintype.card F % 4 = 3) (r : ℕ)
    (h : (∀ b : F, b ≠ 0 → Function.diffTableCount (fBinomial F r) 1 b ≤ 2) ∧
      Function.differentialUniformity (fBinomial F r) = (Fintype.card F + 1) / 4 ∧
      Function.diffTableCount (fBinomial F r) 1 0 = (Fintype.card F + 1) / 4 ∧
      IsLocallyAPN (fBinomial F r)) :
    (∀ b : F, b ≠ 0 → Function.diffTableCount (fParamBinomial F r (-1)) 1 b ≤ 2) ∧
      Function.differentialUniformity (fParamBinomial F r (-1)) =
        (Fintype.card F + 1) / 4 ∧
      Function.diffTableCount (fParamBinomial F r (-1)) 1 0 = (Fintype.card F + 1) / 4 ∧
      IsLocallyAPN (fParamBinomial F r (-1)) := by
  have h_ne0 : ∀ b : F, b ≠ 0 →
      Function.diffTableCount (fParamBinomial F r (-1)) 1 b ≤ 2 := by
    intro b hb
    rw [diffTableCount_fParamBinomial_neg_one_one hq r b]
    exact h.1 _ (mul_ne_zero (pow_ne_zero (r + 1) (neg_ne_zero.mpr one_ne_zero)) hb)
  have h_du : Function.differentialUniformity (fParamBinomial F r (-1)) =
      (Fintype.card F + 1) / 4 := by
    rw [← (affinelyEquivalent_fParamBinomial_neg_one_one hq r).diffUniformity_eq,
      ← fBinomial_eq_fParamBinomial]
    exact h.2.1
  have h_zero : Function.diffTableCount (fParamBinomial F r (-1)) 1 0 =
      (Fintype.card F + 1) / 4 := by
    rw [diffTableCount_fParamBinomial_neg_one_one hq r 0, mul_zero]
    exact h.2.2.1
  exact ⟨h_ne0, h_du, h_zero,
    isLocallyAPN_of_diffTableCount_one_le_two
      (fun a ha ↦ diffTableCount_fParamBinomial_eq_one_of_ne_zero hq r (-1) ha) h_ne0⟩

/-- **Theorem 3.1** (parameter `u = -1`): under the hypotheses of Theorem 3.1, `F_{r,-1}` is
locally-APN with `δ_{F_{r,-1}}(1, b) ≤ 2` (`b ≠ 0`) and
`δ_{F_{r,-1}} = δ_{F_{r,-1}}(1, 0) = (q + 1) / 4`. -/
theorem du_theorem_fParamBinomial_neg_one (hq : Fintype.card F % 4 = 3) {r : ℕ} (hr : 1 < r)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hsub : ∀ b : F, b ≠ 0 →
      ((charSet F 0 0).filter fun x : F ↦ (x + 1) ^ r - x ^ r = b).card ≤ 1) :
    (∀ b : F, b ≠ 0 → Function.diffTableCount (fParamBinomial F r (-1)) 1 b ≤ 2) ∧
      Function.differentialUniformity (fParamBinomial F r (-1)) =
        (Fintype.card F + 1) / 4 ∧
      Function.diffTableCount (fParamBinomial F r (-1)) 1 0 = (Fintype.card F + 1) / 4 ∧
      IsLocallyAPN (fParamBinomial F r (-1)) :=
  du_theorem_of_fBinomial hq r (du_theorem hq hr hgcd hsub)

/-- **Table 1, Row 11** (`\label{table_DU_Fru}`, `Locally-APNBinomialsR.tex:162`): for
`r = p^k + 1`, `u = ±1`, and `|F| = p^n ≡ 3 (mod 4)` (`n` odd), `F_{r,u}` is locally-APN with
`δ_{F_{r,u}} = (q + 1) / 4`. -/
theorem du_theorem_table1_row11 (hq : Fintype.card F % 4 = 3) {p n : ℕ}
    (hp : ringChar F = p) (hcard : Fintype.card F = p ^ n) (hn : Odd n) (k : ℕ)
    {u : F} (hu : u = 1 ∨ u = -1) :
    (∀ b : F, b ≠ 0 → Function.diffTableCount (fParamBinomial F (p ^ k + 1) u) 1 b ≤ 2) ∧
      Function.differentialUniformity (fParamBinomial F (p ^ k + 1) u) =
        (Fintype.card F + 1) / 4 ∧
      Function.diffTableCount (fParamBinomial F (p ^ k + 1) u) 1 0 = (Fintype.card F + 1) / 4 ∧
      IsLocallyAPN (fParamBinomial F (p ^ k + 1) u) := by
  rcases hu with rfl | rfl
  · simpa only [← fBinomial_eq_fParamBinomial] using du_theorem_table3_row1 hq hp hcard hn k
  · exact du_theorem_of_fBinomial hq _ (du_theorem_table3_row1 hq hp hcard hn k)

/-- **Table 1, Row 12** (`\label{table_DU_Fru}`, `Locally-APNBinomialsR.tex:163`): for
`r = (3^k + 1) / 2`, `u = ±1`, characteristic `3`, `|F| = 3^n` (`n` odd), and `gcd(k, n) = 1`,
`F_{r,u}` is locally-APN with `δ_{F_{r,u}} = (q + 1) / 4`. (Sharpness of `gcd(k, n) = 1` is
witnessed by `coulterMatthews_coprime_sharpness_gf3pow9` in `ErrataWitnesses.lean`.) -/
theorem du_theorem_table1_row12 (hchar : ringChar F = 3) {n k : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) (hcop : Nat.gcd k n = 1)
    {u : F} (hu : u = 1 ∨ u = -1) :
    (∀ b : F, b ≠ 0 →
        Function.diffTableCount (fParamBinomial F ((3 ^ k + 1) / 2) u) 1 b ≤ 2) ∧
      Function.differentialUniformity (fParamBinomial F ((3 ^ k + 1) / 2) u) =
        (Fintype.card F + 1) / 4 ∧
      Function.diffTableCount (fParamBinomial F ((3 ^ k + 1) / 2) u) 1 0 =
        (Fintype.card F + 1) / 4 ∧
      IsLocallyAPN (fParamBinomial F ((3 ^ k + 1) / 2) u) := by
  rcases hu with rfl | rfl
  · simpa only [← fBinomial_eq_fParamBinomial] using du_theorem_table3_row2 hchar hcard hn hcop
  · exact du_theorem_of_fBinomial (card_mod4_eq_three hcard hn) _
      (du_theorem_table3_row2 hchar hcard hn hcop)

/-- **Table 1, Row 13** (`\label{table_DU_Fru}`, `Locally-APNBinomialsR.tex:164`): for `r = 3`,
`u = ±1`, and `|F| ≡ 11 (mod 12)`, `F_{3,u}` is locally-APN with `δ_{F_{3,u}} = (q + 1) / 4`. -/
theorem du_theorem_table1_row13 (hq : Fintype.card F % 12 = 11) {u : F} (hu : u = 1 ∨ u = -1) :
    (∀ b : F, b ≠ 0 → Function.diffTableCount (fParamBinomial F 3 u) 1 b ≤ 2) ∧
      Function.differentialUniformity (fParamBinomial F 3 u) = (Fintype.card F + 1) / 4 ∧
      Function.diffTableCount (fParamBinomial F 3 u) 1 0 = (Fintype.card F + 1) / 4 ∧
      IsLocallyAPN (fParamBinomial F 3 u) := by
  rcases hu with rfl | rfl
  · simpa only [← fBinomial_eq_fParamBinomial] using du_theorem_table3_row3 hq
  · exact du_theorem_of_fBinomial (by omega) _ (du_theorem_table3_row3 hq)

/-- **Table 1, Row 14** (`\label{table_DU_Fru}`, `Locally-APNBinomialsR.tex:165`): for
`r = (2 * |F| - 1) / 3`, `u = ±1`, and `|F| ≡ 11 (mod 12)`, `F_{r,u}` is locally-APN with
`δ_{F_{r,u}} = (q + 1) / 4`. -/
theorem du_theorem_table1_row14 (hq : Fintype.card F % 12 = 11) {u : F} (hu : u = 1 ∨ u = -1) :
    (∀ b : F, b ≠ 0 →
        Function.diffTableCount (fParamBinomial F ((2 * Fintype.card F - 1) / 3) u) 1 b ≤ 2) ∧
      Function.differentialUniformity (fParamBinomial F ((2 * Fintype.card F - 1) / 3) u) =
        (Fintype.card F + 1) / 4 ∧
      Function.diffTableCount (fParamBinomial F ((2 * Fintype.card F - 1) / 3) u) 1 0 =
        (Fintype.card F + 1) / 4 ∧
      IsLocallyAPN (fParamBinomial F ((2 * Fintype.card F - 1) / 3) u) := by
  rcases hu with rfl | rfl
  · simpa only [← fBinomial_eq_fParamBinomial] using du_theorem_table3_row4 hq
  · exact du_theorem_of_fBinomial (by omega) _ (du_theorem_table3_row4 hq)

/-- **Table 1, Row 15** (`\label{table_DU_Fru}`, `Locally-APNBinomialsR.tex:166`): for
`r = (3^{(n + 1) / 2} - 1) / 2`, `u = ±1`, characteristic `3`, and `|F| = 3^n` (`n` odd),
`F_{r,u}` is locally-APN with `δ_{F_{r,u}} = (q + 1) / 4`. -/
theorem du_theorem_table1_row15 (hchar : ringChar F = 3) {n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) {u : F} (hu : u = 1 ∨ u = -1) :
    (∀ b : F, b ≠ 0 →
        Function.diffTableCount
          (fParamBinomial F ((3 ^ ((n + 1) / 2) - 1) / 2) u) 1 b ≤ 2) ∧
      Function.differentialUniformity
          (fParamBinomial F ((3 ^ ((n + 1) / 2) - 1) / 2) u) =
        (Fintype.card F + 1) / 4 ∧
      Function.diffTableCount (fParamBinomial F ((3 ^ ((n + 1) / 2) - 1) / 2) u) 1 0 =
        (Fintype.card F + 1) / 4 ∧
      IsLocallyAPN (fParamBinomial F ((3 ^ ((n + 1) / 2) - 1) / 2) u) := by
  rcases hu with rfl | rfl
  · simpa only [← fBinomial_eq_fParamBinomial] using du_theorem_table3_row5 hchar hcard hn
  · exact du_theorem_of_fBinomial (card_mod4_eq_three hcard hn) _
      (du_theorem_table3_row5 hchar hcard hn)

/-- **Table 1, Row 16** (`\label{table_DU_Fru}`, `Locally-APNBinomialsR.tex:167`): for
`r = (3^{n + 1} - 1) / 8`, `u = ±1`, characteristic `3`, and `|F| = 3^n` (`n` odd),
`F_{r,u}` is locally-APN with `δ_{F_{r,u}} = (q + 1) / 4`. -/
theorem du_theorem_table1_row16 (hchar : ringChar F = 3) {n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) {u : F} (hu : u = 1 ∨ u = -1) :
    (∀ b : F, b ≠ 0 →
        Function.diffTableCount (fParamBinomial F ((3 ^ (n + 1) - 1) / 8) u) 1 b ≤ 2) ∧
      Function.differentialUniformity (fParamBinomial F ((3 ^ (n + 1) - 1) / 8) u) =
        (Fintype.card F + 1) / 4 ∧
      Function.diffTableCount (fParamBinomial F ((3 ^ (n + 1) - 1) / 8) u) 1 0 =
        (Fintype.card F + 1) / 4 ∧
      IsLocallyAPN (fParamBinomial F ((3 ^ (n + 1) - 1) / 8) u) := by
  rcases hu with rfl | rfl
  · simpa only [← fBinomial_eq_fParamBinomial] using du_theorem_table3_row6 hchar hcard hn
  · exact du_theorem_of_fBinomial (card_mod4_eq_three hcard hn) _
      (du_theorem_table3_row6 hchar hcard hn)

end DifferentialUniformity

end Papers.arxiv_2512_17603
