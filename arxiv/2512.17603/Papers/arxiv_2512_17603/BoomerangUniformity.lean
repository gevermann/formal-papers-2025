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

public import Papers.arxiv_2512_17603.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_17603.BoomerangUniformityLemmas
import Papers.arxiv_2512_17603.CharDecomp
import Papers.arxiv_2512_17603.Preliminaries
import Papers.arxiv_2512_17603.TableThreeBounds

/-!
# Section 4.1: Boomerang Uniformity of Locally-APN Binomials

This module formalizes Theorem 4.1, Table 2 Rows 6–11, and Table 3 corollaries from Section 4.1
of Koo, Kwon, Ko, and Kim (`arXiv:2512.17603v2`), proving that
`F_r(x) = x ^ r * (1 + χ(x))` and `F_{r,-1}` have boomerang uniformity at most `2` over `𝔽_q`
with `q ≡ 3 (mod 4)` whenever `gcd(r, q - 1) ∣ 2` and `D_{00}(b) ≤ 1` for all `b ≠ 0`, together
with explicit specializations to all six exponent families of Table 3.

## Main declarations

- `Papers.arxiv_2512_17603.bu_theorem` (Theorem 4.1)
- `Papers.arxiv_2512_17603.bu_theorem_fParamBinomial_neg_one`
- `Papers.arxiv_2512_17603.bu_theorem_table3_row1`
- `Papers.arxiv_2512_17603.bu_theorem_table3_row2`
- `Papers.arxiv_2512_17603.bu_theorem_table3_row3`
- `Papers.arxiv_2512_17603.bu_theorem_table3_row4`
- `Papers.arxiv_2512_17603.bu_theorem_table3_row5`
- `Papers.arxiv_2512_17603.bu_theorem_table3_row6`

## Source correspondence

- `Locally-APNBinomialsR.tex`: `\label{subsec_BU_Fr}`, Theorem 4.1,
  Table 2 Rows 6–11 (`\label{table_BU_Fr}`, lines 234–239), and Table 3 (`\label{table_r}`,
  lines 398–412); Table 3 Row 2 and Table 2 Row 7 include `gcd(k, n) = 1` (witnessed sharp by
  `coulterMatthews_coprime_sharpness_gf27` in `ErrataWitnesses.lean`).

## Formalization Notes

- Table 2 Row 10 (`Locally-APNBinomialsR.tex:238`) prints `(3^{n+1}-1)/2` in place of Table 3 Row 5
  `(3^{(n+1)/2}-1)/2` (`Locally-APNBinomialsR.tex:406`); repaired in `bu_theorem_table3_row5`
  (`table2_row10_counterexample_gf27` in `ErrataWitnesses.lean`; see `README.md`).
-/

public section

namespace Papers.arxiv_2512_17603

open Finset

section Theorem4_1

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma sum_boomerangCharCount_le_two
    (hq : Fintype.card F % 4 = 3) {r : ℕ} (hr : 0 < r)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) {b : F} (hb : b ≠ 0)
    (hD00 : ∀ c : F, c ≠ 0 → diffCharCount F r 0 0 c ≤ 1) :
    (∑ i ∈ range 2, ∑ j ∈ range 2, ∑ k ∈ range 2, ∑ l ∈ range 2,
      boomerangCharCount F r i j k l b) ≤ 2 := by
  have hS11_l : ∀ k l : ℕ, boomerangCharCount F r 1 1 k l b = 0 := fun k l ↦
    boomerangCharCount_eq_zero_of_imp fun _ _ hx _ h1 h2 ↦
      (no_boomerang_sol_of_mem_charSet_one_one_or_neg_one hq hr hgcd hb h1 h2).1 hx
  have hS11_r : ∀ i j : ℕ, boomerangCharCount F r i j 1 1 b = 0 := fun i j ↦
    boomerangCharCount_eq_zero_of_imp fun _ _ _ hy h1 h2 ↦
      (no_boomerang_sol_of_mem_charSet_one_one_or_neg_one hq hr hgcd hb h1 h2).2.2.1 hy
  obtain ⟨hc1, hc2, hc3, hc4⟩ := boomerangCharCount_eq_zero_of_cross hq r hb
  have h0000 := boomerangCharCount_zero_zero_zero_zero_eq_zero hq r hgcd hb hD00
  have hasym := boomerangCharCount_asymmetry hq r b
  obtain ⟨h1, h2, h3, h4⟩ := boomerangCharCount_le_one_off_diag hq r hgcd b
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hS11_l, hS11_r, hc1, hc2, hc3, hc4,
    h0000]
  omega

private lemma boomerangCount_one_neg (r : ℕ) (b : F) :
    boomerangCount (fBinomial F r) 1 (-b) = boomerangCount (fBinomial F r) 1 b := by
  rw [boomerangCount_eq_card_filter, boomerangCount_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ Prod.swap p) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun q hq ↦ ?_)
  · obtain ⟨_, h1, h2⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩ <;> dsimp [Prod.swap]
    · linear_combination -h1
    · linear_combination -h2
  · obtain ⟨_, h1, h2⟩ := mem_filter.mp hq
    refine ⟨Prod.swap q, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, Prod.swap_swap q⟩ <;>
      dsimp [Prod.swap]
    · linear_combination -h1
    · linear_combination -h2

private lemma zero_sol_characterize
    (hq : Fintype.card F % 4 = 3) {r : ℕ} (hr : 0 < r)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) {b y : F} (hb : b ≠ 0)
    (hy1 : fBinomial F r 0 - fBinomial F r y = b)
    (hy2 : fBinomial F r (0 + 1) - fBinomial F r (y + 1) = b) :
    y ∈ charSet F 0 0 ∧ fBinomial F r (y + 1) - fBinomial F r y = 2 ∧
      b = -2 * y ^ r ∧ quadraticChar F (b / 2) = -1 := by
  have h2_ne : (2 : F) ≠ 0 := Ring.two_ne_zero (char_ne_two hq)
  obtain ⟨_, _, hy_n11, hy_n1⟩ :=
    no_boomerang_sol_of_mem_charSet_one_one_or_neg_one hq hr hgcd hb hy1 hy2
  have hy_ne0 : y ≠ 0 := by
    rintro rfl; rw [sub_self] at hy1; exact hb hy1.symm
  have hy_n10 : y ∉ charSet F 1 0 := by
    intro h10
    rw [fBinomial_zero hr, fBinomial_eq_zero_of_char_eq_neg_one (mem_charSet_one_zero.mp h10).1,
      sub_zero] at hy1
    exact hb hy1.symm
  have hy_n01 : y ∉ charSet F 0 1 := by
    intro h01
    obtain ⟨hy0, hy1'⟩ := mem_charSet_zero_one.mp h01
    rw [fBinomial_zero hr, fBinomial_eq_two_mul_of_char_eq_one hy0, zero_sub] at hy1
    rw [zero_add, fBinomial_apply, one_pow, MulChar.map_one, Int.cast_one,
      fBinomial_eq_zero_of_char_eq_neg_one hy1', sub_zero] at hy2
    have hb2 : b = 2 := by linear_combination -hy2
    have hyr : y ^ r = -1 := mul_left_cancel₀ h2_ne (by linear_combination -hy1 - hb2)
    by_cases hev : Even r
    · obtain ⟨m, rfl⟩ := hev
      have hsq : IsSquare (-1 : F) := ⟨y ^ m, by rw [← hyr, ← pow_add, ← two_mul, mul_comm]⟩
      exact FiniteField.isSquare_neg_one_iff.mp hsq hq
    · have hodd : Odd r := Nat.not_even_iff_odd.mp hev
      have hgcd1 : Nat.gcd r (Fintype.card F - 1) = 1 := by
        have hle : Nat.gcd r (Fintype.card F - 1) ≤ 2 := Nat.le_of_dvd (by decide) hgcd
        obtain ⟨d, hd⟩ := hgcd
        have hdvd_r := Nat.gcd_dvd_left r (Fintype.card F - 1)
        rcases Nat.eq_zero_or_pos (Nat.gcd r (Fintype.card F - 1)) with hg0 | hgpos
        · simp [hg0] at hd
        · interval_cases h : Nat.gcd r (Fintype.card F - 1)
          · rfl
          · exact absurd (Nat.odd_iff.mp hodd) (by omega)
      have hny_r : (-y) ^ r = 1 := by rw [hodd.neg_pow, hyr, neg_neg]
      have hny_q : (-y) ^ (Fintype.card F - 1) = 1 :=
        FiniteField.pow_card_sub_one_eq_one (-y) (neg_ne_zero.mpr hy_ne0)
      have hny1 : (-y) ^ 1 = 1 := by
        rw [← hgcd1]; exact pow_gcd_eq_one.mpr ⟨hny_r, hny_q⟩
      rw [pow_one] at hny1
      exact hy_n1 (by linear_combination -hny1)
  have hy00 : y ∈ charSet F 0 0 := by
    rcases mem_charSet_cases y with rfl | rfl | h | h | h | h
    · exact absurd rfl hy_ne0
    · exact absurd rfl hy_n1
    · exact h
    · exact absurd h hy_n01
    · exact absurd h hy_n10
    · exact absurd h hy_n11
  obtain ⟨hy0, hy1'⟩ := mem_charSet_zero_zero.mp hy00
  rw [fBinomial_zero hr, fBinomial_eq_two_mul_of_char_eq_one hy0, zero_sub] at hy1
  rw [zero_add, fBinomial_apply, one_pow, MulChar.map_one, Int.cast_one,
    fBinomial_eq_two_mul_of_char_eq_one hy1'] at hy2
  have hb_eq : b = -2 * y ^ r := by linear_combination -hy1
  have hdiff : fBinomial F r (y + 1) - fBinomial F r y = 2 := by
    rw [fBinomial_diff_on_charSet_00 hy00]; linear_combination -hy2 + hy1
  have hb2 : b / 2 = -(y ^ r) := by rw [hb_eq]; field_simp
  have hchi_b : quadraticChar F (b / 2) = -1 := by
    rw [hb2, chi_neg_eq hq, map_pow, hy0, one_pow]
  exact ⟨hy00, hdiff, hb_eq, hchi_b⟩

private lemma boomerangCount_one_le_two_of_zero_sol
    (hq : Fintype.card F % 4 = 3) {r : ℕ} (hr : 0 < r)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) {b : F} (hb : b ≠ 0)
    (hD00 : ∀ c : F, c ≠ 0 → diffCharCount F r 0 0 c ≤ 1)
    {θ : F} (hθ1 : fBinomial F r 0 - fBinomial F r θ = b)
    (hθ2 : fBinomial F r (0 + 1) - fBinomial F r (θ + 1) = b) :
    boomerangCount (fBinomial F r) 1 b ≤ 2 := by
  have h2_ne : (2 : F) ≠ 0 := Ring.two_ne_zero (char_ne_two hq)
  obtain ⟨hθ00, hθ_diff, hb_eq, hchi_b⟩ := zero_sol_characterize hq hr hgcd hb hθ1 hθ2
  have hB0001 : boomerangCharCount F r 0 0 0 1 b = 0 := by
    refine boomerangCharCount_eq_zero_of_imp fun x y hx hy _ h2 ↦ ?_
    obtain ⟨_, hx1⟩ := mem_charSet_zero_zero.mp hx
    obtain ⟨_, hy1⟩ := mem_charSet_zero_one.mp hy
    rw [fBinomial_eq_two_mul_of_char_eq_one hx1,
      fBinomial_eq_zero_of_char_eq_neg_one hy1, sub_zero] at h2
    have hb2 : b / 2 = (x + 1) ^ r := by rw [← h2]; field_simp
    rw [hb2, map_pow, hx1, one_pow] at hchi_b
    norm_num at hchi_b
  have hB0010 : boomerangCharCount F r 0 0 1 0 b = 0 := by
    refine boomerangCharCount_eq_zero_of_imp fun x y hx hy h1 _ ↦ ?_
    obtain ⟨hx0, _⟩ := mem_charSet_zero_zero.mp hx
    obtain ⟨hy0, _⟩ := mem_charSet_one_zero.mp hy
    rw [fBinomial_eq_two_mul_of_char_eq_one hx0,
      fBinomial_eq_zero_of_char_eq_neg_one hy0, sub_zero] at h1
    have hb2 : b / 2 = x ^ r := by rw [← h1]; field_simp
    rw [hb2, map_pow, hx0, one_pow] at hchi_b
    norm_num at hchi_b
  have hB1000 : boomerangCharCount F r 1 0 0 0 b = 0 := by
    refine boomerangCharCount_eq_zero_of_imp fun x y hx hy h1 h2 ↦ ?_
    obtain ⟨hx0, hx1⟩ := mem_charSet_one_zero.mp hx
    obtain ⟨hy0, hy1⟩ := mem_charSet_zero_zero.mp hy
    rw [fBinomial_eq_zero_of_char_eq_neg_one hx0,
      fBinomial_eq_two_mul_of_char_eq_one hy0, zero_sub] at h1
    have hy_eq : y = θ := eq_of_char_eq_one_of_pow_eq hq hgcd hy0
      (mem_charSet_zero_zero.mp hθ00).1
      (mul_left_cancel₀ h2_ne (by linear_combination -h1 - hb_eq))
    rw [fBinomial_eq_two_mul_of_char_eq_one hx1,
      fBinomial_eq_two_mul_of_char_eq_one hy1, hy_eq] at h2
    have hθ_rel : 2 * ((θ + 1) ^ r - θ ^ r) = 2 := by
      rw [← fBinomial_diff_on_charSet_00 hθ00]; exact hθ_diff
    have hx_pow : (x + 1) ^ r = 1 ^ r := by
      rw [one_pow]
      exact mul_left_cancel₀ h2_ne (by linear_combination h2 + hb_eq + hθ_rel)
    have hx_eq0 : x = 0 := add_right_cancel
      (eq_of_char_eq_one_of_pow_eq hq hgcd hx1
        (by rw [zero_add]; exact MulChar.map_one _)
        (by rw [zero_add]; exact hx_pow))
    rw [hx_eq0, quadraticChar_zero] at hx0
    norm_num at hx0
  have hS11_l : ∀ k l : ℕ, boomerangCharCount F r 1 1 k l b = 0 := fun k l ↦
    boomerangCharCount_eq_zero_of_imp fun _ _ hx _ h1 h2 ↦
      (no_boomerang_sol_of_mem_charSet_one_one_or_neg_one hq hr hgcd hb h1 h2).1 hx
  have hS11_r : ∀ i j : ℕ, boomerangCharCount F r i j 1 1 b = 0 := fun i j ↦
    boomerangCharCount_eq_zero_of_imp fun _ _ _ hy h1 h2 ↦
      (no_boomerang_sol_of_mem_charSet_one_one_or_neg_one hq hr hgcd hb h1 h2).2.2.1 hy
  obtain ⟨hc1, hc2, hc3, hc4⟩ := boomerangCharCount_eq_zero_of_cross hq r hb
  have h0000 := boomerangCharCount_zero_zero_zero_zero_eq_zero hq r hgcd hb hD00
  have h0100 := (boomerangCharCount_le_one_off_diag hq r hgcd b).2.2.1
  have hbd_le : ((Finset.univ.filter fun p : F × F ↦
      (p.1 = 0 ∨ p.1 = -1 ∨ p.2 = 0 ∨ p.2 = -1) ∧
      (fBinomial F r p.1 - fBinomial F r p.2 = b ∧
        fBinomial F r (p.1 + 1) - fBinomial F r (p.2 + 1) = b))).card ≤ 1 := by
    refine le_trans (Finset.card_le_card (t := ({(0, θ)} : Finset (F × F))) ?_) (by simp)
    rintro ⟨x, y⟩ hp
    obtain ⟨hp_bd, h1, h2⟩ := (mem_filter.mp hp).2
    obtain ⟨_, hx_n1, _, hy_n1⟩ :=
      no_boomerang_sol_of_mem_charSet_one_one_or_neg_one hq hr hgcd hb h1 h2
    have hy_ne0 : y ≠ 0 := by
      rintro rfl
      have hneg := (zero_sol_characterize hq hr hgcd (neg_ne_zero.mpr hb)
        ((neg_sub _ _).symm.trans (congrArg Neg.neg h1))
        ((neg_sub _ _).symm.trans (congrArg Neg.neg h2))).2.2.2
      rw [neg_div, chi_neg_eq hq, hchi_b] at hneg
      norm_num at hneg
    have hx0 : x = 0 := by
      rcases hp_bd with rfl | h | rfl | h
      · rfl
      · exact absurd h hx_n1
      · exact absurd rfl hy_ne0
      · exact absurd h hy_n1
    subst hx0
    obtain ⟨hy00, hy_diff, _, _⟩ := zero_sol_characterize hq hr hgcd hb h1 h2
    have hD2 : ((charSet F 0 0).filter
        fun z : F ↦ fBinomial F r (z + 1) - fBinomial F r z = 2).card ≤ 1 := by
      simpa [diffCharCount_def] using hD00 2 h2_ne
    have hy_eq : y = θ := Finset.card_le_one.mp hD2
      _ (mem_filter.mpr ⟨hy00, hy_diff⟩) _ (mem_filter.mpr ⟨hθ00, hθ_diff⟩)
    simp [hy_eq]
  rw [boomerangCount_fBinomial_one_decomp b]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hS11_l, hS11_r, hc1, hc2, hc3, hc4,
    h0000, hB0001, hB0010, hB1000]
  omega

private lemma boomerangCount_fBinomial_one_le_two
    (hq : Fintype.card F % 4 = 3) {r : ℕ} (hr : 0 < r)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) {b : F} (hb : b ≠ 0)
    (hD00 : ∀ c : F, c ≠ 0 → diffCharCount F r 0 0 c ≤ 1) :
    boomerangCount (fBinomial F r) 1 b ≤ 2 := by
  classical
  by_cases h0y : ∃ y : F, fBinomial F r 0 - fBinomial F r y = b ∧
      fBinomial F r (0 + 1) - fBinomial F r (y + 1) = b
  · obtain ⟨θ, hθ1, hθ2⟩ := h0y
    exact boomerangCount_one_le_two_of_zero_sol hq hr hgcd hb hD00 hθ1 hθ2
  · by_cases hx0 : ∃ x : F, fBinomial F r x - fBinomial F r 0 = b ∧
        fBinomial F r (x + 1) - fBinomial F r (0 + 1) = b
    · obtain ⟨θ, hθ1, hθ2⟩ := hx0
      rw [← boomerangCount_one_neg r b]
      exact boomerangCount_one_le_two_of_zero_sol hq hr hgcd (neg_ne_zero.mpr hb) hD00
        ((neg_sub _ _).symm.trans (congrArg Neg.neg hθ1))
        ((neg_sub _ _).symm.trans (congrArg Neg.neg hθ2))
    · have hbd_empty : (Finset.univ.filter fun p : F × F ↦
          (p.1 = 0 ∨ p.1 = -1 ∨ p.2 = 0 ∨ p.2 = -1) ∧
          (fBinomial F r p.1 - fBinomial F r p.2 = b ∧
            fBinomial F r (p.1 + 1) - fBinomial F r (p.2 + 1) = b)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro ⟨x, y⟩ _ ⟨hbd, h1, h2⟩
        obtain ⟨_, hx_n1, _, hy_n1⟩ :=
          no_boomerang_sol_of_mem_charSet_one_one_or_neg_one hq hr hgcd hb h1 h2
        rcases hbd with rfl | h | rfl | h
        · exact h0y ⟨y, h1, h2⟩
        · exact hx_n1 h
        · exact hx0 ⟨x, h1, h2⟩
        · exact hy_n1 h
      rw [boomerangCount_fBinomial_one_decomp b, hbd_empty, Finset.card_empty, add_zero]
      exact sum_boomerangCharCount_le_two hq hr hgcd hb hD00

/-- **Theorem 4.1**: if `q ≡ 3 (mod 4)`, `0 < r`, `gcd(r, q - 1) ∣ 2`,
and `D_{00}(b) ≤ 1` for all `b ≠ 0`, then `β_{F_r} ≤ 2`. -/
theorem bu_theorem
    (hq : Fintype.card F % 4 = 3) {r : ℕ} (hr : 0 < r)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hD00 : ∀ b : F, b ≠ 0 → diffCharCount F r 0 0 b ≤ 1) :
    boomerangUniformity (fBinomial F r) ≤ 2 := by
  refine boomerangUniformity_le_of_forall fun a ha b hb ↦ ?_
  have heq := boomerangCount_fParamBinomial_eq hq r 1 ha b
  rw [← fBinomial_eq_fParamBinomial] at heq
  rw [heq]
  split_ifs
  · exact boomerangCount_fBinomial_one_le_two hq hr hgcd
      (div_ne_zero hb (pow_ne_zero r ha)) hD00
  · exact boomerangCount_fBinomial_one_le_two hq hr hgcd
      (div_ne_zero hb (mul_ne_zero (pow_ne_zero r (neg_ne_zero.mpr one_ne_zero))
        (pow_ne_zero r ha))) hD00

/-- **Theorem 4.1** (parameter `u = -1`): under the hypotheses of Theorem 4.1,
`β_{F_{r,-1}} ≤ 2` by affine equivalence with `F_r`. -/
theorem bu_theorem_fParamBinomial_neg_one
    (hq : Fintype.card F % 4 = 3) {r : ℕ} (hr : 0 < r)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hD00 : ∀ b : F, b ≠ 0 → diffCharCount F r 0 0 b ≤ 1) :
    boomerangUniformity (fParamBinomial F r (-1)) ≤ 2 := by
  rw [(affinelyEquivalent_fParamBinomial_neg_one_one hq r).boomerangUniformity_eq.symm,
    ← fBinomial_eq_fParamBinomial]
  exact bu_theorem hq hr hgcd hD00

/-- **Theorem 4.1** (Table 3 Row 1 / Table 2 Row 6): `β_{F_{p^k + 1}} ≤ 2` for
`|F| = p^n ≡ 3 (mod 4)` with `n` odd. -/
theorem bu_theorem_table3_row1
    (hq : Fintype.card F % 4 = 3) {p n : ℕ} (hp : ringChar F = p)
    (hcard : Fintype.card F = p ^ n) (hn : Odd n) (k : ℕ) :
    boomerangUniformity (fBinomial F (p ^ k + 1)) ≤ 2 := by
  obtain ⟨hr, hgcd⟩ := gcd_pow_add_one_card_sub_one_dvd_two hcard hn
  exact bu_theorem hq hr hgcd fun b hb ↦
    diffCharCount_zero_zero_le_one_of_sub_pow_le_one (char_ne_two hq)
      (fun _ _ ↦ card_filter_charSet_00_pow_add_one_le_one (char_ne_two hq) hp hcard hn _) hb

/-- **Theorem 4.1** (Table 3 Row 2 / Table 2 Row 7): `β_{F_{(3^k + 1)/2}} ≤ 2` in characteristic
`3` for `|F| = 3^n`, `n` odd, and `gcd(k, n) = 1`. -/
theorem bu_theorem_table3_row2
    (hchar : ringChar F = 3) {n k : ℕ} (hcard : Fintype.card F = 3 ^ n)
    (hn : Odd n) (hcop : Nat.gcd k n = 1) :
    boomerangUniformity (fBinomial F ((3 ^ k + 1) / 2)) ≤ 2 := by
  have hq := card_mod4_eq_three hcard hn
  obtain ⟨hr, hgcd⟩ := gcd_coulterMatthews_card_sub_one_dvd_two hcard hn hcop
  exact bu_theorem hq hr hgcd fun b hb ↦
    diffCharCount_zero_zero_le_one_of_sub_pow_le_one (char_ne_two hq)
      (fun _ _ ↦ card_filter_charSet_00_coulterMatthews_le_one hchar hcard hcop _) hb

/-- **Theorem 4.1** (Table 3 Row 3 / Table 2 Row 8): `β_{F_3} ≤ 2` when `|F| ≡ 11 (mod 12)`. -/
theorem bu_theorem_table3_row3
    (hq : Fintype.card F % 12 = 11) :
    boomerangUniformity (fBinomial F 3) ≤ 2 := by
  have hq4 : Fintype.card F % 4 = 3 := by omega
  obtain ⟨hr, hgcd⟩ := gcd_three_card_sub_one_dvd_two hq
  exact bu_theorem hq4 hr hgcd fun b hb ↦
    diffCharCount_zero_zero_le_one_of_sub_pow_le_one (char_ne_two hq4)
      (fun _ _ ↦ card_filter_charSet_00_three_le_one hq _) hb

/-- **Theorem 4.1** (Table 3 Row 4 / Table 2 Row 9): `β_{F_{(2|F| - 1)/3}} ≤ 2` when
`|F| ≡ 11 (mod 12)`. -/
theorem bu_theorem_table3_row4
    (hq : Fintype.card F % 12 = 11) :
    boomerangUniformity (fBinomial F ((2 * Fintype.card F - 1) / 3)) ≤ 2 := by
  have hq4 : Fintype.card F % 4 = 3 := by omega
  obtain ⟨hr, hgcd⟩ := gcd_invThree_card_sub_one_dvd_two hq
  exact bu_theorem hq4 hr hgcd fun b hb ↦
    diffCharCount_zero_zero_le_one_of_sub_pow_le_one (char_ne_two hq4)
      (fun _ hc ↦ card_filter_charSet_00_invThree_le_one hq hc) hb

/-- **Theorem 4.1** (Table 3 Row 5 / Table 2 Row 10 repaired): `β_{F_{(3^{(n+1)/2} - 1)/2}} ≤ 2`
in characteristic `3` for `|F| = 3^n` with `n` odd. -/
theorem bu_theorem_table3_row5
    (hchar : ringChar F = 3) {n : ℕ} (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) :
    boomerangUniformity (fBinomial F ((3 ^ ((n + 1) / 2) - 1) / 2)) ≤ 2 := by
  have hq := card_mod4_eq_three hcard hn
  obtain ⟨hr, hgcd⟩ := gcd_dmmwHalf_card_sub_one_dvd_two hcard hn
  exact bu_theorem hq hr hgcd fun b hb ↦
    diffCharCount_zero_zero_le_one_of_sub_pow_le_one (char_ne_two hq)
      (fun _ hc ↦ card_filter_charSet_00_dmmwHalf_le_one hchar hcard hn hc) hb

/-- **Theorem 4.1** (Table 3 Row 6 / Table 2 Row 11): `β_{F_{(3^{n+1} - 1)/8}} ≤ 2` in
characteristic `3` for `|F| = 3^n` with `n` odd. -/
theorem bu_theorem_table3_row6
    (hchar : ringChar F = 3) {n : ℕ} (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) :
    boomerangUniformity (fBinomial F ((3 ^ (n + 1) - 1) / 8)) ≤ 2 := by
  have hq := card_mod4_eq_three hcard hn
  obtain ⟨hr, hgcd⟩ := gcd_dmmwEighth_card_sub_one_dvd_two hcard hn
  exact bu_theorem hq hr hgcd fun b hb ↦
    diffCharCount_zero_zero_le_one_of_sub_pow_le_one (char_ne_two hq)
      (fun _ hc ↦ card_filter_charSet_00_dmmwEighth_le_one hchar hcard hn hc) hb

end Theorem4_1

end Papers.arxiv_2512_17603
