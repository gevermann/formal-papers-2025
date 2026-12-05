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
import Papers.arxiv_2512_17603.DifferentialUniformity
import Papers.arxiv_2512_17603.Mod12Helpers

/-!
# Section 3.2: Differential Character Counts for `F_3`

This module extracts the character-count lemmas from Section 3.2 of
Koo, Kwon, Ko, and Kim (`arXiv:2512.17603v2`): `diffCharCount_three_zero_zero_eq` (Lemma 3.6)
holds for all finite fields `F` with `|F| ≡ 3 (mod 4)` and `ringChar F ≠ 3` (covering both
`|F| ≡ 7 (mod 12)` and `|F| ≡ 11 (mod 12)`), whereas
`diffCharCount_three_zero_one_add_one_zero_eq` (Lemma 3.7) and `card_filter_three_eq_two_mul_eight`
hold for `|F| ≡ 11 (mod 12)`:

- Lemma 3.6 (`diffCharCount_three_zero_zero_eq`): exact formula for `D_{00}(b)`.
- Lemma 3.7 (`diffCharCount_three_zero_one_add_one_zero_eq`): exact formula for
  `D_{01}(b) + D_{10}(b)`.
- `card_filter_three_eq_two_mul_eight`: character-sum formula for `8 * ω_2`.

## Main declarations

- `Papers.arxiv_2512_17603.diffCharCount_three_zero_zero_eq`
- `Papers.arxiv_2512_17603.diffCharCount_three_zero_one_add_one_zero_eq`
- `Papers.arxiv_2512_17603.card_filter_three_eq_two_mul_eight`

## Source correspondence

- `Locally-APNBinomialsR.tex`: Section 3.2, Lemma 3.6, Lemma 3.7, and the `8 * ω_2`
  character-sum identity in Theorem 3.8.

## Formalization Notes

- Lemma 3.6 (`\label{DU_lemma r=3 S00}`, `Locally-APNBinomialsR.tex:594-603`) in
  `arXiv:2512.17603v2` states `q ≡ 3 (mod 4)` without excluding characteristic `3`; in
  characteristic `3` (`q = 27`), `3 = 0` in `𝔽_q` and the stated formula fails
  (`lemma36_counterexample_gf27` in `ErrataWitnesses.lean`). Formalized under the sharp
  hypothesis `Fintype.card F % 4 = 3` and `ringChar F ≠ 3`.
-/

public section

namespace Papers.arxiv_2512_17603

open Finset

section Section3_2

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Lemma 3.6**: for `r = 3`, `q ≡ 3 (mod 4)`, and
`ringChar F ≠ 3`, `D_{00}(b) = 1` if `χ(2b - 1) = χ(2(b - 2)) = χ(3)`, and `0` otherwise. -/
theorem diffCharCount_three_zero_zero_eq (hq : Fintype.card F % 4 = 3)
    (hchar3 : ringChar F ≠ 3) (b : F) :
    diffCharCount F 3 0 0 b =
      if quadraticChar F (2 * b - 1) = quadraticChar F 3 ∧
          quadraticChar F (2 * (b - 2)) = quadraticChar F 3 then 1 else 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (char_ne_two hq)
  have h3 : (3 : F) ≠ 0 := fun h30 ↦ by
    have hdvd : ringChar F ∣ 3 := (ringChar.spec F 3).mp (by exact_mod_cast h30)
    have hp_prime : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
    exact hchar3 ((Nat.prime_three.dvd_iff_eq hp_prime.ne_one).mp hdvd).symm
  have h6 : (6 : F) ≠ 0 := by rw [show (6 : F) = 2 * 3 by ring]; exact mul_ne_zero h2 h3
  have hchi3 : quadraticChar F (3 : F) ≠ 0 := by
    rw [ne_eq, quadraticChar_eq_zero_iff]
    exact h3
  have hchi12 : quadraticChar F (12 : F) = quadraticChar F (3 : F) := by
    rw [show (12 : F) = 2 ^ 2 * 3 by ring, map_mul, quadraticChar_sq_one' h2, one_mul]
  have hle1 : diffCharCount F 3 0 0 b ≤ 1 := by
    rw [diffCharCount_def, Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    rw [mem_filter] at hx₁ hx₂
    have hd1 : 2 * ((x₁ + 1) ^ 3 - x₁ ^ 3) = b :=
      (fBinomial_diff_on_charSet_00 hx₁.1).symm.trans hx₁.2
    have hd2 : 2 * ((x₂ + 1) ^ 3 - x₂ ^ 3) = b :=
      (fBinomial_diff_on_charSet_00 hx₂.1).symm.trans hx₂.2
    have hfac : (6 : F) * (x₁ - x₂) * (x₁ + x₂ + 1) = 0 := by linear_combination hd1 - hd2
    rcases mul_eq_zero.mp hfac with h1' | h2'
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left h6)
    · exfalso
      have hx2_eq : x₂ = -1 * (x₁ + 1) := by linear_combination h2'
      have hc1 : quadraticChar F (x₁ + 1) = 1 := (mem_charSet_zero_zero.mp hx₁.1).2
      have hc2 : quadraticChar F x₂ = 1 := (mem_charSet_zero_zero.mp hx₂.1).1
      rw [hx2_eq, map_mul, chi_neg_one hq, hc1] at hc2
      norm_num at hc2
  have hiff : diffCharCount F 3 0 0 b = 1 ↔
      quadraticChar F (2 * b - 1) = quadraticChar F 3 ∧
        quadraticChar F (2 * (b - 2)) = quadraticChar F 3 := by
    constructor
    · intro h1
      have hpos : 0 < diffCharCount F 3 0 0 b := by omega
      rw [diffCharCount_def, Finset.card_pos] at hpos
      obtain ⟨x, hx⟩ := hpos
      rw [mem_filter] at hx
      obtain ⟨hx0, hx1⟩ := mem_charSet_zero_zero.mp hx.1
      have hdiff : 2 * ((x + 1) ^ 3 - x ^ 3) = b :=
        (fBinomial_diff_on_charSet_00 hx.1).symm.trans hx.2
      have hsq : (6 * x + 3) ^ 2 = 3 * (2 * b - 1) := by linear_combination 6 * hdiff
      have hprod : 12 * (x * (x + 1)) = 2 * (b - 2) := by linear_combination 2 * hdiff
      have h2b1 : 2 * b - 1 ≠ 0 := by
        intro h0
        have hlin : 6 * x + 3 = 0 := sq_eq_zero_iff.mp (by rw [hsq, h0, mul_zero])
        have hx_eq : 2 * x = -1 := mul_left_cancel₀ h3 (by linear_combination hlin)
        have hx1_eq : 2 * (x + 1) = 1 := by linear_combination hx_eq
        have hc1 := congrArg (quadraticChar F) hx_eq
        have hc2 := congrArg (quadraticChar F) hx1_eq
        rw [map_mul, hx0, mul_one, chi_neg_one hq] at hc1
        rw [map_mul, hx1, mul_one, MulChar.map_one] at hc2
        rw [hc1] at hc2
        norm_num at hc2
      have h6x3 : 6 * x + 3 ≠ 0 := fun h0 ↦
        mul_ne_zero h3 h2b1 (by rw [← hsq, h0, zero_pow two_ne_zero])
      have hc_disc : quadraticChar F (3 * (2 * b - 1)) = 1 := by
        rw [← hsq]
        exact quadraticChar_sq_one' h6x3
      rw [map_mul] at hc_disc
      have hc_prod := congrArg (quadraticChar F) hprod
      rw [map_mul, map_mul, hchi12, hx0, hx1, mul_one, mul_one] at hc_prod
      refine ⟨?_, hc_prod.symm⟩
      rcases quadraticChar_dichotomy h3 with h3p | h3p <;> rw [h3p] at hc_disc ⊢ <;> linarith
    · rintro ⟨hc1, hc2⟩
      have h2b1 : 2 * b - 1 ≠ 0 := fun h0 ↦ hchi3 (by rw [← hc1, h0, quadraticChar_zero])
      have hsq3 : quadraticChar F (3 * (2 * b - 1)) = 1 := by
        rw [map_mul, hc1]
        rcases quadraticChar_dichotomy h3 with h3p | h3p <;> simp [h3p]
      obtain ⟨y, hy⟩ := (quadraticChar_one_iff_isSquare (mul_ne_zero h3 h2b1)).mp hsq3
      set x₁ := (y - 3) / 6
      set x₂ := (-y - 3) / 6
      have hsol1 : 2 * ((x₁ + 1) ^ 3 - x₁ ^ 3) = b := by
        have h6x : 6 * x₁ + 3 = y := by dsimp [x₁]; field_simp; ring
        have hsq : (6 * x₁ + 3) ^ 2 = 3 * (2 * b - 1) := by rw [h6x, sq, hy]
        exact mul_left_cancel₀ h6 (by linear_combination hsq)
      have hsol2 : 2 * ((x₂ + 1) ^ 3 - x₂ ^ 3) = b := by
        have h6x : 6 * x₂ + 3 = -y := by dsimp [x₂]; field_simp; ring
        have hsq : (6 * x₂ + 3) ^ 2 = 3 * (2 * b - 1) := by rw [h6x, neg_sq, sq, hy]
        exact mul_left_cancel₀ h6 (by linear_combination hsq)
      have hx2_eq : x₂ = -(x₁ + 1) := by dsimp [x₁, x₂]; field_simp; ring
      have hprod1 : 12 * (x₁ * (x₁ + 1)) = 2 * (b - 2) := by linear_combination 2 * hsol1
      have hc_prod : quadraticChar F (x₁ * (x₁ + 1)) = 1 := by
        have h := congrArg (quadraticChar F) hprod1
        rw [map_mul, hchi12, hc2] at h
        rcases quadraticChar_dichotomy h3 with h3p | h3p <;> rw [h3p] at h <;> linarith
      have hx1_ne : x₁ ≠ 0 := fun h0 ↦ by simp [h0] at hc_prod
      have hx1p_ne : x₁ + 1 ≠ 0 := fun h0 ↦ by simp [h0] at hc_prod
      rw [map_mul] at hc_prod
      have hex_mem : ∃ x ∈ charSet F 0 0, fBinomial F 3 (x + 1) - fBinomial F 3 x = b := by
        rcases quadraticChar_dichotomy hx1_ne with ha | ha <;>
          rcases quadraticChar_dichotomy hx1p_ne with hb' | hb'
        · exact ⟨x₁, mem_charSet_zero_zero.mpr ⟨ha, hb'⟩,
            (fBinomial_diff_on_charSet_00 (mem_charSet_zero_zero.mpr ⟨ha, hb'⟩)).trans hsol1⟩
        · rw [ha, hb'] at hc_prod; norm_num at hc_prod
        · rw [ha, hb'] at hc_prod; norm_num at hc_prod
        · have hx2a : quadraticChar F x₂ = 1 := by
            rw [hx2_eq, chi_neg_eq hq, hb']
            ring
          have hx2b : quadraticChar F (x₂ + 1) = 1 := by
            rw [show x₂ + 1 = -x₁ by linear_combination hx2_eq, chi_neg_eq hq, ha]
            ring
          exact ⟨x₂, mem_charSet_zero_zero.mpr ⟨hx2a, hx2b⟩,
            (fBinomial_diff_on_charSet_00 (mem_charSet_zero_zero.mpr ⟨hx2a, hx2b⟩)).trans hsol2⟩
      obtain ⟨x, hx_mem, hx_eq⟩ := hex_mem
      have hpos : 0 < diffCharCount F 3 0 0 b := by
        rw [diffCharCount_def, Finset.card_pos]
        exact ⟨x, mem_filter.mpr ⟨hx_mem, hx_eq⟩⟩
      omega
  split_ifs with hcond
  · exact hiff.mpr hcond
  · by_contra hne
    exact hcond (hiff.mp (by omega))

/-- **Lemma 3.7**: for `r = 3` and `q ≡ 11 (mod 12)`,
`D_{01}(b) + D_{10}(b) = 1` iff `χ(b * (b ^ ((2q - 1) / 3) - 2 ^ ((2q - 1) / 3))) = -1`. -/
theorem diffCharCount_three_zero_one_add_one_zero_eq (hq : Fintype.card F % 12 = 11) (b : F) :
    diffCharCount F 3 0 1 b + diffCharCount F 3 1 0 b =
      if quadraticChar F (b * (b ^ ((2 * Fintype.card F - 1) / 3) -
        (2 : F) ^ ((2 * Fintype.card F - 1) / 3))) = -1 then 1 else 0 := by
  have h2 := two_ne_zero_mod12 hq
  set r' := (2 * Fintype.card F - 1) / 3
  set α := (2 : F) ^ r'
  have hα3 : α ^ 3 = 2 := pow_invThree_cube hq 2
  have hα_ne : α ≠ 0 := fun h0 ↦ h2 (by rw [← hα3, h0, zero_pow (by decide)])
  have hchi_α : quadraticChar F α = quadraticChar F 2 := chi_pow_invThree hq 2
  have hD01_iff : diffCharCount F 3 0 1 b = 1 ↔
      quadraticChar F (2 * b) = -1 ∧ quadraticChar F (-2 * (b ^ r' - α)) = -1 := by
    have hle := diffCharCount_zero_one_le_one (by omega)
      (gcd_three_card_sub_one_dvd_two hq).2 b
    constructor
    · intro h1
      rw [diffCharCount_def, Finset.card_eq_one] at h1
      obtain ⟨x, hx⟩ := h1
      have hmem : x ∈ (charSet F 0 1).filter fun z ↦
          fBinomial F 3 (z + 1) - fBinomial F 3 z = b := by
        rw [hx]
        exact mem_singleton_self x
      rw [mem_filter] at hmem
      obtain ⟨hx0, hx1⟩ := mem_charSet_zero_one.mp hmem.1
      have hdiff : -2 * x ^ 3 = b := (fBinomial_diff_on_charSet_01 hmem.1).symm.trans hmem.2
      have hx3 : x ^ 3 = -2⁻¹ * b := mul_left_cancel₀ (neg_ne_zero.mpr h2) (by
        calc (-2 : F) * x ^ 3 = b := hdiff
          _ = -2 * (-2⁻¹ * b) := by field_simp)
      have hx_eq : x = -((2⁻¹ * b) ^ r') := by
        calc x = (x ^ 3) ^ r' := (pow_cube_invThree hq x).symm
          _ = (-2⁻¹ * b) ^ r' := by rw [hx3]
          _ = (-1 * (2⁻¹ * b)) ^ r' := by ring_nf
          _ = (-1) ^ r' * (2⁻¹ * b) ^ r' := mul_pow _ _ r'
          _ = -((2⁻¹ * b) ^ r') := by rw [(invThree_odd hq).neg_one_pow]; ring
      have h2b : quadraticChar F (2 * b) = -1 := by
        have h1' : quadraticChar F x = -quadraticChar F (2 * b) := by
          rw [hx_eq, chi_neg_eq (by omega), chi_pow_invThree hq,
            ← chi_two_mul_eq_chi_two_inv_mul hq]
        rw [hx0] at h1'
        linarith
      have hx1_eq : x + 1 = -(b ^ r' - α) / α := by
        have hmul : α * (x + 1) = -(b ^ r' - α) := by
          rw [hx_eq, mul_add, mul_one, mul_neg, ← mul_pow,
            show (2 : F) * (2⁻¹ * b) = b by field_simp]
          ring
        rw [eq_div_iff hα_ne, mul_comm]
        exact hmul
      have h2bα : quadraticChar F (-2 * (b ^ r' - α)) = -1 := by
        have h1' := congrArg (quadraticChar F) hx1_eq
        rw [hx1, div_eq_mul_inv (-(b ^ r' - α)) α, map_mul, chi_inv, hchi_α] at h1'
        have h2a : quadraticChar F (-2 * (b ^ r' - α)) =
            quadraticChar F (-(b ^ r' - α)) * quadraticChar F 2 := by
          rw [show -2 * (b ^ r' - α) = -(b ^ r' - α) * 2 by ring, map_mul]
        rw [h2a]
        rcases quadraticChar_dichotomy h2 with h2p | h2p <;> rw [h2p] at h1' ⊢ <;> linarith
      exact ⟨h2b, h2bα⟩
    · rintro ⟨h2b, h2bα⟩
      set x := -((2⁻¹ * b) ^ r')
      have hx0 : quadraticChar F x = 1 := by
        dsimp [x]
        rw [chi_neg_eq (by omega), chi_pow_invThree hq, ← chi_two_mul_eq_chi_two_inv_mul hq, h2b]
        ring
      have hx1_eq : x + 1 = -(b ^ r' - α) / α := by
        have hmul : α * (x + 1) = -(b ^ r' - α) := by
          dsimp [x]
          rw [mul_add, mul_one, mul_neg, ← mul_pow, show (2 : F) * (2⁻¹ * b) = b by field_simp]
          ring
        rw [eq_div_iff hα_ne, mul_comm]
        exact hmul
      have hx1 : quadraticChar F (x + 1) = -1 := by
        rw [hx1_eq, div_eq_mul_inv (-(b ^ r' - α)) α, map_mul, chi_inv, hchi_α]
        have h2a : quadraticChar F (-2 * (b ^ r' - α)) =
            quadraticChar F (-(b ^ r' - α)) * quadraticChar F 2 := by
          rw [show -2 * (b ^ r' - α) = -(b ^ r' - α) * 2 by ring, map_mul]
        rw [h2a] at h2bα
        rcases quadraticChar_dichotomy h2 with h2p | h2p <;> rw [h2p] at h2bα ⊢ <;> linarith
      have hx_mem : x ∈ charSet F 0 1 := mem_charSet_zero_one.mpr ⟨hx0, hx1⟩
      have hx_diff : fBinomial F 3 (x + 1) - fBinomial F 3 x = b := by
        rw [fBinomial_diff_on_charSet_01 hx_mem]
        dsimp [x]
        rw [Odd.neg_pow (by decide : Odd 3), pow_invThree_cube hq]
        field_simp
      have hpos : 0 < diffCharCount F 3 0 1 b := by
        rw [diffCharCount_def, Finset.card_pos]
        exact ⟨x, mem_filter.mpr ⟨hx_mem, hx_diff⟩⟩
      omega
  have hD10_iff : diffCharCount F 3 1 0 b = 1 ↔
      quadraticChar F (2 * b) = 1 ∧ quadraticChar F (2 * (b ^ r' - α)) = -1 := by
    have hle := diffCharCount_one_zero_le_one (by omega)
      (gcd_three_card_sub_one_dvd_two hq).2 b
    constructor
    · intro h1
      rw [diffCharCount_def, Finset.card_eq_one] at h1
      obtain ⟨x, hx⟩ := h1
      have hmem : x ∈ (charSet F 1 0).filter fun z ↦
          fBinomial F 3 (z + 1) - fBinomial F 3 z = b := by
        rw [hx]
        exact mem_singleton_self x
      rw [mem_filter] at hmem
      obtain ⟨hx0, hx1⟩ := mem_charSet_one_zero.mp hmem.1
      have hdiff : 2 * (x + 1) ^ 3 = b := (fBinomial_diff_on_charSet_10 hmem.1).symm.trans hmem.2
      have hx1_eq : x + 1 = (2⁻¹ * b) ^ r' := by
        have h3 : (x + 1) ^ 3 = 2⁻¹ * b := mul_left_cancel₀ h2 (by
          calc (2 : F) * (x + 1) ^ 3 = b := hdiff
            _ = 2 * (2⁻¹ * b) := by field_simp)
        rw [← pow_cube_invThree hq (x + 1), h3]
      have h2b : quadraticChar F (2 * b) = 1 := by
        rw [chi_two_mul_eq_chi_two_inv_mul hq, ← chi_pow_invThree hq (2⁻¹ * b), ← hx1_eq, hx1]
      have hx_eq : x = (b ^ r' - α) / α := by
        have hmul : α * x = b ^ r' - α := by
          have : α * (x + 1) = b ^ r' := by
            rw [hx1_eq, ← mul_pow, show (2 : F) * (2⁻¹ * b) = b by field_simp]
          linear_combination this
        rw [eq_div_iff hα_ne, mul_comm]
        exact hmul
      have h2bα : quadraticChar F (2 * (b ^ r' - α)) = -1 := by
        have h1' := congrArg (quadraticChar F) hx_eq
        rw [hx0, div_eq_mul_inv (b ^ r' - α) α, map_mul, chi_inv, hchi_α] at h1'
        have h2a : quadraticChar F (2 * (b ^ r' - α)) =
            quadraticChar F (b ^ r' - α) * quadraticChar F 2 := by
          rw [mul_comm (2 : F), map_mul]
        rw [h2a]
        rcases quadraticChar_dichotomy h2 with h2p | h2p <;> rw [h2p] at h1' ⊢ <;> linarith
      exact ⟨h2b, h2bα⟩
    · rintro ⟨h2b, h2bα⟩
      set x := (2⁻¹ * b) ^ r' - 1
      have hx1 : quadraticChar F (x + 1) = 1 := by
        rw [show x + 1 = (2⁻¹ * b) ^ r' by dsimp [x]; ring, chi_pow_invThree hq,
          ← chi_two_mul_eq_chi_two_inv_mul hq, h2b]
      have hx_eq : x = (b ^ r' - α) / α := by
        have hmul : α * x = b ^ r' - α := by
          dsimp [x]
          rw [mul_sub, mul_one, ← mul_pow, show (2 : F) * (2⁻¹ * b) = b by field_simp]
        rw [eq_div_iff hα_ne, mul_comm]
        exact hmul
      have hx0 : quadraticChar F x = -1 := by
        rw [hx_eq, div_eq_mul_inv (b ^ r' - α) α, map_mul, chi_inv, hchi_α]
        have h2a : quadraticChar F (2 * (b ^ r' - α)) =
            quadraticChar F (b ^ r' - α) * quadraticChar F 2 := by
          rw [mul_comm (2 : F), map_mul]
        rw [h2a] at h2bα
        rcases quadraticChar_dichotomy h2 with h2p | h2p <;> rw [h2p] at h2bα ⊢ <;> linarith
      have hx_mem : x ∈ charSet F 1 0 := mem_charSet_one_zero.mpr ⟨hx0, hx1⟩
      have hx_diff : fBinomial F 3 (x + 1) - fBinomial F 3 x = b := by
        rw [fBinomial_diff_on_charSet_10 hx_mem,
          show x + 1 = (2⁻¹ * b) ^ r' by dsimp [x]; ring, pow_invThree_cube hq]
        field_simp
      have hpos : 0 < diffCharCount F 3 1 0 b := by
        rw [diffCharCount_def, Finset.card_pos]
        exact ⟨x, mem_filter.mpr ⟨hx_mem, hx_diff⟩⟩
      omega
  have hle01 := diffCharCount_zero_one_le_one (by omega)
    (gcd_three_card_sub_one_dvd_two hq).2 b
  have hle10 := diffCharCount_one_zero_le_one (by omega)
    (gcd_three_card_sub_one_dvd_two hq).2 b
  have hexcl := diffCharCount_zero_one_eq_zero_or_one_zero (by omega) 3 b
  have hprod_eq : quadraticChar F (2 * b) * quadraticChar F (2 * (b ^ r' - α)) =
      quadraticChar F (b * (b ^ r' - α)) := by
    rw [← map_mul, show (2 * b) * (2 * (b ^ r' - α)) = 2 ^ 2 * (b * (b ^ r' - α)) by ring,
      map_mul, quadraticChar_sq_one' h2, one_mul]
  have hsum_iff : diffCharCount F 3 0 1 b + diffCharCount F 3 1 0 b = 1 ↔
      quadraticChar F (b * (b ^ r' - α)) = -1 := by
    constructor
    · intro h1
      rcases hexcl with h0 | h0
      · rw [h0, zero_add] at h1
        obtain ⟨ha, hb'⟩ := hD10_iff.mp h1
        rw [← hprod_eq, ha, hb']
        ring
      · rw [h0, add_zero] at h1
        obtain ⟨ha, hb'⟩ := hD01_iff.mp h1
        rw [show -2 * (b ^ r' - α) = -(2 * (b ^ r' - α)) by ring, chi_neg_eq (by omega)] at hb'
        rw [← hprod_eq, ha]
        linarith
    · intro hneg
      have hb0 : b ≠ 0 := fun h0 ↦ by simp [h0] at hneg
      have h2b0 : 2 * b ≠ 0 := mul_ne_zero h2 hb0
      rw [← hprod_eq] at hneg
      rcases quadraticChar_dichotomy h2b0 with h2p | h2n
      · rw [h2p, one_mul] at hneg
        have h10 := hD10_iff.mpr ⟨h2p, hneg⟩
        omega
      · rw [h2n, neg_one_mul, neg_eq_iff_eq_neg, neg_neg] at hneg
        have h01 := hD01_iff.mpr ⟨h2n, by
          rw [show -2 * (b ^ r' - α) = -(2 * (b ^ r' - α)) by ring, chi_neg_eq (by omega), hneg]⟩
        omega
  split_ifs with hcond
  · exact hsum_iff.mpr hcond
  · by_contra hne
    exact hcond (hsum_iff.mp (by omega))

/-- Expresses `8 * ω_2` for `F_3` when `|F| ≡ 11 (mod 12)` in terms of the character sum
`∑_{x ∈ S} χ(x) * χ(x - 2^{(2q-1)/3})`. -/
lemma card_filter_three_eq_two_mul_eight (hq : Fintype.card F % 12 = 11) :
    8 * (diffSpectrumCount (fBinomial F 3) 2 : ℤ) =
      (Fintype.card F : ℤ) - 3 -
        4 * ∑ x ∈ Finset.univ.filter (fun x : F ↦
          quadraticChar F (2 * x ^ 3 - 1) = 1 ∧ quadraticChar F (2 * x ^ 3 - 4) = 1),
          quadraticChar F x *
            quadraticChar F (x - (2 : F) ^ ((2 * Fintype.card F - 1) / 3)) := by
  have h2 := two_ne_zero_mod12 hq
  have h3 := three_ne_zero_mod12 hq
  have hchar : ringChar F ≠ 2 := char_ne_two (by omega)
  have hchar3 : ringChar F ≠ 3 := by
    have := ringChar_mod12_eq_eleven hq
    omega
  have hchi3 := chi_three_eq_one_mod12 hq
  have hchi_neg1 : quadraticChar F (-1 : F) = -1 := chi_neg_one (by omega)
  set q := Fintype.card F
  set r' := (2 * q - 1) / 3
  set α := (2 : F) ^ r'
  have hα3 : α ^ 3 = 2 := pow_invThree_cube hq 2
  have h0_ne_2 : (0 : F) ≠ 2 := h2.symm
  have hiff2 : ∀ b : F, Function.diffTableCount (fBinomial F 3) 1 b = 2 ↔
      quadraticChar F (2 * b - 1) = 1 ∧ quadraticChar F (2 * b - 4) = 1 ∧
        quadraticChar F (b * (b ^ r' - α)) = -1 := by
    intro b
    by_cases hb0 : b = 0
    · subst hb0
      have h0 := (du_theorem_table3_row3 hq).2.2.1
      rw [h0]
      simp [hchi_neg1]
      omega
    by_cases hb2 : b = 2
    · subst hb2
      have h224 : (2 : F) * 2 - 4 = 0 := by ring
      rw [diffTableCount_fBinomial_one_eq_of_ne_zero (by omega) (by decide : 0 < 3)
        (gcd_three_card_sub_one_dvd_two hq).2 h0_ne_2.symm,
        diffCharCount_three_zero_zero_eq (by omega) hchar3 2]
      simp [hchi3, h224]
    rw [diffTableCount_fBinomial_one_eq_of_ne_zero (by omega) (by decide : 0 < 3)
      (gcd_three_card_sub_one_dvd_two hq).2 hb0]
    simp only [hb2, ↓reduceIte]
    have h00 := diffCharCount_three_zero_zero_eq (by omega) hchar3 b
    have h01 := diffCharCount_three_zero_one_add_one_zero_eq hq b
    have h2b4 : 2 * (b - 2) = 2 * b - 4 := by ring
    rw [h2b4, hchi3] at h00
    rw [h00, h01]
    split_ifs <;> simp_all <;> omega
  let ind : F → ℤ := fun b ↦
    (1 + quadraticChar F (2 * b - 1)) * (1 + quadraticChar F (2 * b - 4)) *
      (1 - quadraticChar F (b * (b ^ r' - α)))
  have hind_val : ∀ b : F, ind b =
      if b = 2 then 2
      else if Function.diffTableCount (fBinomial F 3) 1 b = 2 then 8 else 0 := by
    intro b
    dsimp [ind]
    by_cases hb2 : b = 2
    · subst hb2
      have h221 : (2 : F) * 2 - 1 = 3 := by ring
      have h224 : (2 : F) * 2 - 4 = 0 := by ring
      dsimp [α]
      simp [h221, h224, hchi3]
    simp only [hb2, ↓reduceIte]
    split_ifs with h2eq
    · obtain ⟨h1, h2', h3'⟩ := (hiff2 b).mp h2eq
      rw [h1, h2', h3']
      norm_num
    · by_cases h1 : quadraticChar F (2 * b - 1) = 1
      · by_cases h2' : quadraticChar F (2 * b - 4) = 1
        · by_cases h3' : quadraticChar F (b * (b ^ r' - α)) = -1
          · exact absurd ((hiff2 b).mpr ⟨h1, h2', h3'⟩) h2eq
          · have hne0 : b * (b ^ r' - α) ≠ 0 := by
              intro h0
              rcases mul_eq_zero.mp h0 with rfl | hsub
              · simp [hchi_neg1] at h1
              · have hbα : b ^ r' = α := sub_eq_zero.mp hsub
                exact hb2 (by rw [← pow_invThree_cube hq b, hbα, hα3])
            rcases quadraticChar_dichotomy hne0 with hp | hn
            · simp [h1, h2', hp]
            · exact absurd hn h3'
        · have hne0 : 2 * b - 4 ≠ 0 := fun h0 ↦
            hb2 (mul_left_cancel₀ h2 (by linear_combination h0))
          rcases quadraticChar_dichotomy hne0 with hp | hn
          · exact absurd hp h2'
          · simp [h1, hn]
      · by_cases h1z : 2 * b - 1 = 0
        · have h2b4 : 2 * b - 4 = -3 := by linear_combination h1z
          have hc4 : quadraticChar F (2 * b - 4) = -1 := by
            rw [h2b4, chi_neg_eq (by omega), hchi3]
          simp [h1z, hc4]
        · rcases quadraticChar_dichotomy h1z with hp | hn
          · exact absurd hp h1
          · simp [hn]
  have hsum_ind : ∑ b : F, ind b = 2 + 8 * (diffSpectrumCount (fBinomial F 3) 2 : ℤ) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (2 : F)), hind_val 2,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have h2_ne2 : Function.diffTableCount (fBinomial F 3) 1 2 ≠ 2 := by
      rw [ne_eq, hiff2 2]
      have h224 : (2 : F) * 2 - 4 = 0 := by ring
      simp [h224]
    have herase : ∑ b ∈ Finset.univ.erase (2 : F), ind b =
        ∑ b : F, if Function.diffTableCount (fBinomial F 3) 1 b = 2 then (8 : ℤ) else 0 := by
      have her1 : ∑ b ∈ Finset.univ.erase (2 : F), ind b =
          ∑ b ∈ Finset.univ.erase (2 : F),
            if Function.diffTableCount (fBinomial F 3) 1 b = 2 then (8 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [hind_val b, ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp hb).1]
      rw [her1, ← Finset.add_sum_erase _ _ (mem_univ (2 : F)),
        ite_eq_right_iff.mpr fun h ↦ absurd h h2_ne2, zero_add]
    rw [herase, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm _ (8 : ℤ),
      diffSpectrumCount_eq_card_filter_of_iff (fBinomial F 3) 2 (fun _ ↦ Iff.rfl)]
  set D1 : ℤ := ∑ x : F, (1 + quadraticChar F (2 * x - 1)) * (1 + quadraticChar F (2 * x - 4))
  set D2 : ℤ := ∑ x : F, (1 + quadraticChar F (2 * x - 1)) * (1 + quadraticChar F (2 * x - 4)) *
    quadraticChar F (x * (x ^ r' - α))
  have hsplit : ∑ b : F, ind b = D1 - D2 := by
    dsimp [ind, D1, D2]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hD1 : D1 = (Fintype.card F : ℤ) - 1 := by
    dsimp [D1]
    simp_rw [show ∀ x : F,
        (1 + quadraticChar F (2 * x - 1)) * (1 + quadraticChar F (2 * x - 4)) =
          1 + quadraticChar F (2 * x - 1) + quadraticChar F (2 * x - 4) +
            quadraticChar F ((2 * x - 1) * (2 * x - 4)) from fun x ↦ by rw [map_mul]; ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hs1 : ∑ x : F, quadraticChar F (2 * x - 1) = 0 :=
      (Fintype.sum_equiv (⟨fun x ↦ 2 * x - 1, fun y ↦ (y + 1) / 2,
        fun _ ↦ by dsimp; field_simp; ring,
        fun _ ↦ by dsimp; field_simp; ring⟩ : F ≃ F) _ _
        fun _ ↦ rfl).trans (quadraticChar_sum_zero hchar)
    have hs2 : ∑ x : F, quadraticChar F (2 * x - 4) = 0 :=
      (Fintype.sum_equiv (⟨fun x ↦ 2 * x - 4, fun y ↦ (y + 4) / 2,
        fun _ ↦ by dsimp; field_simp; ring,
        fun _ ↦ by dsimp; field_simp; ring⟩ : F ≃ F) _ _
        fun _ ↦ rfl).trans (quadraticChar_sum_zero hchar)
    have hs3 : ∑ x : F, quadraticChar F ((2 * x - 1) * (2 * x - 4)) = -1 := by
      simp_rw [show ∀ x : F, (2 * x - 1) * (2 * x - 4) = 4 * x ^ 2 + (-10) * x + 4 by
        intro x; ring]
      rw [sum_quadraticChar_quadratic hchar (four_ne_zero_mod12 hq)]
      have hdisc : (-10 : F) ^ 2 - 4 * 4 * 4 ≠ 0 := by
        rw [show (-10 : F) ^ 2 - 4 * 4 * 4 = 3 * 12 by ring]
        exact mul_ne_zero h3 (twelve_ne_zero_mod12 hq)
      split_ifs
      rw [show (4 : F) = 2 ^ 2 by ring, quadraticChar_sq_one' h2]
    rw [hs1, hs2, hs3]
    ring
  have hD2 : D2 = 4 * ∑ x ∈ Finset.univ.filter (fun x : F ↦
      quadraticChar F (2 * x ^ 3 - 1) = 1 ∧ quadraticChar F (2 * x ^ 3 - 4) = 1),
      quadraticChar F x * quadraticChar F (x - α) := by
    dsimp [D2]
    rw [← (cubeEquivMod12 hq).sum_comp]
    simp only [cubeEquivMod12_apply]
    have hterm : ∀ u : F,
        (1 + quadraticChar F (2 * u ^ 3 - 1)) * (1 + quadraticChar F (2 * u ^ 3 - 4)) *
          quadraticChar F (u ^ 3 * ((u ^ 3) ^ r' - α)) =
        if quadraticChar F (2 * u ^ 3 - 1) = 1 ∧ quadraticChar F (2 * u ^ 3 - 4) = 1 then
          4 * (quadraticChar F u * quadraticChar F (u - α)) else 0 := by
      intro u
      have hu3r : (u ^ 3) ^ r' = u := pow_cube_invThree hq u
      have hcu : quadraticChar F (u ^ 3) = quadraticChar F u := by
        by_cases hu0 : u = 0
        · simp [hu0]
        · rw [map_pow]
          rcases quadraticChar_dichotomy hu0 with hp | hp <;> simp [hp]
      rw [hu3r, map_mul, hcu]
      by_cases h4z : 2 * u ^ 3 - 4 = 0
      · have huα : u = α := by
          have hu3 : u ^ 3 = 2 := mul_left_cancel₀ h2 (by linear_combination h4z)
          rw [← hu3r, hu3]
        simp [huα, sub_self]
      by_cases h1z : 2 * u ^ 3 - 1 = 0
      · have h2u4 : 2 * u ^ 3 - 4 = -3 := by linear_combination h1z
        have hc4 : quadraticChar F (2 * u ^ 3 - 4) = -1 := by
          rw [h2u4, chi_neg_eq (by omega), hchi3]
        simp [h1z, hc4]
      rcases quadraticChar_dichotomy h1z with c1 | c1 <;>
        rcases quadraticChar_dichotomy h4z with c2 | c2 <;> simp [c1, c2]
    simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
  dsimp [q, r', α] at *
  linarith

end Section3_2

end Papers.arxiv_2512_17603
