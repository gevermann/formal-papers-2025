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
import Papers.arxiv_2512_17603.CharacterSums
import Papers.arxiv_2512_17603.DifferentialUniformity
import Papers.arxiv_2512_17603.Mod12Helpers

/-!
# Section 3.3: Differential Spectrum of `F_{(2q-1)/3}`

This module formalizes Section 3.3 of Koo, Kwon, Ko, and Kim
(`arXiv:2512.17603v2`) over finite fields `F` with `|F| ≡ 11 (mod 12)`:

- Lemma 3.9 (`diffCharCount_invThree_zero_zero_eq`): exact formula for `D_{00}(b)`.
- Lemma 3.10 (`diffCharCount_invThree_zero_one_add_one_zero_eq`): exact formula for
  `D_{01}(b) + D_{10}(b)`.
- Theorem 3.11 (`ds_theorem_invThree`): locally-APN property, differential uniformity
  `(q + 1) / 4`, and explicit differential spectrum
  `ω_0 = (q - 3) / 2`, `ω_1 = (q + 5) / 4`, `ω_2 = (q - 3) / 4`, `ω_{(q+1)/4} = 1`.

## Main declarations

- `Papers.arxiv_2512_17603.diffCharCount_invThree_zero_zero_eq`
- `Papers.arxiv_2512_17603.diffCharCount_invThree_zero_one_add_one_zero_eq`
- `Papers.arxiv_2512_17603.ds_theorem_invThree`

## Source correspondence

- `Locally-APNBinomialsR.tex`: Lemma 3.9, Lemma 3.10, and Theorem 3.11.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_17603

open Finset

section Section3_3

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma chi_cube (z : F) : quadraticChar F (z ^ 3) = quadraticChar F z := by
  by_cases hz0 : z = 0
  · simp [hz0]
  · rw [map_pow]; rcases quadraticChar_dichotomy hz0 with h | h <;> simp [h]

/-- **Lemma 3.9**: for `r = (2q - 1) / 3` and
`q ≡ 11 (mod 12)`, `D_{00}(b) = 1` if `χ(b(32 - b^3)) = 1` and `χ(b(b^3 - 8)) = -1`, and `0`
otherwise. -/
theorem diffCharCount_invThree_zero_zero_eq (hq : Fintype.card F % 12 = 11) (b : F) :
    diffCharCount F ((2 * Fintype.card F - 1) / 3) 0 0 b =
      if quadraticChar F (b * (32 - b ^ 3)) = 1 ∧
          quadraticChar F (b * (b ^ 3 - 8)) = -1 then 1 else 0 := by
  have h2 := two_ne_zero_mod12 hq; have h3 := three_ne_zero_mod12 hq
  have h8 := eight_ne_zero_mod12 hq; have h12 := twelve_ne_zero_mod12 hq
  have hchi3 := chi_three_eq_one_mod12 hq
  set r := (2 * Fintype.card F - 1) / 3
  have hle1 : diffCharCount F r 0 0 b ≤ 1 :=
    diffCharCount_zero_zero_le_one (F := F) (r := r) (by omega)
      (gcd_invThree_card_sub_one_dvd_two hq).2
      (fun _ hb' ↦ card_filter_charSet_00_invThree_le_one hq hb') b
  have hchi12 : quadraticChar F (12 : F) = 1 := by
    rw [show (12 : F) = 2 ^ 2 * 3 by ring, map_mul, quadraticChar_sq_one' h2, one_mul, hchi3]
  have hiff : diffCharCount F r 0 0 b = 1 ↔
      quadraticChar F (b * (32 - b ^ 3)) = 1 ∧ quadraticChar F (b * (b ^ 3 - 8)) = -1 := by
    constructor
    · intro h1
      have hpos : 0 < diffCharCount F r 0 0 b := by omega
      rw [diffCharCount_def, Finset.card_pos] at hpos; obtain ⟨x, hx⟩ := hpos
      rw [mem_filter] at hx; obtain ⟨hx0, hx1⟩ := mem_charSet_zero_zero.mp hx.1
      have hdiff : 2 * ((x + 1) ^ r - x ^ r) = b :=
        (fBinomial_diff_on_charSet_00 hx.1).symm.trans hx.2
      have hb0 : b ≠ 0 := by
        intro hb0; subst hb0
        have := diffCharCount_zero_zero_zero (F := F) (r := r) (by omega)
          (gcd_invThree_card_sub_one_dvd_two hq).2
        omega
      set X := x ^ r
      have hX3 : X ^ 3 = x := pow_invThree_cube hq x
      have hX1 : (X + 2⁻¹ * b) ^ 3 = x + 1 := by
        have heq : (x + 1) ^ r = X + 2⁻¹ * b := mul_left_cancel₀ h2 (by
          have h1' : (2 : F) * (x + 1) ^ r = 2 * X + b := by linear_combination hdiff
          rw [h1']; field_simp [h2])
        rw [← heq, pow_invThree_cube hq]
      have hquad : 12 * b * X ^ 2 + 6 * b ^ 2 * X + (b ^ 3 - 8) = 0 := by
        have hsub : 8 * ((X + 2⁻¹ * b) ^ 3 - X ^ 3) = 8 := by rw [hX1, hX3]; ring
        have hexp : 8 * ((X + 2⁻¹ * b) ^ 3 - X ^ 3) =
            12 * b * X ^ 2 + 6 * b ^ 2 * X + b ^ 3 := by field_simp [h2]; ring
        linear_combination hsub - hexp
      have hsq : (12 * b * X + 3 * b ^ 2) ^ 2 = 3 * b * (32 - b ^ 3) := by
        linear_combination 12 * b * hquad
      have h32_ne : 32 - b ^ 3 ≠ 0 := by
        intro h0
        have hlin : 12 * b * X + 3 * b ^ 2 = 0 :=
          sq_eq_zero_iff.mp (by rw [hsq, h0, mul_zero])
        have h4 := four_ne_zero_mod12 hq
        have hX_val : X = -4⁻¹ * b := mul_left_cancel₀ h12 (by
          apply mul_left_cancel₀ hb0
          have h12' : (12 : F) * (-4⁻¹ * b) = -3 * b := by field_simp; ring
          linear_combination hlin - b * h12')
        have hx_val : x = -2⁻¹ := by
          have hb3 : b ^ 3 = 32 := (eq_of_sub_eq_zero h0).symm
          have h64 : (64 : F) ≠ 0 := by
            rw [show (64 : F) = 8 * 8 by ring]; exact mul_ne_zero h8 h8
          calc x = X ^ 3 := hX3.symm
            _ = (-4⁻¹ * b) ^ 3 := by rw [hX_val]
            _ = -(4⁻¹) ^ 3 * b ^ 3 := by ring
            _ = -(4⁻¹) ^ 3 * 32 := by rw [hb3]
            _ = -2⁻¹ := by field_simp; norm_num
        have hx1_val : x + 1 = 2⁻¹ := by rw [hx_val]; field_simp [h2]; norm_num
        have hc1 := congrArg (quadraticChar F) hx_val
        have hc2 := congrArg (quadraticChar F) hx1_val
        rw [hx0, chi_neg_eq (by omega)] at hc1; rw [hx1] at hc2; linarith
      have h12X_ne : 12 * b * X + 3 * b ^ 2 ≠ 0 := fun h0 ↦
        mul_ne_zero (mul_ne_zero h3 hb0) h32_ne (by rw [← hsq, h0, zero_pow two_ne_zero])
      have hc_disc : quadraticChar F (3 * b * (32 - b ^ 3)) = 1 := by
        rw [← hsq]; exact quadraticChar_sq_one' h12X_ne
      rw [mul_assoc, map_mul, hchi3, one_mul] at hc_disc
      have hprod_X : 12 * b * (X * (X + 2⁻¹ * b)) = -(b ^ 3 - 8) := by
        have h12_2 : (12 : F) * 2⁻¹ = 6 := by field_simp; norm_num
        linear_combination hquad + b ^ 2 * X * h12_2
      have hprod_x : (12 * b) ^ 3 * (x * (x + 1)) = -(b ^ 3 - 8) ^ 3 := by
        rw [← hX1, ← hX3, show (12 * b) ^ 3 * (X ^ 3 * (X + 2⁻¹ * b) ^ 3) =
          (12 * b * (X * (X + 2⁻¹ * b))) ^ 3 by ring, hprod_X, Odd.neg_pow (by decide : Odd 3)]
      have hc_prod := congrArg (quadraticChar F) hprod_x
      rw [map_mul, map_mul, chi_cube, hx0, hx1, mul_one, mul_one,
        chi_neg_eq (by omega), chi_cube, map_mul, hchi12, one_mul] at hc_prod
      have hc_bb3 : quadraticChar F (b * (b ^ 3 - 8)) = -1 := by
        rw [map_mul]
        rcases quadraticChar_dichotomy hb0 with hbp | hbp <;>
          rw [hbp] at hc_prod ⊢ <;> linarith
      exact ⟨hc_disc, hc_bb3⟩
    · rintro ⟨hc1, hc2⟩
      have hb0 : b ≠ 0 := fun h0 ↦ by simp [h0] at hc1
      have h32_ne : 32 - b ^ 3 ≠ 0 := fun h0 ↦ by simp [h0] at hc1
      have hsq3 : quadraticChar F (3 * b * (32 - b ^ 3)) = 1 := by
        rw [mul_assoc, map_mul, hchi3, one_mul, hc1]
      obtain ⟨y, hy⟩ := (quadraticChar_one_iff_isSquare
        (mul_ne_zero (mul_ne_zero h3 hb0) h32_ne)).mp hsq3
      set X₁ := (-3 * b ^ 2 + y) / (12 * b); set X₂ := (-3 * b ^ 2 - y) / (12 * b)
      set x₁ := X₁ ^ 3; set x₂ := X₂ ^ 3
      have hsol_X : ∀ X : F, (12 * b * X + 3 * b ^ 2) ^ 2 = 3 * b * (32 - b ^ 3) →
          (X + 2⁻¹ * b) ^ 3 = X ^ 3 + 1 ∧ 2 * ((X ^ 3 + 1) ^ r - (X ^ 3) ^ r) = b := by
        intro X hXsq
        have hq' : 12 * b * X ^ 2 + 6 * b ^ 2 * X + (b ^ 3 - 8) = 0 :=
          mul_left_cancel₀ (mul_ne_zero h12 hb0) (by linear_combination hXsq)
        have hcube_eq : (X + 2⁻¹ * b) ^ 3 = X ^ 3 + 1 :=
          mul_left_cancel₀ h8 (by field_simp; linear_combination hq')
        have hxr : (X ^ 3) ^ r = X := pow_cube_invThree hq X
        have hx1r : (X ^ 3 + 1) ^ r = X + 2⁻¹ * b := by
          rw [← hcube_eq]; exact pow_cube_invThree hq (X + 2⁻¹ * b)
        refine ⟨hcube_eq, ?_⟩
        rw [hx1r, hxr]; field_simp; ring
      have hX1_sq : (12 * b * X₁ + 3 * b ^ 2) ^ 2 = 3 * b * (32 - b ^ 3) := by
        have hlin : 12 * b * X₁ + 3 * b ^ 2 = y := by
          dsimp [X₁]; field_simp [h12, hb0]; ring
        rw [hlin, sq, hy]
      have hX2_sq : (12 * b * X₂ + 3 * b ^ 2) ^ 2 = 3 * b * (32 - b ^ 3) := by
        have hlin : 12 * b * X₂ + 3 * b ^ 2 = -y := by
          dsimp [X₂]; field_simp [h12, hb0]; ring
        rw [hlin, neg_sq, sq, hy]
      obtain ⟨hx1_cube, hsol1⟩ := hsol_X X₁ hX1_sq
      obtain ⟨_, hsol2⟩ := hsol_X X₂ hX2_sq
      have hx2_eq : x₂ = -(x₁ + 1) := by
        dsimp [x₁, x₂]; rw [← hx1_cube, ← Odd.neg_pow (by decide : Odd 3)]
        congr 1; dsimp [X₁, X₂]; field_simp [h12, hb0]; ring
      have hprod_X₁ : 12 * b * (X₁ * (X₁ + 2⁻¹ * b)) = -(b ^ 3 - 8) := by
        have hq' : 12 * b * X₁ ^ 2 + 6 * b ^ 2 * X₁ + (b ^ 3 - 8) = 0 :=
          mul_left_cancel₀ (mul_ne_zero h12 hb0) (by linear_combination hX1_sq)
        have h12_2 : (12 : F) * 2⁻¹ = 6 := by field_simp; norm_num
        linear_combination hq' + b ^ 2 * X₁ * h12_2
      have hprod_x₁ : (12 * b) ^ 3 * (x₁ * (x₁ + 1)) = -(b ^ 3 - 8) ^ 3 := by
        rw [show x₁ = X₁ ^ 3 from rfl, ← hx1_cube,
          show (12 * b) ^ 3 * (X₁ ^ 3 * (X₁ + 2⁻¹ * b) ^ 3) =
            (12 * b * (X₁ * (X₁ + 2⁻¹ * b))) ^ 3 by ring,
          hprod_X₁, Odd.neg_pow (by decide : Odd 3)]
      have hc_prod : quadraticChar F (x₁ * (x₁ + 1)) = 1 := by
        have h := congrArg (quadraticChar F) hprod_x₁
        rw [map_mul, map_mul, chi_cube (12 * b), chi_neg_eq (by omega),
          chi_cube (b ^ 3 - 8), map_mul, hchi12, one_mul] at h
        rw [map_mul] at hc2
        rw [map_mul]
        rcases quadraticChar_dichotomy hb0 with hbp | hbp <;>
          rw [hbp] at h hc2 <;> linarith
      have hx1_ne : x₁ ≠ 0 := fun h0 ↦ by simp [h0] at hc_prod
      have hx1p_ne : x₁ + 1 ≠ 0 := fun h0 ↦ by simp [h0] at hc_prod
      rw [map_mul] at hc_prod
      have hex_mem : ∃ x ∈ charSet F 0 0, fBinomial F r (x + 1) - fBinomial F r x = b := by
        rcases quadraticChar_dichotomy hx1_ne with ha | ha <;>
          rcases quadraticChar_dichotomy hx1p_ne with hb' | hb'
        · exact ⟨x₁, mem_charSet_zero_zero.mpr ⟨ha, hb'⟩,
            (fBinomial_diff_on_charSet_00 (mem_charSet_zero_zero.mpr ⟨ha, hb'⟩)).trans hsol1⟩
        · rw [ha, hb'] at hc_prod; norm_num at hc_prod
        · rw [ha, hb'] at hc_prod; norm_num at hc_prod
        · have hx2a : quadraticChar F x₂ = 1 := by
            rw [hx2_eq, chi_neg_eq (by omega), hb']; ring
          have hx2b : quadraticChar F (x₂ + 1) = 1 := by
            rw [show x₂ + 1 = -x₁ by linear_combination hx2_eq,
              chi_neg_eq (by omega), ha]; ring
          exact ⟨x₂, mem_charSet_zero_zero.mpr ⟨hx2a, hx2b⟩,
            (fBinomial_diff_on_charSet_00 (mem_charSet_zero_zero.mpr ⟨hx2a, hx2b⟩)).trans hsol2⟩
      obtain ⟨x, hx_mem, hx_eq⟩ := hex_mem
      have hpos : 0 < diffCharCount F r 0 0 b := by
        rw [diffCharCount_def, Finset.card_pos]; exact ⟨x, mem_filter.mpr ⟨hx_mem, hx_eq⟩⟩
      omega
  split_ifs with hcond
  · exact hiff.mpr hcond
  · by_contra hne; exact hcond (hiff.mp (by omega))

/-- **Lemma 3.10**: for `r = (2q - 1) / 3` and `q ≡ 11 (mod 12)`,
`D_{01}(b) + D_{10}(b) = 1` if `χ(b(b^3 - 8)) = -1`, and `0` otherwise. -/
theorem diffCharCount_invThree_zero_one_add_one_zero_eq (hq : Fintype.card F % 12 = 11) (b : F) :
    diffCharCount F ((2 * Fintype.card F - 1) / 3) 0 1 b +
        diffCharCount F ((2 * Fintype.card F - 1) / 3) 1 0 b =
      if quadraticChar F (b * (b ^ 3 - 8)) = -1 then 1 else 0 := by
  have h2 := two_ne_zero_mod12 hq; have h8 := eight_ne_zero_mod12 hq
  set r := (2 * Fintype.card F - 1) / 3
  have hchi8 : quadraticChar F (8 : F) = quadraticChar F (2 : F) := by
    rw [show (8 : F) = 2 ^ 2 * 2 by ring, map_mul, quadraticChar_sq_one' h2, one_mul]
  have hD01_iff : diffCharCount F r 0 1 b = 1 ↔
      quadraticChar F (2 * b) = -1 ∧ quadraticChar F (2 * (b ^ 3 - 8)) = 1 := by
    have hle := diffCharCount_zero_one_le_one (F := F) (r := r) (by omega)
      (gcd_invThree_card_sub_one_dvd_two hq).2 b
    constructor
    · intro h1
      rw [diffCharCount_def, Finset.card_eq_one] at h1; obtain ⟨x, hx⟩ := h1
      have hmem : x ∈ (charSet F 0 1).filter fun z ↦
        fBinomial F r (z + 1) - fBinomial F r z = b := by
        rw [hx]; exact mem_singleton_self x
      rw [mem_filter] at hmem; obtain ⟨hx0, hx1⟩ := mem_charSet_zero_one.mp hmem.1
      have hdiff : -2 * x ^ r = b := (fBinomial_diff_on_charSet_01 hmem.1).symm.trans hmem.2
      have hxr : x ^ r = -2⁻¹ * b := mul_left_cancel₀ (neg_ne_zero.mpr h2) (by
        calc (-2 : F) * x ^ r = b := hdiff
          _ = -2 * (-2⁻¹ * b) := by field_simp)
      have hx_eq : x = -8⁻¹ * b ^ 3 := by
        calc x = (x ^ r) ^ 3 := (pow_invThree_cube hq x).symm
          _ = (-2⁻¹ * b) ^ 3 := by rw [hxr]
          _ = -8⁻¹ * b ^ 3 := by field_simp; ring
      have h2b : quadraticChar F (2 * b) = -1 := by
        have h1' : quadraticChar F (x ^ r) = -quadraticChar F (2 * b) := by
          rw [hxr, show -2⁻¹ * b = -(2⁻¹ * b) by ring, chi_neg_eq (by omega),
            ← chi_two_mul_eq_chi_two_inv_mul hq]
        rw [chi_pow_invThree hq, hx0] at h1'; linarith
      have hx1_eq : x + 1 = -(b ^ 3 - 8) / 8 := by rw [hx_eq]; field_simp [h8]; ring
      have h2b8 : quadraticChar F (2 * (b ^ 3 - 8)) = 1 := by
        have h1' := congrArg (quadraticChar F) hx1_eq
        rw [hx1, div_eq_mul_inv (-(b ^ 3 - 8)) 8, map_mul, chi_inv,
          chi_neg_eq (by omega), hchi8] at h1'
        have h2a : quadraticChar F (2 * (b ^ 3 - 8)) =
            quadraticChar F (b ^ 3 - 8) * quadraticChar F 2 := by
          rw [mul_comm (2 : F), map_mul]
        rw [h2a]; rcases quadraticChar_dichotomy h2 with h2p | h2p <;>
          rw [h2p] at h1' ⊢ <;> linarith
      exact ⟨h2b, h2b8⟩
    · rintro ⟨h2b, h2b8⟩
      set x := -8⁻¹ * b ^ 3
      have hx_r : x ^ r = -2⁻¹ * b := by
        have hx_cube : x = (-2⁻¹ * b) ^ 3 := by dsimp [x]; field_simp; ring
        rw [hx_cube]; exact pow_cube_invThree hq (-2⁻¹ * b)
      have hx0 : quadraticChar F x = 1 := by
        rw [← chi_pow_invThree hq x, hx_r, show -2⁻¹ * b = -(2⁻¹ * b) by ring,
          chi_neg_eq (by omega), ← chi_two_mul_eq_chi_two_inv_mul hq, h2b]; ring
      have hx1_eq : x + 1 = -(b ^ 3 - 8) / 8 := by dsimp [x]; field_simp [h8]; ring
      have hx1 : quadraticChar F (x + 1) = -1 := by
        rw [hx1_eq, div_eq_mul_inv (-(b ^ 3 - 8)) 8, map_mul, chi_inv,
          chi_neg_eq (by omega), hchi8]
        have h2a : quadraticChar F (2 * (b ^ 3 - 8)) =
            quadraticChar F (b ^ 3 - 8) * quadraticChar F 2 := by
          rw [mul_comm (2 : F), map_mul]
        rw [h2a] at h2b8
        rcases quadraticChar_dichotomy h2 with h2p | h2p <;> rw [h2p] at h2b8 ⊢ <;> linarith
      have hx_mem : x ∈ charSet F 0 1 := mem_charSet_zero_one.mpr ⟨hx0, hx1⟩
      have hx_diff : fBinomial F r (x + 1) - fBinomial F r x = b := by
        rw [fBinomial_diff_on_charSet_01 hx_mem, hx_r]; field_simp
      have hpos : 0 < diffCharCount F r 0 1 b := by
        rw [diffCharCount_def, Finset.card_pos]; exact ⟨x, mem_filter.mpr ⟨hx_mem, hx_diff⟩⟩
      omega
  have hD10_iff : diffCharCount F r 1 0 b = 1 ↔
      quadraticChar F (2 * b) = 1 ∧ quadraticChar F (2 * (b ^ 3 - 8)) = -1 := by
    have hle := diffCharCount_one_zero_le_one (F := F) (r := r) (by omega)
      (gcd_invThree_card_sub_one_dvd_two hq).2 b
    constructor
    · intro h1
      rw [diffCharCount_def, Finset.card_eq_one] at h1; obtain ⟨x, hx⟩ := h1
      have hmem : x ∈ (charSet F 1 0).filter fun z ↦
        fBinomial F r (z + 1) - fBinomial F r z = b := by
        rw [hx]; exact mem_singleton_self x
      rw [mem_filter] at hmem; obtain ⟨hx0, hx1⟩ := mem_charSet_one_zero.mp hmem.1
      have hdiff : 2 * (x + 1) ^ r = b := (fBinomial_diff_on_charSet_10 hmem.1).symm.trans hmem.2
      have hx1r : (x + 1) ^ r = 2⁻¹ * b := mul_left_cancel₀ h2 (by
        calc (2 : F) * (x + 1) ^ r = b := hdiff
          _ = 2 * (2⁻¹ * b) := by field_simp)
      have h2b : quadraticChar F (2 * b) = 1 := by
        rw [chi_two_mul_eq_chi_two_inv_mul hq, ← hx1r, chi_pow_invThree hq (x + 1), hx1]
      have hx_eq : x = (b ^ 3 - 8) / 8 := by
        have hx1_val : x + 1 = 8⁻¹ * b ^ 3 := by
          calc x + 1 = ((x + 1) ^ r) ^ 3 := (pow_invThree_cube hq (x + 1)).symm
            _ = (2⁻¹ * b) ^ 3 := by rw [hx1r]
            _ = 8⁻¹ * b ^ 3 := by field_simp; ring
        have : x = 8⁻¹ * b ^ 3 - 1 := by linear_combination hx1_val
        rw [this]; field_simp [h8]
      have h2b8 : quadraticChar F (2 * (b ^ 3 - 8)) = -1 := by
        have h1' := congrArg (quadraticChar F) hx_eq
        rw [hx0, div_eq_mul_inv (b ^ 3 - 8) 8, map_mul, chi_inv, hchi8] at h1'
        have h2a : quadraticChar F (2 * (b ^ 3 - 8)) =
            quadraticChar F (b ^ 3 - 8) * quadraticChar F 2 := by
          rw [mul_comm (2 : F), map_mul]
        rw [h2a]; rcases quadraticChar_dichotomy h2 with h2p | h2p <;>
          rw [h2p] at h1' ⊢ <;> linarith
      exact ⟨h2b, h2b8⟩
    · rintro ⟨h2b, h2b8⟩
      set x := (b ^ 3 - 8) / 8
      have hx1_val : x + 1 = (2⁻¹ * b) ^ 3 := by dsimp [x]; field_simp [h8]; ring
      have hx1r : (x + 1) ^ r = 2⁻¹ * b := by
        rw [hx1_val]; exact pow_cube_invThree hq (2⁻¹ * b)
      have hx1 : quadraticChar F (x + 1) = 1 := by
        rw [← chi_pow_invThree hq (x + 1), hx1r, ← chi_two_mul_eq_chi_two_inv_mul hq, h2b]
      have hx0 : quadraticChar F x = -1 := by
        dsimp [x]; rw [div_eq_mul_inv (b ^ 3 - 8) 8, map_mul, chi_inv, hchi8]
        have h2a : quadraticChar F (2 * (b ^ 3 - 8)) =
            quadraticChar F (b ^ 3 - 8) * quadraticChar F 2 := by
          rw [mul_comm (2 : F), map_mul]
        rw [h2a] at h2b8
        rcases quadraticChar_dichotomy h2 with h2p | h2p <;> rw [h2p] at h2b8 ⊢ <;> linarith
      have hx_mem : x ∈ charSet F 1 0 := mem_charSet_one_zero.mpr ⟨hx0, hx1⟩
      have hx_diff : fBinomial F r (x + 1) - fBinomial F r x = b := by
        rw [fBinomial_diff_on_charSet_10 hx_mem, hx1r]; field_simp
      have hpos : 0 < diffCharCount F r 1 0 b := by
        rw [diffCharCount_def, Finset.card_pos]; exact ⟨x, mem_filter.mpr ⟨hx_mem, hx_diff⟩⟩
      omega
  have hle01 := diffCharCount_zero_one_le_one (F := F) (r := r) (by omega)
    (gcd_invThree_card_sub_one_dvd_two hq).2 b
  have hle10 := diffCharCount_one_zero_le_one (F := F) (r := r) (by omega)
    (gcd_invThree_card_sub_one_dvd_two hq).2 b
  have hexcl := diffCharCount_zero_one_eq_zero_or_one_zero (F := F) (by omega) r b
  have hprod_eq : quadraticChar F (2 * b) * quadraticChar F (2 * (b ^ 3 - 8)) =
      quadraticChar F (b * (b ^ 3 - 8)) := by
    rw [← map_mul, show (2 * b) * (2 * (b ^ 3 - 8)) = 2 ^ 2 * (b * (b ^ 3 - 8)) by ring,
      map_mul, quadraticChar_sq_one' h2, one_mul]
  have hsum_iff : diffCharCount F r 0 1 b + diffCharCount F r 1 0 b = 1 ↔
      quadraticChar F (b * (b ^ 3 - 8)) = -1 := by
    constructor
    · intro h1
      rcases hexcl with h0 | h0
      · rw [h0, zero_add] at h1; obtain ⟨ha, hb'⟩ := hD10_iff.mp h1
        rw [← hprod_eq, ha, hb']; ring
      · rw [h0, add_zero] at h1; obtain ⟨ha, hb'⟩ := hD01_iff.mp h1
        rw [← hprod_eq, ha, hb']; ring
    · intro hneg
      have hb0 : b ≠ 0 := fun h0 ↦ by simp [h0] at hneg
      have h2b0 : 2 * b ≠ 0 := mul_ne_zero h2 hb0
      rw [← hprod_eq] at hneg
      rcases quadraticChar_dichotomy h2b0 with h2p | h2n
      · rw [h2p, one_mul] at hneg
        have h10 := hD10_iff.mpr ⟨h2p, hneg⟩; omega
      · rw [h2n, neg_one_mul, neg_eq_iff_eq_neg, neg_neg] at hneg
        have h01 := hD01_iff.mpr ⟨h2n, hneg⟩; omega
  split_ifs with hcond
  · exact hsum_iff.mpr hcond
  · by_contra hne; exact hcond (hsum_iff.mp (by omega))

/-- **Theorem 3.11**: for `q = |F| ≡ 11 (mod 12)` with `q > 11`,
`F_{(2q-1)/3}` is locally-APN with `δ = (q + 1) / 4` and differential spectrum
`ω_0 = (q - 3) / 2`, `ω_1 = (q + 5) / 4`, `ω_2 = (q - 3) / 4`, `ω_{(q+1)/4} = 1`. -/
theorem ds_theorem_invThree (hq : Fintype.card F % 12 = 11) (hq11 : 11 < Fintype.card F) :
    let q := Fintype.card F
    let r := (2 * q - 1) / 3
    IsLocallyAPN (fBinomial F r) ∧
      Function.differentialUniformity (fBinomial F r) = (q + 1) / 4 ∧
      diffSpectrumCount (fBinomial F r) 0 = (q - 3) / 2 ∧
      diffSpectrumCount (fBinomial F r) 1 = (q + 5) / 4 ∧
      diffSpectrumCount (fBinomial F r) 2 = (q - 3) / 4 ∧
      diffSpectrumCount (fBinomial F r) ((q + 1) / 4) = 1 ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ (q + 1) / 4 →
        diffSpectrumCount (fBinomial F r) i = 0 := by
  dsimp only
  have h2 := two_ne_zero_mod12 hq; have h8 := eight_ne_zero_mod12 hq
  have h24 := twentyFour_ne_zero_mod12 hq
  have hchar : ringChar F ≠ 2 := char_ne_two (by omega)
  set q := Fintype.card F; set r := (2 * q - 1) / 3
  have hr_pos : 0 < r := (invThree_odd hq).pos
  obtain ⟨hle2, hdu, h0_val, hloc⟩ := du_theorem_table3_row4 hq
  have hle2' : ∀ b : F, b ≠ 0 → Function.diffTableCount (fBinomial F r) 1 b ≤ 2 := hle2
  have h0_val' : Function.diffTableCount (fBinomial F r) 1 0 = (q + 1) / 4 := h0_val
  have h0_ne_2 : (0 : F) ≠ 2 := h2.symm
  have hiff2 : ∀ b : F, Function.diffTableCount (fBinomial F r) 1 b = 2 ↔
      quadraticChar F (b * (32 - b ^ 3)) = 1 ∧ quadraticChar F (b * (b ^ 3 - 8)) = -1 := by
    intro b
    by_cases hb0 : b = 0
    · subst hb0; rw [h0_val']; simp; omega
    by_cases hb2 : b = 2
    · subst hb2
      rw [diffTableCount_fBinomial_one_eq_of_ne_zero (by omega) hr_pos
        (gcd_invThree_card_sub_one_dvd_two hq).2 h0_ne_2.symm,
        diffCharCount_invThree_zero_zero_eq hq 2]
      norm_num
    rw [diffTableCount_fBinomial_one_eq_of_ne_zero (by omega) hr_pos
      (gcd_invThree_card_sub_one_dvd_two hq).2 hb0]
    simp only [hb2, ↓reduceIte]
    rw [diffCharCount_invThree_zero_zero_eq hq b,
      diffCharCount_invThree_zero_one_add_one_zero_eq hq b]
    split_ifs <;> simp_all
  have hchi3 := chi_three_eq_one_mod12 hq
  let ind : F → ℤ := fun b ↦
    (1 + quadraticChar F (b * (32 - b ^ 3))) * (1 - quadraticChar F (b * (b ^ 3 - 8)))
  have hind_val : ∀ b : F, ind b =
      if b = 0 then 1 else if b = 2 then 2 else
      if Function.diffTableCount (fBinomial F r) 1 b = 2 then 4 else 0 := by
    intro b; dsimp [ind]
    by_cases hb0 : b = 0
    · subst hb0; simp
    by_cases hb2 : b = 2
    · subst hb2
      have h48 : quadraticChar F ((2 : F) * (32 - 2 ^ 3)) = 1 := by
        rw [show (2 : F) * (32 - 2 ^ 3) = 4 ^ 2 * 3 by ring, map_mul,
          quadraticChar_sq_one' (four_ne_zero_mod12 hq), one_mul, hchi3]
      rw [h48, show (2 : F) * (2 ^ 3 - 8) = 0 by ring, quadraticChar_zero]
      simp [hb0]
    simp only [hb0, hb2, ↓reduceIte, hiff2 b]
    have hb3_8 : b ^ 3 - 8 ≠ 0 := fun h0 ↦ hb2 ((cubeEquivMod12 hq).injective (by
      simp only [cubeEquivMod12_apply]; linear_combination h0))
    by_cases h32 : 32 - b ^ 3 = 0
    · have hb3 : b ^ 3 = 32 := (eq_of_sub_eq_zero h32).symm
      have hcb : quadraticChar F b = quadraticChar F 2 := by
        rw [← chi_cube b, hb3, show (32 : F) = (2 ^ 2) ^ 2 * 2 by ring, map_mul,
          quadraticChar_sq_one' (pow_ne_zero 2 h2), one_mul]
      have hc24 : quadraticChar F (24 : F) = quadraticChar F 2 := by
        rw [show (24 : F) = 2 ^ 2 * 2 * 3 by ring, map_mul, map_mul,
          quadraticChar_sq_one' h2, one_mul, hchi3, mul_one]
      have hcprod : quadraticChar F (b * (b ^ 3 - 8)) = 1 := by
        rw [hb3, show b * (32 - 8) = 24 * b by ring, map_mul, hc24, hcb]
        rcases quadraticChar_dichotomy h2 with h2p | h2p <;> simp [h2p]
      simp [h32, hcprod]
    · rcases quadraticChar_dichotomy (mul_ne_zero hb0 h32) with hc1 | hc1 <;>
        rcases quadraticChar_dichotomy (mul_ne_zero hb0 hb3_8) with hc2 | hc2 <;>
        simp [hc1, hc2]
  have hsum_ind : ∑ b : F, ind b = 3 + 4 * (diffSpectrumCount (fBinomial F r) 2 : ℤ) := by
    have h0_ne_2' : (0 : F) ≠ 2 := h2.symm
    have hsum1 : ∑ b : F, ind b =
        1 + 2 + ∑ b ∈ Finset.univ.erase (0 : F) |>.erase (2 : F),
          if Function.diffTableCount (fBinomial F r) 1 b = 2 then (4 : ℤ) else 0 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F)),
        ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨h0_ne_2'.symm, mem_univ (2 : F)⟩)]
      simp only [hind_val, ↓reduceIte, h0_ne_2'.symm]
      rw [add_assoc]; congr 2
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [mem_erase, mem_erase] at hb
      simp only [hb.2.1, hb.1, ↓reduceIte]
    have h0_not2 : Function.diffTableCount (fBinomial F r) 1 0 ≠ 2 := by rw [h0_val']; omega
    have h2_not2 : Function.diffTableCount (fBinomial F r) 1 2 ≠ 2 := by
      rw [ne_eq, hiff2 2]; norm_num
    have hsum2 : (∑ b ∈ (Finset.univ.erase (0 : F)).erase (2 : F),
        if Function.diffTableCount (fBinomial F r) 1 b = 2 then (4 : ℤ) else 0) =
        ∑ b : F, if Function.diffTableCount (fBinomial F r) 1 b = 2 then (4 : ℤ) else 0 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F)),
        ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨h0_ne_2'.symm, mem_univ (2 : F)⟩)]
      simp [h0_not2, h2_not2]
    rw [hsum1, hsum2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm _ (4 : ℤ),
      diffSpectrumCount_eq_card_filter]
    ring
  have hsum_eval : ∑ b : F, ind b = (Fintype.card F : ℤ) := by
    dsimp [ind]
    rw [← (cubeEquivMod12 hq).symm.sum_comp]
    simp only [cubeEquivMod12_symm_apply]
    have hterm : ∀ u : F,
        (1 + quadraticChar F (u ^ r * (32 - (u ^ r) ^ 3))) *
          (1 - quadraticChar F (u ^ r * ((u ^ r) ^ 3 - 8))) =
        1 + quadraticChar F (u * (32 - u)) - quadraticChar F (u * (u - 8)) -
          quadraticChar F (u ^ 2 * (u - 8) * (32 - u)) := fun u ↦ by
      have hur : (u ^ r) ^ 3 = u := pow_invThree_cube hq u
      have hcur : quadraticChar F (u ^ r) = quadraticChar F u := chi_pow_invThree hq u
      rw [hur, show u ^ 2 = u * u by ring]
      simp only [map_mul, hcur]
      ring
    simp_rw [show (2 * Fintype.card F - 1) / 3 = r from rfl, hterm, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hs1 : ∑ u : F, quadraticChar F (u * (32 - u)) = 1 := by
      simp_rw [show ∀ u : F, u * (32 - u) = (-1) * u ^ 2 + 32 * u + 0 by intro u; ring]
      have hdisc : (32 : F) ^ 2 - 4 * 0 * (-1) ≠ 0 := by
        rw [show (32 : F) ^ 2 - 4 * 0 * (-1) = 32 ^ 2 by ring]
        exact pow_ne_zero 2 (by
          rw [show (32 : F) = 4 * 8 by ring]; exact mul_ne_zero (four_ne_zero_mod12 hq) h8)
      rw [sum_quadraticChar_quadratic hchar (neg_ne_zero.mpr one_ne_zero),
        ite_eq_left_iff.mpr fun h ↦ absurd hdisc h, chi_neg_one (F := F) (by omega)]
      ring
    have hs2 : ∑ u : F, quadraticChar F (u * (u - 8)) = -1 := by
      simp_rw [show ∀ u : F, u * (u - 8) = 1 * u ^ 2 + (-8) * u + 0 by intro u; ring]
      have hdisc : (-8 : F) ^ 2 - 4 * 0 * 1 ≠ 0 := by
        rw [show (-8 : F) ^ 2 - 4 * 0 * 1 = (-8) ^ 2 by ring]
        exact pow_ne_zero 2 (neg_ne_zero.mpr h8)
      rw [sum_quadraticChar_quadratic hchar one_ne_zero,
        ite_eq_left_iff.mpr fun h ↦ absurd hdisc h, MulChar.map_one]
    have hs3 : ∑ u : F, quadraticChar F (u ^ 2 * (u - 8) * (32 - u)) = 2 := by
      have hquad_sum : ∑ u : F, quadraticChar F ((-1) * u ^ 2 + 40 * u + (-256)) = 1 := by
        have hdisc : (40 : F) ^ 2 - 4 * (-256) * (-1) ≠ 0 := by
          rw [show (40 : F) ^ 2 - 4 * (-256) * (-1) = 24 ^ 2 by ring]
          exact pow_ne_zero 2 h24
        rw [sum_quadraticChar_quadratic hchar (neg_ne_zero.mpr one_ne_zero),
          ite_eq_left_iff.mpr fun h ↦ absurd hdisc h, chi_neg_one (F := F) (by omega)]
        ring
      have h0_val' : quadraticChar F ((-1 : F) * 0 ^ 2 + 40 * 0 + (-256)) = -1 := by
        rw [show (-1 : F) * 0 ^ 2 + 40 * 0 + (-256) = -1 * (16 ^ 2) by ring, map_mul,
          chi_neg_one (F := F) (by omega), quadraticChar_sq_one' (by
            rw [show (16 : F) = 2 * 8 by ring]; exact mul_ne_zero h2 h8), mul_one]
      rw [← Finset.sum_erase_add _ _ (mem_univ (0 : F)), h0_val'] at hquad_sum
      rw [← Finset.sum_erase_add _ _ (mem_univ (0 : F)), zero_pow two_ne_zero, zero_mul, zero_mul,
        quadraticChar_zero, add_zero]
      have herase_eq : ∑ u ∈ Finset.univ.erase (0 : F),
          quadraticChar F (u ^ 2 * (u - 8) * (32 - u)) =
          ∑ u ∈ Finset.univ.erase (0 : F), quadraticChar F ((-1) * u ^ 2 + 40 * u + (-256)) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hu0 : u ≠ 0 := (mem_erase.mp hu).1
        rw [show u ^ 2 * (u - 8) * (32 - u) = u ^ 2 * ((-1) * u ^ 2 + 40 * u + (-256)) by ring,
          map_mul, quadraticChar_sq_one' hu0, one_mul]
      rw [herase_eq]; linarith
    linarith
  have hother : ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ (q + 1) / 4 →
      diffSpectrumCount (fBinomial F r) i = 0 :=
    fun i hi0 hi1 hi2 himax ↦ spectrum_other_eq_zero h0_val' hle2' hi0 hi1 hi2 himax
  have hwmax : diffSpectrumCount (fBinomial F r) ((q + 1) / 4) = 1 := by
    rw [diffSpectrumCount_eq_card_filter, Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext b; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hb; by_contra hb0; have := hle2' b hb0; omega
    · rintro rfl; exact h0_val'
  have htot : ∑ i ∈ range (q + 1), diffSpectrumCount (fBinomial F r) i = q :=
    sum_diffSpectrumCount (fBinomial F r)
  have hmul : ∑ i ∈ range (q + 1), i * diffSpectrumCount (fBinomial F r) i = q :=
    sum_mul_diffSpectrumCount (fBinomial F r)
  have h4_mem : ∀ i ∈ ({0, 1, 2, (q + 1) / 4} : Finset ℕ), i < q + 1 := by
    intro i hi; simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> omega
  have hd1 : (0 : ℕ) ∉ ({1, 2, (q + 1) / 4} : Finset ℕ) := by simp; omega
  have hd2 : (1 : ℕ) ∉ ({2, (q + 1) / 4} : Finset ℕ) := by simp; omega
  have hd3 : (2 : ℕ) ∉ ({(q + 1) / 4} : Finset ℕ) := by simp; omega
  have heq_tot : ∑ i ∈ ({0, 1, 2, (q + 1) / 4} : Finset ℕ), diffSpectrumCount (fBinomial F r) i =
      ∑ i ∈ range (q + 1), diffSpectrumCount (fBinomial F r) i :=
    Finset.sum_subset (fun i hi ↦ mem_range.mpr (h4_mem i hi)) fun i _ hi ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hi
      exact hother i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have heq_mul : ∑ i ∈ ({0, 1, 2, (q + 1) / 4} : Finset ℕ),
      i * diffSpectrumCount (fBinomial F r) i =
      ∑ i ∈ range (q + 1), i * diffSpectrumCount (fBinomial F r) i :=
    Finset.sum_subset (fun i hi ↦ mem_range.mpr (h4_mem i hi)) fun i _ hi ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hi
      rw [hother i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2, mul_zero]
  rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
    Finset.sum_singleton, hwmax, htot] at heq_tot
  rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
    Finset.sum_singleton, hwmax, hmul] at heq_mul
  simp only [zero_mul, one_mul, mul_one, zero_add] at heq_mul
  have hw2 : diffSpectrumCount (fBinomial F r) 2 = (q - 3) / 4 := by
    have : (3 : ℤ) + 4 * (diffSpectrumCount (fBinomial F r) 2 : ℤ) = (q : ℤ) := by linarith
    omega
  have hw1 : diffSpectrumCount (fBinomial F r) 1 = (q + 5) / 4 := by omega
  have hw0 : diffSpectrumCount (fBinomial F r) 0 = (q - 3) / 2 := by omega
  exact ⟨hloc, hdu, hw0, hw1, hw2, hwmax, hother⟩

end Section3_3

end Papers.arxiv_2512_17603
