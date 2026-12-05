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

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_17603.BoomerangUniformityLemmas
import Papers.arxiv_2512_17603.CharDecomp
import Papers.arxiv_2512_17603.DifferentialUniformity
import Papers.arxiv_2512_17603.Preliminaries

/-!
# Section 4.2 Lemmas: Characteristic-3 Helpers and Lemma 4.8

This module extracts the characteristic-`3` arithmetic helpers, the quarter-power bijection
`exp4Equiv`, Lemma 4.8 (`boomerangCharCount_two_eq`), and the decomposition
`boomerangCount_two_one_eq_sum` from Section 4.2 of Koo, Kwon, Ko, and
Kim (`arXiv:2512.17603v2`) over finite fields `F` with `ringChar F = 3` and `|F| = 3^n` (`n` odd).

## Main declarations

- `Papers.arxiv_2512_17603.two_eq_neg_one_char3`
- `Papers.arxiv_2512_17603.neg_two_eq_one_char3`
- `Papers.arxiv_2512_17603.exp4_odd`
- `Papers.arxiv_2512_17603.pow_two_mul_exp4`
- `Papers.arxiv_2512_17603.chi_pow_exp4`
- `Papers.arxiv_2512_17603.exp4Equiv`
- `Papers.arxiv_2512_17603.exp4Equiv_apply`
- `Papers.arxiv_2512_17603.boomerangCharCount_two_eq`
- `Papers.arxiv_2512_17603.boomerangCount_two_one_eq_sum`

## Source correspondence

- `Locally-APNBinomialsR.tex`: Section 4.2, Lemma 4.8, and the reduction of `β_{F_2}(1, b)` to
  off-diagonal character counts.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_17603

open Finset

section Char3Helpers

variable {F : Type*} [Field F] [Fintype F]

omit [Field F] in
private lemma card_three_pow_mod8 {n : ℕ} (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) :
    Fintype.card F % 8 = 3 := by
  rw [hcard]
  obtain ⟨m, rfl⟩ := hn
  have h9 : ∀ k : ℕ, 9 ^ k % 8 = 1 := fun k ↦ by
    induction k with | zero => simp | succ k _ => omega
  rw [show 3 ^ (2 * m + 1) = 9 ^ m * 3 by rw [pow_add, pow_mul, pow_one]; norm_num]
  have := h9 m
  omega

omit [Field F] in
/-- The exponent `(|F| + 1) / 4` is odd when `|F| = 3 ^ n` with `n` odd. -/
lemma exp4_odd {n : ℕ} (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) :
    Odd ((Fintype.card F + 1) / 4) := by
  have h8 := card_three_pow_mod8 hcard hn
  rw [Nat.odd_iff]
  omega

omit [Field F] in
private lemma two_mul_exp4 {n : ℕ} (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) :
    2 * ((Fintype.card F + 1) / 4) = Fintype.card F / 2 + 1 := by
  have h8 := card_three_pow_mod8 hcard hn
  omega

omit [Fintype F] in
/-- In characteristic `3`, `(2 : F) = -1`. -/
lemma two_eq_neg_one_char3 (hchar : ringChar F = 3) : (2 : F) = -1 := by
  have : CharP F 3 := ringChar.of_eq hchar
  have h3 : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
  linear_combination h3

omit [Fintype F] in
/-- In characteristic `3`, `(-2 : F) = 1`. -/
lemma neg_two_eq_one_char3 (hchar : ringChar F = 3) : (-2 : F) = 1 := by
  linear_combination -(two_eq_neg_one_char3 hchar)

/-- In characteristic `3` with `|F| = 3 ^ n` (`n` odd), `z ^ (2 * ((|F| + 1) / 4)) = χ(z) * z`.
-/
lemma pow_two_mul_exp4 [DecidableEq F] (hchar : ringChar F = 3) {n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) (z : F) :
    z ^ (2 * ((Fintype.card F + 1) / 4)) = (quadraticChar F z : F) * z := by
  have he := two_mul_exp4 hcard hn
  have he_pos := (exp4_odd hcard hn).pos
  have hchar2 : ringChar F ≠ 2 := by omega
  by_cases hz : z = 0
  · simp [hz, he_pos.ne']
  · rw [he, pow_add, pow_one, quadraticChar_eq_pow_of_char_ne_two' hchar2 z]

/-- For `|F| = 3 ^ n` (`n` odd), `χ(z ^ ((|F| + 1) / 4)) = χ(z)`. -/
lemma chi_pow_exp4 [DecidableEq F] {n : ℕ} (hcard : Fintype.card F = 3 ^ n) (hn : Odd n)
    (z : F) : quadraticChar F (z ^ ((Fintype.card F + 1) / 4)) = quadraticChar F z := by
  have hodd := exp4_odd hcard hn
  by_cases hz : z = 0
  · simp [hz, hodd.pos.ne']
  · rw [map_pow]
    rcases quadraticChar_dichotomy hz with hp | hp <;> simp [hp, hodd.neg_one_pow]

/-- The bijection `z ↦ z ^ ((|F| + 1) / 4)` on `F` when `ringChar F = 3` and `|F| = 3 ^ n`
(`n` odd). -/
noncomputable def exp4Equiv [DecidableEq F] (hchar : ringChar F = 3) {n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) : F ≃ F :=
  Equiv.ofBijective (fun z : F ↦ z ^ ((Fintype.card F + 1) / 4))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy ↦ by
      dsimp only at hxy
      have he_pos : 0 < (Fintype.card F + 1) / 4 := (exp4_odd hcard hn).pos
      by_cases hx : x = 0
      · subst hx
        rw [zero_pow he_pos.ne'] at hxy
        exact (pow_eq_zero_iff he_pos.ne').mp hxy.symm |>.symm
      · by_cases hy : y = 0
        · subst hy
          rw [zero_pow he_pos.ne'] at hxy
          exact (pow_eq_zero_iff he_pos.ne').mp hxy
        · have hchi : quadraticChar F x = quadraticChar F y := by
            rw [← chi_pow_exp4 hcard hn x, hxy, chi_pow_exp4 hcard hn y]
          have hsq : (quadraticChar F x : F) * x = (quadraticChar F y : F) * y := by
            rw [← pow_two_mul_exp4 hchar hcard hn x, ← pow_two_mul_exp4 hchar hcard hn y,
              mul_comm 2, pow_mul, pow_mul, hxy]
          rw [hchi] at hsq
          have hc_ne : (quadraticChar F y : F) ≠ 0 := by
            rcases quadraticChar_dichotomy hy with hp | hp <;> simp [hp]
          exact mul_left_cancel₀ hc_ne hsq, rfl⟩)

/-- Evaluation of `exp4Equiv` at `z`. -/
@[simp]
lemma exp4Equiv_apply [DecidableEq F] (hchar : ringChar F = 3) {n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) (z : F) :
    exp4Equiv hchar hcard hn z = z ^ ((Fintype.card F + 1) / 4) := by
  rw [exp4Equiv]
  rfl

end Char3Helpers

section Section4_2

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Lemma 4.8**: for `p = 3`, `n` odd, `r = 2`, and `b ≠ 0`, exact
character conditions for `B_{0001}(b) = 1`, `B_{0010}(b) = 1`, `B_{0100}(b) = 1`, and
`B_{1000}(b) = 1`. -/
theorem boomerangCharCount_two_eq (hchar : ringChar F = 3) {n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) {b : F} (hb : b ≠ 0) :
    let e := (Fintype.card F + 1) / 4
    (boomerangCharCount F 2 0 0 0 1 b = 1 ↔
      quadraticChar F b = -1 ∧ quadraticChar F (b ^ e + 1) = -1 ∧
        quadraticChar F (b ^ e - 1) = -1 ∧
        quadraticChar F ((-b ^ e + 1) ^ e + 1) = -1) ∧
    (boomerangCharCount F 2 0 0 1 0 b = 1 ↔
      quadraticChar F b = -1 ∧ quadraticChar F (b ^ e - 1) = -1 ∧
        quadraticChar F ((b ^ e + 1) ^ e - 1) = -1 ∧
        quadraticChar F (b ^ e + 1) = 1) ∧
    (boomerangCharCount F 2 0 1 0 0 b = 1 ↔
      quadraticChar F b = 1 ∧ quadraticChar F (b ^ e - 1) = 1 ∧
        quadraticChar F (b ^ e + 1) = 1 ∧
        quadraticChar F ((b ^ e + 1) ^ e + 1) = -1) ∧
    (boomerangCharCount F 2 1 0 0 0 b = 1 ↔
      quadraticChar F b = 1 ∧ quadraticChar F (b ^ e + 1) = 1 ∧
        quadraticChar F (b ^ e - 1) = -1 ∧
        quadraticChar F ((-b ^ e + 1) ^ e - 1) = -1) := by
  dsimp only
  have h2_neg1 := two_eq_neg_one_char3 hchar
  have hq := card_mod4_eq_three hcard hn
  have hgcd2 : Nat.gcd 2 (Fintype.card F - 1) ∣ 2 := Nat.gcd_dvd_left 2 _
  set e := (Fintype.card F + 1) / 4
  have hpart1 : ∀ c : F, c ≠ 0 → (boomerangCharCount F 2 0 0 0 1 c = 1 ↔
      quadraticChar F c = -1 ∧ quadraticChar F (c ^ e + 1) = -1 ∧
        quadraticChar F (c ^ e - 1) = -1 ∧
        quadraticChar F ((-c ^ e + 1) ^ e + 1) = -1) := by
    intro c hc
    have hle := (boomerangCharCount_le_one_off_diag hq 2 hgcd2 c).1
    constructor
    · intro h1
      have hpos : 0 < boomerangCharCount F 2 0 0 0 1 c := by omega
      rw [boomerangCharCount_def, Finset.card_pos] at hpos
      obtain ⟨⟨x, y⟩, hp⟩ := hpos
      obtain ⟨hp1, h1', h2'⟩ := mem_filter.mp hp
      obtain ⟨hx, hy⟩ := mem_product.mp hp1
      obtain ⟨hx0, hx1⟩ := mem_charSet_zero_zero.mp hx
      obtain ⟨hy0, hy1⟩ := mem_charSet_zero_one.mp hy
      rw [fBinomial_eq_two_mul_of_char_eq_one hx0, fBinomial_eq_two_mul_of_char_eq_one hy0] at h1'
      rw [fBinomial_eq_two_mul_of_char_eq_one hx1,
        fBinomial_eq_zero_of_char_eq_neg_one hy1, sub_zero] at h2'
      have hx1_sq : (x + 1) ^ 2 = -c := by linear_combination -h2' + ((x + 1) ^ 2) * h2_neg1
      have hxy_sq : x ^ 2 - y ^ 2 = -c := by
        linear_combination -h1' + (x ^ 2 - y ^ 2) * h2_neg1
      have hx1_eq : x + 1 = -(c ^ e) := by
        have hp_e := congrArg (· ^ e) hx1_sq
        rw [← pow_mul, pow_two_mul_exp4 hchar hcard hn (x + 1), hx1, Int.cast_one,
          one_mul, (exp4_odd hcard hn).neg_pow] at hp_e
        exact hp_e
      have hchic : quadraticChar F c = -1 := by
        have h := congrArg (quadraticChar F) hx1_sq
        rw [quadraticChar_sq_one' (fun h0 ↦ by simp [h0] at hx1), chi_neg_eq hq] at h
        linarith
      have hy_sq : y ^ 2 = -c ^ e + 1 := by
        have hx_eq : x = -c ^ e - 1 := by linear_combination hx1_eq
        have hce2 : (c ^ e) ^ 2 = -c := by
          rw [← pow_mul, mul_comm e 2, pow_two_mul_exp4 hchar hcard hn c, hchic]
          norm_num
        have hx2 : x ^ 2 = -c - c ^ e + 1 := by
          rw [hx_eq]
          linear_combination hce2 + (c ^ e) * h2_neg1
        linear_combination -hxy_sq + hx2
      have hy_eq : y = (-c ^ e + 1) ^ e := by
        have hp_e := congrArg (· ^ e) hy_sq
        rw [← pow_mul, pow_two_mul_exp4 hchar hcard hn y, hy0, Int.cast_one, one_mul] at hp_e
        exact hp_e
      have hc_p1 : quadraticChar F (c ^ e + 1) = -1 := by
        have hx_neg : -x = c ^ e + 1 := by linear_combination -hx1_eq
        rw [← hx_neg, chi_neg_eq hq, hx0]
      have hc_m1 : quadraticChar F (c ^ e - 1) = -1 := by
        have h := congrArg (quadraticChar F) hy_sq
        rw [quadraticChar_sq_one' (fun h0 ↦ by simp [h0] at hy0),
          show -c ^ e + 1 = -(c ^ e - 1) by ring, chi_neg_eq hq] at h
        linarith
      have hc_nest : quadraticChar F ((-c ^ e + 1) ^ e + 1) = -1 := by
        rw [← hy_eq]
        exact hy1
      exact ⟨hchic, hc_p1, hc_m1, hc_nest⟩
    · rintro ⟨hchic, hc_p1, hc_m1, hc_nest⟩
      set x := -c ^ e - 1
      set y := (-c ^ e + 1) ^ e
      have hx0 : quadraticChar F x = 1 := by
        rw [show x = -(c ^ e + 1) by dsimp [x]; ring, chi_neg_eq hq, hc_p1]
        ring
      have hx1 : quadraticChar F (x + 1) = 1 := by
        rw [show x + 1 = -(c ^ e) by dsimp [x]; ring, chi_neg_eq hq,
          chi_pow_exp4 hcard hn, hchic]
        ring
      have hy0 : quadraticChar F y = 1 := by
        dsimp [y]
        rw [chi_pow_exp4 hcard hn, show -c ^ e + 1 = -(c ^ e - 1) by ring,
          chi_neg_eq hq, hc_m1]
        ring
      have hy1 : quadraticChar F (y + 1) = -1 := hc_nest
      have hce2 : (c ^ e) ^ 2 = -c := by
        rw [← pow_mul, mul_comm e 2, pow_two_mul_exp4 hchar hcard hn c, hchic]
        norm_num
      have hy2_eq : y ^ 2 = -c ^ e + 1 := by
        dsimp [y]
        rw [← pow_mul, mul_comm e 2, pow_two_mul_exp4 hchar hcard hn]
        have hcy : quadraticChar F (-c ^ e + 1) = 1 := by
          rw [show -c ^ e + 1 = -(c ^ e - 1) by ring, chi_neg_eq hq, hc_m1]
          ring
        rw [hcy]
        norm_num
      have h1' : fBinomial F 2 x - fBinomial F 2 y = c := by
        rw [fBinomial_eq_two_mul_of_char_eq_one hx0, fBinomial_eq_two_mul_of_char_eq_one hy0]
        have hx2 : x ^ 2 = -c - c ^ e + 1 := by
          dsimp [x]
          linear_combination hce2 + (c ^ e) * h2_neg1
        linear_combination 2 * hx2 - 2 * hy2_eq - c * h2_neg1
      have h2' : fBinomial F 2 (x + 1) - fBinomial F 2 (y + 1) = c := by
        rw [fBinomial_eq_two_mul_of_char_eq_one hx1,
          fBinomial_eq_zero_of_char_eq_neg_one hy1, sub_zero]
        have hx1_sq : (x + 1) ^ 2 = -c := by
          rw [show x + 1 = -c ^ e by dsimp [x]; ring, neg_sq]
          exact hce2
        linear_combination 2 * hx1_sq + (-c) * h2_neg1
      have hpos : 0 < boomerangCharCount F 2 0 0 0 1 c := by
        rw [boomerangCharCount_def, Finset.card_pos]
        exact ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨mem_charSet_zero_zero.mpr ⟨hx0, hx1⟩,
          mem_charSet_zero_one.mpr ⟨hy0, hy1⟩⟩, h1', h2'⟩⟩
      omega
  have hpart2 : ∀ c : F, c ≠ 0 → (boomerangCharCount F 2 0 0 1 0 c = 1 ↔
      quadraticChar F c = -1 ∧ quadraticChar F (c ^ e - 1) = -1 ∧
        quadraticChar F ((c ^ e + 1) ^ e - 1) = -1 ∧
        quadraticChar F (c ^ e + 1) = 1) := by
    intro c hc
    have hle := (boomerangCharCount_le_one_off_diag hq 2 hgcd2 c).2.1
    constructor
    · intro h1
      have hpos : 0 < boomerangCharCount F 2 0 0 1 0 c := by omega
      rw [boomerangCharCount_def, Finset.card_pos] at hpos
      obtain ⟨⟨x, y⟩, hp⟩ := hpos
      obtain ⟨hp1, h1', h2'⟩ := mem_filter.mp hp
      obtain ⟨hx, hy⟩ := mem_product.mp hp1
      obtain ⟨hx0, hx1⟩ := mem_charSet_zero_zero.mp hx
      obtain ⟨hy0, hy1⟩ := mem_charSet_one_zero.mp hy
      rw [fBinomial_eq_two_mul_of_char_eq_one hx0,
        fBinomial_eq_zero_of_char_eq_neg_one hy0, sub_zero] at h1'
      rw [fBinomial_eq_two_mul_of_char_eq_one hx1, fBinomial_eq_two_mul_of_char_eq_one hy1] at h2'
      have hx_sq : x ^ 2 = -c := by linear_combination -h1' + (x ^ 2) * h2_neg1
      have hxy_sq : (x + 1) ^ 2 - (y + 1) ^ 2 = -c := by
        linear_combination -h2' + ((x + 1) ^ 2 - (y + 1) ^ 2) * h2_neg1
      have hx_eq : x = -(c ^ e) := by
        have hp_e := congrArg (· ^ e) hx_sq
        rw [← pow_mul, pow_two_mul_exp4 hchar hcard hn x, hx0, Int.cast_one,
          one_mul, (exp4_odd hcard hn).neg_pow] at hp_e
        exact hp_e
      have hchic : quadraticChar F c = -1 := by
        have h := congrArg (quadraticChar F) hx_sq
        rw [quadraticChar_sq_one' (fun h0 ↦ by simp [h0] at hx0), chi_neg_eq hq] at h
        linarith
      have hy1_sq : (y + 1) ^ 2 = c ^ e + 1 := by
        have hce2 : (c ^ e) ^ 2 = -c := by
          rw [← pow_mul, mul_comm e 2, pow_two_mul_exp4 hchar hcard hn c, hchic]
          norm_num
        have hx1_sq : (x + 1) ^ 2 = -c + c ^ e + 1 := by
          rw [hx_eq]
          linear_combination hce2 - (c ^ e) * h2_neg1
        linear_combination -hxy_sq + hx1_sq
      have hy1_eq : y + 1 = (c ^ e + 1) ^ e := by
        have hp_e := congrArg (· ^ e) hy1_sq
        rw [← pow_mul, pow_two_mul_exp4 hchar hcard hn (y + 1), hy1, Int.cast_one,
          one_mul] at hp_e
        exact hp_e
      have hc_m1 : quadraticChar F (c ^ e - 1) = -1 := by
        have hx1_neg : -(x + 1) = c ^ e - 1 := by linear_combination -hx_eq
        rw [← hx1_neg, chi_neg_eq hq, hx1]
      have hc_p1 : quadraticChar F (c ^ e + 1) = 1 := by
        rw [← hy1_sq]
        exact quadraticChar_sq_one' (fun h0 ↦ by simp [h0] at hy1)
      have hc_nest : quadraticChar F ((c ^ e + 1) ^ e - 1) = -1 := by
        rw [show (c ^ e + 1) ^ e - 1 = y by linear_combination -hy1_eq]
        exact hy0
      exact ⟨hchic, hc_m1, hc_nest, hc_p1⟩
    · rintro ⟨hchic, hc_m1, hc_nest, hc_p1⟩
      set x := -c ^ e
      set y := (c ^ e + 1) ^ e - 1
      have hx0 : quadraticChar F x = 1 := by
        dsimp [x]
        rw [chi_neg_eq hq, chi_pow_exp4 hcard hn, hchic]
        ring
      have hx1 : quadraticChar F (x + 1) = 1 := by
        rw [show x + 1 = -(c ^ e - 1) by dsimp [x]; ring, chi_neg_eq hq, hc_m1]
        ring
      have hy0 : quadraticChar F y = -1 := hc_nest
      have hy1 : quadraticChar F (y + 1) = 1 := by
        rw [show y + 1 = (c ^ e + 1) ^ e by dsimp [y]; ring, chi_pow_exp4 hcard hn, hc_p1]
      have hce2 : (c ^ e) ^ 2 = -c := by
        rw [← pow_mul, mul_comm e 2, pow_two_mul_exp4 hchar hcard hn c, hchic]
        norm_num
      have hy1_sq : (y + 1) ^ 2 = c ^ e + 1 := by
        rw [show y + 1 = (c ^ e + 1) ^ e by dsimp [y]; ring, ← pow_mul, mul_comm e 2,
          pow_two_mul_exp4 hchar hcard hn, hc_p1]
        norm_num
      have h1' : fBinomial F 2 x - fBinomial F 2 y = c := by
        rw [fBinomial_eq_two_mul_of_char_eq_one hx0,
          fBinomial_eq_zero_of_char_eq_neg_one hy0, sub_zero]
        have hx2 : x ^ 2 = -c := by dsimp [x]; rw [neg_sq]; exact hce2
        linear_combination 2 * hx2 + (-c) * h2_neg1
      have h2' : fBinomial F 2 (x + 1) - fBinomial F 2 (y + 1) = c := by
        rw [fBinomial_eq_two_mul_of_char_eq_one hx1, fBinomial_eq_two_mul_of_char_eq_one hy1]
        have hx1_sq : (x + 1) ^ 2 = -c + c ^ e + 1 := by
          dsimp [x]
          linear_combination hce2 - (c ^ e) * h2_neg1
        linear_combination 2 * hx1_sq - 2 * hy1_sq - c * h2_neg1
      have hpos : 0 < boomerangCharCount F 2 0 0 1 0 c := by
        rw [boomerangCharCount_def, Finset.card_pos]
        exact ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨mem_charSet_zero_zero.mpr ⟨hx0, hx1⟩,
          mem_charSet_one_zero.mpr ⟨hy0, hy1⟩⟩, h1', h2'⟩⟩
      omega
  refine ⟨hpart1 b hb, hpart2 b hb, ?_, ?_⟩
  · rw [boomerangCharCount_swap 2 0 1 0 0 b, hpart1 (-b) (neg_ne_zero.mpr hb)]
    have hneg_e : (-b) ^ e = -(b ^ e) := (exp4_odd hcard hn).neg_pow b
    rw [hneg_e, chi_neg_eq hq, show -b ^ e + 1 = -(b ^ e - 1) by ring,
      show -b ^ e - 1 = -(b ^ e + 1) by ring, show -(-b ^ e) + 1 = b ^ e + 1 by ring,
      chi_neg_eq hq, chi_neg_eq hq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, h4⟩
  · rw [boomerangCharCount_swap 2 1 0 0 0 b, hpart2 (-b) (neg_ne_zero.mpr hb)]
    have hneg_e : (-b) ^ e = -(b ^ e) := (exp4_odd hcard hn).neg_pow b
    rw [hneg_e, chi_neg_eq hq, show -b ^ e - 1 = -(b ^ e + 1) by ring,
      show -b ^ e + 1 = -(b ^ e - 1) by ring, chi_neg_eq hq, chi_neg_eq hq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Reduction of `β_{F_2}(1, b)` (`b ≠ 0`) to the sum of the four off-diagonal restricted
boomerang counts `B_{0001}(b) + B_{0010}(b) + B_{0100}(b) + B_{1000}(b)`. -/
lemma boomerangCount_two_one_eq_sum (hchar : ringChar F = 3) {n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) {b : F} (hb : b ≠ 0) :
    boomerangCount (fBinomial F 2) 1 b =
      boomerangCharCount F 2 0 0 0 1 b + boomerangCharCount F 2 0 0 1 0 b +
        boomerangCharCount F 2 0 1 0 0 b + boomerangCharCount F 2 1 0 0 0 b := by
  have h2_neg1 := two_eq_neg_one_char3 hchar
  have hq := card_mod4_eq_three hcard hn
  have hgcd2 : Nat.gcd 2 (Fintype.card F - 1) ∣ 2 := Nat.gcd_dvd_left 2 _
  have hno_bd : ∀ p : F × F,
      (p.1 = 0 ∨ p.1 = -1 ∨ p.2 = 0 ∨ p.2 = -1) →
      fBinomial F 2 p.1 - fBinomial F 2 p.2 = b →
      fBinomial F 2 (p.1 + 1) - fBinomial F 2 (p.2 + 1) = b → False := by
    rintro ⟨x, y⟩ hbd h1 h2
    dsimp only at h1 h2
    obtain ⟨_, hx_n1, _, hy_n1⟩ :=
      no_boomerang_sol_of_mem_charSet_one_one_or_neg_one hq (by decide : 0 < 2) hgcd2 hb h1 h2
    have hzero_y : ∀ {c : F}, c ≠ 0 → ∀ z : F, fBinomial F 2 0 - fBinomial F 2 z = c →
        fBinomial F 2 (0 + 1) - fBinomial F 2 (z + 1) = c → False := by
      intro c hc z hz1 hz2
      have hz0 : z ≠ 0 := by rintro rfl; rw [sub_self] at hz1; exact hc hz1.symm
      have hz1_ne : z ≠ -1 := (no_boomerang_sol_of_mem_charSet_one_one_or_neg_one
        hq (by decide : 0 < 2) hgcd2 hc hz1 hz2).2.2.2
      have hzc0 : quadraticChar F z = 1 := by
        rcases quadraticChar_dichotomy hz0 with hp | hn'
        · exact hp
        · rw [fBinomial_zero (by decide), fBinomial_eq_zero_of_char_eq_neg_one hn',
            sub_self] at hz1
          exact absurd hz1.symm hc
      have hzc1 : quadraticChar F (z + 1) = 1 := by
        rcases quadraticChar_dichotomy (fun h0 ↦ hz1_ne (eq_neg_of_add_eq_zero_left h0)) with hp
          | hn'
        · exact hp
        · rw [zero_add, fBinomial_apply, one_pow, MulChar.map_one, Int.cast_one,
            fBinomial_eq_zero_of_char_eq_neg_one hn', sub_zero] at hz2
          rw [fBinomial_zero (by decide), fBinomial_eq_two_mul_of_char_eq_one hzc0] at hz1
          have hsq : IsSquare (-1 : F) := ⟨z, by
            have h2z : (2 : F) * (z ^ 2 + 1) = 0 := by linear_combination hz2 - hz1
            have hz2_1 : z ^ 2 + 1 = 0 := (mul_eq_zero.mp h2z).resolve_left
              (by rw [h2_neg1]; exact neg_ne_zero.mpr one_ne_zero)
            linear_combination -hz2_1⟩
          exact False.elim (FiniteField.isSquare_neg_one_iff.mp hsq hq)
      rw [fBinomial_zero (by decide), fBinomial_eq_two_mul_of_char_eq_one hzc0] at hz1
      rw [zero_add, fBinomial_apply, one_pow, MulChar.map_one, Int.cast_one,
        fBinomial_eq_two_mul_of_char_eq_one hzc1] at hz2
      have hlin : (-4 : F) * z = 0 := by linear_combination hz2 - hz1
      have hn4 : (-4 : F) ≠ 0 := by
        have : (-4 : F) = -1 := by linear_combination -h2_neg1
        rw [this]
        exact neg_ne_zero.mpr one_ne_zero
      exact hz0 ((mul_eq_zero.mp hlin).resolve_left hn4)
    rcases hbd with rfl | h | rfl | h
    · exact hzero_y hb y h1 h2
    · exact hx_n1 h
    · exact hzero_y (neg_ne_zero.mpr hb) x ((neg_sub _ _).symm.trans (congrArg Neg.neg h1))
        ((neg_sub _ _).symm.trans (congrArg Neg.neg h2))
    · exact hy_n1 h
  have hbd_empty : (Finset.univ.filter fun p : F × F ↦
      (p.1 = 0 ∨ p.1 = -1 ∨ p.2 = 0 ∨ p.2 = -1) ∧
      (fBinomial F 2 p.1 - fBinomial F 2 p.2 = b ∧
        fBinomial F 2 (p.1 + 1) - fBinomial F 2 (p.2 + 1) = b)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro p _ ⟨hbd, h1, h2⟩
    exact hno_bd p hbd h1 h2
  have hS11_l : ∀ k l : ℕ, boomerangCharCount F 2 1 1 k l b = 0 := fun k l ↦ by
    rw [boomerangCharCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hp ⟨h1, h2⟩
    exact (no_boomerang_sol_of_mem_charSet_one_one_or_neg_one hq (by decide : 0 < 2) hgcd2 hb h1
      h2).1
      (mem_product.mp hp).1
  have hS11_r : ∀ i j : ℕ, boomerangCharCount F 2 i j 1 1 b = 0 := fun i j ↦ by
    rw [boomerangCharCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hp ⟨h1, h2⟩
    exact (no_boomerang_sol_of_mem_charSet_one_one_or_neg_one hq (by decide : 0 < 2) hgcd2 hb h1
      h2).2.2.1
      (mem_product.mp hp).2
  obtain ⟨hc1, hc2, hc3, hc4⟩ := boomerangCharCount_eq_zero_of_cross hq 2 hb
  have h0000 := boomerangCharCount_zero_zero_zero_zero_eq_zero hq 2 hgcd2 hb
    (fun c _ ↦ diffCharCount_zero_zero_le_one hq hgcd2
      (fun d _ ↦ Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ by
        have h1 := (mem_filter.mp hx₁).2
        have h2 := (mem_filter.mp hx₂).2
        have hlin : (2 : F) * (x₁ - x₂) = 0 := by linear_combination h1 - h2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left
          (by rw [h2_neg1]; exact neg_ne_zero.mpr one_ne_zero))) c)
  rw [boomerangCount_fBinomial_one_decomp b, hbd_empty, Finset.card_empty, add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hS11_l, hS11_r, hc1, hc2, hc3, hc4,
    h0000]
  ring

end Section4_2

end Papers.arxiv_2512_17603
