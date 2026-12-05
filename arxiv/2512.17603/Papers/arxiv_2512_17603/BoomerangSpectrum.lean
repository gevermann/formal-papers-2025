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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_17603.BoomerangSpectrumLemma
import Papers.arxiv_2512_17603.BoomerangUniformityLemmas
import Papers.arxiv_2512_17603.CharDecomp
import Papers.arxiv_2512_17603.CharacterSums
import Papers.arxiv_2512_17603.Mod12Helpers

/-!
# Section 4.2: Boomerang Spectrum of `F_2` and `F_{(3^{n-1}+1)/2}` in Characteristic `3`

This module formalizes Theorem 4.9 and Corollary 4.10 of Section 4.2 (`\label{subsec_BS_F2}`,
supporting Remark 4.7 `\label{MW25_remark}`) of Koo, Kwon, Ko, and Kim (`arXiv:2512.17603v2`)
over finite fields `F` of characteristic `3` with `|F| = 3^n` (`n ≥ 3` odd), building on
`BoomerangSpectrumLemma`:

1. **Theorem 4.9** (`bs_theorem_two`): for `n ≥ 3` odd, `β_{F_2} = 1` and the boomerang spectrum
   of `F_2` is `ν_0 = (3q - 5 + 2Λ) / 4`, `ν_1 = (q + 1 - 2Λ) / 4`, and `ν_i = 0` (`i ≥ 2`),
   where `Λ = ∑_{x ∈ F} χ(x + 1) χ(x^2 + 1)`.
2. **Corollary 4.10** (`bs_corollary_coulterMatthews_prev`): for `n ≥ 3` odd,
   `β_{F_{(3^{n-1} + 1)/2}} = 1` with the same boomerang spectrum as `F_2`.

## Main declarations

- `Papers.arxiv_2512_17603.bs_theorem_two`
- `Papers.arxiv_2512_17603.bs_corollary_coulterMatthews_prev`

## Source correspondence

- `Locally-APNBinomialsR.tex`: Section 4.2, Remark 4.7, Theorem 4.9, and Corollary 4.10; Lemma
  4.8 is in `BoomerangSpectrumLemma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_17603

open Finset Polynomial

section Section4_2

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma four_mul_nu1_eq (hchar : ringChar F = 3) {n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) :
    4 * (boomerangSpectrumCount (fBinomial F 2) 1 : ℤ) =
      (Fintype.card F : ℤ) + 1 -
        2 * ∑ x : F, quadraticChar F (x + 1) * quadraticChar F (x ^ 2 + 1) := by
  have h2_neg1 := two_eq_neg_one_char3 hchar
  have hn2_1 := neg_two_eq_one_char3 hchar
  have hq := card_mod4_eq_three hcard hn
  have hchar2 := char_ne_two hq
  set q := Fintype.card F
  set e := (q + 1) / 4
  have he_odd : Odd e := exp4_odd hcard hn
  have h0001_all : ∀ b : F, b ≠ 0 → (boomerangCharCount F 2 0 0 0 1 b = 1 ↔
      quadraticChar F b = -1 ∧ quadraticChar F (b ^ e + 1) = -1 ∧
        quadraticChar F (b ^ e - 1) = -1 ∧
        quadraticChar F ((-b ^ e + 1) ^ e + 1) = -1) :=
    fun b hb ↦ (boomerangCharCount_two_eq hchar hcard hn hb).1
  have h0010_all : ∀ b : F, b ≠ 0 → (boomerangCharCount F 2 0 0 1 0 b = 1 ↔
      quadraticChar F b = -1 ∧ quadraticChar F (b ^ e - 1) = -1 ∧
        quadraticChar F ((b ^ e + 1) ^ e - 1) = -1 ∧
        quadraticChar F (b ^ e + 1) = 1) :=
    fun b hb ↦ (boomerangCharCount_two_eq hchar hcard hn hb).2.1
  have h0100_all : ∀ b : F, b ≠ 0 → (boomerangCharCount F 2 0 1 0 0 b = 1 ↔
      quadraticChar F b = 1 ∧ quadraticChar F (b ^ e - 1) = 1 ∧
        quadraticChar F (b ^ e + 1) = 1 ∧
        quadraticChar F ((b ^ e + 1) ^ e + 1) = -1) :=
    fun b hb ↦ (boomerangCharCount_two_eq hchar hcard hn hb).2.2.1
  have h1000_all : ∀ b : F, b ≠ 0 → (boomerangCharCount F 2 1 0 0 0 b = 1 ↔
      quadraticChar F b = 1 ∧ quadraticChar F (b ^ e + 1) = 1 ∧
        quadraticChar F (b ^ e - 1) = -1 ∧
        quadraticChar F ((-b ^ e + 1) ^ e - 1) = -1) :=
    fun b hb ↦ (boomerangCharCount_two_eq hchar hcard hn hb).2.2.2
  have h_right_pair : ∀ b : F, b ≠ 0 →
      (boomerangCharCount F 2 0 1 0 0 b + boomerangCharCount F 2 0 0 1 0 b = 1 ↔
        quadraticChar F b * quadraticChar F (b ^ e - 1) = 1 ∧
          quadraticChar F (b ^ e + 1) = 1 ∧
          quadraticChar F ((b ^ e + 1) ^ e - 1) = -1) := by
    intro b hb
    have hle := boomerangCharCount_le_one_off_diag hq 2 (Nat.gcd_dvd_left 2 _) b
    have hprod_rel : quadraticChar F (b ^ e + 1) = 1 →
        quadraticChar F ((b ^ e + 1) ^ e + 1) * quadraticChar F ((b ^ e + 1) ^ e - 1) =
          quadraticChar F b := by
      intro hcp1
      have hmul : ((b ^ e + 1) ^ e + 1) * ((b ^ e + 1) ^ e - 1) = b ^ e := by
        have hp2 : ((b ^ e + 1) ^ e) ^ 2 = (quadraticChar F (b ^ e + 1) : F) * (b ^ e + 1) := by
          rw [← pow_mul, mul_comm e 2]
          exact pow_two_mul_exp4 hchar hcard hn (b ^ e + 1)
        rw [hcp1, Int.cast_one, one_mul] at hp2
        linear_combination hp2
      rw [← map_mul, hmul, chi_pow_exp4 hcard hn]
    constructor
    · intro hsum
      have hexcl : boomerangCharCount F 2 0 1 0 0 b = 0 ∨ boomerangCharCount F 2 0 0 1 0 b = 0 := by
        by_contra hboth
        push Not at hboth
        have h1 := (h0100_all b hb).mp (by omega)
        have h2 := (h0010_all b hb).mp (by omega)
        linarith
      rcases hexcl with h0 | h0
      · rw [h0, zero_add] at hsum
        obtain ⟨hc1, hc2, hc3, hc4⟩ := (h0010_all b hb).mp hsum
        exact ⟨by rw [hc1, hc2]; ring, hc4, hc3⟩
      · rw [h0, add_zero] at hsum
        obtain ⟨hc1, hc2, hc3, hc4⟩ := (h0100_all b hb).mp hsum
        have hpr := hprod_rel hc3
        rw [hc4, hc1] at hpr
        exact ⟨by rw [hc1, hc2]; ring, hc3, by linarith⟩
    · rintro ⟨hprod, hcp1, hnest⟩
      rcases quadraticChar_dichotomy hb with hbp | hbn
      · rw [hbp, one_mul] at hprod
        have h0100 : boomerangCharCount F 2 0 1 0 0 b = 1 := by
          refine (h0100_all b hb).mpr ⟨hbp, hprod, hcp1, ?_⟩
          have hpr := hprod_rel hcp1
          rw [hnest, hbp] at hpr
          linarith
        have h0010 : boomerangCharCount F 2 0 0 1 0 b = 0 := by
          by_contra hne
          have := (h0010_all b hb).mp (by omega)
          linarith
        omega
      · rw [hbn, neg_one_mul, neg_eq_iff_eq_neg] at hprod
        have h0010 : boomerangCharCount F 2 0 0 1 0 b = 1 :=
          (h0010_all b hb).mpr ⟨hbn, hprod, hnest, hcp1⟩
        have h0100 : boomerangCharCount F 2 0 1 0 0 b = 0 := by
          by_contra hne
          have := (h0100_all b hb).mp (by omega)
          linarith
        omega
  have h_left_pair : ∀ b : F, b ≠ 0 →
      (boomerangCharCount F 2 0 0 0 1 b + boomerangCharCount F 2 1 0 0 0 b = 1 ↔
        boomerangCharCount F 2 0 1 0 0 (-b) + boomerangCharCount F 2 0 0 1 0 (-b) = 1) := by
    intro b _
    rw [boomerangCharCount_swap 2 0 0 0 1 b, boomerangCharCount_swap 2 1 0 0 0 b]
  have h_beta_one : ∀ b : F, b ≠ 0 →
      (boomerangCount (fBinomial F 2) 1 b = 1 ↔
        (boomerangCharCount F 2 0 1 0 0 b + boomerangCharCount F 2 0 0 1 0 b = 1) ∨
        (boomerangCharCount F 2 0 1 0 0 (-b) + boomerangCharCount F 2 0 0 1 0 (-b) = 1)) := by
    intro b hb
    rw [boomerangCount_two_one_eq_sum hchar hcard hn hb, ← h_left_pair b hb]
    obtain ⟨hle1, hle2, hle3, hle4⟩ :=
      boomerangCharCount_le_one_off_diag hq 2 (Nat.gcd_dvd_left 2 _) b
    have hexcl : ¬ (boomerangCharCount F 2 0 0 0 1 b + boomerangCharCount F 2 1 0 0 0 b = 1 ∧
        boomerangCharCount F 2 0 1 0 0 b + boomerangCharCount F 2 0 0 1 0 b = 1) := by
      rintro ⟨hL, hR⟩
      obtain ⟨hprodR, hcp1R, _⟩ := (h_right_pair b hb).mp hR
      obtain ⟨hprodL, hcp1L, _⟩ :=
        (h_right_pair (-b) (neg_ne_zero.mpr hb)).mp ((h_left_pair b hb).mp hL)
      have hneg_e : (-b) ^ e = -(b ^ e) := he_odd.neg_pow b
      rw [hneg_e, show -b ^ e + 1 = -(b ^ e - 1) by ring, chi_neg_eq hq] at hcp1L
      rw [hneg_e, chi_neg_eq hq, show -b ^ e - 1 = -(b ^ e + 1) by ring,
        chi_neg_eq hq, hcp1R] at hprodL
      have hcm1 : quadraticChar F (b ^ e - 1) = -1 := by linarith
      have hbp : quadraticChar F b = 1 := by linarith
      rw [hbp, hcm1] at hprodR
      norm_num at hprodR
    rcases boomerangCharCount_asymmetry hq 2 b with ⟨h0100_0, h1000_0⟩ | ⟨h0001_0, h0010_0⟩ <;>
      omega
  let A : ℤ := ∑ b : F, (1 + quadraticChar F b * quadraticChar F (b ^ e - 1)) *
    (1 + quadraticChar F (b ^ e + 1)) * (1 - quadraticChar F ((b ^ e + 1) ^ e - 1))
  have hA_eq : A = 2 + 4 * (boomerangSpectrumCount (fBinomial F 2) 1 : ℤ) := by
    let P : F → Prop := fun b ↦ b ≠ 0 ∧
      boomerangCharCount F 2 0 1 0 0 b + boomerangCharCount F 2 0 0 1 0 b = 1
    have hP_card : 2 * (Finset.univ.filter P).card = boomerangSpectrumCount (fBinomial F 2) 1 := by
      have hdisj : Disjoint (Finset.univ.filter P)
          (Finset.univ.filter fun b : F ↦ P (-b)) := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        rw [mem_filter] at hb1 hb2
        obtain ⟨hprodR, hcp1R, _⟩ := (h_right_pair b hb1.2.1).mp hb1.2.2
        obtain ⟨hprodL, hcp1L, _⟩ := (h_right_pair (-b) hb2.2.1).mp hb2.2.2
        have hneg_e : (-b) ^ e = -(b ^ e) := he_odd.neg_pow b
        rw [hneg_e, show -b ^ e + 1 = -(b ^ e - 1) by ring, chi_neg_eq hq] at hcp1L
        rw [hneg_e, chi_neg_eq hq, show -b ^ e - 1 = -(b ^ e + 1) by ring,
          chi_neg_eq hq, hcp1R] at hprodL
        have hcm1 : quadraticChar F (b ^ e - 1) = -1 := by linarith
        have hbp : quadraticChar F b = 1 := by linarith
        rw [hbp, hcm1] at hprodR
        norm_num at hprodR
      have hunion : (Finset.univ.filter fun b : F ↦
            b ≠ 0 ∧ boomerangCount (fBinomial F 2) 1 b = 1) =
          (Finset.univ.filter P) ∪ (Finset.univ.filter fun b : F ↦ P (-b)) := by
        ext b
        simp only [mem_filter, mem_univ, true_and, mem_union, P, neg_ne_zero]
        constructor
        · rintro ⟨hb, h1⟩
          rcases (h_beta_one b hb).mp h1 with hL | hR
          · exact Or.inl ⟨hb, hL⟩
          · exact Or.inr ⟨hb, hR⟩
        · rintro (⟨hb, hL⟩ | ⟨hb, hR⟩)
          · exact ⟨hb, (h_beta_one b hb).mpr (Or.inl hL)⟩
          · exact ⟨hb, (h_beta_one b hb).mpr (Or.inr hR)⟩
      have hneg_card : (Finset.univ.filter fun b : F ↦ P (-b)).card = (Finset.univ.filter P).card :=
        Finset.card_bij (fun b _ ↦ -b)
          (fun b hb ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩)
          (fun _ _ _ _ h ↦ neg_injective h)
          (fun b hb ↦ ⟨-b, mem_filter.mpr ⟨mem_univ _, by
            rw [neg_neg]; exact (mem_filter.mp hb).2⟩, neg_neg b⟩)
      have hspec1 : boomerangSpectrumCount (fBinomial F 2) 1 =
          (Finset.univ.filter fun b : F ↦
            b ≠ 0 ∧ boomerangCount (fBinomial F 2) 1 b = 1).card :=
        boomerangSpectrumCount_eq_card_filter_of_iff _ _ fun _ ↦ Iff.rfl
      rw [hspec1, hunion, card_union_of_disjoint hdisj, hneg_card]
      ring
    have hterm : ∀ b : F,
        (1 + quadraticChar F b * quadraticChar F (b ^ e - 1)) *
          (1 + quadraticChar F (b ^ e + 1)) * (1 - quadraticChar F ((b ^ e + 1) ^ e - 1)) =
        if b = 0 then 2 else if P b then 8 else 0 := by
      intro b
      by_cases hb : b = 0
      · subst hb; simp [he_odd.pos.ne']
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb]
      dsimp [P]
      rw [if_congr (and_iff_right hb) rfl rfl]
      by_cases h1 : quadraticChar F b * quadraticChar F (b ^ e - 1) = 1
      · by_cases h2 : quadraticChar F (b ^ e + 1) = 1
        · by_cases h3 : quadraticChar F ((b ^ e + 1) ^ e - 1) = -1
          · rw [ite_eq_left_iff.mpr fun hn' ↦
              absurd ((h_right_pair b hb).mpr ⟨h1, h2, h3⟩) hn', h1, h2, h3]
            norm_num
          · rw [ite_eq_right_iff.mpr fun hp' ↦
              False.elim (h3 ((h_right_pair b hb).mp hp').2.2)]
            have hne0 : (b ^ e + 1) ^ e - 1 ≠ 0 := by
              intro h0
              have : (b ^ e + 1) ^ e = 1 := sub_eq_zero.mp h0
              have : b ^ e + 1 = 1 := (exp4Equiv hchar hcard hn).injective
                (by simp only [exp4Equiv_apply]; rw [this, one_pow])
              have : b ^ e = 0 := add_right_cancel (this.trans (zero_add 1).symm)
              exact hb ((pow_eq_zero_iff he_odd.pos.ne').mp this)
            rcases quadraticChar_dichotomy hne0 with hp | hn'
            · simp [h2, hp]
            · exact absurd hn' h3
        · rw [ite_eq_right_iff.mpr fun hp' ↦
            False.elim (h2 ((h_right_pair b hb).mp hp').2.1)]
          by_cases h0 : b ^ e + 1 = 0
          · have hbe : b ^ e = -1 := eq_neg_of_add_eq_zero_left h0
            have hcb : quadraticChar F b = -1 := by
              rw [← chi_pow_exp4 hcard hn b, hbe, chi_neg_one hq]
            have hbm1 : b ^ e - 1 = 1 := by rw [hbe]; linear_combination hn2_1
            rw [hcb, hbm1, MulChar.map_one]
            norm_num
          · rcases quadraticChar_dichotomy h0 with hp | hn'
            · exact absurd hp h2
            · simp [hn']
      · rw [ite_eq_right_iff.mpr fun hp' ↦
          False.elim (h1 ((h_right_pair b hb).mp hp').1)]
        by_cases h0 : b ^ e - 1 = 0
        · have hbep1 : b ^ e + 1 = -1 := by
            have hbe1 : b ^ e = 1 := sub_eq_zero.mp h0
            rw [hbe1]
            linear_combination h2_neg1
          rw [hbep1, chi_neg_one hq]
          norm_num
        · rcases quadraticChar_dichotomy hb with hbp | hbn <;>
            rcases quadraticChar_dichotomy h0 with hmp | hmn <;>
            simp_all
    dsimp [A]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F)), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have herase : ∑ b ∈ Finset.univ.erase (0 : F),
          (if b = 0 then (2 : ℤ) else if P b then 8 else 0) =
        ∑ b : F, if P b then (8 : ℤ) else 0 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F))]
      have hP0 : ¬ P 0 := fun h ↦ h.1 rfl
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP0, zero_add]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp hb).1]
    rw [herase, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcast : ((Finset.univ.filter P).card : ℤ) * 8 =
        4 * (boomerangSpectrumCount (fBinomial F 2) 1 : ℤ) := by
      have : 2 * ((Finset.univ.filter P).card : ℤ) =
          (boomerangSpectrumCount (fBinomial F 2) 1 : ℤ) := by exact_mod_cast hP_card
      linarith
    linarith
  have hA_eval : A = (q : ℤ) + 3 -
      2 * ∑ x : F, quadraticChar F (x + 1) * quadraticChar F (x ^ 2 + 1) := by
    have hA_sub : A = ∑ y : F, (1 + quadraticChar F y * quadraticChar F (y - 1)) *
          (1 + quadraticChar F (y + 1)) * (1 - quadraticChar F ((y + 1) ^ e - 1)) := by
      rw [← (exp4Equiv hchar hcard hn).sum_comp]
      dsimp [A]
      simp only [exp4Equiv_apply]
      simp_rw [chi_pow_exp4 hcard hn]
      dsimp [q, e]
    rw [hA_sub]
    have hA1 : ∑ y : F, (1 + quadraticChar F y * quadraticChar F (y - 1)) *
          (1 + quadraticChar F (y + 1)) * (1 - quadraticChar F ((y + 1) ^ e - 1)) =
        (q : ℤ) - 1 - ∑ y : F,
          (quadraticChar F (y * (y - 1)) + quadraticChar F (y + 1) +
            quadraticChar F (y * (y ^ 2 - 1))) * quadraticChar F ((y + 1) ^ e - 1) := by
      have hterm1 : ∀ y : F, (1 + quadraticChar F y * quadraticChar F (y - 1)) *
            (1 + quadraticChar F (y + 1)) * (1 - quadraticChar F ((y + 1) ^ e - 1)) =
          1 + quadraticChar F (y * (y - 1)) + quadraticChar F (y + 1) +
            quadraticChar F (y * (y ^ 2 - 1)) - quadraticChar F ((y + 1) ^ e - 1) -
            (quadraticChar F (y * (y - 1)) + quadraticChar F (y + 1) +
              quadraticChar F (y * (y ^ 2 - 1))) * quadraticChar F ((y + 1) ^ e - 1) := fun y ↦ by
        rw [map_mul, show y * (y ^ 2 - 1) = y * (y - 1) * (y + 1) by ring, map_mul, map_mul]
        ring
      simp_rw [hterm1]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hs1 : ∑ y : F, quadraticChar F (y * (y - 1)) = -1 := by
        simp_rw [show ∀ y : F, y * (y - 1) = 1 * y ^ 2 + (-1) * y + 0 by intro y; ring]
        rw [sum_quadraticChar_quadratic hchar2 one_ne_zero,
          ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h, MulChar.map_one]
      have hs2 : ∑ y : F, quadraticChar F (y + 1) = 0 :=
        (Fintype.sum_equiv (Equiv.addRight (1 : F)) _ _ fun _ ↦ rfl).trans
          (quadraticChar_sum_zero hchar2)
      have hs3 : ∑ y : F, quadraticChar F (y * (y ^ 2 - 1)) = 0 :=
        sum_quadraticChar_mul_sq_sub_one hq
      have hs4 : ∑ y : F, quadraticChar F ((y + 1) ^ e - 1) = 0 :=
        (Fintype.sum_equiv (((Equiv.addRight (1 : F)).trans (exp4Equiv hchar hcard hn)).trans
          (Equiv.subRight (1 : F))) _ _ fun y ↦ by
            simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.subRight_apply,
              exp4Equiv_apply]
            rfl).trans (quadraticChar_sum_zero hchar2)
      dsimp [q]
      linarith
    let psi : F ≃ F := (Equiv.addRight (1 : F)).trans (exp4Equiv hchar hcard hn)
    have hpsi_symm : ∀ t : F, psi.symm t = (quadraticChar F t : F) * t ^ 2 - 1 := by
      intro t
      have h1 : psi ((quadraticChar F t : F) * t ^ 2 - 1) = t := by
        dsimp [psi]
        simp only [exp4Equiv_apply]
        rw [show (quadraticChar F t : F) * t ^ 2 - 1 + 1 = (quadraticChar F t : F) * t ^ 2 by ring]
        by_cases ht0 : t = 0
        · subst ht0
          rw [quadraticChar_zero, Int.cast_zero, zero_mul, zero_pow he_odd.pos.ne']
        · rcases quadraticChar_dichotomy ht0 with htp | htn
          · rw [htp, Int.cast_one, one_mul, ← pow_mul, pow_two_mul_exp4 hchar hcard hn t, htp,
              Int.cast_one, one_mul]
          · rw [htn, Int.cast_neg, Int.cast_one, neg_one_mul, he_odd.neg_pow, ← pow_mul,
              pow_two_mul_exp4 hchar hcard hn t, htn]
            ring
      exact psi.injective ((psi.apply_symm_apply t).trans h1.symm)
    have hA2 : ∑ y : F,
          (quadraticChar F (y * (y - 1)) + quadraticChar F (y + 1) +
            quadraticChar F (y * (y ^ 2 - 1))) * quadraticChar F ((y + 1) ^ e - 1) =
        -4 + 2 * ∑ x : F, quadraticChar F (x + 1) * quadraticChar F (x ^ 2 + 1) := by
      rw [← psi.symm.sum_comp]
      have hpsi_val : ∀ t : F, psi (psi.symm t) = t := psi.apply_symm_apply
      have hterm2 : ∀ t : F,
          (quadraticChar F (psi.symm t * (psi.symm t - 1)) +
            quadraticChar F (psi.symm t + 1) +
            quadraticChar F (psi.symm t * (psi.symm t ^ 2 - 1))) *
            quadraticChar F ((psi.symm t + 1) ^ e - 1) =
          if t = 0 then 1 else
          (quadraticChar F t + 1) * quadraticChar F ((t + 1) * (t ^ 2 + 1)) +
            quadraticChar F t * quadraticChar F (t - 1) - (if t = 1 then 2 else 0) := fun t ↦ by
        have hpe : (psi.symm t + 1) ^ e = t := by
          have h1 : exp4Equiv hchar hcard hn (psi.symm t + 1) = t := hpsi_val t
          rwa [exp4Equiv_apply] at h1
        rw [hpe, hpsi_symm t]
        by_cases ht0 : t = 0
        · subst ht0
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            show (quadraticChar F 0 : F) * 0 ^ 2 - 1 = -1 by simp,
            neg_add_cancel, quadraticChar_zero, show (-1 : F) ^ 2 - 1 = 0 by ring,
            mul_zero, zero_sub, show (-1 : F) * (-1 - 1) = -1 by linear_combination -hn2_1,
            chi_neg_one hq]
          norm_num
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0]
        rcases quadraticChar_dichotomy ht0 with htp | htn
        · rw [htp, Int.cast_one, one_mul, show t ^ 2 - 1 + 1 = t ^ 2 by ring,
            show t ^ 2 - 1 - 1 = t ^ 2 - 2 by ring, quadraticChar_sq_one' ht0,
            show (t ^ 2 - 1) * ((t ^ 2 - 1) ^ 2 - 1) = (t ^ 2 - 1) * (t ^ 2 - 2) * t ^ 2 by ring,
            map_mul (quadraticChar F) ((t ^ 2 - 1) * (t ^ 2 - 2)) (t ^ 2),
            quadraticChar_sq_one' ht0, mul_one]
          by_cases ht1 : t = 1
          · subst ht1
            rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, sub_self, quadraticChar_zero,
              show ((1 : F) + 1) * (1 ^ 2 + 1) = 2 ^ 2 by ring,
              quadraticChar_sq_one' (by rw [h2_neg1]; exact neg_ne_zero.mpr one_ne_zero)]
            norm_num
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht1]
            have hfac : quadraticChar F ((t ^ 2 - 1) * (t ^ 2 - 2)) * quadraticChar F (t - 1) =
                quadraticChar F ((t + 1) * (t ^ 2 + 1)) := by
              rw [← map_mul,
                show (t ^ 2 - 1) * (t ^ 2 - 2) * (t - 1) =
                  (t - 1) ^ 2 * ((t + 1) * (t ^ 2 + 1)) by
                  linear_combination -(t - 1) ^ 2 * (t + 1) * h2_neg1,
                map_mul, quadraticChar_sq_one' (sub_ne_zero.mpr ht1), one_mul]
            linarith
        · have ht1 : t ≠ 1 := fun h1 ↦ by rw [h1, MulChar.map_one] at htn; norm_num at htn
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht1, htn, Int.cast_neg, Int.cast_one,
            neg_one_mul, show -t ^ 2 - 1 + 1 = -(t ^ 2) by ring, chi_neg_eq hq,
            quadraticChar_sq_one' ht0,
            show (-t ^ 2 - 1) * ((-t ^ 2 - 1) ^ 2 - 1) =
              (-t ^ 2 - 1) * (-t ^ 2 - 2) * (-(t ^ 2)) by ring,
            map_mul (quadraticChar F) ((-t ^ 2 - 1) * (-t ^ 2 - 2)) (-(t ^ 2)),
            chi_neg_eq hq, quadraticChar_sq_one' ht0]
          ring
      simp_rw [hterm2]
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F)), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have herase : ∑ t ∈ Finset.univ.erase (0 : F),
          (if t = 0 then (1 : ℤ) else
            (quadraticChar F t + 1) * quadraticChar F ((t + 1) * (t ^ 2 + 1)) +
              quadraticChar F t * quadraticChar F (t - 1) - (if t = 1 then 2 else 0)) =
          ∑ t ∈ Finset.univ.erase (0 : F),
            ((quadraticChar F t + 1) * quadraticChar F ((t + 1) * (t ^ 2 + 1)) +
              quadraticChar F t * quadraticChar F (t - 1) - (if t = 1 then 2 else 0)) :=
        Finset.sum_congr rfl fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp ht).1
      rw [herase, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hsub_t : ∑ t ∈ Finset.univ.erase (0 : F), quadraticChar F t * quadraticChar F (t - 1)
          = -1 := by
        rw [← zero_add (∑ t ∈ Finset.univ.erase (0 : F), _),
          ← zero_mul (quadraticChar F ((0 : F) - 1)), ← quadraticChar_zero (F := F),
          Finset.add_sum_erase _ (fun t : F ↦ quadraticChar F t * quadraticChar F (t - 1))
            (mem_univ (0 : F))]
        simp_rw [← map_mul, show ∀ t : F, t * (t - 1) = 1 * t ^ 2 + (-1) * t + 0 by intro t; ring]
        rw [sum_quadraticChar_quadratic hchar2 one_ne_zero,
          ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h, MulChar.map_one]
      have hcorr1 : ∑ t ∈ Finset.univ.erase (0 : F), (if t = 1 then (2 : ℤ) else 0) = 2 := by
        have h1mem : (1 : F) ∈ Finset.univ.erase (0 : F) := mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ h1mem, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hz : ∑ t ∈ (Finset.univ.erase (0 : F)).erase (1 : F),
            (if t = 1 then (2 : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun t ht ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp ht).1
        rw [hz, add_zero]
      have hsplit_t : ∑ t ∈ Finset.univ.erase (0 : F),
          (quadraticChar F t + 1) * quadraticChar F ((t + 1) * (t ^ 2 + 1)) =
          (∑ t : F, quadraticChar F (t * (t + 1) * (t ^ 2 + 1))) +
            ((∑ t : F, quadraticChar F ((t + 1) * (t ^ 2 + 1))) - 1) := by
        have h0_1 : ∑ t : F, quadraticChar F (t * (t + 1) * (t ^ 2 + 1)) =
            ∑ t ∈ Finset.univ.erase (0 : F),
              quadraticChar F t * quadraticChar F ((t + 1) * (t ^ 2 + 1)) := by
          rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F)), zero_mul, zero_mul,
            quadraticChar_zero, zero_add]
          exact Finset.sum_congr rfl fun t _ ↦ by rw [mul_assoc, map_mul]
        have h0_2 : ∑ t : F, quadraticChar F ((t + 1) * (t ^ 2 + 1)) =
            1 + ∑ t ∈ Finset.univ.erase (0 : F), quadraticChar F ((t + 1) * (t ^ 2 + 1)) := by
          rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F))]
          simp
        rw [h0_1, h0_2]
        simp only [add_sub_cancel_left]
        rw [← Finset.sum_add_distrib]
        have : ∀ t : F, (quadraticChar F t + 1) * quadraticChar F ((t + 1) * (t ^ 2 + 1)) =
            quadraticChar F t * quadraticChar F ((t + 1) * (t ^ 2 + 1)) +
              quadraticChar F ((t + 1) * (t ^ 2 + 1)) := fun _ ↦ by ring
        simp_rw [this]
      have hsq_p1_ne : ∀ t : F, t ^ 2 + 1 ≠ 0 := by
        intro t h0
        have hsq : IsSquare (-1 : F) := ⟨t, by linear_combination -h0⟩
        exact FiniteField.isSquare_neg_one_iff.mp hsq hq
      have hrat_sum : ∑ t : F, quadraticChar F (t * (t + 1) * (t ^ 2 + 1)) =
          -1 + ∑ x : F, quadraticChar F (x + 1) * quadraticChar F (x ^ 2 + 1) := by
        let f : F → F := fun t ↦ t * (t + 1) / (t ^ 2 + 1)
        have hf_ne1 : ∀ t : F, t ≠ 1 → f t ≠ 1 := by
          intro t ht1 h1
          have hmul := (div_eq_one_iff_eq (hsq_p1_ne t)).mp h1
          exact ht1 (by linear_combination hmul)
        have hfib : ∀ z : F, z ≠ 1 →
            ((Finset.univ.erase (1 : F)).filter fun t : F ↦ f t = z).card =
              (1 + quadraticChar F (1 + z - z ^ 2)).toNat := by
          intro z hz1
          have hz1_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
          have hquad_iff : ∀ t : F, t ≠ 1 →
              (f t = z ↔ (2 * (z - 1) * t - 1) ^ 2 = 1 + z - z ^ 2) := by
            intro t _
            dsimp [f]
            rw [div_eq_iff (hsq_p1_ne t)]
            constructor
            · intro heq
              linear_combination -4 * (z - 1) * heq - z * (z - 1) * h2_neg1
            · intro hsq
              have hdiff : (z - 1) * (t * (t + 1) - z * (t ^ 2 + 1)) = 0 := by
                linear_combination
                  -hsq - (z - 1) * (t * (t + 1) - z * (t ^ 2 + 1) + z) * h2_neg1
              exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hz1_ne)
          have hdisc_val : (1 + quadraticChar F (1 + z - z ^ 2)).toNat =
              if 1 + z - z ^ 2 = 0 then 1
              else if quadraticChar F (1 + z - z ^ 2) = 1 then 2 else 0 := by
            by_cases hd0 : 1 + z - z ^ 2 = 0
            · simp [hd0]
            · rcases quadraticChar_dichotomy hd0 with hdp | hdn
              · simp [hd0, hdp]
              · simp [hd0, hdn]
          rw [hdisc_val]
          by_cases hd0 : 1 + z - z ^ 2 = 0
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd0 h, Finset.card_eq_one]
            refine ⟨(2 * (z - 1))⁻¹, ?_⟩
            ext t
            simp only [mem_filter, mem_erase, mem_univ, and_true, mem_singleton]
            constructor
            · rintro ⟨ht1, hft⟩
              have hlin := sq_eq_zero_iff.mp ((hquad_iff t ht1).mp hft |>.trans hd0)
              have h2z : 2 * (z - 1) ≠ 0 :=
                mul_ne_zero (by rw [h2_neg1]; exact neg_ne_zero.mpr one_ne_zero) hz1_ne
              exact mul_left_cancel₀ h2z (by rw [mul_inv_cancel₀ h2z]; linear_combination hlin)
            · rintro rfl
              have h2z : 2 * (z - 1) ≠ 0 :=
                mul_ne_zero (by rw [h2_neg1]; exact neg_ne_zero.mpr one_ne_zero) hz1_ne
              have hne1 : (2 * (z - 1))⁻¹ ≠ 1 := by
                intro h1
                have h2z1 : 2 * (z - 1) = 1 := inv_eq_one.mp h1
                have hz20 : (2 : F) * z = 0 := by linear_combination h2z1 + h2_neg1
                have : z = 0 := (mul_eq_zero.mp hz20).resolve_left (Ring.two_ne_zero hchar2)
                subst this
                simp at hd0
              exact ⟨hne1, (hquad_iff _ hne1).mpr (by
                rw [mul_inv_cancel₀ h2z, sub_self, zero_pow two_ne_zero, hd0])⟩
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd0]
            rcases quadraticChar_dichotomy hd0 with hdp | hdn
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdp h]
              obtain ⟨w, hw⟩ := (quadraticChar_one_iff_isSquare hd0).mp hdp
              have hw0 : w ≠ 0 := fun h0 ↦ hd0 (by rw [hw, h0, zero_mul])
              have h2z : 2 * (z - 1) ≠ 0 :=
                mul_ne_zero (by rw [h2_neg1]; exact neg_ne_zero.mpr one_ne_zero) hz1_ne
              set t₁ := (1 + w) / (2 * (z - 1))
              set t₂ := (1 - w) / (2 * (z - 1))
              have ht12_ne : t₁ ≠ t₂ := by
                intro heq
                have : (1 + w) = (1 - w) := div_left_inj₀ h2z |>.mp heq
                have : 2 * w = 0 := by linear_combination this
                exact mul_ne_zero (by rw [h2_neg1]; exact neg_ne_zero.mpr one_ne_zero) hw0 this
              have ht_ne1 : ∀ u : F, (2 * (z - 1) * u - 1) ^ 2 = 1 + z - z ^ 2 → u ≠ 1 := by
                intro u hu rfl
                have hsq1 : (2 * (z - 1) - 1) ^ 2 = 1 + z - z ^ 2 := by simpa using hu
                have : (z - 1) ^ 2 = 0 := by
                  rw [h2_neg1] at hsq1
                  linear_combination -hsq1 + z * (z - 1) * h2_neg1
                exact hz1_ne (sq_eq_zero_iff.mp this)
              have ht1_sol : (2 * (z - 1) * t₁ - 1) ^ 2 = 1 + z - z ^ 2 := by
                have : 2 * (z - 1) * t₁ - 1 = w := by
                  dsimp [t₁]; field_simp [h2z, Ring.two_ne_zero hchar2]; ring
                rw [this, sq, hw]
              have ht2_sol : (2 * (z - 1) * t₂ - 1) ^ 2 = 1 + z - z ^ 2 := by
                have : 2 * (z - 1) * t₂ - 1 = -w := by
                  dsimp [t₂]; field_simp [h2z, Ring.two_ne_zero hchar2]; ring
                rw [this, neg_sq, sq, hw]
              have hset : ((Finset.univ.erase (1 : F)).filter fun t : F ↦ f t = z) = {t₁, t₂} := by
                ext t
                simp only [mem_filter, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
                constructor
                · rintro ⟨ht1, hft⟩
                  have hsq := (hquad_iff t ht1).mp hft
                  rw [hw, ← sq, sq_eq_sq_iff_eq_or_eq_neg] at hsq
                  rcases hsq with hpos | hneg
                  · left; dsimp [t₁]; rw [eq_div_iff h2z]; linear_combination hpos
                  · right; dsimp [t₂]; rw [eq_div_iff h2z]; linear_combination hneg
                · rintro (rfl | rfl)
                  · exact ⟨ht_ne1 t₁ ht1_sol, (hquad_iff t₁ (ht_ne1 t₁ ht1_sol)).mpr ht1_sol⟩
                  · exact ⟨ht_ne1 t₂ ht2_sol, (hquad_iff t₂ (ht_ne1 t₂ ht2_sol)).mpr ht2_sol⟩
              rw [hset, card_pair ht12_ne]
            · rw [ite_eq_right_iff.mpr fun h ↦ by rw [hdn] at h; norm_num at h,
                Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro t ht hft
              have hsq := (hquad_iff t (mem_erase.mp ht).1).mp hft
              have hc := congrArg (quadraticChar F) hsq
              rw [quadraticChar_sq_one' (fun h0 ↦ hd0 (by rw [← hsq, h0, zero_pow two_ne_zero])),
                hdn] at hc
              norm_num at hc
        have h1_val : quadraticChar F ((1 : F) * (1 + 1) * (1 ^ 2 + 1)) = 1 := by
          rw [show (1 : F) * (1 + 1) * (1 ^ 2 + 1) = 2 ^ 2 by ring,
            quadraticChar_sq_one' (by rw [h2_neg1]; exact neg_ne_zero.mpr one_ne_zero)]
        rw [← Finset.add_sum_erase _ _ (mem_univ (1 : F)), h1_val]
        have herase1 : ∑ t ∈ Finset.univ.erase (1 : F),
              quadraticChar F (t * (t + 1) * (t ^ 2 + 1)) =
            ∑ t ∈ Finset.univ.erase (1 : F), quadraticChar F (f t) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          dsimp [f]
          rw [div_eq_mul_inv, map_mul (quadraticChar F) (t * (t + 1)),
            map_mul (quadraticChar F) (t * (t + 1)), chi_inv]
        rw [herase1, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.erase (1 : F))
          (g := f) (fun t ht ↦ mem_erase.mpr ⟨hf_ne1 t (mem_erase.mp ht).1, mem_univ _⟩)]
        have hfib_sum : ∑ z ∈ Finset.univ.erase (1 : F),
            ∑ t ∈ (Finset.univ.erase (1 : F)).filter (fun t ↦ f t = z), quadraticChar F (f t) =
            ∑ z ∈ Finset.univ.erase (1 : F), (1 + quadraticChar F (1 + z - z ^ 2)) *
              quadraticChar F z := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hz1 := (mem_erase.mp hz).1
          rw [Finset.sum_congr rfl fun t ht ↦ by rw [(mem_filter.mp ht).2], Finset.sum_const,
            nsmul_eq_mul, hfib z hz1, Int.ofNat_toNat, max_eq_left (by
              have : -1 ≤ quadraticChar F (1 + z - z ^ 2) := by
                by_cases h0 : 1 + z - z ^ 2 = 0
                · simp [h0]
                · rcases quadraticChar_dichotomy h0 with h | h <;> simp [h]
              linarith)]
        rw [hfib_sum]
        have hadd_z1 : (∑ z ∈ Finset.univ.erase (1 : F),
              (1 + quadraticChar F (1 + z - z ^ 2)) * quadraticChar F z) =
            (∑ z : F, (1 + quadraticChar F (1 + z - z ^ 2)) * quadraticChar F z) - 2 := by
          rw [← Finset.add_sum_erase _ _ (mem_univ (1 : F))]
          simp
        rw [hadd_z1]
        have hsub_s : ∑ z : F, (1 + quadraticChar F (1 + z - z ^ 2)) * quadraticChar F z =
            ∑ x : F, quadraticChar F (x + 1) * quadraticChar F (x ^ 2 + 1) := by
          rw [← Fintype.sum_equiv (Equiv.neg F) _ _ fun _ ↦ rfl,
            ← Fintype.sum_equiv (Equiv.addRight (1 : F)) _ _ fun _ ↦ rfl]
          simp only [Equiv.neg_apply, Equiv.coe_addRight, add_mul, one_mul]
          rw [Finset.sum_add_distrib]
          have hlin0 : ∑ x : F, quadraticChar F (-(x + 1)) = 0 :=
            (Fintype.sum_equiv ((Equiv.addRight (1 : F)).trans (Equiv.neg F)) _ _
              fun _ ↦ rfl).trans (quadraticChar_sum_zero hchar2)
          rw [hlin0, zero_add]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hpoly : 1 + -(x + 1) - (-(x + 1)) ^ 2 = -(x ^ 2 + 1) := by
            linear_combination -x * h2_neg1
          rw [hpoly, chi_neg_eq hq, chi_neg_eq hq]
          ring
        rw [hsub_s]
        ring
      have hcos_eq : ∑ t : F, quadraticChar F ((t + 1) * (t ^ 2 + 1)) =
          ∑ x : F, quadraticChar F (x + 1) * quadraticChar F (x ^ 2 + 1) :=
        Finset.sum_congr rfl fun x _ ↦ map_mul _ _ _
      rw [hsplit_t, hsub_t, hcorr1, hrat_sum, hcos_eq]
      ring
    linarith
  linarith

/-- **Theorem 4.9**: for `p = 3` and `n ≥ 3` odd, `β_{F_2} = 1` and
the boomerang spectrum of `F_2` is `ν_0 = (3q - 5 + 2Λ) / 4`, `ν_1 = (q + 1 - 2Λ) / 4`, and
`ν_i = 0` (`i ≥ 2`), where `Λ = ∑_{x ∈ F} χ(x + 1) χ(x^2 + 1)`. -/
theorem bs_theorem_two (hchar : ringChar F = 3) {n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) (hn3 : 3 ≤ n) :
    let q := Fintype.card F
    let Λ : ℤ := ∑ x : F, quadraticChar F (x + 1) * quadraticChar F (x ^ 2 + 1)
    boomerangUniformity (fBinomial F 2) = 1 ∧
      4 * (boomerangSpectrumCount (fBinomial F 2) 0 : ℤ) = 3 * (q : ℤ) - 5 + 2 * Λ ∧
      4 * (boomerangSpectrumCount (fBinomial F 2) 1 : ℤ) = (q : ℤ) + 1 - 2 * Λ ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 1 → boomerangSpectrumCount (fBinomial F 2) i = 0 := by
  dsimp only
  have hq := card_mod4_eq_three hcard hn
  have hchar2 := char_ne_two hq
  set q := Fintype.card F
  have hq_ge27 : 27 ≤ q := by
    rw [show q = 3 ^ n from hcard]
    exact le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) hn3)
  have h4nu1 := four_mul_nu1_eq hchar hcard hn
  have hbu_le1 : boomerangUniformity (fBinomial F 2) ≤ 1 := by
    refine boomerangUniformity_le_of_forall fun a ha b hb ↦ ?_
    obtain ⟨g, hg0, hg⟩ := boomerangCount_fBinomial_eq_one_of_ne_zero hq 2 ha
    rw [hg b]
    have hc : g b ≠ 0 := fun h0 ↦ hb (g.injective (h0.trans hg0.symm))
    rw [boomerangCount_two_one_eq_sum hchar hcard hn hc]
    have hle := boomerangCharCount_le_one_off_diag hq 2 (Nat.gcd_dvd_left 2 _) (g b)
    obtain ⟨h0001, h0010, h0100, h1000⟩ := boomerangCharCount_two_eq hchar hcard hn hc
    by_cases c1 : boomerangCharCount F 2 0 0 0 1 (g b) = 1
    · obtain ⟨ha1, ha2, _, _⟩ := h0001.mp c1
      have c2 : boomerangCharCount F 2 0 0 1 0 (g b) = 0 := by
        by_contra hne
        have := (h0010.mp (by omega)).2.2.2
        linarith
      have c3 : boomerangCharCount F 2 0 1 0 0 (g b) = 0 := by
        by_contra hne
        have := (h0100.mp (by omega)).1
        linarith
      have c4 : boomerangCharCount F 2 1 0 0 0 (g b) = 0 := by
        by_contra hne
        have := (h1000.mp (by omega)).1
        linarith
      omega
    · by_cases c2 : boomerangCharCount F 2 0 0 1 0 (g b) = 1
      · obtain ⟨ha1, _, _, _⟩ := h0010.mp c2
        have c3 : boomerangCharCount F 2 0 1 0 0 (g b) = 0 := by
          by_contra hne
          have := (h0100.mp (by omega)).1
          linarith
        have c4 : boomerangCharCount F 2 1 0 0 0 (g b) = 0 := by
          by_contra hne
          have := (h1000.mp (by omega)).1
          linarith
        omega
      · by_cases c3 : boomerangCharCount F 2 0 1 0 0 (g b) = 1
        · obtain ⟨_, ha2, _, _⟩ := h0100.mp c3
          have c4 : boomerangCharCount F 2 1 0 0 0 (g b) = 0 := by
            by_contra hne
            have := (h1000.mp (by omega)).2.2.1
            linarith
          omega
        · omega
  let g : F[X] := (X + 1) * (X ^ 2 + 1)
  have hg_deg : g.natDegree = 3 := by dsimp [g]; compute_degree!
  have hg_sqf : Squarefree g := by
    have h2_inv : C (2⁻¹ : F) * 2 = 1 := by
      rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ (Ring.two_ne_zero hchar2), map_one]
    have hcop1 : IsCoprime (X + 1 : F[X]) (X ^ 2 + 1) := by
      refine ⟨-C (2⁻¹ : F) * (X - 1), C (2⁻¹ : F), ?_⟩
      linear_combination h2_inv
    have hsq1 : Squarefree (X + 1 : F[X]) := by
      rw [show (X + 1 : F[X]) = X - C (-1) by simp]
      exact (irreducible_X_sub_C (-1)).squarefree
    have hsq2 : Squarefree (X ^ 2 + 1 : F[X]) := by
      refine squarefree_of_isCoprime_derivative ⟨1, -C (2⁻¹ : F) * X, ?_⟩
      rw [derivative_add, derivative_X_pow, derivative_one, add_zero, Nat.cast_ofNat, map_ofNat]
      linear_combination -X ^ 2 * h2_inv
    exact squarefree_mul_iff.mpr ⟨hcop1.isRelPrime, hsq1, hsq2⟩
  have hweil := abs_sum_quadraticChar_eval_le_of_squarefree hchar2 (by omega : 0 < g.natDegree)
    hg_sqf
  rw [hg_deg] at hweil
  have hg_sum : ∑ x : F, quadraticChar F (g.eval x) =
      ∑ x : F, quadraticChar F (x + 1) * quadraticChar F (x ^ 2 + 1) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [g]
    simp [eval_mul, eval_add, eval_pow, eval_X, eval_one, map_mul]
  rw [hg_sum] at hweil
  have hnu1_pos : 0 < boomerangSpectrumCount (fBinomial F 2) 1 := by
    have habs := (abs_le.mp hweil).2
    have hsq_lt : (4 * Real.sqrt q) ^ 2 < ((q : ℝ) + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
      have hqr : (27 : ℝ) ≤ q := by exact_mod_cast hq_ge27
      nlinarith
    have hlt : 4 * Real.sqrt q < (q : ℝ) + 1 := by nlinarith [Real.sqrt_nonneg q]
    have h4r : (4 * (boomerangSpectrumCount (fBinomial F 2) 1 : ℤ) : ℝ) =
        (q : ℝ) + 1 - 2 *
          ((∑ x : F, quadraticChar F (x + 1) * quadraticChar F (x ^ 2 + 1) : ℤ) : ℝ) := by
      have h := congrArg (Int.cast : ℤ → ℝ) h4nu1
      push_cast at h ⊢
      exact h
    push_cast [quadraticChar_apply] at h4r
    have hpos_r : (0 : ℝ) < (boomerangSpectrumCount (fBinomial F 2) 1 : ℝ) := by
      norm_num at habs
      linarith
    exact_mod_cast hpos_r
  have hbu_eq1 : boomerangUniformity (fBinomial F 2) = 1 := by
    refine le_antisymm hbu_le1 ?_
    rw [boomerangSpectrumCount_eq_card_filter_of_iff _ _ fun _ ↦ Iff.rfl, Finset.card_pos]
      at hnu1_pos
    obtain ⟨b, hb⟩ := hnu1_pos
    simp only [mem_filter, mem_univ, true_and] at hb
    exact hb.2 ▸ boomerangCount_le_boomerangUniformity (fBinomial F 2) one_ne_zero hb.1
  have htot := sum_boomerangSpectrumCount (fBinomial F 2)
  have hother : ∀ i : ℕ, i ≠ 0 → i ≠ 1 → boomerangSpectrumCount (fBinomial F 2) i = 0 := by
    intro i hi0 hi1
    simp only [boomerangSpectrumCount_eq_card_filter_of_iff _ _ fun _ ↦ Iff.rfl,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff, mem_univ, forall_true_left, not_and]
    intro b hb0 hbi
    have hle := boomerangCount_le_boomerangUniformity (fBinomial F 2) one_ne_zero hb0
    omega
  have hsum01 : boomerangSpectrumCount (fBinomial F 2) 0 +
      boomerangSpectrumCount (fBinomial F 2) 1 = q - 1 := by
    have hsplit : ∑ i ∈ range (q ^ 2 + 1), boomerangSpectrumCount (fBinomial F 2) i =
        boomerangSpectrumCount (fBinomial F 2) 0 + boomerangSpectrumCount (fBinomial F 2) 1 := by
      have h0mem : 0 ∈ range (q ^ 2 + 1) := mem_range.mpr (by omega)
      have h1mem : 1 ∈ (range (q ^ 2 + 1)).erase 0 :=
        mem_erase.mpr ⟨by decide, mem_range.mpr (by nlinarith)⟩
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
      have hzero : ∑ i ∈ ((range (q ^ 2 + 1)).erase 0).erase 1,
          boomerangSpectrumCount (fBinomial F 2) i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [mem_erase, mem_erase] at hi
          exact hother i hi.2.1 hi.1
      rw [hzero, add_zero]
    linarith
  have h4nu0 : 4 * (boomerangSpectrumCount (fBinomial F 2) 0 : ℤ) =
      3 * (q : ℤ) - 5 +
        2 * ∑ x : F, quadraticChar F (x + 1) * quadraticChar F (x ^ 2 + 1) := by
    have hs : (boomerangSpectrumCount (fBinomial F 2) 0 : ℤ) +
        (boomerangSpectrumCount (fBinomial F 2) 1 : ℤ) = (q : ℤ) - 1 := by
      have : (q : ℤ) ≥ 1 := by omega
      omega
    linarith
  exact ⟨hbu_eq1, h4nu0, h4nu1, hother⟩

/-- **Corollary 4.10**: for `p = 3` and `n ≥ 3` odd,
`β_{F_{(3^{n-1} + 1)/2}} = 1`, and `F_{(3^{n-1} + 1)/2}` has the exact same boomerang spectrum as
`F_2`. -/
theorem bs_corollary_coulterMatthews_prev (hchar : ringChar F = 3) {n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) (hn3 : 3 ≤ n) :
    let r := (3 ^ (n - 1) + 1) / 2
    boomerangUniformity (fBinomial F r) = 1 ∧
      ∀ i : ℕ, boomerangSpectrumCount (fBinomial F r) i = boomerangSpectrumCount (fBinomial F 2)
        i := by
  dsimp only
  have hsub : n - (n - 1) = 1 := by omega
  have heq := linearlyEquivalent_fBinomial_coulterMatthews (by decide : Odd 3) hchar hcard
    (k := n - 1) (by omega)
  rw [hsub, show (3 ^ 1 + 1) / 2 = 2 by decide] at heq
  have hspec := spectrumCount_fBinomial_coulterMatthews (by decide : Odd 3) hchar hcard
    (card_mod4_eq_three hcard hn) (k := n - 1) (by omega)
  simp only [hsub, show (3 ^ 1 + 1) / 2 = 2 by decide] at hspec
  have hbu2 := (bs_theorem_two hchar hcard hn hn3).1
  refine ⟨?_, fun i ↦ (hspec i).2⟩
  rw [← heq.affinelyEquivalent.boomerangUniformity_eq, hbu2]

end Section4_2

end Papers.arxiv_2512_17603
