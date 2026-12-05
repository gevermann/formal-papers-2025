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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Character-Partition Decompositions and Spectrum Sum Identities

This module establishes the basic character-partition decompositions and spectrum sum identities
for `F_r` from Koo, Kwon, Ko, and Kim (`arXiv:2512.17603v2`):

1. Field partition `mem_charSet_cases` and values of `F_r(x + 1) - F_r(x)` on `S_{00}, S_{01},
   S_{10}, S_{11}`.
2. Differential count decomposition `diffTableCount_fBinomial_one_eq_sum_diffCharCount` and
   boomerang count decomposition `boomerangCount_fBinomial_one_decomp`.
3. Spectrum sum identities `sum_diffSpectrumCount`, `sum_mul_diffSpectrumCount`, and
   `sum_boomerangSpectrumCount`.

## Main declarations

- `Papers.arxiv_2512_17603.mem_charSet_cases`
- `Papers.arxiv_2512_17603.fBinomial_diff_on_charSet_00`
- `Papers.arxiv_2512_17603.fBinomial_diff_on_charSet_01`
- `Papers.arxiv_2512_17603.fBinomial_diff_on_charSet_10`
- `Papers.arxiv_2512_17603.fBinomial_diff_on_charSet_11`
- `Papers.arxiv_2512_17603.diffTableCount_fBinomial_one_eq_sum_diffCharCount`
- `Papers.arxiv_2512_17603.boomerangCount_fBinomial_one_decomp`
- `Papers.arxiv_2512_17603.sum_diffSpectrumCount`
- `Papers.arxiv_2512_17603.sum_mul_diffSpectrumCount`
- `Papers.arxiv_2512_17603.sum_boomerangSpectrumCount`

## Source correspondence

- `Locally-APNBinomialsR.tex`: eq. (14) (`\label{DS_identity}`, `sum_diffSpectrumCount`,
  `sum_mul_diffSpectrumCount`), eq. (26) (`\label{BS_identity}`, `sum_boomerangSpectrumCount`),
  and Section 3–4 character-partition decompositions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_17603

open Finset

section CharacterDecomp

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Partition of `F` into `{0, -1}` and the four character sets `S_{00}, S_{01}, S_{10}, S_{11}`.
-/
lemma mem_charSet_cases (x : F) :
    x = 0 ∨ x = -1 ∨
      x ∈ charSet F 0 0 ∨ x ∈ charSet F 0 1 ∨ x ∈ charSet F 1 0 ∨ x ∈ charSet F 1 1 := by
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  by_cases hx1 : x = -1
  · exact Or.inr (Or.inl hx1)
  have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (eq_neg_of_add_eq_zero_left h)
  rcases quadraticChar_dichotomy hx0 with h0 | h0 <;>
    rcases quadraticChar_dichotomy hx1' with h1 | h1
  · exact Or.inr (Or.inr (Or.inl (mem_charSet_zero_zero.mpr ⟨h0, h1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_charSet_zero_one.mpr ⟨h0, h1⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_charSet_one_zero.mpr ⟨h0, h1⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_charSet_one_one.mpr ⟨h0, h1⟩)))))

/-- Difference `F_r(x + 1) - F_r(x)` on `S_{00}`. -/
lemma fBinomial_diff_on_charSet_00 {r : ℕ} {x : F} (hx : x ∈ charSet F 0 0) :
    fBinomial F r (x + 1) - fBinomial F r x = 2 * ((x + 1) ^ r - x ^ r) := by
  obtain ⟨hx0, hx1⟩ := mem_charSet_zero_zero.mp hx
  rw [fBinomial_eq_two_mul_of_char_eq_one hx1, fBinomial_eq_two_mul_of_char_eq_one hx0]
  ring

/-- Difference `F_r(x + 1) - F_r(x)` on `S_{01}`. -/
lemma fBinomial_diff_on_charSet_01 {r : ℕ} {x : F} (hx : x ∈ charSet F 0 1) :
    fBinomial F r (x + 1) - fBinomial F r x = -2 * x ^ r := by
  obtain ⟨hx0, hx1⟩ := mem_charSet_zero_one.mp hx
  rw [fBinomial_eq_zero_of_char_eq_neg_one hx1, fBinomial_eq_two_mul_of_char_eq_one hx0]
  ring

/-- Difference `F_r(x + 1) - F_r(x)` on `S_{10}`. -/
lemma fBinomial_diff_on_charSet_10 {r : ℕ} {x : F} (hx : x ∈ charSet F 1 0) :
    fBinomial F r (x + 1) - fBinomial F r x = 2 * (x + 1) ^ r := by
  obtain ⟨hx0, hx1⟩ := mem_charSet_one_zero.mp hx
  rw [fBinomial_eq_two_mul_of_char_eq_one hx1, fBinomial_eq_zero_of_char_eq_neg_one hx0]
  ring

/-- Difference `F_r(x + 1) - F_r(x)` on `S_{11}`. -/
lemma fBinomial_diff_on_charSet_11 {r : ℕ} {x : F} (hx : x ∈ charSet F 1 1) :
    fBinomial F r (x + 1) - fBinomial F r x = 0 := by
  obtain ⟨hx0, hx1⟩ := mem_charSet_one_one.mp hx
  rw [fBinomial_eq_zero_of_char_eq_neg_one hx1, fBinomial_eq_zero_of_char_eq_neg_one hx0, sub_zero]

/-- Decomposition of `δ_{F_r}(1, b)` into `D_{00}(b) + D_{01}(b) + D_{10}(b) + D_{11}(b)`
plus the boundary contributions at `x = 0` (`b = 2`) and `x = -1` (`b = 0`) when `q ≡ 3 (mod 4)`. -/
theorem diffTableCount_fBinomial_one_eq_sum_diffCharCount
    (hq : Fintype.card F % 4 = 3) {r : ℕ} (hr : 0 < r) (b : F) :
    Function.diffTableCount (fBinomial F r) 1 b =
      diffCharCount F r 0 0 b + diffCharCount F r 0 1 b +
        diffCharCount F r 1 0 b + diffCharCount F r 1 1 b +
        (if b = 0 then 1 else 0) + (if b = 2 then 1 else 0) := by
  have hchar : ringChar F ≠ 2 := by
    intro h2
    have hev := FiniteField.even_card_of_char_two h2
    omega
  have hneg1 : quadraticChar F (-1 : F) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff]
    exact not_not.mpr hq
  have h0_ne_neg1 : (0 : F) ≠ -1 := by
    intro h
    have : (1 : F) = 0 := by
      calc
        (1 : F) = 0 + 1 := (zero_add 1).symm
        _ = -1 + 1 := by rw [h]
        _ = 0 := neg_add_cancel 1
    exact one_ne_zero this
  have h2_ne_0 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hval0 : Function.addDeriv (fBinomial F r) 1 0 = 2 := by
    rw [Function.addDeriv_apply, zero_add, fBinomial_zero hr, sub_zero, fBinomial_apply, one_pow,
      MulChar.map_one, Int.cast_one]
    ring
  have hval_neg1 : Function.addDeriv (fBinomial F r) 1 (-1) = 0 := by
    rw [Function.addDeriv_apply, neg_add_cancel, fBinomial_zero hr, zero_sub,
      fBinomial_eq_zero_of_char_eq_neg_one hneg1, neg_zero]
  let P : F → Prop := fun x ↦ Function.addDeriv (fBinomial F r) 1 x = b
  let S00 := (charSet F 0 0).filter P
  let S01 := (charSet F 0 1).filter P
  let S10 := (charSet F 1 0).filter P
  let S11 := (charSet F 1 1).filter P
  let Sbd : Finset F := (if P 0 then {0} else ∅) ∪ (if P (-1) then {-1} else ∅)
  have hdisj_sets :
      Disjoint S00 S01 ∧ Disjoint (S00 ∪ S01) S10 ∧
        Disjoint (S00 ∪ S01 ∪ S10) S11 ∧ Disjoint (S00 ∪ S01 ∪ S10 ∪ S11) Sbd := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (mem_charSet_zero_zero.mp (mem_filter.mp hx1).1).2
      have h2 := (mem_charSet_zero_one.mp (mem_filter.mp hx2).1).2
      rw [h1] at h2; norm_num at h2
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h2 := (mem_charSet_one_zero.mp (mem_filter.mp hx2).1).1
      rcases mem_union.mp hx1 with hx | hx
      · have h1 := (mem_charSet_zero_zero.mp (mem_filter.mp hx).1).1
        rw [h1] at h2; norm_num at h2
      · have h1 := (mem_charSet_zero_one.mp (mem_filter.mp hx).1).1
        rw [h1] at h2; norm_num at h2
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨h2a, h2b⟩ := mem_charSet_one_one.mp (mem_filter.mp hx2).1
      rcases mem_union.mp hx1 with hx12 | hx3
      · rcases mem_union.mp hx12 with hx | hx
        · have h1 := (mem_charSet_zero_zero.mp (mem_filter.mp hx).1).1
          rw [h1] at h2a; norm_num at h2a
        · have h1 := (mem_charSet_zero_one.mp (mem_filter.mp hx).1).1
          rw [h1] at h2a; norm_num at h2a
      · have h1 := (mem_charSet_one_zero.mp (mem_filter.mp hx3).1).2
        rw [h1] at h2b; norm_num at h2b
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hx01 : x = 0 ∨ x = -1 := by
        rcases mem_union.mp hx2 with h | h
        · split_ifs at h <;> simp_all
        · split_ifs at h <;> simp_all
      have hmem : ∀ i j, x ∈ charSet F i j → False := by
        intro i j hij
        obtain ⟨ha, hb⟩ := mem_charSet.mp hij
        rcases hx01 with rfl | rfl
        · simp at ha
          exact pow_ne_zero i (by decide) ha.symm
        · simp at hb
          exact pow_ne_zero j (by decide) hb.symm
      rcases mem_union.mp hx1 with hx123 | hx4
      · rcases mem_union.mp hx123 with hx12 | hx3
        · rcases mem_union.mp hx12 with hx | hx
          · exact hmem 0 0 (mem_filter.mp hx).1
          · exact hmem 0 1 (mem_filter.mp hx).1
        · exact hmem 1 0 (mem_filter.mp hx3).1
      · exact hmem 1 1 (mem_filter.mp hx4).1
  have hunion :
      (Finset.univ.filter P) = S00 ∪ S01 ∪ S10 ∪ S11 ∪ Sbd := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, S00, S01, S10, S11, Sbd]
    constructor
    · intro hPx
      rcases mem_charSet_cases x with rfl | rfl | h | h | h | h
      · exact Or.inr (Or.inl (by simp [hPx]))
      · exact Or.inr (Or.inr (by simp [hPx]))
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h, hPx⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h, hPx⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨h, hPx⟩))
      · exact Or.inl (Or.inr ⟨h, hPx⟩)
    · rintro ((((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | (h | h))
      · exact h
      · exact h
      · exact h
      · exact h
      · split_ifs at h with h0 <;> simp_all
      · split_ifs at h with h1 <;> simp_all
  have hSbd_card : Sbd.card = (if b = 0 then 1 else 0) + (if b = 2 then 1 else 0) := by
    have hd : Disjoint (if P 0 then ({0} : Finset F) else ∅)
        (if P (-1) then ({-1} : Finset F) else ∅) := by
      split_ifs <;> simp [h0_ne_neg1]
    rw [card_union_of_disjoint hd]
    have hP0 : P 0 ↔ b = 2 := by
      change Function.addDeriv (fBinomial F r) 1 0 = b ↔ b = 2
      rw [hval0]
      exact eq_comm
    have hP1 : P (-1) ↔ b = 0 := by
      change Function.addDeriv (fBinomial F r) 1 (-1) = b ↔ b = 0
      rw [hval_neg1]
      exact eq_comm
    by_cases hb0 : b = 0
    · have hb2 : b ≠ 2 := by rw [hb0]; exact h2_ne_0.symm
      have hp0 : ¬ P 0 := fun h ↦ hb2 (hP0.mp h)
      have hp1 : P (-1) := hP1.mpr hb0
      simp [hb0, hp0, hp1, h2_ne_0.symm]
    · by_cases hb2 : b = 2
      · have hp0 : P 0 := hP0.mpr hb2
        have hp1 : ¬ P (-1) := fun h ↦ hb0 (hP1.mp h)
        simp [hb2, hp0, hp1, h2_ne_0]
      · have hp0 : ¬ P 0 := fun h ↦ hb2 (hP0.mp h)
        have hp1 : ¬ P (-1) := fun h ↦ hb0 (hP1.mp h)
        simp [hb0, hb2, hp0, hp1]
  rw [Function.diffTableCount_eq_card_filter, hunion,
    card_union_of_disjoint hdisj_sets.2.2.2,
    card_union_of_disjoint hdisj_sets.2.2.1,
    card_union_of_disjoint hdisj_sets.2.1,
    card_union_of_disjoint hdisj_sets.1,
    hSbd_card]
  have hcard_eq : ∀ i j : ℕ,
      ((charSet F i j).filter P).card = diffCharCount F r i j b := fun i j ↦ by
    rw [diffCharCount_def]
    exact congrArg Finset.card (Finset.filter_congr fun x _ ↦ by
      simp [P, Function.addDeriv_apply])
  dsimp only [S00, S01, S10, S11]
  rw [hcard_eq 0 0, hcard_eq 0 1, hcard_eq 1 0, hcard_eq 1 1]
  ring

/-- Decomposition of `β_{F_r}(1, b)` into `B_{ijkl}(b)` (`i, j, k, l ∈ {0, 1}`)
plus the boundary pairs `(x, y)` with `x ∈ {0, -1}` or `y ∈ {0, -1}`. -/
lemma boomerangCount_fBinomial_one_decomp {r : ℕ} (b : F) :
    boomerangCount (fBinomial F r) 1 b =
      (∑ i ∈ range 2, ∑ j ∈ range 2, ∑ k ∈ range 2, ∑ l ∈ range 2,
        boomerangCharCount F r i j k l b) +
      ((Finset.univ.filter fun p : F × F ↦
        (p.1 = 0 ∨ p.1 = -1 ∨ p.2 = 0 ∨ p.2 = -1) ∧
        (fBinomial F r p.1 - fBinomial F r p.2 = b ∧
          fBinomial F r (p.1 + 1) - fBinomial F r (p.2 + 1) = b))).card := by
  let Q : F × F → Prop := fun p ↦
    fBinomial F r p.1 - fBinomial F r p.2 = b ∧
      fBinomial F r (p.1 + 1) - fBinomial F r (p.2 + 1) = b
  let Bd : F × F → Prop := fun p ↦ p.1 = 0 ∨ p.1 = -1 ∨ p.2 = 0 ∨ p.2 = -1
  have hsplit :
      (Finset.univ.filter Q).card =
        (Finset.univ.filter fun p ↦ ¬ Bd p ∧ Q p).card +
          (Finset.univ.filter fun p ↦ Bd p ∧ Q p).card := by
    have hun :
        (Finset.univ.filter Q) =
          (Finset.univ.filter fun p ↦ ¬ Bd p ∧ Q p) ∪
            (Finset.univ.filter fun p ↦ Bd p ∧ Q p) := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_union]
      tauto
    have hd :
        Disjoint (Finset.univ.filter fun p ↦ ¬ Bd p ∧ Q p)
          (Finset.univ.filter fun p ↦ Bd p ∧ Q p) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (mem_filter.mp hp1).2.1 (mem_filter.mp hp2).2.1
    rw [hun, card_union_of_disjoint hd]
  have hnonbd :
      (Finset.univ.filter fun p ↦ ¬ Bd p ∧ Q p) =
        (range 2 ×ˢ range 2 ×ˢ range 2 ×ˢ range 2).biUnion fun t ↦
          ((charSet F t.1 t.2.1) ×ˢ (charSet F t.2.2.1 t.2.2.2)).filter Q := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_product, mem_range, Bd,
      not_or]
    constructor
    · rintro ⟨⟨hx0, hx1, hy0, hy1⟩, hQ⟩
      have hx_cases : ∃ i < 2, ∃ j < 2, x ∈ charSet F i j := by
        rcases mem_charSet_cases x with h | h | h | h | h | h
        · exact absurd h hx0
        · exact absurd h hx1
        · exact ⟨0, by decide, 0, by decide, h⟩
        · exact ⟨0, by decide, 1, by decide, h⟩
        · exact ⟨1, by decide, 0, by decide, h⟩
        · exact ⟨1, by decide, 1, by decide, h⟩
      have hy_cases : ∃ k < 2, ∃ l < 2, y ∈ charSet F k l := by
        rcases mem_charSet_cases y with h | h | h | h | h | h
        · exact absurd h hy0
        · exact absurd h hy1
        · exact ⟨0, by decide, 0, by decide, h⟩
        · exact ⟨0, by decide, 1, by decide, h⟩
        · exact ⟨1, by decide, 0, by decide, h⟩
        · exact ⟨1, by decide, 1, by decide, h⟩
      obtain ⟨i, hi, j, hj, hxij⟩ := hx_cases
      obtain ⟨k, hk, l, hl, hykl⟩ := hy_cases
      exact ⟨(i, j, k, l), ⟨hi, hj, hk, hl⟩, ⟨hxij, hykl⟩, hQ⟩
    · rintro ⟨⟨i, j, k, l⟩, ⟨_, _, _, _⟩, ⟨hxij, hykl⟩, hQ⟩
      obtain ⟨hxa, hxb⟩ := mem_charSet.mp hxij
      obtain ⟨hya, hyb⟩ := mem_charSet.mp hykl
      refine ⟨⟨?_, ?_, ?_, ?_⟩, hQ⟩
      · rintro rfl; simp at hxa; exact pow_ne_zero i (by decide) hxa.symm
      · rintro rfl; simp at hxb; exact pow_ne_zero j (by decide) hxb.symm
      · rintro rfl; simp at hya; exact pow_ne_zero k (by decide) hya.symm
      · rintro rfl; simp at hyb; exact pow_ne_zero l (by decide) hyb.symm
  have hdisj :
      ((range 2 ×ˢ range 2 ×ˢ range 2 ×ˢ range 2 :
          Finset (ℕ × ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ × ℕ)).PairwiseDisjoint
        fun t ↦ ((charSet F t.1 t.2.1) ×ˢ (charSet F t.2.2.1 t.2.2.2)).filter Q := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ⟨x, y⟩ hp1 hp2
    rw [mem_coe, mem_product, mem_range, mem_product, mem_range, mem_product, mem_range,
      mem_range] at ht₁ ht₂
    rw [mem_filter, mem_product] at hp1 hp2
    obtain ⟨hxa1, hxb1⟩ := mem_charSet.mp hp1.1.1
    obtain ⟨hya1, hyb1⟩ := mem_charSet.mp hp1.1.2
    obtain ⟨hxa2, hxb2⟩ := mem_charSet.mp hp2.1.1
    obtain ⟨hya2, hyb2⟩ := mem_charSet.mp hp2.1.2
    have hpow_inj : ∀ a b : ℕ, a < 2 → b < 2 → (-1 : ℤ) ^ a = (-1 : ℤ) ^ b → a = b := by
      intro a b ha hb h
      interval_cases a <;> interval_cases b <;> simp at h ⊢
    have hi : t₁.1 = t₂.1 := hpow_inj _ _ ht₁.1 ht₂.1 (hxa1.symm.trans hxa2)
    have hj : t₁.2.1 = t₂.2.1 := hpow_inj _ _ ht₁.2.1 ht₂.2.1 (hxb1.symm.trans hxb2)
    have hk : t₁.2.2.1 = t₂.2.2.1 := hpow_inj _ _ ht₁.2.2.1 ht₂.2.2.1 (hya1.symm.trans hya2)
    have hl : t₁.2.2.2 = t₂.2.2.2 := hpow_inj _ _ ht₁.2.2.2 ht₂.2.2.2 (hyb1.symm.trans hyb2)
    exact hne (Prod.ext hi (Prod.ext hj (Prod.ext hk hl)))
  have hsum4 :
      ((range 2 ×ˢ range 2 ×ˢ range 2 ×ˢ range 2).biUnion fun t ↦
        ((charSet F t.1 t.2.1) ×ˢ (charSet F t.2.2.1 t.2.2.2)).filter Q).card =
      ∑ i ∈ range 2, ∑ j ∈ range 2, ∑ k ∈ range 2, ∑ l ∈ range 2,
        boomerangCharCount F r i j k l b := by
    rw [card_biUnion hdisj, Finset.sum_product]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_product]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_product]
    refine sum_congr rfl fun k _ ↦ ?_
    refine sum_congr rfl fun l _ ↦ ?_
    exact (boomerangCharCount_def F r i j k l b).symm
  rw [boomerangCount_eq_card_filter, hsplit, hnonbd, hsum4]

omit [DecidableEq F] in
/-- Sum of differential spectrum multiplicities: `∑_{i=0}^{|F|} ω_i = |F|` (`\label{DS_identity}`,
eq. 14). -/
theorem sum_diffSpectrumCount (f : F → F) :
    ∑ i ∈ range (Fintype.card F + 1), diffSpectrumCount f i = Fintype.card F := by
  classical
  have hpart :
      (Finset.univ : Finset F) =
        (range (Fintype.card F + 1)).biUnion fun i ↦
          Finset.univ.filter fun b : F ↦ Function.diffTableCount f 1 b = i := by
    ext b
    simp only [mem_univ, true_iff, mem_biUnion, mem_range, mem_filter, true_and]
    refine ⟨Function.diffTableCount f 1 b, Nat.lt_succ_of_le ?_, rfl⟩
    rw [← Nat.card_eq_fintype_card]
    exact Function.diffTableCount_le_card f 1 b
  have hdisj :
      ((range (Fintype.card F + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        fun i ↦ Finset.univ.filter fun b : F ↦ Function.diffTableCount f 1 b = i := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb1 hb2
    rw [mem_filter] at hb1 hb2
    exact hij (hb1.2.symm.trans hb2.2)
  have hcard := congrArg Finset.card hpart
  simp_rw [diffSpectrumCount_eq_card_filter]
  rw [card_univ, card_biUnion hdisj] at hcard
  exact hcard.symm

omit [DecidableEq F] in
/-- Weighted sum of differential spectrum multiplicities: `∑_{i=0}^{|F|} i * ω_i = |F|`
(`\label{DS_identity}`, eq. 14). -/
theorem sum_mul_diffSpectrumCount (f : F → F) :
    ∑ i ∈ range (Fintype.card F + 1), i * diffSpectrumCount f i = Fintype.card F := by
  classical
  have hpart :
      (Finset.univ : Finset F) =
        (range (Fintype.card F + 1)).biUnion fun i ↦
          Finset.univ.filter fun b : F ↦ Function.diffTableCount f 1 b = i := by
    ext b
    simp only [mem_univ, true_iff, mem_biUnion, mem_range, mem_filter, true_and]
    refine ⟨Function.diffTableCount f 1 b, Nat.lt_succ_of_le ?_, rfl⟩
    rw [← Nat.card_eq_fintype_card]
    exact Function.diffTableCount_le_card f 1 b
  have hdisj :
      ((range (Fintype.card F + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        fun i ↦ Finset.univ.filter fun b : F ↦ Function.diffTableCount f 1 b = i := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb1 hb2
    rw [mem_filter] at hb1 hb2
    exact hij (hb1.2.symm.trans hb2.2)
  have hsum_fibers :
      ∑ b : F, Function.diffTableCount f 1 b =
        ∑ i ∈ range (Fintype.card F + 1), i * diffSpectrumCount f i := by
    calc
      ∑ b : F, Function.diffTableCount f 1 b
          = ∑ b ∈ (range (Fintype.card F + 1)).biUnion
              (fun i ↦ Finset.univ.filter fun x : F ↦ Function.diffTableCount f 1 x = i),
              Function.diffTableCount f 1 b := by rw [← hpart]
      _ = ∑ i ∈ range (Fintype.card F + 1),
            ∑ b ∈ Finset.univ.filter (fun x : F ↦ Function.diffTableCount f 1 x = i),
              Function.diffTableCount f 1 b := Finset.sum_biUnion hdisj
      _ = ∑ i ∈ range (Fintype.card F + 1), i * diffSpectrumCount f i := by
          refine sum_congr rfl fun i _ ↦ ?_
          have hconst :
              ∑ b ∈ Finset.univ.filter (fun x : F ↦ Function.diffTableCount f 1 x = i),
                  Function.diffTableCount f 1 b =
                ∑ _b ∈ Finset.univ.filter (fun x : F ↦ Function.diffTableCount f 1 x = i), i :=
            sum_congr rfl fun b hb ↦ (mem_filter.mp hb).2
          rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, diffSpectrumCount_eq_card_filter]
  have hcount_all : ∑ b : F, Function.diffTableCount f 1 b = Fintype.card F := by
    simp_rw [Function.diffTableCount_eq_card_filter, Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun y _ ↦
      Finset.sum_eq_single (Function.addDeriv f 1 y)
        (fun _ _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb)
        (fun h ↦ absurd (mem_univ _) h)]
    simp
  exact hsum_fibers.symm.trans hcount_all

omit [DecidableEq F] in
/-- Sum of boomerang spectrum multiplicities: `∑_{i=0}^{|F|^2} ν_i = |F| - 1`
(`\label{BS_identity}`, eq. 26). -/
theorem sum_boomerangSpectrumCount (f : F → F) :
    ∑ i ∈ range (Fintype.card F ^ 2 + 1), boomerangSpectrumCount f i = Fintype.card F - 1 := by
  classical
  have hpart :
      (Finset.univ.erase (0 : F)) =
        (range (Fintype.card F ^ 2 + 1)).biUnion fun i ↦
          Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ boomerangCount f 1 b = i := by
    ext b
    simp only [mem_erase, mem_univ, and_true, mem_biUnion, mem_range, mem_filter, true_and]
    constructor
    · intro hb0
      refine ⟨boomerangCount f 1 b, Nat.lt_succ_of_le ?_, hb0, rfl⟩
      rw [boomerangCount_eq_card_filter]
      calc
        (Finset.univ.filter _).card ≤ (Finset.univ : Finset (F × F)).card := card_filter_le _ _
        _ = Fintype.card F ^ 2 := by simp [sq]
    · rintro ⟨_, _, hb0, _⟩
      exact hb0
  have hdisj :
      ((range (Fintype.card F ^ 2 + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        fun i ↦ Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ boomerangCount f 1 b = i := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb1 hb2
    rw [mem_filter] at hb1 hb2
    exact hij (hb1.2.2.symm.trans hb2.2.2)
  have hcard := congrArg Finset.card hpart
  simp_rw [boomerangSpectrumCount_eq_card_filter]
  rw [card_erase_of_mem (mem_univ _), card_univ, card_biUnion hdisj] at hcard
  exact hcard.symm

end CharacterDecomp

end Papers.arxiv_2512_17603
