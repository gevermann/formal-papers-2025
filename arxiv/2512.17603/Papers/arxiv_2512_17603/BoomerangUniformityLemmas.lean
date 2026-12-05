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
import Papers.arxiv_2512_17603.Preliminaries

/-!
# Section 4.1: Boomerang Uniformity Lemmas

This module formalizes the character-partition lemmas from Section 4.1 of
Koo, Kwon, Ko, and Kim (`arXiv:2512.17603v2`) for `F_r(x) = x ^ r * (1 + χ(x))` over `𝔽_q` with
`q ≡ 3 (mod 4)`:

1. Pair-swap symmetry `boomerangCharCount_swap`: `B_{ijkl}(b) = B_{klij}(-b)`.
2. Lemma 4.2 (`no_boomerang_sol_of_mem_charSet_one_one_or_neg_one`): exclusion of `S_{11} ∪ {-1}`.
3. Lemma 4.3 (`boomerangCharCount_eq_zero_of_cross`): vanishing of cross terms `B_{0101}`,
   `B_{0110}`, `B_{1010}`, and `B_{1001}`.
4. Lemma 4.4 (`boomerangCharCount_zero_zero_zero_zero_eq_zero_of_no_sol`,
   `boomerangCharCount_zero_zero_zero_zero_eq_zero`): vanishing of `B_{0000}(b)`.
5. Lemma 4.5 (`boomerangCharCount_asymmetry`): mutual exclusion between `(B_{0100}, B_{1000})` and
   `(B_{0001}, B_{0010})`.
6. Lemma 4.6 (`boomerangCharCount_le_one_off_diag`): upper bound `≤ 1` on the off-diagonal terms.

## Main declarations

- `Papers.arxiv_2512_17603.boomerangCharCount_swap`
- `Papers.arxiv_2512_17603.no_boomerang_sol_of_mem_charSet_one_one_or_neg_one` (Lemma 4.2)
- `Papers.arxiv_2512_17603.boomerangCharCount_eq_zero_of_cross` (Lemma 4.3)
- `Papers.arxiv_2512_17603.boomerangCharCount_zero_zero_zero_zero_eq_zero_of_no_sol` (Lemma 4.4)
- `Papers.arxiv_2512_17603.boomerangCharCount_zero_zero_zero_zero_eq_zero` (Lemma 4.4)
- `Papers.arxiv_2512_17603.boomerangCharCount_asymmetry` (Lemma 4.5)
- `Papers.arxiv_2512_17603.boomerangCharCount_le_one_off_diag` (Lemma 4.6)

## Source correspondence

- `Locally-APNBinomialsR.tex`: `\label{subsec_BU_Fr}`, Lemma 4.2,
  Lemma 4.3, Lemma 4.4,
  Lemma 4.5, and Lemma 4.6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_17603

open Finset

section Helpers

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
private lemma two_ne_zero_of_mod4 (hq : Fintype.card F % 4 = 3) : (2 : F) ≠ 0 :=
  Ring.two_ne_zero (char_ne_two hq)

private lemma chi_div_two_eq_neg_chi (hq : Fintype.card F % 4 = 3) (b : F) :
    quadraticChar F (-b / 2) = -quadraticChar F (b / 2) := by
  rw [neg_div, chi_neg_eq hq]

lemma boomerangCharCount_eq_zero_of_imp {r i j k l : ℕ} {b : F}
    (h : ∀ x y : F, x ∈ charSet F i j → y ∈ charSet F k l →
      fBinomial F r x - fBinomial F r y = b →
      fBinomial F r (x + 1) - fBinomial F r (y + 1) = b → False) :
    boomerangCharCount F r i j k l b = 0 := by
  rw [boomerangCharCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y⟩ hp ⟨h1, h2⟩
  obtain ⟨hx, hy⟩ := mem_product.mp hp
  exact h x y hx hy h1 h2

end Helpers

section Section4_1

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Symmetry of restricted boomerang counts under swapping pairs: `B_{ijkl}(b) = B_{klij}(-b)`.
-/
lemma boomerangCharCount_swap (r i j k l : ℕ) (b : F) :
    boomerangCharCount F r i j k l b = boomerangCharCount F r k l i j (-b) := by
  rw [boomerangCharCount_def, boomerangCharCount_def]
  refine Finset.card_bij (fun p _ ↦ Prod.swap p) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun q hq ↦ ?_)
  · obtain ⟨hp1, h1, h2⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hy, hx⟩, ?_, ?_⟩ <;> dsimp [Prod.swap]
    · linear_combination -h1
    · linear_combination -h2
  · obtain ⟨hq1, h1, h2⟩ := mem_filter.mp hq
    obtain ⟨hy, hx⟩ := mem_product.mp hq1
    refine ⟨Prod.swap q, mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_, ?_⟩, Prod.swap_swap q⟩ <;>
      dsimp [Prod.swap]
    · linear_combination -h1
    · linear_combination -h2

/-- **Lemma 4.2**: when `q ≡ 3 (mod 4)`, `0 < r`, `gcd(r, q - 1) ∣ 2`,
and `b ≠ 0`, no solution `(x, y)` to the boomerang system has `x ∈ S_{11} ∪ {-1}` or
`y ∈ S_{11} ∪ {-1}`. -/
theorem no_boomerang_sol_of_mem_charSet_one_one_or_neg_one
    (hq : Fintype.card F % 4 = 3) {r : ℕ} (hr : 0 < r)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) {b x y : F} (hb : b ≠ 0)
    (h1 : fBinomial F r x - fBinomial F r y = b)
    (h2 : fBinomial F r (x + 1) - fBinomial F r (y + 1) = b) :
    x ∉ charSet F 1 1 ∧ x ≠ -1 ∧ y ∉ charSet F 1 1 ∧ y ≠ -1 := by
  have h2_ne : (2 : F) ≠ 0 := two_ne_zero_of_mod4 hq
  have hleft : ∀ {c u v : F}, c ≠ 0 → (u ∈ charSet F 1 1 ∨ u = -1) →
      fBinomial F r u - fBinomial F r v = c →
      fBinomial F r (u + 1) - fBinomial F r (v + 1) = c → False := by
    intro c u v hc hu g1 g2
    have hu0 : fBinomial F r u = 0 ∧ fBinomial F r (u + 1) = 0 := by
      rcases hu with hu11 | rfl
      · obtain ⟨ha, hb'⟩ := mem_charSet_one_one.mp hu11
        exact ⟨fBinomial_eq_zero_of_char_eq_neg_one ha, fBinomial_eq_zero_of_char_eq_neg_one hb'⟩
      · exact ⟨fBinomial_eq_zero_of_char_eq_neg_one (chi_neg_one hq),
          by rw [neg_add_cancel, fBinomial_zero hr]⟩
    have hv1 : fBinomial F r v = -c := by linear_combination -g1 + hu0.1
    have hv2 : fBinomial F r (v + 1) = -c := by linear_combination -g2 + hu0.2
    have hchi_one : ∀ z : F, fBinomial F r z = -c → quadraticChar F z = 1 := by
      intro z hz
      have hz_ne : z ≠ 0 := fun h0 ↦ by
        rw [h0, fBinomial_zero hr] at hz; exact hc (by linear_combination hz)
      rcases quadraticChar_dichotomy hz_ne with hpos | hneg
      · exact hpos
      · rw [fBinomial_eq_zero_of_char_eq_neg_one hneg] at hz
        exact False.elim (hc (by linear_combination hz))
    have hyv0 : quadraticChar F v = 1 := hchi_one v hv1
    have hyv1 : quadraticChar F (v + 1) = 1 := hchi_one (v + 1) hv2
    have hpow : v ^ r = (v + 1) ^ r := by
      have heq2 : (2 : F) * v ^ r = 2 * (v + 1) ^ r := by
        rw [← fBinomial_eq_two_mul_of_char_eq_one hyv0, ← fBinomial_eq_two_mul_of_char_eq_one hyv1,
          hv1, hv2]
      exact mul_left_cancel₀ h2_ne heq2
    exact not_pow_eq_add_one_pow_of_mem_S00 hq hgcd
      (mem_charSet_zero_zero.mpr ⟨hyv0, hyv1⟩) hpow
  refine ⟨fun hx ↦ hleft hb (Or.inl hx) h1 h2, fun hx ↦ hleft hb (Or.inr hx) h1 h2,
    fun hy ↦ hleft (neg_ne_zero.mpr hb) (Or.inl hy)
      ((neg_sub _ _).symm.trans (congrArg Neg.neg h1))
      ((neg_sub _ _).symm.trans (congrArg Neg.neg h2)),
    fun hy ↦ hleft (neg_ne_zero.mpr hb) (Or.inr hy)
      ((neg_sub _ _).symm.trans (congrArg Neg.neg h1))
      ((neg_sub _ _).symm.trans (congrArg Neg.neg h2))⟩

/-- **Lemma 4.3**: for `q ≡ 3 (mod 4)` and `b ≠ 0`,
`B_{0101}(b) = B_{0110}(b) = B_{1010}(b) = B_{1001}(b) = 0`. -/
theorem boomerangCharCount_eq_zero_of_cross
    (hq : Fintype.card F % 4 = 3) (r : ℕ) {b : F} (hb : b ≠ 0) :
    boomerangCharCount F r 0 1 0 1 b = 0 ∧
      boomerangCharCount F r 0 1 1 0 b = 0 ∧
      boomerangCharCount F r 1 0 1 0 b = 0 ∧
      boomerangCharCount F r 1 0 0 1 b = 0 := by
  have h2_ne : (2 : F) ≠ 0 := two_ne_zero_of_mod4 hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine boomerangCharCount_eq_zero_of_imp fun x y hx hy _ h2 ↦ ?_
    rw [fBinomial_eq_zero_of_char_eq_neg_one (mem_charSet_zero_one.mp hx).2,
      fBinomial_eq_zero_of_char_eq_neg_one (mem_charSet_zero_one.mp hy).2, sub_zero] at h2
    exact hb h2.symm
  · refine boomerangCharCount_eq_zero_of_imp fun x y hx hy h1 h2 ↦ ?_
    obtain ⟨hx0, hx1⟩ := mem_charSet_zero_one.mp hx
    obtain ⟨hy0, hy1⟩ := mem_charSet_one_zero.mp hy
    rw [fBinomial_eq_two_mul_of_char_eq_one hx0, fBinomial_eq_zero_of_char_eq_neg_one hy0,
      sub_zero] at h1
    rw [fBinomial_eq_zero_of_char_eq_neg_one hx1, fBinomial_eq_two_mul_of_char_eq_one hy1,
      zero_sub] at h2
    have hpow : x ^ r = -((y + 1) ^ r) := mul_left_cancel₀ h2_ne (by linear_combination h1 - h2)
    have hchi := congrArg (quadraticChar F) hpow
    rw [map_pow, hx0, one_pow, chi_neg_eq hq, map_pow, hy1, one_pow] at hchi
    norm_num at hchi
  · refine boomerangCharCount_eq_zero_of_imp fun x y hx hy h1 _ ↦ ?_
    rw [fBinomial_eq_zero_of_char_eq_neg_one (mem_charSet_one_zero.mp hx).1,
      fBinomial_eq_zero_of_char_eq_neg_one (mem_charSet_one_zero.mp hy).1, sub_zero] at h1
    exact hb h1.symm
  · refine boomerangCharCount_eq_zero_of_imp fun x y hx hy h1 h2 ↦ ?_
    obtain ⟨hx0, hx1⟩ := mem_charSet_one_zero.mp hx
    obtain ⟨hy0, hy1⟩ := mem_charSet_zero_one.mp hy
    rw [fBinomial_eq_zero_of_char_eq_neg_one hx0, fBinomial_eq_two_mul_of_char_eq_one hy0,
      zero_sub] at h1
    rw [fBinomial_eq_two_mul_of_char_eq_one hx1, fBinomial_eq_zero_of_char_eq_neg_one hy1,
      sub_zero] at h2
    have hpow : (x + 1) ^ r = -(y ^ r) := mul_left_cancel₀ h2_ne (by linear_combination h2 - h1)
    have hchi := congrArg (quadraticChar F) hpow
    rw [map_pow, hx1, one_pow, chi_neg_eq hq, map_pow, hy0, one_pow] at hchi
    norm_num at hchi

/-- **Lemma 4.4** (`\label{BU_lemma 0000}`, first sentence): if `ringChar F ≠ 2` and the reduced
system `x^r - y^r = b / 2`, `(x + 1)^r - (y + 1)^r = b / 2` has no solution in `S_{00} × S_{00}`,
then `B_{0000}(b) = 0`. -/
theorem boomerangCharCount_zero_zero_zero_zero_eq_zero_of_no_sol
    (hchar : ringChar F ≠ 2) (r : ℕ) {b : F}
    (hno : ∀ x ∈ charSet F 0 0, ∀ y ∈ charSet F 0 0,
      x ^ r - y ^ r = b / 2 → (x + 1) ^ r - (y + 1) ^ r = b / 2 → False) :
    boomerangCharCount F r 0 0 0 0 b = 0 := by
  have h2_ne : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  refine boomerangCharCount_eq_zero_of_imp fun x y hx hy h1 h2 ↦ ?_
  obtain ⟨hx0, hx1⟩ := mem_charSet_zero_zero.mp hx
  obtain ⟨hy0, hy1⟩ := mem_charSet_zero_zero.mp hy
  rw [fBinomial_eq_two_mul_of_char_eq_one hx0, fBinomial_eq_two_mul_of_char_eq_one hy0] at h1
  rw [fBinomial_eq_two_mul_of_char_eq_one hx1, fBinomial_eq_two_mul_of_char_eq_one hy1] at h2
  refine hno x hx y hy ?_ ?_
  · rw [eq_div_iff h2_ne]; linear_combination h1
  · rw [eq_div_iff h2_ne]; linear_combination h2

/-- **Lemma 4.4** (`\label{BU_lemma 0000}`, second sentence): if `q ≡ 3 (mod 4)`,
`gcd(r, q - 1) ∣ 2`, and `D_{00}(c) ≤ 1` for all `c ≠ 0`, then `B_{0000}(b) = 0` for all
`b ≠ 0`. -/
theorem boomerangCharCount_zero_zero_zero_zero_eq_zero
    (hq : Fintype.card F % 4 = 3) (r : ℕ)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) {b : F} (hb : b ≠ 0)
    (hD00 : ∀ c : F, c ≠ 0 → diffCharCount F r 0 0 c ≤ 1) :
    boomerangCharCount F r 0 0 0 0 b = 0 := by
  have h2_ne : (2 : F) ≠ 0 := two_ne_zero_of_mod4 hq
  refine boomerangCharCount_zero_zero_zero_zero_eq_zero_of_no_sol (char_ne_two hq) r
    fun x hx y hy h1 h2 ↦ ?_
  set c := fBinomial F r (x + 1) - fBinomial F r x
  have hc_ne : c ≠ 0 := by
    rw [show c = 2 * ((x + 1) ^ r - x ^ r) from fBinomial_diff_on_charSet_00 hx]
    exact mul_ne_zero h2_ne (sub_ne_zero.mpr
      fun h ↦ not_pow_eq_add_one_pow_of_mem_S00 hq hgcd hx h.symm)
  have hy_eq : fBinomial F r (y + 1) - fBinomial F r y = c := by
    rw [fBinomial_diff_on_charSet_00 hy]
    dsimp [c]
    rw [fBinomial_diff_on_charSet_00 hx]
    linear_combination 2 * (h1 - h2)
  have hcard : ((charSet F 0 0).filter
      fun z : F ↦ fBinomial F r (z + 1) - fBinomial F r z = c).card ≤ 1 := by
    simpa [diffCharCount_def] using hD00 c hc_ne
  have hxy : x = y := Finset.card_le_one.mp hcard
    _ (mem_filter.mpr ⟨hx, rfl⟩) _ (mem_filter.mpr ⟨hy, hy_eq⟩)
  rw [hxy, sub_self] at h1
  exact hb ((div_eq_zero_iff.mp h1.symm).resolve_right h2_ne)

/-- **Lemma 4.5**: when `q ≡ 3 (mod 4)`, either
`B_{0100}(b) = B_{1000}(b) = 0` or `B_{0001}(b) = B_{0010}(b) = 0`. -/
theorem boomerangCharCount_asymmetry
    (hq : Fintype.card F % 4 = 3) (r : ℕ) (b : F) :
    (boomerangCharCount F r 0 1 0 0 b = 0 ∧ boomerangCharCount F r 1 0 0 0 b = 0) ∨
      (boomerangCharCount F r 0 0 0 1 b = 0 ∧ boomerangCharCount F r 0 0 1 0 b = 0) := by
  have h2_ne : (2 : F) ≠ 0 := two_ne_zero_of_mod4 hq
  have hchi_pos : ∀ c : F,
      (0 < boomerangCharCount F r 0 0 0 1 c ∨ 0 < boomerangCharCount F r 0 0 1 0 c) →
      quadraticChar F (c / 2) = 1 := by
    intro c hpos
    rcases hpos with h01 | h10
    · rw [boomerangCharCount_def, Finset.card_pos] at h01
      obtain ⟨⟨x, y⟩, hp⟩ := h01
      obtain ⟨hp1, _, h2⟩ := mem_filter.mp hp
      obtain ⟨hx, hy⟩ := mem_product.mp hp1
      obtain ⟨_, hx1⟩ := mem_charSet_zero_zero.mp hx
      obtain ⟨_, hy1⟩ := mem_charSet_zero_one.mp hy
      rw [fBinomial_eq_two_mul_of_char_eq_one hx1, fBinomial_eq_zero_of_char_eq_neg_one hy1,
        sub_zero] at h2
      have hc2 : c / 2 = (x + 1) ^ r := by rw [← h2]; field_simp
      rw [hc2, map_pow, hx1, one_pow]
    · rw [boomerangCharCount_def, Finset.card_pos] at h10
      obtain ⟨⟨x, y⟩, hp⟩ := h10
      obtain ⟨hp1, h1, _⟩ := mem_filter.mp hp
      obtain ⟨hx, hy⟩ := mem_product.mp hp1
      obtain ⟨hx0, _⟩ := mem_charSet_zero_zero.mp hx
      obtain ⟨hy0, _⟩ := mem_charSet_one_zero.mp hy
      rw [fBinomial_eq_two_mul_of_char_eq_one hx0, fBinomial_eq_zero_of_char_eq_neg_one hy0,
        sub_zero] at h1
      have hc2 : c / 2 = x ^ r := by rw [← h1]; field_simp
      rw [hc2, map_pow, hx0, one_pow]
  by_cases hR : boomerangCharCount F r 0 0 0 1 b = 0 ∧ boomerangCharCount F r 0 0 1 0 b = 0
  · exact Or.inr hR
  · refine Or.inl ⟨?_, ?_⟩
    · by_contra hne
      have hposR : 0 < boomerangCharCount F r 0 0 0 1 b ∨ 0 < boomerangCharCount F r 0 0 1 0 b := by
        omega
      have hposL : 0 < boomerangCharCount F r 0 0 0 1 (-b) ∨
          0 < boomerangCharCount F r 0 0 1 0 (-b) := by
        rw [← boomerangCharCount_swap r 0 1 0 0 b]; omega
      have h1 := hchi_pos b hposR
      have h2 := hchi_pos (-b) hposL
      rw [chi_div_two_eq_neg_chi hq, h1] at h2
      norm_num at h2
    · by_contra hne
      have hposR : 0 < boomerangCharCount F r 0 0 0 1 b ∨ 0 < boomerangCharCount F r 0 0 1 0 b := by
        omega
      have hposL : 0 < boomerangCharCount F r 0 0 0 1 (-b) ∨
          0 < boomerangCharCount F r 0 0 1 0 (-b) := by
        rw [← boomerangCharCount_swap r 1 0 0 0 b]; omega
      have h1 := hchi_pos b hposR
      have h2 := hchi_pos (-b) hposL
      rw [chi_div_two_eq_neg_chi hq, h1] at h2
      norm_num at h2

/-- **Lemma 4.6**: when `q ≡ 3 (mod 4)` and `gcd(r, q - 1) ∣ 2`, each of
`B_{0001}(b)`, `B_{0010}(b)`, `B_{0100}(b)`, and `B_{1000}(b)` is at most `1`. -/
theorem boomerangCharCount_le_one_off_diag
    (hq : Fintype.card F % 4 = 3) (r : ℕ)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) (b : F) :
    boomerangCharCount F r 0 0 0 1 b ≤ 1 ∧
      boomerangCharCount F r 0 0 1 0 b ≤ 1 ∧
      boomerangCharCount F r 0 1 0 0 b ≤ 1 ∧
      boomerangCharCount F r 1 0 0 0 b ≤ 1 := by
  have h2_ne : (2 : F) ≠ 0 := two_ne_zero_of_mod4 hq
  have h0001 : ∀ c : F, boomerangCharCount F r 0 0 0 1 c ≤ 1 := by
    intro c
    rw [boomerangCharCount_def, Finset.card_le_one]
    rintro ⟨x₁, y₁⟩ hp1 ⟨x₂, y₂⟩ hp2
    obtain ⟨hp1', h1a, h1b⟩ := mem_filter.mp hp1
    obtain ⟨hp2', h2a, h2b⟩ := mem_filter.mp hp2
    obtain ⟨hx1, hy1⟩ := mem_product.mp hp1'
    obtain ⟨hx2, hy2⟩ := mem_product.mp hp2'
    obtain ⟨hx1_0, hx1_1⟩ := mem_charSet_zero_zero.mp hx1
    obtain ⟨hx2_0, hx2_1⟩ := mem_charSet_zero_zero.mp hx2
    obtain ⟨hy1_0, hy1_1⟩ := mem_charSet_zero_one.mp hy1
    obtain ⟨hy2_0, hy2_1⟩ := mem_charSet_zero_one.mp hy2
    rw [fBinomial_eq_two_mul_of_char_eq_one hx1_1,
      fBinomial_eq_zero_of_char_eq_neg_one hy1_1, sub_zero] at h1b
    rw [fBinomial_eq_two_mul_of_char_eq_one hx2_1,
      fBinomial_eq_zero_of_char_eq_neg_one hy2_1, sub_zero] at h2b
    have hx_eq : x₁ = x₂ := add_right_cancel
      (eq_of_char_eq_one_of_pow_eq hq hgcd hx1_1 hx2_1
        (mul_left_cancel₀ h2_ne (h1b.trans h2b.symm)))
    rw [fBinomial_eq_two_mul_of_char_eq_one hx1_0,
      fBinomial_eq_two_mul_of_char_eq_one hy1_0] at h1a
    rw [fBinomial_eq_two_mul_of_char_eq_one hx2_0,
      fBinomial_eq_two_mul_of_char_eq_one hy2_0, ← hx_eq] at h2a
    have hy_eq : y₁ = y₂ := eq_of_char_eq_one_of_pow_eq hq hgcd hy1_0 hy2_0
      (mul_left_cancel₀ h2_ne (by linear_combination h2a - h1a))
    exact Prod.ext hx_eq hy_eq
  have h0010 : ∀ c : F, boomerangCharCount F r 0 0 1 0 c ≤ 1 := by
    intro c
    rw [boomerangCharCount_def, Finset.card_le_one]
    rintro ⟨x₁, y₁⟩ hp1 ⟨x₂, y₂⟩ hp2
    obtain ⟨hp1', h1a, h1b⟩ := mem_filter.mp hp1
    obtain ⟨hp2', h2a, h2b⟩ := mem_filter.mp hp2
    obtain ⟨hx1, hy1⟩ := mem_product.mp hp1'
    obtain ⟨hx2, hy2⟩ := mem_product.mp hp2'
    obtain ⟨hx1_0, hx1_1⟩ := mem_charSet_zero_zero.mp hx1
    obtain ⟨hx2_0, hx2_1⟩ := mem_charSet_zero_zero.mp hx2
    obtain ⟨hy1_0, hy1_1⟩ := mem_charSet_one_zero.mp hy1
    obtain ⟨hy2_0, hy2_1⟩ := mem_charSet_one_zero.mp hy2
    rw [fBinomial_eq_two_mul_of_char_eq_one hx1_0,
      fBinomial_eq_zero_of_char_eq_neg_one hy1_0, sub_zero] at h1a
    rw [fBinomial_eq_two_mul_of_char_eq_one hx2_0,
      fBinomial_eq_zero_of_char_eq_neg_one hy2_0, sub_zero] at h2a
    have hx_eq : x₁ = x₂ :=
      eq_of_char_eq_one_of_pow_eq hq hgcd hx1_0 hx2_0 (mul_left_cancel₀ h2_ne (h1a.trans h2a.symm))
    rw [fBinomial_eq_two_mul_of_char_eq_one hx1_1,
      fBinomial_eq_two_mul_of_char_eq_one hy1_1] at h1b
    rw [fBinomial_eq_two_mul_of_char_eq_one hx2_1,
      fBinomial_eq_two_mul_of_char_eq_one hy2_1, ← hx_eq] at h2b
    have hy_eq : y₁ = y₂ := add_right_cancel
      (eq_of_char_eq_one_of_pow_eq hq hgcd hy1_1 hy2_1
        (mul_left_cancel₀ h2_ne (by linear_combination h2b - h1b)))
    exact Prod.ext hx_eq hy_eq
  refine ⟨h0001 b, h0010 b, ?_, ?_⟩
  · rw [boomerangCharCount_swap]; exact h0001 (-b)
  · rw [boomerangCharCount_swap]; exact h0010 (-b)

end Section4_1

end Papers.arxiv_2512_17603
