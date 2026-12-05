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

public import Papers.arxiv_2512_17603.CharacterSums

import PaperLib.Data.Nat.PowGcd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Table 3 Exponent Bounds in `S_{00}` and GCD Conditions

This module formalizes the `gcd(r, |F| - 1) ∣ 2` and `#{x ∈ S_{00} | (x + 1)^r - x^r = b} ≤ 1`
hypotheses for all six exponent families in Table 3 of Koo, Kwon, Ko, and
Kim (`arXiv:2512.17603v2`), together with the bridge
`diffCharCount_zero_zero_le_one_of_sub_pow_le_one`:

1. Row 1: `r = p^k + 1` (`|F| = p^n`, `n` odd).
2. Row 2: `r = (3^k + 1) / 2` (`p = 3`, `|F| = 3^n`, `n` odd, `gcd(k, n) = 1`).
3. Row 3: `r = 3` (`|F| ≡ 11 (mod 12)`).
4. Row 4: `r = (2 * |F| - 1) / 3` (`|F| ≡ 11 (mod 12)`).
5. Row 5: `r = (3^{(n + 1) / 2} - 1) / 2` (`p = 3`, `|F| = 3^n`, `n` odd).
6. Row 6: `r = (3^{n + 1} - 1) / 8` (`p = 3`, `|F| = 3^n`, `n` odd).

## Main declarations

- `Papers.arxiv_2512_17603.diffCharCount_zero_zero_le_one_of_sub_pow_le_one`
- `Papers.arxiv_2512_17603.gcd_pow_add_one_card_sub_one_dvd_two`
- `Papers.arxiv_2512_17603.card_filter_charSet_00_pow_add_one_le_one`
- `Papers.arxiv_2512_17603.gcd_coulterMatthews_card_sub_one_dvd_two`
- `Papers.arxiv_2512_17603.card_filter_charSet_00_coulterMatthews_le_one`
- `Papers.arxiv_2512_17603.gcd_three_card_sub_one_dvd_two`
- `Papers.arxiv_2512_17603.card_filter_charSet_00_three_le_one`
- `Papers.arxiv_2512_17603.gcd_invThree_card_sub_one_dvd_two`
- `Papers.arxiv_2512_17603.card_filter_charSet_00_invThree_le_one`
- `Papers.arxiv_2512_17603.gcd_dmmwHalf_card_sub_one_dvd_two`
- `Papers.arxiv_2512_17603.card_filter_charSet_00_dmmwHalf_le_one`
- `Papers.arxiv_2512_17603.gcd_dmmwEighth_card_sub_one_dvd_two`
- `Papers.arxiv_2512_17603.card_filter_charSet_00_dmmwEighth_le_one`

## Source correspondence

- `Locally-APNBinomialsR.tex`: Table 3 (`\label{table_r}`, lines 398–412), Lemma 3.3
  (`\label{DU_lemma 00}`, `Locally-APNBinomialsR.tex:507-519`), and Theorem 3.1 / Theorem 4.1
  Table 3 verification; Row 2 includes `gcd(k, n) = 1` (`Locally-APNBinomialsR.tex:403`,
  witnessed sharp by `coulterMatthews_coprime_sharpness_gf27` in `ErrataWitnesses.lean`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_17603

open Finset

section Table3

variable {F : Type*} [Field F] [Fintype F]

private lemma card_S00_filter_le_one [DecidableEq F] {r : ℕ} {b : F}
    (hinj : ∀ x₁ ∈ charSet F 0 0, ∀ x₂ ∈ charSet F 0 0,
      (x₁ + 1) ^ r - x₁ ^ r = b → (x₂ + 1) ^ r - x₂ ^ r = b → x₁ = x₂) :
    ((charSet F 0 0).filter fun x : F ↦ (x + 1) ^ r - x ^ r = b).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x₁ hx₁ x₂ hx₂
  rw [mem_filter] at hx₁ hx₂
  exact hinj x₁ hx₁.1 x₂ hx₂.1 hx₁.2 hx₂.2

private lemma gcd_dvd_two_bezout {a b c d : ℕ} (h : c * a - d * b = 2) : Nat.gcd a b ∣ 2 := by
  rw [← h]
  exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b) c)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) d)

private lemma not_mem_S00_neg_add_one [DecidableEq F] (hq : Fintype.card F % 4 = 3)
    {x₁ x₂ : F} (hx₁ : x₁ ∈ charSet F 0 0) (hx₂ : x₂ ∈ charSet F 0 0)
    (heq : x₂ = -(x₁ + 1)) : False := by
  have hc1 := (mem_charSet_zero_zero.mp hx₁).2
  have hc2 := (mem_charSet_zero_zero.mp hx₂).1
  rw [heq, show -(x₁ + 1) = -1 * (x₁ + 1) by ring, map_mul, chi_neg_one hq, hc1] at hc2
  norm_num at hc2

/-- Conversion from `#{x ∈ S_{00} | (x + 1)^r - x^r = b} ≤ 1` (`b ≠ 0`) to `D_{00}(b) ≤ 1`. -/
theorem diffCharCount_zero_zero_le_one_of_sub_pow_le_one [DecidableEq F] (hchar : ringChar F ≠ 2)
    {r : ℕ} (hsub : ∀ b : F, b ≠ 0 →
      ((charSet F 0 0).filter fun x : F ↦ (x + 1) ^ r - x ^ r = b).card ≤ 1)
    {b : F} (hb : b ≠ 0) : diffCharCount F r 0 0 b ≤ 1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  rw [diffCharCount_def]
  have hfilt : ((charSet F 0 0).filter fun x : F ↦ fBinomial F r (x + 1) - fBinomial F r x = b) =
      ((charSet F 0 0).filter fun x : F ↦ (x + 1) ^ r - x ^ r = b / 2) := by
    ext x
    simp only [mem_filter]
    refine and_congr_right fun hx ↦ ?_
    rw [fBinomial_diff_on_charSet_00 hx, eq_div_iff h2, mul_comm]
  rw [hfilt]
  exact hsub (b / 2) (div_ne_zero hb h2)

/-! ### Row 1: `r = p^k + 1` (`p = ringChar F`, `|F| = p^n`, `n` odd) -/

omit [Field F] in
/-- Table 3, Row 1 (gcd): `0 < p^k + 1` and `gcd(p^k + 1, |F| - 1) ∣ 2`. -/
theorem gcd_pow_add_one_card_sub_one_dvd_two {p n k : ℕ} (hcard : Fintype.card F = p ^ n)
    (hn : Odd n) : 0 < p ^ k + 1 ∧ Nat.gcd (p ^ k + 1) (Fintype.card F - 1) ∣ 2 := by
  refine ⟨Nat.succ_pos _, ?_⟩
  rw [hcard]
  have hnpos := hn.pos
  have hodd_div : Odd (n / Nat.gcd n k) := by
    set d := Nat.gcd n k
    obtain ⟨q, hq⟩ := Nat.gcd_dvd_left n k
    have hd : 0 < d := Nat.pos_of_dvd_of_pos ⟨q, hq⟩ hnpos
    rw [hq] at hn ⊢
    rw [Nat.mul_div_cancel_left _ hd]
    exact (Nat.odd_mul.mp hn).2
  by_cases hp : p = 0
  · subst hp
    by_cases hk0 : k = 0 <;> by_cases hn0 : n = 0 <;> simp [hk0, hn0]
  rw [Nat.gcd_comm, Nat.gcd_pow_sub_one_pow_add_one_of_odd_div (Nat.pos_of_ne_zero hp) hodd_div]
  split_ifs <;> decide

/-- Table 3, Row 1 (`S_{00}` bound): `#{x ∈ S_{00} | (x + 1)^{p^k + 1} - x^{p^k + 1} = b} ≤ 1`.
-/
theorem card_filter_charSet_00_pow_add_one_le_one [DecidableEq F] (hchar_ne : ringChar F ≠ 2)
    {p n k : ℕ} (hp : ringChar F = p) (hcard : Fintype.card F = p ^ n) (hn : Odd n) (b : F) :
    ((charSet F 0 0).filter fun x : F ↦
      (x + 1) ^ (p ^ k + 1) - x ^ (p ^ k + 1) = b).card ≤ 1 := by
  have : CharP F p := ringChar.of_eq hp
  have hp_prime : Nat.Prime p := CharP.char_is_prime F p
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by rw [← hp]; exact hchar_ne)
  refine card_S00_filter_le_one fun x₁ _ x₂ _ h1 h2 ↦ ?_
  have hlin : ∀ x : F, (x + 1) ^ (p ^ k + 1) - x ^ (p ^ k + 1) = x ^ (p ^ k) + x + 1 :=
    fun x ↦ by
      rw [pow_succ, pow_succ, add_pow_char_pow (p := p), one_pow]
      ring
  have heq : x₁ ^ (p ^ k) + x₁ = x₂ ^ (p ^ k) + x₂ := by
    rw [hlin] at h1 h2
    linear_combination h1 - h2
  by_contra hne
  set δ := x₁ - x₂
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
  have hδ_pow : δ ^ (p ^ k) = -δ := eq_neg_of_add_eq_zero_left
    (by dsimp [δ]; rw [sub_pow_char_pow (p := p)]; linear_combination heq)
  have hiter : ∀ m : ℕ, δ ^ (p ^ (m * k)) = (-1 : F) ^ m * δ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, pow_add, pow_mul, ih, mul_pow, hδ_pow, ← pow_mul, mul_comm m, pow_mul,
        Odd.neg_one_pow hp_odd.pow, pow_succ']
      ring
  have hcard_pow : ∀ m : ℕ, δ ^ (p ^ (n * m)) = δ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, pow_add, pow_mul, ih, ← hcard, FiniteField.pow_card]
  have hneg_eq : (-1 : F) ^ n * δ = δ := by rw [← hiter n, hcard_pow k]
  rw [Odd.neg_one_pow hn, neg_one_mul] at hneg_eq
  exact hδ ((Ring.eq_self_iff_eq_zero_of_char_ne_two hchar_ne).mp hneg_eq)

/-! ### Row 2: `r = (3^k + 1) / 2` (`p = 3`, `|F| = 3^n`, `n` odd, `gcd(k, n) = 1`) -/

omit [Field F] in
/-- Table 3, Row 2 (gcd): `0 < (3^k + 1) / 2` and `gcd((3^k + 1) / 2, |F| - 1) ∣ 2`
(with `gcd(k, n) = 1`). -/
theorem gcd_coulterMatthews_card_sub_one_dvd_two {n k : ℕ} (hcard : Fintype.card F = 3 ^ n)
    (hn : Odd n) (hcop : Nat.gcd k n = 1) :
    0 < (3 ^ k + 1) / 2 ∧ Nat.gcd ((3 ^ k + 1) / 2) (Fintype.card F - 1) ∣ 2 := by
  refine ⟨Nat.div_pos (by have := Nat.one_le_pow k 3 (by decide); omega) two_pos, ?_⟩
  rw [hcard]
  exact (Nat.gcd_dvd_gcd_of_dvd_left (3 ^ n - 1)
    ⟨2, by rw [mul_comm, two_mul_half_add k]⟩).trans
    (gcd_pow_add_one_pow_sub_one (by decide : Odd 3) (by rwa [hcop, Nat.div_one])).dvd

/-- Table 3, Row 2 (`S_{00}` bound): `#{x ∈ S_{00} | (x + 1)^r - x^r = b} ≤ 1`
(with `gcd(k, n) = 1`). -/
theorem card_filter_charSet_00_coulterMatthews_le_one [DecidableEq F] (hchar : ringChar F = 3)
    {n k : ℕ} (hcard : Fintype.card F = 3 ^ n) (hcop : Nat.gcd k n = 1) (b : F) :
    ((charSet F 0 0).filter fun x : F ↦
      (x + 1) ^ ((3 ^ k + 1) / 2) - x ^ ((3 ^ k + 1) / 2) = b).card ≤ 1 := by
  have : CharP F 3 := ringChar.of_eq hchar
  have hthree : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
  have h3k1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  have hex_w : ∀ x ∈ charSet F 0 0, (x + 1) ^ ((3 ^ k + 1) / 2) - x ^ ((3 ^ k + 1) / 2) = b →
      ∃ t : F, t ≠ 0 ∧ x + 1 = (t + t⁻¹) ^ 2 ∧
        (t ^ (3 ^ k - 1)) ^ 2 + b * (t ^ (3 ^ k - 1)) + 1 = 0 := by
    intro x hx hxb
    obtain ⟨hx0, hx1⟩ := mem_charSet_zero_zero.mp hx
    obtain ⟨u, hu⟩ := (quadraticChar_one_iff_isSquare (fun h ↦ by simp [h] at hx0)).mp hx0
    obtain ⟨v, hv⟩ := (quadraticChar_one_iff_isSquare (fun h ↦ by simp [h] at hx1)).mp hx1
    rw [← sq] at hu hv
    set t := v - u
    have hvu : (v - u) * (v + u) = 1 := by linear_combination hu - hv
    have ht0 : t ≠ 0 := left_ne_zero_of_mul_eq_one hvu
    have hsum : v + u = t⁻¹ := eq_inv_of_mul_eq_one_right hvu
    have hv_t : v = -(t + t⁻¹) := by rw [← hsum]; dsimp [t]; linear_combination v * hthree
    have hu_t : u = t - t⁻¹ := by rw [← hsum]; dsimp [t]; linear_combination u * hthree
    clear_value t
    set w := t ^ (3 ^ k - 1)
    have hwt1 : t ^ (3 ^ k) * t⁻¹ = w := by
      rw [show 3 ^ k = (3 ^ k - 1) + 1 by omega, pow_succ, mul_assoc,
        mul_inv_cancel₀ ht0, mul_one]
    have hwt2 : (t⁻¹) ^ (3 ^ k) * t = w⁻¹ := by
      rw [inv_pow, ← hwt1, mul_inv, inv_inv, mul_comm]
    have hb_w : b = -(w + w⁻¹) := by
      rw [← hxb, hv, hu, ← pow_mul, ← pow_mul, two_mul_half_add k, pow_succ,
        pow_succ, hv_t, hu_t, Odd.neg_pow (Odd.pow (by decide : Odd 3)),
        add_pow_char_pow (p := 3), sub_pow_char_pow (p := 3)]
      linear_combination -(w + w⁻¹) * hthree - 4 * hwt1 - 4 * hwt2 +
        (2 * (t * (t⁻¹) ^ (3 ^ k) + t ^ (3 ^ k) * t⁻¹)) * hthree
    refine ⟨t, ht0, by rw [hv, hv_t, neg_sq], ?_⟩
    have hquad : w * (b + (w + w⁻¹)) = 0 := by rw [hb_w]; ring
    rw [mul_add, mul_add, mul_inv_cancel₀ (pow_ne_zero _ ht0)] at hquad
    linear_combination hquad
  refine card_S00_filter_le_one fun x₁ hx₁ x₂ hx₂ h1 h2 ↦ ?_
  obtain ⟨t₁, ht₁, hx1_eq, hw₁⟩ := hex_w x₁ hx₁ h1
  obtain ⟨t₂, ht₂, hx2_eq, hw₂⟩ := hex_w x₂ hx₂ h2
  set w₁ := t₁ ^ (3 ^ k - 1)
  set w₂ := t₂ ^ (3 ^ k - 1)
  have hpow2 : ∀ z : F, z ≠ 0 → z ^ (3 ^ k - 1) = 1 → z = 1 ∨ z = -1 := fun z hz0 hzk ↦ by
    have hzg : z ^ (Nat.gcd (3 ^ k - 1) (3 ^ n - 1)) = 1 := pow_gcd_eq_one.mpr
      ⟨hzk, by rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one z hz0⟩
    rw [Nat.pow_sub_one_gcd_pow_sub_one, hcop] at hzg
    exact sq_eq_one_iff.mp hzg
  have hsq_eq : (t₂ + t₂⁻¹) ^ 2 = (t₁ + t₁⁻¹) ^ 2 := by
    rcases mul_eq_zero.mp (show (w₁ - w₂) * (w₁ + w₂ + b) = 0 by linear_combination hw₁ - hw₂)
      with hsub | hsum
    · rcases hpow2 (t₂ / t₁) (div_ne_zero ht₂ ht₁) (by
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ ht₁)]
        exact (sub_eq_zero.mp hsub).symm) with h1 | h1
      · rw [(div_eq_one_iff_eq ht₁).mp h1]
      · have : t₂ = -t₁ := by rw [div_eq_iff ht₁] at h1; linear_combination h1
        rw [this, inv_neg]; ring
    · rcases hpow2 (t₁ * t₂) (mul_ne_zero ht₁ ht₂)
        (by rw [mul_pow]; linear_combination -hw₁ + w₁ * hsum) with h1 | h1
      · rw [eq_inv_of_mul_eq_one_right h1, inv_inv, add_comm]
      · have ht2 : t₂ = -(t₁⁻¹) := by
          calc t₂ = t₁⁻¹ * (t₁ * t₂) := by rw [inv_mul_cancel_left₀ ht₁]
            _ = -(t₁⁻¹) := by rw [h1]; ring
        rw [ht2, inv_neg, inv_inv]; ring
  exact add_right_cancel (by rw [hx1_eq, hx2_eq, hsq_eq])

/-! ### Rows 3 and 4: `r = 3` and `r = (2 * |F| - 1) / 3` (`|F| ≡ 11 (mod 12)`) -/

omit [Field F] in
/-- Table 3, Row 3 (gcd): `0 < 3` and `gcd(3, |F| - 1) ∣ 2` when `|F| ≡ 11 (mod 12)`. -/
theorem gcd_three_card_sub_one_dvd_two (hq : Fintype.card F % 12 = 11) :
    0 < 3 ∧ Nat.gcd 3 (Fintype.card F - 1) ∣ 2 := by
  rw [(Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).gcd_eq_one]
  exact ⟨by decide, one_dvd 2⟩

/-- Table 3, Row 3 (`S_{00}` bound): `#{x ∈ S_{00} | (x + 1)^3 - x^3 = b} ≤ 1`. -/
theorem card_filter_charSet_00_three_le_one [DecidableEq F] (hq : Fintype.card F % 12 = 11)
    (b : F) : ((charSet F 0 0).filter fun x : F ↦ (x + 1) ^ 3 - x ^ 3 = b).card ≤ 1 := by
  have h3_ne := three_ne_zero_mod12 hq
  refine card_S00_filter_le_one fun x₁ hx₁ x₂ hx₂ h1 h2 ↦ ?_
  have hfac : (3 : F) * (x₁ - x₂) * (x₁ + x₂ + 1) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.mp hfac with h1' | h2'
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left h3_ne)
  · exact False.elim (not_mem_S00_neg_add_one (by omega) hx₁ hx₂ (by linear_combination h2'))

omit [Field F] in
/-- Table 3, Row 4 (gcd): `0 < (2 * |F| - 1) / 3` and `gcd((2 * |F| - 1) / 3, |F| - 1) ∣ 2`. -/
theorem gcd_invThree_card_sub_one_dvd_two (hq : Fintype.card F % 12 = 11) :
    0 < (2 * Fintype.card F - 1) / 3 ∧
      Nat.gcd ((2 * Fintype.card F - 1) / 3) (Fintype.card F - 1) ∣ 2 := by
  set q := Fintype.card F
  set r := (2 * q - 1) / 3
  have h3r : 3 * r = 2 * q - 1 := Nat.mul_div_cancel' (by omega)
  exact ⟨by omega, gcd_dvd_two_bezout (c := 6) (d := 4) (by omega)⟩

/-- Table 3, Row 4 (`S_{00}` bound): `#{x ∈ S_{00} | (x + 1)^r - x^r = b} ≤ 1` (`b ≠ 0`). -/
theorem card_filter_charSet_00_invThree_le_one [DecidableEq F] (hq : Fintype.card F % 12 = 11)
    {b : F} (hb : b ≠ 0) : ((charSet F 0 0).filter fun x : F ↦
      (x + 1) ^ ((2 * Fintype.card F - 1) / 3) -
        x ^ ((2 * Fintype.card F - 1) / 3) = b).card ≤ 1 := by
  have h3_ne := three_ne_zero_mod12 hq
  set q := Fintype.card F
  set r := (2 * q - 1) / 3
  have h3r : 3 * r = 2 * (q - 1) + 1 := by dsimp [r, q]; omega
  have hcube : ∀ z : F, (z ^ r) ^ 3 = z := fun z ↦ by
    by_cases hz : z = 0
    · simp [hz, (show 0 < r by dsimp [r, q]; omega).ne']
    · rw [← pow_mul, mul_comm r 3, h3r, pow_add, pow_mul, pow_right_comm z 2 (q - 1), pow_one]
      dsimp [q]
      rw [FiniteField.pow_card_sub_one_eq_one z hz, one_pow, one_mul]
  have hquad_u : ∀ x : F, (x + 1) ^ r - x ^ r = b →
      (3 : F) * b * (x ^ r) ^ 2 + (3 : F) * b ^ 2 * (x ^ r) + (b ^ 3 - 1) = 0 := fun x hxb ↦ by
    have heq1 : (x ^ r + b) ^ 3 - (x ^ r) ^ 3 = 1 := by
      rw [← show (x + 1) ^ r = x ^ r + b by linear_combination hxb, hcube (x + 1), hcube x]
      ring
    linear_combination heq1
  refine card_S00_filter_le_one fun x₁ hx₁ x₂ hx₂ h1 h2 ↦ ?_
  rcases mul_eq_zero.mp (show (3 : F) * b * (x₁ ^ r - x₂ ^ r) * (x₁ ^ r + x₂ ^ r + b) = 0 by
      linear_combination hquad_u x₁ h1 - hquad_u x₂ h2) with h1' | h2'
  · rw [← hcube x₁, ← hcube x₂,
      sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left (mul_ne_zero h3_ne hb))]
  · have hu2 : x₂ ^ r = -((x₁ + 1) ^ r) := by
      rw [show (x₁ + 1) ^ r = x₁ ^ r + b by linear_combination h1]
      linear_combination h2'
    exact False.elim (not_mem_S00_neg_add_one (by omega) hx₁ hx₂
      (by rw [← hcube x₂, hu2, Odd.neg_pow (by decide : Odd 3), hcube (x₁ + 1)]))

/-! ### Row 5: `r = (3^{(n + 1) / 2} - 1) / 2` (`p = 3`, `|F| = 3^n`, `n` odd) -/

private lemma half_mul_id {n : ℕ} (hn : Odd n) :
    (3 ^ ((n + 1) / 2) - 1) * (3 ^ ((n + 1) / 2) + 1) = 3 * (3 ^ n - 1) + 2 := by
  set m := (n + 1) / 2
  have h2m : 2 * m = n + 1 := Nat.mul_div_cancel' (Even.two_dvd (hn.add_odd odd_one))
  zify [Nat.one_le_pow m 3 (by decide), Nat.one_le_pow n 3 (by decide)]
  have hsq : (3 : ℤ) ^ m * (3 : ℤ) ^ m = 3 * (3 : ℤ) ^ n := by
    rw [← pow_add, ← two_mul, h2m, pow_succ']
  linear_combination hsq

private lemma pow_eq_self_of_exp [DecidableEq F] (hchar_ne : ringChar F ≠ 2) {n e : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (he : 2 * e = 3 * (3 ^ n - 1) + 2)
    {z : F} (hz : quadraticChar F z = 1) : z ^ e = z := by
  have hdiv2 : 2 * (Fintype.card F / 2) = 3 ^ n - 1 := by
    rw [hcard]
    have := two_mul_half_sub n
    omega
  rw [show e = 3 * (Fintype.card F / 2) + 1 by omega, pow_add, pow_mul,
    pow_right_comm z 3 (Fintype.card F / 2), pow_one,
    ← quadraticChar_eq_pow_of_char_ne_two' hchar_ne z, hz]
  simp

omit [Field F] in
/-- Table 3, Row 5 (gcd): `0 < (3^{(n + 1) / 2} - 1) / 2` and `gcd(r, |F| - 1) ∣ 2`. -/
theorem gcd_dmmwHalf_card_sub_one_dvd_two {n : ℕ} (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) :
    0 < (3 ^ ((n + 1) / 2) - 1) / 2 ∧
      Nat.gcd ((3 ^ ((n + 1) / 2) - 1) / 2) (Fintype.card F - 1) ∣ 2 := by
  rw [hcard]
  set m := (n + 1) / 2
  have h2m : 2 * m = n + 1 := Nat.mul_div_cancel' (Even.two_dvd (hn.add_odd odd_one))
  have h3m_ge : 3 ≤ 3 ^ m :=
    le_trans (by decide) (Nat.pow_le_pow_right (by decide) (show 1 ≤ m by omega))
  refine ⟨by omega, gcd_dvd_two_bezout (c := 2 * (3 ^ m + 1)) (d := 3) ?_⟩
  rw [mul_comm 2, mul_assoc, two_mul_half_sub m, mul_comm, half_mul_id hn]
  omega

/-- Table 3, Row 5 (`S_{00}` bound): `#{x ∈ S_{00} | (x + 1)^r - x^r = b} ≤ 1` (`b ≠ 0`). -/
theorem card_filter_charSet_00_dmmwHalf_le_one [DecidableEq F] (hchar : ringChar F = 3) {n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) {b : F} (hb : b ≠ 0) :
    ((charSet F 0 0).filter fun x : F ↦ (x + 1) ^ ((3 ^ ((n + 1) / 2) - 1) / 2) -
        x ^ ((3 ^ ((n + 1) / 2) - 1) / 2) = b).card ≤ 1 := by
  have : CharP F 3 := ringChar.of_eq hchar
  have hchar_ne : ringChar F ≠ 2 := by omega
  have hthree : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
  set m := (n + 1) / 2
  set r := (3 ^ m - 1) / 2
  have hmul_id := half_mul_id hn
  have hpow_id : ∀ z : F, quadraticChar F z = 1 → (z ^ r) ^ (3 ^ m + 1) = z := fun z hz ↦ by
    rw [← pow_mul]
    exact pow_eq_self_of_exp hchar_ne hcard
      (by rw [← mul_assoc, two_mul_half_sub m, hmul_id]) hz
  have hev_m : Even (3 ^ m + 1) := (Odd.pow (by decide : Odd 3)).add_odd odd_one
  let u : F → F := fun x ↦ (x + 1) ^ r + x ^ r
  have hu_props : ∀ x ∈ charSet F 0 0, (x + 1) ^ r - x ^ r = b →
      x = (u x - b) ^ (3 ^ m + 1) ∧ b * (u x) ^ (3 ^ m) + b ^ (3 ^ m) * u x + 1 = 0 := by
    intro x hx hxb
    obtain ⟨hx0, hx1⟩ := mem_charSet_zero_zero.mp hx
    have hux1 : u x + b = -((x + 1) ^ r) := by
      dsimp [u]; linear_combination (x + 1) ^ r * hthree - hxb
    have hux2 : u x - b = -(x ^ r) := by dsimp [u]; linear_combination x ^ r * hthree + hxb
    have hp1 : (u x + b) ^ (3 ^ m + 1) = x + 1 := by
      rw [hux1, hev_m.neg_pow, hpow_id (x + 1) hx1]
    have hp2 : (u x - b) ^ (3 ^ m + 1) = x := by rw [hux2, hev_m.neg_pow, hpow_id x hx0]
    refine ⟨hp2.symm, ?_⟩
    have hexp1 : (u x + b) ^ (3 ^ m + 1) =
        (u x) ^ (3 ^ m + 1) + b * (u x) ^ (3 ^ m) + b ^ (3 ^ m) * u x + b ^ (3 ^ m + 1) := by
      rw [pow_succ, add_pow_char_pow (p := 3)]; ring
    have hexp2 : (u x - b) ^ (3 ^ m + 1) =
        (u x) ^ (3 ^ m + 1) - b * (u x) ^ (3 ^ m) - b ^ (3 ^ m) * u x + b ^ (3 ^ m + 1) := by
      rw [pow_succ, sub_pow_char_pow (p := 3)]; ring
    linear_combination (b * (u x) ^ (3 ^ m) + b ^ (3 ^ m) * u x) * hthree -
      hp1 + hp2 + hexp1 - hexp2
  refine card_S00_filter_le_one fun x₁ hx₁ x₂ hx₂ h1 h2 ↦ ?_
  obtain ⟨hx1_u, heq1⟩ := hu_props x₁ hx₁ h1
  obtain ⟨hx2_u, heq2⟩ := hu_props x₂ hx₂ h2
  by_contra hne
  set δ := u x₁ - u x₂
  have hδ : δ ≠ 0 := sub_ne_zero.mpr fun hu ↦ hne (by rw [hx1_u, hx2_u, hu])
  have hδ_eq : b * δ ^ (3 ^ m) + b ^ (3 ^ m) * δ = 0 := by
    dsimp [δ]; rw [sub_pow_char_pow (p := 3)]; linear_combination heq1 - heq2
  have h3m_eq : 3 ^ m = (3 ^ m - 1) + 1 :=
    (Nat.sub_add_cancel (Nat.one_le_pow m 3 (by decide))).symm
  have hfac : b * δ * (δ ^ (3 ^ m - 1) + b ^ (3 ^ m - 1)) = 0 := by
    have hδp : δ ^ (3 ^ m) = δ ^ (3 ^ m - 1) * δ := by conv_lhs => rw [h3m_eq, pow_succ]
    have hbp : b ^ (3 ^ m) = b ^ (3 ^ m - 1) * b := by conv_lhs => rw [h3m_eq, pow_succ]
    linear_combination hδ_eq - b * hδp - δ * hbp
  have hδb : δ ^ (3 ^ m - 1) = -b ^ (3 ^ m - 1) :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hb hδ))
  have hraise : ∀ z : F, z ≠ 0 → z ^ ((3 ^ m - 1) * (3 ^ m + 1)) = z ^ 2 := fun z hz ↦ by
    rw [hmul_id, ← hcard, pow_add, pow_mul, pow_right_comm z 3 (Fintype.card F - 1),
      FiniteField.pow_card_sub_one_eq_one z hz, one_pow, one_mul]
  have hsq_eq : δ ^ 2 = b ^ 2 := by
    rw [← hraise δ hδ, ← hraise b hb, pow_mul, pow_mul, hδb, hev_m.neg_pow]
  have hev_sub : Even (3 ^ m - 1) :=
    even_iff_two_dvd.mpr (two_dvd_pow_sub_one (by decide : Odd 3) m)
  have hδb_pos : δ ^ (3 ^ m - 1) = b ^ (3 ^ m - 1) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h1 | h1 <;> simp [h1, hev_sub.neg_pow]
  exact pow_ne_zero _ hb ((mul_eq_zero.mp (show (2 : F) * b ^ (3 ^ m - 1) = 0 by
    linear_combination hδb - hδb_pos)).resolve_left (Ring.two_ne_zero hchar_ne))

/-! ### Row 6: `r = (3^{n + 1} - 1) / 8` (`p = 3`, `|F| = 3^n`, `n` odd) -/

private lemma eight_dvd_pow_succ_sub_one {n : ℕ} (hn : Odd n) : 8 ∣ 3 ^ (n + 1) - 1 := by
  have h9 : ∀ k : ℕ, 8 ∣ 9 ^ k - 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have : 1 ≤ 9 ^ k := Nat.one_le_pow k 9 (by decide)
      rw [show 9 ^ (k + 1) - 1 = 9 * (9 ^ k - 1) + 8 by rw [pow_succ']; omega]
      exact dvd_add (dvd_mul_of_dvd_right ih 9) (dvd_refl 8)
  obtain ⟨m, rfl⟩ := hn
  rw [show 3 ^ (2 * m + 1 + 1) = 9 ^ (m + 1) by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; norm_num]
  exact h9 (m + 1)

omit [Field F] in
/-- Table 3, Row 6 (gcd): `0 < (3^{n + 1} - 1) / 8` and `gcd(r, |F| - 1) ∣ 2`. -/
theorem gcd_dmmwEighth_card_sub_one_dvd_two {n : ℕ} (hcard : Fintype.card F = 3 ^ n)
    (hn : Odd n) :
    0 < (3 ^ (n + 1) - 1) / 8 ∧
      Nat.gcd ((3 ^ (n + 1) - 1) / 8) (Fintype.card F - 1) ∣ 2 := by
  rw [hcard]
  have h3n1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have h8r := Nat.mul_div_cancel' (eight_dvd_pow_succ_sub_one hn)
  have h9_le : 9 ≤ 3 ^ (n + 1) :=
    le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) (by have := hn.pos; omega))
  exact ⟨by omega, gcd_dvd_two_bezout (c := 8) (d := 3) (by rw [h8r, pow_succ']; omega)⟩

/-- Table 3, Row 6 (`S_{00}` bound): `#{x ∈ S_{00} | (x + 1)^r - x^r = b} ≤ 1` (`b ≠ 0`). -/
theorem card_filter_charSet_00_dmmwEighth_le_one [DecidableEq F] (hchar : ringChar F = 3) {n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) {b : F} (hb : b ≠ 0) :
    ((charSet F 0 0).filter fun x : F ↦
      (x + 1) ^ ((3 ^ (n + 1) - 1) / 8) - x ^ ((3 ^ (n + 1) - 1) / 8) = b).card ≤ 1 := by
  have : CharP F 3 := ringChar.of_eq hchar
  have hchar_ne : ringChar F ≠ 2 := by omega
  have h3n1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  set r := (3 ^ (n + 1) - 1) / 8
  have h8r : 8 * r = 3 ^ (n + 1) - 1 := Nat.mul_div_cancel' (eight_dvd_pow_succ_sub_one hn)
  have hpow4 : ∀ z : F, quadraticChar F z = 1 → (z ^ r) ^ 4 = z := fun z hz ↦ by
    rw [← pow_mul]
    refine pow_eq_self_of_exp hchar_ne hcard ?_ hz
    rw [show 2 * (r * 4) = 8 * r by ring, h8r, pow_succ']
    omega
  have hcubic_u : ∀ x ∈ charSet F 0 0, (x + 1) ^ r - x ^ r = b →
      (x ^ r) ^ 3 + b ^ 2 * (x ^ r) + (b ^ 3 - b⁻¹) = 0 := fun x hx hxb ↦ by
    obtain ⟨hx0, hx1⟩ := mem_charSet_zero_zero.mp hx
    have heq1 : (x ^ r + b) ^ 4 - (x ^ r) ^ 4 = 1 := by
      rw [← show (x + 1) ^ r = x ^ r + b by linear_combination hxb, hpow4 (x + 1) hx1,
        hpow4 x hx0]
      ring
    have hexp4 : (x ^ r + b) ^ 4 = (x ^ r) ^ 4 + b * (x ^ r) ^ 3 + b ^ 3 * (x ^ r) + b ^ 4 := by
      rw [show (x ^ r + b) ^ 4 = (x ^ r + b) ^ 3 * (x ^ r + b) by ring, add_pow_char (p := 3)]
      ring
    exact (mul_eq_zero.mp (show b * ((x ^ r) ^ 3 + b ^ 2 * (x ^ r) + (b ^ 3 - b⁻¹)) = 0 by
      have hbinv := mul_inv_cancel₀ hb
      linear_combination heq1 - hexp4 - hbinv)).resolve_left hb
  refine card_S00_filter_le_one fun x₁ hx₁ x₂ hx₂ h1 h2 ↦ ?_
  have hc1 := hcubic_u x₁ hx₁ h1
  have hc2 := hcubic_u x₂ hx₂ h2
  by_contra hne
  have hu_ne : x₁ ^ r ≠ x₂ ^ r := fun hu ↦ hne (by
    rw [← hpow4 x₁ (mem_charSet_zero_zero.mp hx₁).1,
      ← hpow4 x₂ (mem_charSet_zero_zero.mp hx₂).1, hu])
  set δ := x₁ ^ r - x₂ ^ r
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hu_ne
  have hsq : δ ^ 2 + b ^ 2 = 0 := (mul_eq_zero.mp (show δ * (δ ^ 2 + b ^ 2) = 0 by
    have hcub : δ ^ 3 = (x₁ ^ r) ^ 3 - (x₂ ^ r) ^ 3 := by dsimp [δ]; rw [sub_pow_char (p := 3)]
    linear_combination hc1 - hc2 + hcub)).resolve_left hδ
  exact (FiniteField.isSquare_neg_one_iff.mp ⟨δ / b, by
    rw [← sq, div_pow, eq_neg_of_add_eq_zero_left hsq, neg_div, div_self (pow_ne_zero 2 hb)]⟩)
    (card_mod4_eq_three hcard hn)

end Table3

end Papers.arxiv_2512_17603
