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

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2512_17603.Preliminaries

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Shared `|F| ≡ 11 (mod 12)` Arithmetic, Cubic Bijection, and Spectrum Helpers

This module provides shared helpers for Sections 3.2, 3.3, and 4.2 of Koo, Kwon, Ko, and Kim
(`arXiv:2512.17603v2`):

1. Non-vanishing constants (`two_ne_zero_mod12`, `four_ne_zero_mod12`, `six_ne_zero_mod12`,
   `eight_ne_zero_mod12`, `twelve_ne_zero_mod12`, `twentyFour_ne_zero_mod12`),
   `ringChar_mod12_eq_eleven`, and quadratic-character identities (`chi_two_mul_eq_chi_two_inv_mul`,
   `chi_inv`, `chi_three_eq_one_mod12`).
2. Properties of the inverse cube exponent `(2 * |F| - 1) / 3` (`invThree_mul_three`,
   `invThree_odd`, `pow_invThree_cube`, `pow_cube_invThree`, `chi_pow_invThree`, and the
   equivalence `cubeEquivMod12` with `cubeEquivMod12_apply` / `cubeEquivMod12_symm_apply`).
3. Differential spectrum zero-tail helper (`spectrum_other_eq_zero`) and polynomial
   squarefreeness from derivative coprimality (`squarefree_of_isCoprime_derivative`).

## Main declarations

- `Papers.arxiv_2512_17603.two_ne_zero_mod12`
- `Papers.arxiv_2512_17603.chi_three_eq_one_mod12`
- `Papers.arxiv_2512_17603.invThree_mul_three`
- `Papers.arxiv_2512_17603.pow_invThree_cube`
- `Papers.arxiv_2512_17603.pow_cube_invThree`
- `Papers.arxiv_2512_17603.cubeEquivMod12`
- `Papers.arxiv_2512_17603.spectrum_other_eq_zero`
- `Papers.arxiv_2512_17603.squarefree_of_isCoprime_derivative`

## Source correspondence

- Supports `Locally-APNBinomialsR.tex` Sections 3.2, 3.3, and 4.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_17603

open Finset Polynomial

section Mod12Helpers

variable {F : Type*} [Field F] [Fintype F]

/-- `2 ≠ 0` when `|F| ≡ 11 (mod 12)`. -/
lemma two_ne_zero_mod12 (hq : Fintype.card F % 12 = 11) : (2 : F) ≠ 0 :=
  Ring.two_ne_zero (char_ne_two (by omega))

/-- `4 ≠ 0` when `|F| ≡ 11 (mod 12)`. -/
lemma four_ne_zero_mod12 (hq : Fintype.card F % 12 = 11) : (4 : F) ≠ 0 := by
  rw [show (4 : F) = 2 * 2 by ring]
  exact mul_ne_zero (two_ne_zero_mod12 hq) (two_ne_zero_mod12 hq)

/-- `6 ≠ 0` when `|F| ≡ 11 (mod 12)`. -/
lemma six_ne_zero_mod12 (hq : Fintype.card F % 12 = 11) : (6 : F) ≠ 0 := by
  rw [show (6 : F) = 2 * 3 by ring]
  exact mul_ne_zero (two_ne_zero_mod12 hq) (three_ne_zero_mod12 hq)

/-- `8 ≠ 0` when `|F| ≡ 11 (mod 12)`. -/
lemma eight_ne_zero_mod12 (hq : Fintype.card F % 12 = 11) : (8 : F) ≠ 0 := by
  rw [show (8 : F) = 2 * 4 by ring]
  exact mul_ne_zero (two_ne_zero_mod12 hq) (four_ne_zero_mod12 hq)

/-- `12 ≠ 0` when `|F| ≡ 11 (mod 12)`. -/
lemma twelve_ne_zero_mod12 (hq : Fintype.card F % 12 = 11) : (12 : F) ≠ 0 := by
  rw [show (12 : F) = 2 * 6 by ring]
  exact mul_ne_zero (two_ne_zero_mod12 hq) (six_ne_zero_mod12 hq)

/-- `24 ≠ 0` when `|F| ≡ 11 (mod 12)`. -/
lemma twentyFour_ne_zero_mod12 (hq : Fintype.card F % 12 = 11) : (24 : F) ≠ 0 := by
  rw [show (24 : F) = 2 * 12 by ring]
  exact mul_ne_zero (two_ne_zero_mod12 hq) (twelve_ne_zero_mod12 hq)

/-- `χ(2 * u) = χ(2⁻¹ * u)` when `|F| ≡ 11 (mod 12)`. -/
lemma chi_two_mul_eq_chi_two_inv_mul [DecidableEq F] (hq : Fintype.card F % 12 = 11) (u : F) :
    quadraticChar F (2 * u) = quadraticChar F (2⁻¹ * u) := by
  have h2 := two_ne_zero_mod12 hq
  rw [show 2 * u = 2 ^ 2 * (2⁻¹ * u) by field_simp, map_mul, quadraticChar_sq_one' h2, one_mul]

/-- `χ(u⁻¹) = χ(u)` for every `u ∈ F`. -/
lemma chi_inv [DecidableEq F] (u : F) : quadraticChar F u⁻¹ = quadraticChar F u := by
  by_cases hu : u = 0
  · simp [hu]
  · have h1 := congrArg (quadraticChar F) (mul_inv_cancel₀ hu)
    rw [map_mul, MulChar.map_one] at h1
    rcases quadraticChar_dichotomy hu with hp | hp <;> rw [hp] at h1 ⊢ <;> linarith

/-- The characteristic of `F` satisfies `ringChar F ≡ 11 (mod 12)` when `|F| ≡ 11 (mod 12)`. -/
lemma ringChar_mod12_eq_eleven (hq : Fintype.card F % 12 = 11) : ringChar F % 12 = 11 := by
  set p := ringChar F
  have hp_prime : Nat.Prime p := CharP.char_is_prime F p
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  obtain ⟨n, hn⟩ := FiniteField.card F p
  have hcard_p : Fintype.card F = p ^ (n : ℕ) := hn.2
  have hp_cop : p % 12 ∈ ({1, 5, 7, 11} : Finset ℕ) := by
    have h2 : p ≠ 2 := by
      intro h2
      rw [h2] at hcard_p
      have : 2 ∣ 2 ^ (n : ℕ) := dvd_pow_self 2 (PNat.ne_zero n)
      omega
    have h3 : p ≠ 3 := by
      intro h3
      rw [h3] at hcard_p
      have : 3 ∣ 3 ^ (n : ℕ) := dvd_pow_self 3 (PNat.ne_zero n)
      omega
    have hp3 : p % 3 ≠ 0 := fun hm ↦
      h3 ((hp_prime.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero hm))
    have := hp_prime.odd_of_ne_two h2
    rw [Nat.odd_iff] at this
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hpow_mod : ∀ m : ℕ, (p % 12 = 1 → p ^ m % 12 = 1) ∧
      (p % 12 = 5 → p ^ m % 12 = 1 ∨ p ^ m % 12 = 5) ∧
      (p % 12 = 7 → p ^ m % 12 = 1 ∨ p ^ m % 12 = 7) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.mul_mod]
      refine ⟨fun h1 ↦ ?_, fun h5 ↦ ?_, fun h7 ↦ ?_⟩
      · have := ih.1 h1; rw [this, h1]
      · rcases ih.2.1 h5 with hm | hm <;> rw [hm, h5] <;> decide
      · rcases ih.2.2 h7 with hm | hm <;> rw [hm, h7] <;> decide
  rw [hcard_p] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_cop
  rcases hp_cop with h1 | h5 | h7 | h11
  · exfalso; have := (hpow_mod n).1 h1; omega
  · exfalso; rcases (hpow_mod n).2.1 h5 with h | h <;> omega
  · exfalso; rcases (hpow_mod n).2.2 h7 with h | h <;> omega
  · exact h11

/-- `χ(3) = 1` when `|F| ≡ 11 (mod 12)` (by quadratic reciprocity). -/
lemma chi_three_eq_one_mod12 [DecidableEq F] (hq : Fintype.card F % 12 = 11) :
    quadraticChar F (3 : F) = 1 := by
  rw [quadraticChar_one_iff_isSquare (three_ne_zero_mod12 hq)]
  set p := ringChar F
  have hp_prime : Nat.Prime p := CharP.char_is_prime F p
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp_mod12 := ringChar_mod12_eq_eleven hq
  have hp12 : p % 12 = 11 := hp_mod12
  have hqr := legendreSym.quadratic_reciprocity (p := p) (q := 3) (by omega) (by decide) (by omega)
  have h3p : legendreSym 3 (p : ℤ) = -1 := by
    have hp_mod3 : (p : ℤ) % (3 : ℕ) = 2 := by exact_mod_cast (show p % 3 = 2 by omega)
    rw [legendreSym.mod 3 p, hp_mod3]
    decide
  have hpow_neg : (-1 : ℤ) ^ (p / 2 * (3 / 2)) = -1 := by
    have h32 : (3 : ℕ) / 2 = 1 := rfl
    rw [h32, mul_one]
    exact Odd.neg_one_pow ⟨p / 4, by omega⟩
  have hleg : legendreSym p (3 : ℕ) = 1 := by rw [h3p, hpow_neg] at hqr; linarith
  have h3_ne_zmod : ((3 : ℤ) : ZMod p) ≠ 0 := fun h0 ↦ by
    have h0' : ((3 : ℕ) : ZMod p) = 0 := by simpa using h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0'
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  obtain ⟨u, hu⟩ := (legendreSym.eq_one_iff p h3_ne_zmod).mp hleg
  have : Algebra (ZMod p) F := ZMod.algebra F p
  refine ⟨algebraMap (ZMod p) F u, ?_⟩
  simpa [map_mul, map_ofNat] using congrArg (algebraMap (ZMod p) F) hu

omit [Field F] in
/-- `3 * ((2 * |F| - 1) / 3) = 2 * |F| - 1` when `|F| ≡ 11 (mod 12)`. -/
lemma invThree_mul_three (hq : Fintype.card F % 12 = 11) :
    3 * ((2 * Fintype.card F - 1) / 3) = 2 * Fintype.card F - 1 :=
  Nat.mul_div_cancel' (by omega)

omit [Field F] in
/-- `(2 * |F| - 1) / 3` is odd when `|F| ≡ 11 (mod 12)`. -/
lemma invThree_odd (hq : Fintype.card F % 12 = 11) :
    Odd ((2 * Fintype.card F - 1) / 3) := by
  have h3r := invThree_mul_three hq
  rw [Nat.odd_iff] at *
  omega

/-- `(z ^ ((2 * |F| - 1) / 3)) ^ 3 = z` when `|F| ≡ 11 (mod 12)`. -/
lemma pow_invThree_cube (hq : Fintype.card F % 12 = 11) (z : F) :
    (z ^ ((2 * Fintype.card F - 1) / 3)) ^ 3 = z := by
  set q := Fintype.card F
  set r := (2 * q - 1) / 3
  have h3r : 3 * r = 2 * (q - 1) + 1 := by
    have := invThree_mul_three hq
    dsimp [r, q] at *
    omega
  by_cases hz : z = 0
  · simp [hz, (show 0 < r by dsimp [r, q]; omega).ne']
  · rw [← pow_mul, mul_comm r 3, h3r, pow_add, pow_mul, pow_right_comm z 2 (q - 1), pow_one]
    dsimp [q]
    rw [FiniteField.pow_card_sub_one_eq_one z hz, one_pow, one_mul]

/-- `(u ^ 3) ^ ((2 * |F| - 1) / 3) = u` when `|F| ≡ 11 (mod 12)`. -/
lemma pow_cube_invThree (hq : Fintype.card F % 12 = 11) (u : F) :
    (u ^ 3) ^ ((2 * Fintype.card F - 1) / 3) = u := by
  rw [← pow_mul, mul_comm 3, pow_mul]
  exact pow_invThree_cube hq u

/-- `χ(z ^ ((2 * |F| - 1) / 3)) = χ(z)` when `|F| ≡ 11 (mod 12)`. -/
lemma chi_pow_invThree [DecidableEq F] (hq : Fintype.card F % 12 = 11) (z : F) :
    quadraticChar F (z ^ ((2 * Fintype.card F - 1) / 3)) = quadraticChar F z := by
  set r := (2 * Fintype.card F - 1) / 3
  have hr_odd : Odd r := invThree_odd hq
  by_cases hz : z = 0
  · simp [hz, hr_odd.pos.ne']
  · rw [map_pow]
    rcases quadraticChar_dichotomy hz with h1 | h1 <;> simp [h1, hr_odd.neg_one_pow]

/-- The cube permutation `u ↦ u ^ 3` on `F` when `|F| ≡ 11 (mod 12)`. -/
def cubeEquivMod12 (hq : Fintype.card F % 12 = 11) : F ≃ F where
  toFun u := u ^ 3
  invFun x := x ^ ((2 * Fintype.card F - 1) / 3)
  left_inv u := pow_cube_invThree hq u
  right_inv x := pow_invThree_cube hq x

@[simp]
lemma cubeEquivMod12_apply (hq : Fintype.card F % 12 = 11) (u : F) :
    cubeEquivMod12 hq u = u ^ 3 := by
  rw [cubeEquivMod12]
  rfl

@[simp]
lemma cubeEquivMod12_symm_apply (hq : Fintype.card F % 12 = 11) (x : F) :
    (cubeEquivMod12 hq).symm x = x ^ ((2 * Fintype.card F - 1) / 3) := by
  rw [cubeEquivMod12]
  rfl

omit [Fintype F] in
/-- All differential spectrum multiplicities outside `{0, 1, 2, m}` vanish when
`δ_f(1, 0) = m` and `δ_f(1, b) ≤ 2` for all `b ≠ 0`. -/
lemma spectrum_other_eq_zero {f : F → F} {m : ℕ}
    (h0_val : Function.diffTableCount f 1 0 = m)
    (hle2 : ∀ b : F, b ≠ 0 → Function.diffTableCount f 1 b ≤ 2)
    {i : ℕ} (hi0 : i ≠ 0) (hi1 : i ≠ 1) (hi2 : i ≠ 2) (himax : i ≠ m) :
    diffSpectrumCount f i = 0 := by
  have : IsEmpty {b : F // Function.diffTableCount f 1 b = i} := ⟨fun ⟨b, hb⟩ ↦ by
    by_cases hb0 : b = 0
    · subst hb0
      rw [h0_val] at hb
      exact himax hb.symm
    · have := hle2 b hb0
      omega⟩
  simp [diffSpectrumCount_def]

omit [Fintype F] in
/-- A polynomial coprime to its formal derivative is squarefree. -/
lemma squarefree_of_isCoprime_derivative {P : F[X]}
    (hcop : IsCoprime P (derivative P)) : Squarefree P := by
  intro d hd
  obtain ⟨q, rfl⟩ := hd
  have hd_dvd_P : d ∣ d * d * q := ⟨d * q, by ring⟩
  have hd_dvd_dP : d ∣ derivative (d * d * q) := by
    rw [derivative_mul, derivative_mul]
    exact ⟨(derivative d + derivative d) * q + d * derivative q, by ring⟩
  obtain ⟨u, v, huv⟩ := hcop
  exact isUnit_of_dvd_one (by
    rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hd_dvd_P u) (dvd_mul_of_dvd_right hd_dvd_dP v))

end Mod12Helpers

end Papers.arxiv_2512_17603
