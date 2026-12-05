module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Bose, Abhay Kumar Singh,
   "Weight distributions of two classes of linear codes with few weights derived from Weil
   sums", arXiv:2510.25578 (v2), https://arxiv.org/abs/2510.25578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25578.CodeDPrimeSums
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2510_25578.Partitions

/-!
# Code `C_{D'}` Kernel, Dimension, Dual Fiber Counts, and Weight-Distribution Helpers

This module provides the shared foundation for Theorem `Th2` (`main.tex`, Section 4):

1. **Injectivity and Dimension**: `countCodewordZero2_lt_card`,
   `hammingNorm_tracePairMap_definingSetD2_pos`, `tracePairMap_definingSetD2_ne_zero`, and
   `finrank_tracePairCode_definingSetD2`, showing unconditionally that
   `tracePairMap p (definingSetD2 p ℓ k f)` is injective and
   $\dim_{\mathbb{F}_p}(\mathcal{C}_{D'}) = 2e$.
2. **Dual Value and Quadratic-Character Fibers**: `card_filter_fStar_eq_zero`,
   `card_filter_fStar_eq_zero_ne_zero`, `card_zmod_quadraticChar_eq_one`,
   `card_zmod_quadraticChar_eq_neg_one`, `card_filter_fStar_quadraticChar_eq_one`,
   `card_filter_fStar_quadraticChar_eq_neg_one`, `card_filter_fStar_ne_zero`, together with
   positivity/nonnegativity lemmas for the frequency factors.
3. **Product-Fiber and Weight-Distribution Helpers**: `card_prod_filter_eq`,
   `weightPolynomial_of_weightDistribution`, `weightEnumerator_of_weightPolynomial`,
   `card_nonzero_weights_of_distinct`, and `card_nonzero_weights_le`.

## Source correspondence

* `main.tex`: Section 4.
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### 1. Arithmetic Helpers for `spsDivP`, Frequency Signs, and Codeword Weight Bounds -/

section FrequencyBounds

private lemma abs_eps_eq_one {p : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) :
    |ε| = 1 := by
  rcases ((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1 with rfl | rfl <;>
    decide

private lemma abs_spsDivP_eq (p ℓ k : ℕ) :
    |spsDivP p ℓ k| = (p : ℤ) ^ (eHalf ℓ k - 1) := by
  rw [spsDivP_def, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity)]

/-- Whenever $\ell \equiv 1 \pmod p$ for odd primes $p, \ell$ and $k > 0$, we have $4 \le e$. -/
theorem four_le_eTot_of_mod_eq_one {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hk : 0 < k) (hmod : ℓ % p = 1) : 4 ≤ eTot ℓ k := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hℓ5 : 5 ≤ ℓ := by
    have := hℓ.two_le
    rcases (by omega : ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4 ∨ 5 ≤ ℓ) with rfl | rfl | rfl | h5
    · have : 2 % p = 2 := Nat.mod_eq_of_lt (by omega); omega
    · rcases eq_or_lt_of_le hp3 with rfl | hp3lt
      · norm_num at hmod
      · have : 3 % p = 3 := Nat.mod_eq_of_lt hp3lt; omega
    · exact absurd hℓ (by decide)
    · exact h5
  rw [eTot_eq hℓ hk]
  have hk1 : 1 ≤ ℓ ^ (k - 1) := Nat.one_le_pow _ _ hℓ.pos
  have hℓ1 : 4 ≤ ℓ - 1 := by omega
  nlinarith

/-- Whenever $2 \le k$ for an odd prime $\ell$, we have $4 \le e = \phi(\ell^k)$. -/
theorem four_le_eTot_of_two_le_k {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk2 : 2 ≤ k) :
    4 ≤ eTot ℓ k := by
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  rw [eTot_eq hℓ (by omega)]
  have hpow : ℓ ≤ ℓ ^ (k - 1) :=
    (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos (by omega))
  have hℓ1 : 2 ≤ ℓ - 1 := by omega
  nlinarith

/-- Strictly positive frequency factor $p^{e-1} - \varepsilon (\sqrt{p^*}^e / p) > 0$. -/
theorem sub_mul_spsDivP_pos {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    0 < (p : ℤ) ^ (eTot ℓ k - 1) - ε * spsDivP p ℓ k := by
  have hr : 0 < eHalf ℓ k := eHalf_pos hℓ hℓ2 hk
  have he : eTot ℓ k = 2 * eHalf ℓ k := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> decide
  have hlt : eHalf ℓ k - 1 < eTot ℓ k - 1 := by omega
  have hpow : (p : ℤ) ^ (eHalf ℓ k - 1) < (p : ℤ) ^ (eTot ℓ k - 1) :=
    pow_lt_pow_right₀ (by omega) hlt
  have habs : |ε * spsDivP p ℓ k| = (p : ℤ) ^ (eHalf ℓ k - 1) := by
    rw [abs_mul, hε_abs, one_mul, abs_spsDivP_eq]
  have hle := le_abs_self (ε * spsDivP p ℓ k)
  omega

/-- Strict positivity of $p^{e-1} + \varepsilon (p - 1)(\sqrt{p^*}^e / p)$. -/
theorem add_mul_spsDivP_pos {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    0 < (p : ℤ) ^ (eTot ℓ k - 1) + ε * ((p : ℤ) - 1) * spsDivP p ℓ k := by
  have hr : 0 < eHalf ℓ k := eHalf_pos hℓ hℓ2 hk
  have he : eTot ℓ k = 2 * eHalf ℓ k := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> decide
  have hle_exp : eHalf ℓ k ≤ eTot ℓ k - 1 := by omega
  have hpow_le : (p : ℤ) ^ eHalf ℓ k ≤ (p : ℤ) ^ (eTot ℓ k - 1) :=
    pow_le_pow_right₀ (by omega) hle_exp
  have hpow_mul : ((p : ℤ) - 1) * (p : ℤ) ^ (eHalf ℓ k - 1) =
      (p : ℤ) ^ eHalf ℓ k - (p : ℤ) ^ (eHalf ℓ k - 1) := by
    rw [sub_mul, one_mul, mul_comm (p : ℤ), ← pow_succ, Nat.sub_add_cancel hr]
  have habs : |ε * ((p : ℤ) - 1) * spsDivP p ℓ k| =
      (p : ℤ) ^ eHalf ℓ k - (p : ℤ) ^ (eHalf ℓ k - 1) := by
    rw [abs_mul, abs_mul, hε_abs, one_mul, abs_of_nonneg (by omega), abs_spsDivP_eq, hpow_mul]
  have hge := neg_abs_le (ε * ((p : ℤ) - 1) * spsDivP p ℓ k)
  have hpos1 : (1 : ℤ) ≤ (p : ℤ) ^ (eHalf ℓ k - 1) := one_le_pow₀ (by omega)
  omega

/-- Nonnegativity of $p^{e-1} + \varepsilon (p - 1)(\sqrt{p^*}^e / p) - 1$. -/
theorem add_mul_spsDivP_sub_one_nonneg {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    0 ≤ (p : ℤ) ^ (eTot ℓ k - 1) + ε * ((p : ℤ) - 1) * spsDivP p ℓ k - 1 := by
  have hpos := add_mul_spsDivP_pos hp hp2 hℓ hℓ2 hk hε
  omega

/-- Strict positivity of $p^{e-1} + \varepsilon (p - 1)(\sqrt{p^*}^e / p) - 1$ when
$4 \le e = \phi(\ell^k)$. -/
theorem add_mul_spsDivP_sub_one_pos_of_four_le_eTot {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (he4 : 4 ≤ eTot ℓ k) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    0 < (p : ℤ) ^ (eTot ℓ k - 1) + ε * ((p : ℤ) - 1) * spsDivP p ℓ k - 1 := by
  have he : eTot ℓ k = 2 * eHalf ℓ k := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hr2 : 2 ≤ eHalf ℓ k := by omega
  have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> decide
  have hpow_le : (p : ℤ) ^ eHalf ℓ k ≤ (p : ℤ) ^ (eTot ℓ k - 1) :=
    pow_le_pow_right₀ (by omega) (by omega)
  have hpow_mul : ((p : ℤ) - 1) * (p : ℤ) ^ (eHalf ℓ k - 1) =
      (p : ℤ) ^ eHalf ℓ k - (p : ℤ) ^ (eHalf ℓ k - 1) := by
    rw [sub_mul, one_mul, mul_comm (p : ℤ), ← pow_succ, Nat.sub_add_cancel (by omega)]
  have habs : |ε * ((p : ℤ) - 1) * spsDivP p ℓ k| =
      (p : ℤ) ^ eHalf ℓ k - (p : ℤ) ^ (eHalf ℓ k - 1) := by
    rw [abs_mul, abs_mul, hε_abs, one_mul, abs_of_nonneg (by omega), abs_spsDivP_eq, hpow_mul]
  have hge := neg_abs_le (ε * ((p : ℤ) - 1) * spsDivP p ℓ k)
  have hpr : (3 : ℤ) ≤ (p : ℤ) ^ (eHalf ℓ k - 1) :=
    hp3.trans ((pow_one (p : ℤ)).symm.le.trans (pow_le_pow_right₀ (by omega) (by omega)))
  omega

/-- Strict positivity of $p^{e-1} + \varepsilon (p - 1)(\sqrt{p^*}^e / p) - 1$ when
$2 \le k$. -/
theorem add_mul_spsDivP_sub_one_pos_of_two_le_k {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk2 : 2 ≤ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    0 < (p : ℤ) ^ (eTot ℓ k - 1) + ε * ((p : ℤ) - 1) * spsDivP p ℓ k - 1 :=
  add_mul_spsDivP_sub_one_pos_of_four_le_eTot hp hp2 hℓ hℓ2 (by omega)
    (four_le_eTot_of_two_le_k hℓ hℓ2 hk2) hε

end FrequencyBounds

/-! ### 2. Codeword Non-Vanishing, Kernel Triviality, and Dimension (`sec4` / `Th2`) -/

section KernelAndDimension

private lemma eHalf_eq_one_data {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hr1 : eHalf ℓ k = 1) :
    ℓ = 3 ∧ k = 1 ∧ 5 ≤ p ∧ ℓ % p ≠ 1 := by
  have he2 : eTot ℓ k = 2 := by have := two_mul_eHalf hℓ hℓ2 hk; omega
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hk1 : k = 1 := by
    by_contra hk_ne
    have hk2 : 2 ≤ k := by omega
    have h4 := four_le_eTot_of_two_le_k hℓ hℓ2 hk2
    omega
  have hℓ_eq : ℓ = 3 := by
    rw [eTot_eq hℓ hk, hk1, Nat.sub_self, pow_zero, mul_one] at he2
    omega
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p) with rfl | rfl | rfl | hp5
    · exact absurd rfl hp2
    · exact absurd hℓ_eq.symm hpℓ
    · exact absurd hp (by decide)
    · exact hp5
  have hmod : ℓ % p ≠ 1 := by
    rw [hℓ_eq, Nat.mod_eq_of_lt (by omega)]
    decide
  exact ⟨hℓ_eq, hk1, hp5, hmod⟩

private lemma abs_B_le {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    let B := if ℓ % p = 1 then
        (p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ)
      else (p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ)
    |B| ≤ (p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) := by
  intro B
  have hN_mul : 2 * (ℓ : ℤ) ^ k * (expN p ℓ k : ℤ) = (p : ℤ) ^ eTot ℓ k - 1 := by
    exact_mod_cast (by
      rw [two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord,
        Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, Nat.cast_one] :
      ((2 * ℓ ^ k * expN p ℓ k : ℕ) : ℤ) = (p : ℤ) ^ eTot ℓ k - 1)
  have hB : ∀ m : ℤ, 0 ≤ m → m ≤ (ℓ : ℤ) ^ k →
      |(p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * m * (expN p ℓ k : ℤ)| ≤
        (p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) := fun m hm0 hm_le ↦ by
    have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
    have hN0 : (0 : ℤ) ≤ expN p ℓ k := Int.natCast_nonneg _
    have hm1 : 2 * m * (expN p ℓ k : ℤ) ≤ (p : ℤ) ^ eTot ℓ k - 1 := by nlinarith
    have hm2 : 0 ≤ 2 * m * (expN p ℓ k : ℤ) := by nlinarith
    have hpe0 : (0 : ℤ) ≤ (p : ℤ) ^ eTot ℓ k := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  have hℓk : (ℓ : ℤ) ≤ (ℓ : ℤ) ^ k :=
    by exact_mod_cast (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos hk)
  have hℓ0 : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
  dsimp only [B]
  split_ifs
  · exact hB ((ℓ : ℤ) - 1) (by omega) (by omega)
  · exact hB (ℓ : ℤ) (by omega) hℓk

private lemma B_eq_of_eHalf_one {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hr1 : eHalf ℓ k = 1) :
    (if ℓ % p = 1 then
        (p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ)
      else (p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ)) =
      -(p : ℤ) * ((p : ℤ) - 1) := by
  obtain ⟨_, hk1, _, hmod⟩ := eHalf_eq_one_data hp hp2 hℓ hℓ2 hpℓ hk hr1
  have he2 : eTot ℓ k = 2 := by have := two_mul_eHalf hℓ hℓ2 hk; omega
  have h2N : 2 * (ℓ : ℤ) * (expN p ℓ k : ℤ) = (p : ℤ) ^ 2 - 1 := by
    have h := two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord
    rw [he2] at h
    have hZ : (2 * (ℓ : ℤ) ^ k * (expN p ℓ k : ℤ)) = (p : ℤ) ^ 2 - 1 := by
      exact_mod_cast (by
        rw [h, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, Nat.cast_one] :
        ((2 * ℓ ^ k * expN p ℓ k : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1)
    rwa [show (ℓ : ℤ) ^ k = (ℓ : ℤ) by rw [hk1, pow_one]] at hZ
  rw [ite_eq_right hmod, he2]
  linear_combination -(p : ℤ) * h2N

private lemma sParam_mul_le {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) ≤ (p : ℤ) ^ eHalf ℓ k + 1 ∧
    2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ) ≤ (p : ℤ) ^ eHalf ℓ k - 1 := by
  have h2ℓs : 2 * (ℓ : ℤ) ^ k * (sParam p ℓ k : ℤ) = (p : ℤ) ^ eHalf ℓ k + 1 := by
    exact_mod_cast two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
  have hs_pos : (1 : ℤ) ≤ sParam p ℓ k := by
    exact_mod_cast sParam_pos hp hp2 hℓ hℓ2 hpℓ hk hord
  have hℓk : (ℓ : ℤ) ≤ (ℓ : ℤ) ^ k :=
    by exact_mod_cast (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos hk)
  have h0 : 2 * (sParam p ℓ k : ℤ) ≥ 2 := by omega
  have h1 : 2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) ≤ 2 * (ℓ : ℤ) ^ k * (sParam p ℓ k : ℤ) := by
    nlinarith
  have h2 : 2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ) ≤
      2 * ((ℓ : ℤ) ^ k - 1) * (sParam p ℓ k : ℤ) := by
    nlinarith
  refine ⟨h1.trans_eq h2ℓs, ?_⟩
  linarith

private lemma countCodewordZero2_lt_card_of_A_bound {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) {γ δ : Fq} {A : ℤ}
    (hN : (countCodewordZero2 p ℓ k f γ δ : ℤ) =
      (p : ℤ) ^ (2 * eTot ℓ k - 2) + ε * spsDivP p ℓ k * A - 1)
    (hA : |A| ≤ (p : ℤ) ^ eTot ℓ k + 4 * (p : ℤ) ^ eHalf ℓ k + 1) :
    countCodewordZero2 p ℓ k f γ δ < (definingSetD2 p ℓ k (Fq := Fq) f).card := by
  have hp : p.Prime := Fact.out
  have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have hr := eHalf_pos hℓ hℓ2 hk
  have he : eTot ℓ k = 2 * eHalf ℓ k := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hε := abs_eps_eq_one hf
  have hZ := card_definingSetD2 hp2 hℓ hℓ2 hpℓ hk hord hcard hf
  set B := if ℓ % p = 1 then
      (p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ)
    else (p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ)
  have hpow : (p : ℤ) ^ (2 * eTot ℓ k - 1) - (p : ℤ) ^ (2 * eTot ℓ k - 2) =
      (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1) := by
    rw [show 2 * eTot ℓ k - 1 = (2 * eTot ℓ k - 2) + 1 by omega, pow_succ]
    ring
  have hdiff : ((definingSetD2 p ℓ k (Fq := Fq) f).card : ℤ) -
      (countCodewordZero2 p ℓ k f γ δ : ℤ) =
      (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1) + ε * spsDivP p ℓ k * (B - A) := by
    change ((definingSetD2 p ℓ k (Fq := Fq) f).card : ℤ) =
      (p : ℤ) ^ (2 * eTot ℓ k - 1) - 1 + ε * spsDivP p ℓ k * B at hZ
    rw [hZ, hN, ← hpow]
    ring
  have hlt : |ε * spsDivP p ℓ k * (B - A)| < (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1) := by
    rw [abs_mul, abs_mul, hε, one_mul, abs_spsDivP_eq]
    have hba : |B - A| ≤ |B| + |A| := abs_sub _ _
    rcases (by omega : eHalf ℓ k = 1 ∨ 2 ≤ eHalf ℓ k) with hr1 | hr2
    · obtain ⟨_, _, hp5, _⟩ := eHalf_eq_one_data hp hp2 hℓ hℓ2 hpℓ hk hr1
      have hBeq := B_eq_of_eHalf_one hp hp2 hℓ hℓ2 hpℓ hk hord hr1
      have hBabs : |B| = (p : ℤ) * ((p : ℤ) - 1) := by
        dsimp only [B]
        rw [hBeq, neg_mul, abs_neg, abs_mul, abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
      have he2 : eTot ℓ k = 2 := by omega
      rw [hr1, he2] at hA ⊢
      rw [pow_one] at hA
      simp only [show (1 : ℕ) - 1 = 0 by rfl, pow_zero, one_mul, show 2 * 2 - 2 = 2 by rfl]
      have hp5Z : (5 : ℤ) ≤ p := by omega
      have h5p : 5 * (p : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
      have h4p2 : 4 * (p : ℤ) ^ 2 ≤ ((p : ℤ) - 1) * (p : ℤ) ^ 2 := by nlinarith
      linarith
    · have hBabs := abs_B_le hp hp2 hℓ hℓ2 hpℓ hk hord
      change |B| ≤ (p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) at hBabs
      have hsum_ba : |B - A| ≤ (p : ℤ) ^ (eTot ℓ k + 1) + 4 * (p : ℤ) ^ eHalf ℓ k + 1 := by
        calc |B - A| ≤ |B| + |A| := hba
          _ ≤ (p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) +
                ((p : ℤ) ^ eTot ℓ k + 4 * (p : ℤ) ^ eHalf ℓ k + 1) := add_le_add hBabs hA
          _ = (p : ℤ) ^ (eTot ℓ k + 1) + 4 * (p : ℤ) ^ eHalf ℓ k + 1 := by
                rw [pow_succ]; ring
      have hmul_ba : (p : ℤ) ^ (eHalf ℓ k - 1) * |B - A| ≤
          (p : ℤ) ^ (3 * eHalf ℓ k) + 5 * (p : ℤ) ^ (2 * eHalf ℓ k - 1) := by
        have hm := mul_le_mul_of_nonneg_left hsum_ba
          (by positivity : 0 ≤ (p : ℤ) ^ (eHalf ℓ k - 1))
        have h1 : (p : ℤ) ^ (eHalf ℓ k - 1) * (p : ℤ) ^ (eTot ℓ k + 1) =
            (p : ℤ) ^ (3 * eHalf ℓ k) := by
          rw [← pow_add, show (eHalf ℓ k - 1) + (eTot ℓ k + 1) = 3 * eHalf ℓ k by omega]
        have h2 : (p : ℤ) ^ (eHalf ℓ k - 1) * (p : ℤ) ^ eHalf ℓ k =
            (p : ℤ) ^ (2 * eHalf ℓ k - 1) := by
          rw [← pow_add, show (eHalf ℓ k - 1) + eHalf ℓ k = 2 * eHalf ℓ k - 1 by omega]
        have h3 : (p : ℤ) ^ (eHalf ℓ k - 1) ≤ (p : ℤ) ^ (2 * eHalf ℓ k - 1) :=
          pow_le_pow_right₀ (by omega) (by omega)
        calc (p : ℤ) ^ (eHalf ℓ k - 1) * |B - A|
            ≤ (p : ℤ) ^ (eHalf ℓ k - 1) *
                ((p : ℤ) ^ (eTot ℓ k + 1) + 4 * (p : ℤ) ^ eHalf ℓ k + 1) := hm
          _ = (p : ℤ) ^ (3 * eHalf ℓ k) + 4 * (p : ℤ) ^ (2 * eHalf ℓ k - 1) +
                (p : ℤ) ^ (eHalf ℓ k - 1) := by
              rw [mul_add, mul_add, mul_one, mul_left_comm _ 4, h1, h2]
          _ ≤ (p : ℤ) ^ (3 * eHalf ℓ k) + 5 * (p : ℤ) ^ (2 * eHalf ℓ k - 1) := by linarith
      have h5_lt : 5 * (p : ℤ) ^ (2 * eHalf ℓ k - 1) < (p : ℤ) ^ (3 * eHalf ℓ k) := by
        have hsplit : (p : ℤ) ^ (3 * eHalf ℓ k) =
            (p : ℤ) ^ (eHalf ℓ k + 1) * (p : ℤ) ^ (2 * eHalf ℓ k - 1) := by
          rw [← pow_add, show (eHalf ℓ k + 1) + (2 * eHalf ℓ k - 1) = 3 * eHalf ℓ k by omega]
        have h27 : (27 : ℤ) ≤ (p : ℤ) ^ (eHalf ℓ k + 1) := by
          have hp27 : (27 : ℤ) ≤ (p : ℤ) ^ 3 := by
            calc (27 : ℤ) = 3 ^ 3 := by norm_num
              _ ≤ (p : ℤ) ^ 3 := pow_le_pow_left₀ (by omega) hp3 3
          exact hp27.trans (pow_le_pow_right₀ (by omega) (by omega))
        have hpos : (0 : ℤ) < (p : ℤ) ^ (2 * eHalf ℓ k - 1) := by positivity
        nlinarith
      have h3r_le : (p : ℤ) ^ (3 * eHalf ℓ k) ≤ (p : ℤ) ^ (2 * eTot ℓ k - 2) :=
        pow_le_pow_right₀ (by omega) (by omega)
      have h2_lt : 2 * (p : ℤ) ^ (3 * eHalf ℓ k) ≤
          (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1) := by
        have hpos : (0 : ℤ) ≤ (p : ℤ) ^ (2 * eTot ℓ k - 2) := by positivity
        nlinarith
      linarith
  have hge := neg_abs_le (ε * spsDivP p ℓ k * (B - A))
  omega

private lemma abs_qChar_le_one {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    |quadraticChar (ZMod p) x| ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> decide

private lemma abs_one_add_mul_le_two {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |1 + a * b| ≤ 2 ∧ |1 - a * b| ≤ 2 := by
  have hab : |a * b| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg a, abs_nonneg b]
  exact ⟨(abs_add_le _ _).trans (by rw [abs_one]; linarith),
    (abs_sub _ _).trans (by rw [abs_one]; linarith)⟩

private lemma abs_base_sub_le {p ℓ k : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) {M : ℤ} (hM0 : 0 ≤ M) (hM : M ≤ (p : ℤ) ^ eHalf ℓ k + 1) :
    |(p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) - M * (p : ℤ) ^ eHalf ℓ k| ≤
      (p : ℤ) ^ eTot ℓ k + (p : ℤ) ^ eHalf ℓ k := by
  have he : eTot ℓ k = 2 * eHalf ℓ k := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hr : 0 < eHalf ℓ k := eHalf_pos hℓ hℓ2 hk
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.pos
  have hr0 : (0 : ℤ) ≤ (p : ℤ) ^ eHalf ℓ k := by positivity
  have hpe1 : (p : ℤ) ^ eTot ℓ k = (p : ℤ) ^ (eTot ℓ k - 1) * (p : ℤ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hpe2 : (p : ℤ) ^ eTot ℓ k = (p : ℤ) ^ eHalf ℓ k * (p : ℤ) ^ eHalf ℓ k := by
    rw [← pow_add, ← two_mul, ← he]
  have hX0 : 0 ≤ (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) := by positivity
  have hX1 : (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ≤ (p : ℤ) ^ eTot ℓ k := by
    rw [hpe1]
    have hnn : (0 : ℤ) ≤ (p : ℤ) ^ (eTot ℓ k - 1) := by positivity
    linarith
  have hY0 : 0 ≤ M * (p : ℤ) ^ eHalf ℓ k := by positivity
  have hY1 : M * (p : ℤ) ^ eHalf ℓ k ≤ (p : ℤ) ^ eTot ℓ k + (p : ℤ) ^ eHalf ℓ k := by
    calc M * (p : ℤ) ^ eHalf ℓ k
        ≤ ((p : ℤ) ^ eHalf ℓ k + 1) * (p : ℤ) ^ eHalf ℓ k :=
          mul_le_mul_of_nonneg_right hM (by positivity)
      _ = (p : ℤ) ^ eTot ℓ k + (p : ℤ) ^ eHalf ℓ k := by rw [add_mul, one_mul, hpe2]
  rw [abs_le]
  constructor <;> linarith

private lemma abs_sub_mul_sParam_sub_p {p ℓ k : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {X m : ℤ} (hX0 : 0 ≤ X) (hX1 : X ≤ (p : ℤ) ^ eTot ℓ k)
    (hm0 : 0 ≤ m) (hm_ub : 2 * m * (sParam p ℓ k : ℤ) ≤ (p : ℤ) ^ eHalf ℓ k + 1) :
    |X - 2 * m * (sParam p ℓ k : ℤ) * ((p : ℤ) ^ eHalf ℓ k - (p : ℤ))| ≤
      (p : ℤ) ^ eTot ℓ k + 4 * (p : ℤ) ^ eHalf ℓ k + 1 := by
  have he : eTot ℓ k = 2 * eHalf ℓ k := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hr : 0 < eHalf ℓ k := eHalf_pos hℓ hℓ2 hk
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.pos
  have hpe2 : (p : ℤ) ^ eTot ℓ k = (p : ℤ) ^ eHalf ℓ k * (p : ℤ) ^ eHalf ℓ k := by
    rw [← pow_add, ← two_mul, ← he]
  have hpr : (p : ℤ) ≤ (p : ℤ) ^ eHalf ℓ k :=
    (pow_one (p : ℤ)).symm.le.trans (pow_le_pow_right₀ hp1 hr)
  have hY0 : 0 ≤ 2 * m * (sParam p ℓ k : ℤ) * ((p : ℤ) ^ eHalf ℓ k - (p : ℤ)) := by positivity
  have hY1 : 2 * m * (sParam p ℓ k : ℤ) * ((p : ℤ) ^ eHalf ℓ k - (p : ℤ)) ≤
      (p : ℤ) ^ eTot ℓ k + (p : ℤ) ^ eHalf ℓ k := by
    calc 2 * m * (sParam p ℓ k : ℤ) * ((p : ℤ) ^ eHalf ℓ k - (p : ℤ))
        ≤ ((p : ℤ) ^ eHalf ℓ k + 1) * (p : ℤ) ^ eHalf ℓ k :=
          mul_le_mul hm_ub (by linarith) (by linarith) (by positivity)
      _ = (p : ℤ) ^ eTot ℓ k + (p : ℤ) ^ eHalf ℓ k := by rw [add_mul, one_mul, hpe2]
  have hr0 : (0 : ℤ) ≤ (p : ℤ) ^ eHalf ℓ k := by positivity
  rw [abs_le]
  constructor <;> linarith

private lemma fStar_zero_delta_ne_zero_head_bounds {p ℓ k : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    0 ≤ (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) ^ eHalf ℓ k - (p : ℤ)) * ((p : ℤ) - 1) ∧
    (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) ^ eHalf ℓ k - (p : ℤ)) * ((p : ℤ) - 1) ≤
      (p : ℤ) ^ eTot ℓ k ∧
    0 ≤ (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ∧
    (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ≤ (p : ℤ) ^ eTot ℓ k := by
  have he : eTot ℓ k = 2 * eHalf ℓ k := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hr : 0 < eHalf ℓ k := eHalf_pos hℓ hℓ2 hk
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.pos
  have hpe1 : (p : ℤ) ^ eTot ℓ k = (p : ℤ) ^ (eTot ℓ k - 1) * (p : ℤ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hpr : (p : ℤ) ≤ (p : ℤ) ^ eHalf ℓ k :=
    (pow_one (p : ℤ)).symm.le.trans (pow_le_pow_right₀ hp1 hr)
  have hpow_pe : (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) ^ eHalf ℓ k - (p : ℤ)) =
      (p : ℤ) ^ (eTot ℓ k - 1) - (p : ℤ) ^ eHalf ℓ k := by
    rw [mul_sub, ← pow_add, show (eHalf ℓ k - 1) + eHalf ℓ k = eTot ℓ k - 1 by omega,
      ← pow_succ, Nat.sub_add_cancel hr]
  have h2_0 : 0 ≤ (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) := by positivity
  have h2_1 : (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ≤ (p : ℤ) ^ eTot ℓ k := by
    rw [hpe1]
    have hnn : (0 : ℤ) ≤ (p : ℤ) ^ (eTot ℓ k - 1) := by positivity
    linarith
  refine ⟨by positivity, ?_, h2_0, h2_1⟩
  rw [hpow_pe]
  have h0 : 0 ≤ (p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) := by positivity
  linarith [show ((p : ℤ) ^ (eTot ℓ k - 1) - (p : ℤ) ^ eHalf ℓ k) * ((p : ℤ) - 1) =
    (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) - (p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) by ring]

private lemma abs_code_A_general {p ℓ k : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) {A : ℤ} (M α β : ℤ)
    (hAeq : A = (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) - M * (p : ℤ) ^ eHalf ℓ k +
      ((p : ℤ) ^ eHalf ℓ k * α - β))
    (hM0 : 0 ≤ M) (hM : M ≤ (p : ℤ) ^ eHalf ℓ k + 1)
    (hα : |α| ≤ 2) (hβ : |β| ≤ (p : ℤ) ^ eHalf ℓ k + 1) :
    |A| ≤ (p : ℤ) ^ eTot ℓ k + 4 * (p : ℤ) ^ eHalf ℓ k + 1 := by
  have hr0 : (0 : ℤ) ≤ (p : ℤ) ^ eHalf ℓ k := by positivity
  have hbase := abs_base_sub_le hp hℓ hℓ2 hk hM0 hM
  have h1 : |(p : ℤ) ^ eHalf ℓ k * α| ≤ 2 * (p : ℤ) ^ eHalf ℓ k := by
    rw [abs_mul, abs_of_nonneg hr0]
    nlinarith
  rw [hAeq]
  exact (abs_add_le _ _).trans ((add_le_add hbase (abs_sub _ _)).trans (by linarith))

/-- Under the standing Section 4 hypotheses, every nonzero parameter pair $(\gamma, \delta) \neq
(0, 0)$ yields strictly fewer zero coordinates than $|D'|$. -/
theorem countCodewordZero2_lt_card {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
    countCodewordZero2 p ℓ k f γ δ < (definingSetD2 p ℓ k (Fq := Fq) f).card := by
  have : CharP Fq p := (Algebra.charP_iff (ZMod p) Fq p).mp inferInstance
  have hp : p.Prime := Fact.out
  have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have hr := eHalf_pos hℓ hℓ2 hk
  have he := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hr0 : (0 : ℤ) ≤ (p : ℤ) ^ eHalf ℓ k := by positivity
  have he0 : (0 : ℤ) ≤ (p : ℤ) ^ eTot ℓ k := by positivity
  have hs_bnd := sParam_mul_le hp hp2 hℓ hℓ2 hpℓ hk hord
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hα : Subgroup.zpowers α = ⊤ := eq_top_iff.mpr fun x _ ↦ hα_gen x
  by_cases hfγ : fStar γ = 0
  · by_cases hδ : δ = 0
    · subst hδ
      have hγ : γ ≠ 0 := fun h0 ↦ hgd (Prod.ext h0 rfl)
      have hN := countCodewordZero2_fStar_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hγ
        hfγ
      have hZ := card_definingSetD2 hp2 hℓ hℓ2 hpℓ hk hord hcard hf
      have hpow : (p : ℤ) ^ (2 * eTot ℓ k - 1) - (p : ℤ) ^ (2 * eTot ℓ k - 2) =
          (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1) := by
        rw [show 2 * eTot ℓ k - 1 = (2 * eTot ℓ k - 2) + 1 by omega, pow_succ]
        ring
      have hpos : (0 : ℤ) < (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1) := by
        exact mul_pos (pow_pos (by omega) _) (by omega)
      omega
    · have hN := countCodewordZero2_fStar_zero_delta_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf
        hfq hfγ hδ
      refine countCodewordZero2_lt_card_of_A_bound hp2 hℓ hℓ2 hpℓ hk hord hcard hf hN ?_
      have hb := fStar_zero_delta_ne_zero_head_bounds hp hℓ hℓ2 hk
      split_ifs
      · exact abs_sub_mul_sParam_sub_p hp hℓ hℓ2 hk hb.1 hb.2.1 (by have := hℓ.two_le; omega)
          (by linarith [hs_bnd.2])
      · exact abs_sub_mul_sParam_sub_p hp hℓ hℓ2 hk hb.2.2.1 hb.2.2.2
          (by have := hℓ.two_le; omega) (by linarith [hs_bnd.2])
      · exact abs_sub_mul_sParam_sub_p hp hℓ hℓ2 hk hb.1 hb.2.1 (by positivity) hs_bnd.1
      · exact abs_sub_mul_sParam_sub_p hp hℓ hℓ2 hk hb.2.2.1 hb.2.2.2 (by positivity) hs_bnd.1
  · by_cases hδ : δ = 0
    · subst hδ
      have hN := countCodewordZero2_fStar_ne_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq
        hfγ
      set A : ℤ :=
        if ℓ % p = 1 ∧ p % 4 = 1 then
          quadraticChar (ZMod p) (fStar γ) * (2 * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ))
        else if ℓ % p ≠ 1 ∧ p % 4 = 1 then
          quadraticChar (ZMod p) (fStar γ) *
            (quadraticChar (ZMod p) (eTot ℓ k : ZMod p) +
              ((ℓ : ℤ) - 1) * quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)) *
            (2 * (expN p ℓ k : ℤ))
        else 0
      have hN' : (countCodewordZero2 p ℓ k f γ 0 : ℤ) =
          (p : ℤ) ^ (2 * eTot ℓ k - 2) + ε * spsDivP p ℓ k * A - 1 := by
        rw [hN]
        dsimp only [A]
        split_ifs <;> ring
      refine countCodewordZero2_lt_card_of_A_bound hp2 hℓ hℓ2 hpℓ hk hord hcard hf hN' ?_
      have h2N : 2 * (ℓ : ℤ) ^ k * (expN p ℓ k : ℤ) = (p : ℤ) ^ eTot ℓ k - 1 := by
        exact_mod_cast (by
          rw [two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord,
            Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, Nat.cast_one] :
          ((2 * ℓ ^ k * expN p ℓ k : ℕ) : ℤ) = (p : ℤ) ^ eTot ℓ k - 1)
      have hN0 : (0 : ℤ) ≤ expN p ℓ k := Int.natCast_nonneg _
      have hℓk : (ℓ : ℤ) ≤ (ℓ : ℤ) ^ k :=
        by exact_mod_cast (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos hk)
      have h2ℓN : 2 * (ℓ : ℤ) * (expN p ℓ k : ℤ) ≤ (p : ℤ) ^ eTot ℓ k := by nlinarith
      have h2ℓ1N : 2 * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ) ≤ (p : ℤ) ^ eTot ℓ k := by nlinarith
      have hq1 := abs_qChar_le_one (p := p) (fStar γ)
      have hq2 := abs_qChar_le_one (p := p) (eTot ℓ k : ZMod p)
      have hq3 := abs_qChar_le_one (p := p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)
      have hℓ_nn : (0 : ℤ) ≤ (ℓ : ℤ) - 1 := by have := hℓ.two_le; omega
      have hA_le : |A| ≤ (p : ℤ) ^ eTot ℓ k := by
        dsimp only [A]
        split_ifs
        · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ))]
          exact (mul_le_mul_of_nonneg_right hq1 (by positivity)).trans (by linarith)
        · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (expN p ℓ k : ℤ))]
          have hsum_q : |quadraticChar (ZMod p) (eTot ℓ k : ZMod p) +
              ((ℓ : ℤ) - 1) * quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)| ≤ ℓ := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg hℓ_nn]
            have hm3 := mul_le_mul_of_nonneg_left hq3 hℓ_nn
            linarith
          have h12 : |quadraticChar (ZMod p) (fStar γ)| *
              |quadraticChar (ZMod p) (eTot ℓ k : ZMod p) +
                ((ℓ : ℤ) - 1) * quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)| ≤ ℓ :=
            (mul_le_mul hq1 hsum_q (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          calc |_| * |_| * (2 * (expN p ℓ k : ℤ)) ≤ (ℓ : ℤ) * (2 * (expN p ℓ k : ℤ)) :=
                mul_le_mul_of_nonneg_right h12 (by positivity)
            _ = 2 * (ℓ : ℤ) * (expN p ℓ k : ℤ) := by ring
            _ ≤ (p : ℤ) ^ eTot ℓ k := h2ℓN
        · rw [abs_zero]
          exact he0
      linarith
    · have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      have hq1 := abs_qChar_le_one (p := p) (fStar γ)
      have hq2 := abs_qChar_le_one (p := p) (eTot ℓ k : ZMod p)
      have hq3 := abs_qChar_le_one (p := p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)
      have hℓ_nn : (0 : ℤ) ≤ (ℓ : ℤ) - 1 := by have := hℓ.two_le; omega
      have hq1_2 := abs_one_add_mul_le_two hq1 (by rw [abs_one])
      simp only [mul_one] at hq1_2
      by_cases hmod : ℓ % p = 1 <;> rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp4 | hp4
      · have hN := countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_one_mod_four_one
          hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf hfq hfγ hδ hmod hp4
        refine countCodewordZero2_lt_card_of_A_bound hp2 hℓ hℓ2 hpℓ hk hord hcard hf hN ?_
        have hrem2 : |2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ) * quadraticChar (ZMod p) (fStar γ)| ≤
            (p : ℤ) ^ eHalf ℓ k + 1 := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          calc 2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ) * |quadraticChar (ZMod p) (fStar γ)|
              ≤ 2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ) * 1 :=
                mul_le_mul_of_nonneg_left hq1 (by positivity)
            _ ≤ (p : ℤ) ^ eHalf ℓ k + 1 := by linarith [hs_bnd.2]
        split_ifs
        · exact abs_code_A_general hp hℓ hℓ2 hk (2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ))
            (1 + quadraticChar (ZMod p) (fStar γ))
            (2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ) * quadraticChar (ZMod p) (fStar γ))
            (by ring) (by positivity) (by linarith [hs_bnd.2]) hq1_2.1 hrem2
        · exact abs_code_A_general hp hℓ hℓ2 hk (2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ)) 0
            (2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ) * quadraticChar (ZMod p) (fStar γ))
            (by ring) (by positivity) (by linarith [hs_bnd.2]) (by norm_num) hrem2
      · have hN := countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_one_mod_four_three
          hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf hfq hfγ hδ hmod hp4
        refine countCodewordZero2_lt_card_of_A_bound hp2 hℓ hℓ2 hpℓ hk hord hcard hf hN ?_
        split_ifs
        · exact abs_code_A_general hp hℓ hℓ2 hk (2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ))
            (1 + quadraticChar (ZMod p) (fStar γ)) 0 (by ring) (by positivity)
            (by linarith [hs_bnd.2]) hq1_2.1 (by rw [abs_zero]; positivity)
        · exact abs_code_A_general hp hℓ hℓ2 hk (2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ))
            (1 - quadraticChar (ZMod p) (fStar γ)) 0 (by ring) (by positivity)
            (by linarith [hs_bnd.2]) hq1_2.2 (by rw [abs_zero]; positivity)
        · exact abs_code_A_general hp hℓ hℓ2 hk (2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ)) 0 0
            (by ring) (by positivity) (by linarith [hs_bnd.2]) (by norm_num)
            (by rw [abs_zero]; positivity)
      · have hN := countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_ne_one_mod_four_one
          hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf hfq hfγ hδ hmod hp4
        refine countCodewordZero2_lt_card_of_A_bound hp2 hℓ hℓ2 hpℓ hk hord hcard hf hN ?_
        have hrem_tail : |2 * (sParam p ℓ k : ℤ) * (quadraticChar (ZMod p) (fStar γ) *
            (quadraticChar (ZMod p) (eTot ℓ k : ZMod p) +
              ((ℓ : ℤ) - 1) * quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)))| ≤
            (p : ℤ) ^ eHalf ℓ k + 1 := by
          have hsum_q : |quadraticChar (ZMod p) (eTot ℓ k : ZMod p) +
              ((ℓ : ℤ) - 1) * quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)| ≤ ℓ := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg hℓ_nn]
            have hm3 := mul_le_mul_of_nonneg_left hq3 hℓ_nn
            linarith
          have h12 : |quadraticChar (ZMod p) (fStar γ)| *
              |quadraticChar (ZMod p) (eTot ℓ k : ZMod p) +
                ((ℓ : ℤ) - 1) * quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)| ≤ ℓ :=
            (mul_le_mul hq1 hsum_q (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (sParam p ℓ k : ℤ)), abs_mul]
          calc 2 * (sParam p ℓ k : ℤ) * (|_| * |_|) ≤ 2 * (sParam p ℓ k : ℤ) * ℓ :=
                mul_le_mul_of_nonneg_left h12 (by positivity)
            _ = 2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) := by ring
            _ ≤ (p : ℤ) ^ eHalf ℓ k + 1 := hs_bnd.1
        split_ifs
        · exact abs_code_A_general hp hℓ hℓ2 hk (2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ))
            (1 + quadraticChar (ZMod p) (fStar γ) * quadraticChar (ZMod p) (eTot ℓ k : ZMod p))
            (2 * (sParam p ℓ k : ℤ) * (quadraticChar (ZMod p) (fStar γ) *
              (quadraticChar (ZMod p) (eTot ℓ k : ZMod p) +
                ((ℓ : ℤ) - 1) * quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p))))
            (by ring) (by positivity) hs_bnd.1 (abs_one_add_mul_le_two hq1 hq2).1 hrem_tail
        · exact abs_code_A_general hp hℓ hℓ2 hk (2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ))
            (1 + quadraticChar (ZMod p) (fStar γ) *
              quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p))
            (2 * (sParam p ℓ k : ℤ) * (quadraticChar (ZMod p) (fStar γ) *
              (quadraticChar (ZMod p) (eTot ℓ k : ZMod p) +
                ((ℓ : ℤ) - 1) * quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p))))
            (by ring) (by positivity) hs_bnd.1 (abs_one_add_mul_le_two hq1 hq3).1 hrem_tail
        · exact abs_code_A_general hp hℓ hℓ2 hk (2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ)) 0
            (2 * (sParam p ℓ k : ℤ) * (quadraticChar (ZMod p) (fStar γ) *
              (quadraticChar (ZMod p) (eTot ℓ k : ZMod p) +
                ((ℓ : ℤ) - 1) * quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p))))
            (by ring) (by positivity) hs_bnd.1 (by norm_num) hrem_tail
      · have hN := countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_ne_one_mod_four_three
          hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf hfq hfγ hδ hmod hp4
        refine countCodewordZero2_lt_card_of_A_bound hp2 hℓ hℓ2 hpℓ hk hord hcard hf hN ?_
        have hσs : |((-1 : ℤ) ^ sParam p ℓ k)| = 1 := by
          rcases Nat.even_or_odd (sParam p ℓ k) with hs | hs
          · rw [hs.neg_one_pow, abs_one]
          · rw [hs.neg_one_pow, abs_neg, abs_one]
        have hσq : |(-1 : ℤ) ^ sParam p ℓ k * quadraticChar (ZMod p) (fStar γ)| ≤ 1 := by
          rw [abs_mul, hσs, one_mul]; exact hq1
        have hq2' := abs_one_add_mul_le_two hσq hq2
        have hq3' := abs_one_add_mul_le_two hσq hq3
        rw [mul_assoc ((-1 : ℤ) ^ sParam p ℓ k)] at hN ⊢
        split_ifs
        · exact abs_code_A_general hp hℓ hℓ2 hk (2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ))
            (1 - (-1 : ℤ) ^ sParam p ℓ k * quadraticChar (ZMod p) (fStar γ) *
              quadraticChar (ZMod p) (eTot ℓ k : ZMod p))
            0 (by ring) (by positivity) hs_bnd.1 (by simpa [mul_assoc] using hq2'.2)
            (by rw [abs_zero]; positivity)
        · exact abs_code_A_general hp hℓ hℓ2 hk (2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ))
            (1 + (-1 : ℤ) ^ sParam p ℓ k * quadraticChar (ZMod p) (fStar γ) *
              quadraticChar (ZMod p) (eTot ℓ k : ZMod p))
            0 (by ring) (by positivity) hs_bnd.1 (by simpa [mul_assoc] using hq2'.1)
            (by rw [abs_zero]; positivity)
        · exact abs_code_A_general hp hℓ hℓ2 hk (2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ))
            (1 + (-1 : ℤ) ^ sParam p ℓ k * quadraticChar (ZMod p) (fStar γ) *
              quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p))
            0 (by ring) (by positivity) hs_bnd.1 (by simpa [mul_assoc] using hq3'.1)
            (by rw [abs_zero]; positivity)
        · exact abs_code_A_general hp hℓ hℓ2 hk (2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ))
            (1 - (-1 : ℤ) ^ sParam p ℓ k * quadraticChar (ZMod p) (fStar γ) *
              quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p))
            0 (by ring) (by positivity) hs_bnd.1 (by simpa [mul_assoc] using hq3'.2)
            (by rw [abs_zero]; positivity)
        · exact abs_code_A_general hp hℓ hℓ2 hk (2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ)) 0 0
            (by ring) (by positivity) hs_bnd.1 (by norm_num) (by rw [abs_zero]; positivity)

/-- Positive Hamming weight of `tracePairMap p (definingSetD2 p ℓ k f) (γ, δ)` for all
$(\gamma, \delta) \neq (0, 0)$. -/
theorem hammingNorm_tracePairMap_definingSetD2_pos {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
    0 < hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) (γ, δ)) := by
  rw [hammingNorm_tracePairMap_eq_card_sub, ← countCodewordZero2_def]
  exact Nat.sub_pos_of_lt
    (countCodewordZero2_lt_card hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hgd)

/-- Kernel triviality of `tracePairMap p (definingSetD2 p ℓ k f)`: every nonzero
$(\gamma, \delta)$ maps to a nonzero codeword. -/
theorem tracePairMap_definingSetD2_ne_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
    tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) (γ, δ) ≠ 0 :=
  hammingNorm_pos_iff.mp
    (hammingNorm_tracePairMap_definingSetD2_pos hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hgd)

/-- Dimension of $\mathcal{C}_{D'}$ over $\mathbb{F}_p$:
$\dim_{\mathbb{F}_p}(\mathcal{C}_{D'}) = 2e$. -/
theorem finrank_tracePairCode_definingSetD2 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar) :
    Module.finrank (ZMod p) (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f)) =
      2 * eTot ℓ k :=
  finrank_tracePairCode_eq hcard (definingSetD2 p ℓ k (Fq := Fq) f) fun _ _ hgd ↦
    tracePairMap_definingSetD2_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hgd

end KernelAndDimension

/-! ### 3. Dual Value and Quadratic-Character Fiber Cardinalities -/

section DualFibers

/-- Number of $\gamma \in \mathbb{F}_q$ with $f^*(\gamma) = 0$ (`LX3(1)`). -/
theorem card_filter_fStar_eq_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsRF p f fStar ε) :
    ((Finset.univ.filter fun γ : Fq ↦ fStar γ = 0).card : ℤ) =
      (p : ℤ) ^ (eTot ℓ k - 1) + ε * ((p : ℤ) - 1) * spsDivP p ℓ k := by
  simpa using card_dual_eq_int_of_isRF_eTot hp2 hℓ hℓ2 hk hcard hf 0

/-- Number of $\gamma \in \mathbb{F}_q^*$ with $f^*(\gamma) = 0$. -/
theorem card_filter_fStar_eq_zero_ne_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {f fStar : Fq → ZMod p}
    {ε : ℤ} (hf : IsRF p f fStar ε) :
    ((Finset.univ.filter fun γ : Fq ↦ γ ≠ 0 ∧ fStar γ = 0).card : ℤ) =
      (p : ℤ) ^ (eTot ℓ k - 1) + ε * ((p : ℤ) - 1) * spsDivP p ℓ k - 1 := by
  have h0 : fStar 0 = 0 := fStar_zero_eq_zero hp2 hf
  have hsplit : (Finset.univ.filter fun γ : Fq ↦ γ ≠ 0 ∧ fStar γ = 0) =
      (Finset.univ.filter fun γ : Fq ↦ fStar γ = 0).erase 0 := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  have hmem : (0 : Fq) ∈ Finset.univ.filter fun γ : Fq ↦ fStar γ = 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩
  rw [hsplit, Finset.card_erase_of_mem hmem, Nat.cast_sub (Finset.card_pos.mpr ⟨0, hmem⟩),
    Nat.cast_one, card_filter_fStar_eq_zero hp2 hℓ hℓ2 hk hcard hf]

private lemma card_zmod_quadraticChar_pair {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    #{z : ZMod p | z ≠ 0 ∧ quadraticChar (ZMod p) z = 1} = (p - 1) / 2 ∧
    #{z : ZMod p | z ≠ 0 ∧ quadraticChar (ZMod p) z = -1} = (p - 1) / 2 := by
  let S1 : Finset (ZMod p) := Finset.univ.filter fun z ↦ z ≠ 0 ∧ quadraticChar (ZMod p) z = 1
  let S2 : Finset (ZMod p) := Finset.univ.filter fun z ↦ z ≠ 0 ∧ quadraticChar (ZMod p) z = -1
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    have h1' := (Finset.mem_filter.mp h1).2.2
    have h2' := (Finset.mem_filter.mp h2).2.2
    omega
  have hunion : S1 ∪ S2 = Finset.univ.erase (0 : ZMod p) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      S1, S2]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact ⟨hz, trivial⟩
    · rintro ⟨hz, _⟩
      rcases quadraticChar_dichotomy hz with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
  have hsum_cards : S1.card + S2.card = p - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card]
  have hchar_sum : ∑ z ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) z = 0 := by
    have htot := quadraticChar_sum_zero (by simpa [ZMod.ringChar_zmod_n] using hp2 :
      ringChar (ZMod p) ≠ 2)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), quadraticChar_zero, zero_add]
      at htot
    exact htot
  have hsum_val : (S1.card : ℤ) - (S2.card : ℤ) = 0 := by
    rw [← hunion, Finset.sum_union hdisj] at hchar_sum
    have hs1 : ∑ z ∈ S1, quadraticChar (ZMod p) z = (S1.card : ℤ) := by
      rw [Finset.sum_congr rfl fun z hz ↦ (Finset.mem_filter.mp hz).2.2, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    have hs2 : ∑ z ∈ S2, quadraticChar (ZMod p) z = -(S2.card : ℤ) := by
      rw [Finset.sum_congr rfl fun z hz ↦ (Finset.mem_filter.mp hz).2.2, Finset.sum_const,
        nsmul_eq_mul, mul_neg_one]
    rw [hs1, hs2] at hchar_sum
    linarith
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have h12 : S1.card = S2.card := by exact_mod_cast (by linarith : (S1.card : ℤ) = (S2.card : ℤ))
  have h1 : S1.card = (p - 1) / 2 := by omega
  have h2 : S2.card = (p - 1) / 2 := by omega
  exact ⟨h1, h2⟩

/-- Number of quadratic residues in $\mathbb{F}_p^*$: $(p - 1)/2$. -/
theorem card_zmod_quadraticChar_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    #{z : ZMod p | z ≠ 0 ∧ quadraticChar (ZMod p) z = 1} = (p - 1) / 2 :=
  (card_zmod_quadraticChar_pair hp2).1

/-- Number of quadratic non-residues in $\mathbb{F}_p^*$: $(p - 1)/2$. -/
theorem card_zmod_quadraticChar_eq_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    #{z : ZMod p | z ≠ 0 ∧ quadraticChar (ZMod p) z = -1} = (p - 1) / 2 :=
  (card_zmod_quadraticChar_pair hp2).2

private lemma card_filter_fStar_mem_zmod {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsRF p f fStar ε) {S : Finset (ZMod p)} (hS : (0 : ZMod p) ∉ S) :
    ((Finset.univ.filter fun γ : Fq ↦ fStar γ ∈ S).card : ℤ) =
      (S.card : ℤ) * ((p : ℤ) ^ (eTot ℓ k - 1) - ε * spsDivP p ℓ k) := by
  have hfib : (Finset.univ.filter fun γ : Fq ↦ fStar γ ∈ S).card =
      ∑ lam ∈ S, #{γ : Fq | fStar γ = lam} := by
    have hmap : Set.MapsTo fStar ↑(Finset.univ.filter fun γ : Fq ↦ fStar γ ∈ S) ↑S :=
      fun γ hγ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hγ)).2
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun lam hlam ↦ ?_
    congr 1
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hlam, h⟩⟩
  rw [hfib, Nat.cast_sum]
  have hconst : ∀ lam ∈ S, ((#{γ : Fq | fStar γ = lam} : ℕ) : ℤ) =
      (p : ℤ) ^ (eTot ℓ k - 1) - ε * spsDivP p ℓ k := fun lam hlam ↦ by
    have hne : lam ≠ 0 := fun h0 ↦ hS (h0 ▸ hlam)
    rw [card_dual_eq_int_of_isRF_eTot hp2 hℓ hℓ2 hk hcard hf lam, ite_eq_right hne]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- Number of $\gamma \in \mathbb{F}_q$ with $f^*(\gamma) \neq 0$ and
$\eta_1(f^*(\gamma)) = 1$. -/
theorem card_filter_fStar_quadraticChar_eq_one {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {f fStar : Fq → ZMod p}
    {ε : ℤ} (hf : IsRF p f fStar ε) :
    ((Finset.univ.filter fun γ : Fq ↦
        fStar γ ≠ 0 ∧ quadraticChar (ZMod p) (fStar γ) = 1).card : ℤ) =
      (((p - 1) / 2 : ℕ) : ℤ) * ((p : ℤ) ^ (eTot ℓ k - 1) - ε * spsDivP p ℓ k) := by
  let S : Finset (ZMod p) := Finset.univ.filter fun z ↦ z ≠ 0 ∧ quadraticChar (ZMod p) z = 1
  have hS0 : (0 : ZMod p) ∉ S := by simp [S]
  have hfilt : (Finset.univ.filter fun γ : Fq ↦
      fStar γ ≠ 0 ∧ quadraticChar (ZMod p) (fStar γ) = 1) =
      Finset.univ.filter fun γ : Fq ↦ fStar γ ∈ S := by
    ext γ; simp [S]
  rw [hfilt, card_filter_fStar_mem_zmod hp2 hℓ hℓ2 hk hcard hf hS0,
    card_zmod_quadraticChar_eq_one hp2]

/-- Number of $\gamma \in \mathbb{F}_q$ with $f^*(\gamma) \neq 0$ and
$\eta_1(f^*(\gamma)) = -1$. -/
theorem card_filter_fStar_quadraticChar_eq_neg_one {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {f fStar : Fq → ZMod p}
    {ε : ℤ} (hf : IsRF p f fStar ε) :
    ((Finset.univ.filter fun γ : Fq ↦
        fStar γ ≠ 0 ∧ quadraticChar (ZMod p) (fStar γ) = -1).card : ℤ) =
      (((p - 1) / 2 : ℕ) : ℤ) * ((p : ℤ) ^ (eTot ℓ k - 1) - ε * spsDivP p ℓ k) := by
  let S : Finset (ZMod p) := Finset.univ.filter fun z ↦ z ≠ 0 ∧ quadraticChar (ZMod p) z = -1
  have hS0 : (0 : ZMod p) ∉ S := by simp [S]
  have hfilt : (Finset.univ.filter fun γ : Fq ↦
      fStar γ ≠ 0 ∧ quadraticChar (ZMod p) (fStar γ) = -1) =
      Finset.univ.filter fun γ : Fq ↦ fStar γ ∈ S := by
    ext γ; simp [S]
  rw [hfilt, card_filter_fStar_mem_zmod hp2 hℓ hℓ2 hk hcard hf hS0,
    card_zmod_quadraticChar_eq_neg_one hp2]

/-- Total number of $\gamma \in \mathbb{F}_q$ with $f^*(\gamma) \neq 0$. -/
theorem card_filter_fStar_ne_zero {p ℓ k : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsRF p f fStar ε) :
    ((Finset.univ.filter fun γ : Fq ↦ fStar γ ≠ 0).card : ℤ) =
      ((p : ℤ) - 1) * ((p : ℤ) ^ (eTot ℓ k - 1) - ε * spsDivP p ℓ k) := by
  let S : Finset (ZMod p) := Finset.univ.erase 0
  have hS0 : (0 : ZMod p) ∉ S := Finset.notMem_erase 0 _
  have hfilt : (Finset.univ.filter fun γ : Fq ↦ fStar γ ≠ 0) =
      Finset.univ.filter fun γ : Fq ↦ fStar γ ∈ S := by
    ext γ; simp [S]
  rw [hfilt, card_filter_fStar_mem_zmod hp2 hℓ hℓ2 hk hcard hf hS0]
  simp only [S, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ,
    ZMod.card, Nat.cast_sub hp.out.pos, Nat.cast_one]

end DualFibers

/-! ### 4. Reusable Product-Fiber and Weight-Distribution Helpers -/

section WeightHelpers

/-- Cardinality of a product-type predicate filter splits as the product of the factor fiber
cardinalities. -/
theorem card_prod_filter_eq {α β : Type*} [Fintype α] [Fintype β] (P : α → Prop)
    (Q : β → Prop) [DecidablePred P] [DecidablePred Q] :
    #{gd : α × β | P gd.1 ∧ Q gd.2} = #{g : α | P g} * #{d : β | Q d} := by
  rw [← Finset.card_product]
  congr 1
  ext gd
  simp [Finset.mem_product, Finset.mem_filter]

/-- Convert a pointwise `weightDistribution` sum formula into the closed-form one-variable
`Set.weightPolynomial`. -/
theorem weightPolynomial_of_weightDistribution {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    (C : Set (ι → R)) {κ : Type*} (I : Finset κ) (wFun : κ → ℕ) (fFun : κ → ℕ)
    (hw : ∀ w : ℕ, C.weightDistribution w =
      (if w = 0 then 1 else 0) + ∑ i ∈ I, (if w = wFun i then fFun i else 0)) :
    C.weightPolynomial = 1 + ∑ i ∈ I, (fFun i : ℕ) • Polynomial.X ^ wFun i := by
  have hle : ∀ i ∈ I, fFun i ≠ 0 → wFun i ≤ Fintype.card ι := by
    intro i hi hfi
    by_contra! hgt
    have h0 := Set.weightDistribution_eq_zero_of_card_lt (C := C) hgt
    rw [hw (wFun i)] at h0
    have hsum : fFun i ≤ ∑ j ∈ I, (if wFun i = wFun j then fFun j else 0) :=
      Finset.single_le_sum (fun j _ ↦ by split_ifs <;> omega) hi |>.trans' (by simp)
    omega
  rw [Set.weightPolynomial_def]
  simp_rw [hw, Nat.cast_add, Nat.cast_sum, map_add, map_sum]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.range (Fintype.card ι + 1)) (t := I)]
  congr 1
  · have h0 : ∑ w ∈ Finset.range (Fintype.card ι + 1),
        Polynomial.monomial w ((if w = 0 then (1 : ℕ) else 0 : ℕ) : ℤ) =
        Polynomial.monomial 0 (1 : ℤ) := by
      refine Finset.sum_eq_single 0 (fun w _ hw0 ↦ by simp [hw0])
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h) |>.trans ?_
      simp
    rw [h0, Polynomial.monomial_zero_left, map_one]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hfi : fFun i = 0
    · simp [hfi]
    · have hw_mem : wFun i ∈ Finset.range (Fintype.card ι + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i hi hfi))
      rw [Finset.sum_eq_single (wFun i) (fun w _ hne ↦ by simp [hne])
        (fun h ↦ absurd hw_mem h)]
      simp [← Polynomial.C_mul_X_pow_eq_monomial, nsmul_eq_mul]

/-- Convert a closed-form `Set.weightPolynomial` into the closed-form homogeneous
`Set.weightEnumerator`. -/
theorem weightEnumerator_of_weightPolynomial {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    (C : Set (ι → R)) {κ : Type*} (I : Finset κ) (wFun : κ → ℕ) (fFun : κ → ℕ)
    (hpoly : C.weightPolynomial = 1 + ∑ i ∈ I, (fFun i : ℕ) • Polynomial.X ^ wFun i) :
    C.weightEnumerator = MvPolynomial.X 0 ^ Fintype.card ι +
      ∑ i ∈ I, (fFun i : ℕ) •
        (MvPolynomial.X 0 ^ (Fintype.card ι - wFun i) * MvPolynomial.X 1 ^ wFun i) := by
  have hw : ∀ w : ℕ, C.weightDistribution w =
      (if w = 0 then 1 else 0) + ∑ i ∈ I, (if w = wFun i then fFun i else 0) := fun w ↦ by
    have hcoeff := congrArg (fun P : Polynomial ℤ ↦ P.coeff w) hpoly
    rw [Set.coeff_weightPolynomial, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      Polynomial.coeff_one] at hcoeff
    simp_rw [nsmul_eq_mul, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow] at hcoeff
    exact_mod_cast (by
      simpa [mul_ite, mul_one, mul_zero, ← ite_and, eq_comm] using hcoeff :
      ((C.weightDistribution w : ℕ) : ℤ) =
        (((if w = 0 then 1 else 0) + ∑ i ∈ I, (if w = wFun i then fFun i else 0) : ℕ) : ℤ))
  have hle : ∀ i ∈ I, fFun i ≠ 0 → wFun i ≤ Fintype.card ι := by
    intro i hi hfi
    by_contra! hgt
    have h0 := Set.weightDistribution_eq_zero_of_card_lt (C := C) hgt
    rw [hw (wFun i)] at h0
    have hsum : fFun i ≤ ∑ j ∈ I, (if wFun i = wFun j then fFun j else 0) :=
      Finset.single_le_sum (fun j _ ↦ by split_ifs <;> omega) hi |>.trans' (by simp)
    omega
  have hterm : ∀ w : ℕ,
      (MvPolynomial.C (C.weightDistribution w : ℤ) : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 0 ^ (Fintype.card ι - w) * MvPolynomial.X 1 ^ w =
        (if w = 0 then MvPolynomial.X 0 ^ Fintype.card ι else 0) +
          ∑ i ∈ I, if w = wFun i then
            (fFun i : ℕ) •
              (MvPolynomial.X 0 ^ (Fintype.card ι - wFun i) * MvPolynomial.X 1 ^ wFun i)
          else 0 := fun w ↦ by
    rw [hw w, Nat.cast_add, Nat.cast_sum, map_add, map_sum, add_mul, add_mul, Finset.sum_mul,
      Finset.sum_mul]
    congr 1
    · by_cases hw0 : w = 0 <;> simp [hw0]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hwi : w = wFun i
      · subst hwi; simp [mul_assoc, nsmul_eq_mul, map_natCast]
      · simp [hwi]
  rw [Set.weightEnumerator_def]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.range (Fintype.card ι + 1)) (t := I)]
  congr 1
  · exact (Finset.sum_ite_eq' (Finset.range (Fintype.card ι + 1)) 0 _).trans (by simp)
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hfi : fFun i = 0
    · simp [hfi]
    · have hw_mem : wFun i ∈ Finset.range (Fintype.card ι + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i hi hfi))
      exact (Finset.sum_ite_eq' (Finset.range (Fintype.card ι + 1)) (wFun i) _).trans
        (by simp [hw_mem])

/-- Count the number of distinct nonzero weights occurring with positive frequency in `C`
over `{1, ..., n}`. -/
theorem card_nonzero_weights_of_distinct {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    (C : Set (ι → R)) (n : ℕ) {κ : Type*} (I : Finset κ) (wFun : κ → ℕ) (fFun : κ → ℕ)
    (hw : ∀ w : ℕ, C.weightDistribution w =
      (if w = 0 then 1 else 0) + ∑ i ∈ I, (if w = wFun i then fFun i else 0))
    (hw_pos : ∀ i ∈ I, 0 < wFun i) (hw_le : ∀ i ∈ I, wFun i ≤ n)
    (hf_pos : ∀ i ∈ I, 0 < fFun i) (hinj : ∀ i ∈ I, ∀ j ∈ I, wFun i = wFun j → i = j) :
    #{w ∈ Finset.Icc 1 n | C.weightDistribution w ≠ 0} = I.card := by
  have hfilt : (Finset.Icc 1 n).filter (fun w ↦ C.weightDistribution w ≠ 0) = I.image wFun := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hw1, _⟩, hne⟩
      rw [hw w, ite_eq_right (by omega), zero_add] at hne
      obtain ⟨i, hi, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have heq : w = wFun i := by by_contra h'; simp [h'] at hsum
      exact ⟨i, hi, heq.symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨hw_pos i hi, hw_le i hi⟩, ?_⟩
      rw [hw (wFun i)]
      have hge : fFun i ≤ ∑ j ∈ I, (if wFun i = wFun j then fFun j else 0) :=
        Finset.single_le_sum (fun j _ ↦ by split_ifs <;> omega) hi |>.trans' (by simp)
      have hfi := hf_pos i hi
      omega
  rw [hfilt, Finset.card_image_of_injOn hinj]

/-- Upper bound on the number of distinct nonzero weights in `C` over `{1, ..., n}` when its
weight distribution is supported on at most `I.image wFun`. -/
theorem card_nonzero_weights_le {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    (C : Set (ι → R)) (n : ℕ) {κ : Type*} (I : Finset κ) (wFun : κ → ℕ) (fFun : κ → ℕ)
    (hw : ∀ w : ℕ, C.weightDistribution w =
      (if w = 0 then 1 else 0) + ∑ i ∈ I, (if w = wFun i then fFun i else 0)) :
    #{w ∈ Finset.Icc 1 n | C.weightDistribution w ≠ 0} ≤ I.card := by
  have hsub : (Finset.Icc 1 n).filter (fun w ↦ C.weightDistribution w ≠ 0) ⊆ I.image wFun := by
    intro w hwmem
    rw [Finset.mem_filter, Finset.mem_Icc] at hwmem
    rcases hwmem with ⟨⟨hw1, _⟩, hne⟩
    rw [hw w, ite_eq_right (by omega), zero_add] at hne
    obtain ⟨i, hi, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have heq : w = wFun i := by by_contra h'; simp [h'] at hsum
    exact Finset.mem_image.mpr ⟨i, hi, heq.symm⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end WeightHelpers

end Papers.arxiv_2510_25578
