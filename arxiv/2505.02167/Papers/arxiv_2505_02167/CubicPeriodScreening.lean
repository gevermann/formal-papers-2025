

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Laurent, Paul Underwood, "A Cubic
   Composite Test", arXiv:2505.02167v1, https://arxiv.org/abs/2505.02167v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.GaussianPeriod
public import Papers.arxiv_2505_02167.DiscriminantAndRoots
public import Papers.arxiv_2505_02167.ModCubicRing
public import TauCeti.NumberTheory.NumberField.Index.Basic

import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Papers.arxiv_2505_02167.CubicReinforcement
import TauCeti.NumberTheory.JacobiSum.Cubic
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Quadratic
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind
import TauCeti.NumberTheory.NumberField.Index.Exponent
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Cubic Gaussian Period Screening (`arXiv:2505.02167`, Section 6)

Unconditional formalization under standard Lean axioms of the Section 6 cubic screening
implication of Pierre Laurent and Paul Underwood, *A Cubic Composite Test*
(`main.tex`, `arXiv:2505.02167`):

1. **Uniqueness of $4p = L^2 + 27 M^2$**: `int_norm_four_mul_prime_unique` establishes uniqueness
   of `L` and `M ^ 2` for any prime `p` with `L % 3 = 1`.
2. **Gauss's cubic period equation**: `gaussianPeriod_three_cubic_eq` proves via cubic Gauss and
   Jacobi sums in `CyclotomicField (3 * p) ℚ` and `CyclotomicField 3 ℚ` that for prime
   `p % 3 = 1`, the degree-`3` Gaussian period `η₀` satisfies
   `(3 * η₀ + 1) ^ 3 - 3 * p * (3 * η₀ + 1) - p * L = 0` for `4 * p = L ^ 2 + 27 * M ^ 2`
   with `L % 3 = 1`.
3. **Explicit isomorphism with `ZMod.gaussianPeriodField`**: `gaussianPeriodCubicRoot`,
   `aeval_gaussianPeriodCubicRoot_eq_zero`, `isIntegral_gaussianPeriodCubicRoot`,
   `adjoin_gaussianPeriodCubicRoot_eq_top`, and
   `exists_integralPrimitiveElement_gaussianPeriodField` identify `depressedCubic (paramA k)`
   with the minimal polynomial of an integral primitive element of
   `ZMod.gaussianPeriodField ζ a 3 m` when `a = (paramA k).natAbs` is prime.
4. **Kummer–Dedekind and Section 6 screening theorems**: combining the conductor-exponent bound
   `not_dvd_exponent_of_not_dvd_discr_minpoly`, `ncard_primesOver_eq_card_monicFactorsMod`, and
   `ZMod.ncard_primesOver_gaussianPeriodField_iff_pow_eq_one` yields the unconditional implication
   `screening_pow_modEq_one_of_modX_pow_sub_one_eq_one` for all prime `a = (paramA k).natAbs` and
   all prime `n`, the exact equivalence `modX_pow_sub_one_eq_one_iff_pow_modEq_one` under
   `Int.gcd (paramA k * (2 * k - 1)) n = 1`, the screening-to-reinforcement bridge
   `reinforcement_of_not_pow_modEq_one`, and concrete screening/sharpness witnesses.

## Main declarations

* `CubicCompositeTest.int_norm_four_mul_prime_unique`: uniqueness of `4 * p = L ^ 2 + 27 * M ^ 2`
  with `L % 3 = 1` for prime `p`.
* `CubicCompositeTest.gaussianPeriod_three_cubic_eq`: Gauss's cubic period equation for `η₀`
  in a `p`-th cyclotomic extension with `p % 3 = 1`.
* `CubicCompositeTest.gaussianPeriodCubicRoot`,
  `CubicCompositeTest.gaussianPeriodCubicRoot_def`,
  `CubicCompositeTest.aeval_gaussianPeriodCubicRoot_eq_zero`,
  `CubicCompositeTest.isIntegral_gaussianPeriodCubicRoot`,
  `CubicCompositeTest.adjoin_gaussianPeriodCubicRoot_eq_top`,
  `CubicCompositeTest.exists_integralPrimitiveElement_gaussianPeriodField`: explicit algebraic
  integer generator of `ZMod.gaussianPeriodField ζ a 3 m` with minimal polynomial
  `depressedCubic (paramA k)`.
* `CubicCompositeTest.screening_pow_modEq_one_of_modX_pow_sub_one_eq_one`: unconditional Section 6
  implication `modX n (depressedCubic (paramA k)) ^ (n - 1) = 1 → n ^ ((a - 1) / 3) ≡ 1 [MOD a]`
  for prime `a = (paramA k).natAbs` and prime `n`.
* `CubicCompositeTest.modX_pow_sub_one_eq_one_iff_pow_modEq_one`: exact equivalence when
  `Int.gcd (paramA k * (2 * k - 1)) n = 1`.
* `CubicCompositeTest.reinforcement_of_not_pow_modEq_one`: screening pass
  `¬ (n ^ ((a - 1) / 3) ≡ 1 [MOD a])` yields `B ≠ 1` and the Section 5 reinforcement identity.
* `CubicCompositeTest.witness_screening_13_0`,
  `CubicCompositeTest.witness_screening_converse_fails_5_3`,
  `CubicCompositeTest.witness_screening_rejects_11_0`: concrete witnesses and converse sharpness.

## Source correspondence

From `main.tex` (`arXiv:2505.02167`), Section 6
(*Accelerating the search for a suitable B*, lines 121–136):
`CubicCompositeTest.screening_pow_modEq_one_of_modX_pow_sub_one_eq_one`,
`CubicCompositeTest.modX_pow_sub_one_eq_one_iff_pow_modEq_one`,
`CubicCompositeTest.reinforcement_of_not_pow_modEq_one`,
`CubicCompositeTest.witness_screening_13_0`,
`CubicCompositeTest.witness_screening_converse_fails_5_3`,
`CubicCompositeTest.witness_screening_rejects_11_0`.

## Formalization notes

* Formalization note on Section 6 (lines 125–127): the source remarks that "more often than not"
  for prime `a` and prime `n`, `B ≡ 1 (mod n, x ^ 3 - a x - a)` implies
  `n ^ ((a - 1) / 3) ≡ 1 (mod a)` with no known counterexample. By identifying the splitting
  behavior of `x ^ 3 - a x - a` with the cubic Gaussian period subfield of `ℚ(ζ_a)`, this
  implication holds unconditionally for all primes `a = 7 + k(k - 1)` and all primes `n`.
-/

@[expose] public section

open scoped NumberField
open Polynomial

namespace Papers.arxiv_2505_02167

/-! ### 1. Uniqueness of `4 * p = L ^ 2 + 27 * M ^ 2` -/

section NormUniqueness

private lemma eq_zero_of_four_mul_prime_norm_dvd {p L₁ M₁ L₂ M₂ s : ℤ} (hp : 0 < p)
    (hs : s ^ 2 = 1) (h₁ : 4 * p = L₁ ^ 2 + 27 * M₁ ^ 2)
    (h₂ : 4 * p = L₂ ^ 2 + 27 * M₂ ^ 2) (hdvd : p ∣ L₁ * M₂ + s * (L₂ * M₁)) :
    L₁ * M₂ + s * (L₂ * M₁) = 0 := by
  obtain ⟨d, hd⟩ := hdvd
  have hid :
      (L₁ * L₂ - 27 * s * M₁ * M₂) ^ 2 + 27 * (L₁ * M₂ + s * (L₂ * M₁)) ^ 2 =
        16 * p ^ 2 := by
    calc
      (L₁ * L₂ - 27 * s * M₁ * M₂) ^ 2 + 27 * (L₁ * M₂ + s * (L₂ * M₁)) ^ 2
          = L₁ ^ 2 * L₂ ^ 2 + 27 * L₁ ^ 2 * M₂ ^ 2 + 27 * s ^ 2 * M₁ ^ 2 * L₂ ^ 2 +
              729 * s ^ 2 * M₁ ^ 2 * M₂ ^ 2 := by ring
      _ = L₁ ^ 2 * L₂ ^ 2 + 27 * L₁ ^ 2 * M₂ ^ 2 + 27 * 1 * M₁ ^ 2 * L₂ ^ 2 +
            729 * 1 * M₁ ^ 2 * M₂ ^ 2 := by rw [hs]
      _ = (L₁ ^ 2 + 27 * M₁ ^ 2) * (L₂ ^ 2 + 27 * M₂ ^ 2) := by ring
      _ = (4 * p) * (4 * p) := by rw [← h₁, ← h₂]
      _ = 16 * p ^ 2 := by ring
  rw [hd] at hid
  have hle : 27 * (p * d) ^ 2 ≤ 16 * p ^ 2 := by
    nlinarith [sq_nonneg (L₁ * L₂ - 27 * s * M₁ * M₂)]
  have hle' : 27 * d ^ 2 ≤ 16 := by
    have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp
    nlinarith
  have hd0 : d = 0 := by
    rcases le_or_gt d (-1) with hd1 | hd1
    · nlinarith
    · rcases le_or_gt 1 d with hd2 | hd2
      · nlinarith
      · omega
  rw [hd, hd0, mul_zero]

/-- Uniqueness of the representation `4 * p = L ^ 2 + 27 * M ^ 2` with `L % 3 = 1` for a prime
`p : ℕ`: any two solutions `(L₁, M₁)` and `(L₂, M₂)` satisfy `L₁ = L₂` and `M₁ ^ 2 = M₂ ^ 2`. -/
theorem int_norm_four_mul_prime_unique {p : ℕ} (hp : p.Prime) {L₁ M₁ L₂ M₂ : ℤ}
    (h₁ : 4 * (p : ℤ) = L₁ ^ 2 + 27 * M₁ ^ 2)
    (h₂ : 4 * (p : ℤ) = L₂ ^ 2 + 27 * M₂ ^ 2)
    (hL₁ : L₁ % 3 = 1) (hL₂ : L₂ % 3 = 1) :
    L₁ = L₂ ∧ M₁ ^ 2 = M₂ ^ 2 := by
  have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hprod :
      4 * (p : ℤ) * (M₂ ^ 2 - M₁ ^ 2) = (L₁ * M₂ - L₂ * M₁) * (L₁ * M₂ + L₂ * M₁) := by
    calc
      4 * (p : ℤ) * (M₂ ^ 2 - M₁ ^ 2)
          = (4 * (p : ℤ)) * M₂ ^ 2 - (4 * (p : ℤ)) * M₁ ^ 2 := by ring
      _ = (L₁ ^ 2 + 27 * M₁ ^ 2) * M₂ ^ 2 - (L₂ ^ 2 + 27 * M₂ ^ 2) * M₁ ^ 2 := by
          nth_rw 1 [h₁]
          nth_rw 1 [h₂]
      _ = (L₁ * M₂ - L₂ * M₁) * (L₁ * M₂ + L₂ * M₁) := by ring
  have hdvd : (p : ℤ) ∣ (L₁ * M₂ - L₂ * M₁) * (L₁ * M₂ + L₂ * M₁) := by
    rw [← hprod]
    exact ⟨4 * (M₂ ^ 2 - M₁ ^ 2), by ring⟩
  have hmul0 : (L₁ * M₂ - L₂ * M₁) * (L₁ * M₂ + L₂ * M₁) = 0 := by
    rcases hp_int.dvd_or_dvd hdvd with hsub | hadd
    · have h0 := eq_zero_of_four_mul_prime_norm_dvd hp_pos (s := -1) (by norm_num) h₁ h₂
        (by simpa [sub_eq_add_neg, neg_mul] using hsub)
      have h0' : L₁ * M₂ - L₂ * M₁ = 0 := by linear_combination h0
      rw [h0', zero_mul]
    · have h0 := eq_zero_of_four_mul_prime_norm_dvd hp_pos (s := 1) (by norm_num) h₁ h₂
        (by simpa using hadd)
      have h0' : L₁ * M₂ + L₂ * M₁ = 0 := by linear_combination h0
      rw [h0', mul_zero]
  rw [hmul0] at hprod
  have hM : M₁ ^ 2 = M₂ ^ 2 := by
    have h4p : (4 * (p : ℤ)) ≠ 0 := by omega
    have hsub0 := (mul_eq_zero.mp hprod).resolve_left h4p
    linarith
  have hLsq : L₁ ^ 2 = L₂ ^ 2 := by
    calc
      L₁ ^ 2 = 4 * (p : ℤ) - 27 * M₁ ^ 2 := by linarith
      _ = 4 * (p : ℤ) - 27 * M₂ ^ 2 := by rw [hM]
      _ = L₂ ^ 2 := by linarith
  have hL_pm : L₁ = L₂ ∨ L₁ = -L₂ := sq_eq_sq_iff_eq_or_eq_neg.mp hLsq
  refine ⟨hL_pm.resolve_right fun hneg ↦ ?_, hM⟩
  omega

end NormUniqueness

/-! ### 2. Gauss's Cubic Period Equation in `CyclotomicField p ℚ` -/

section CubicPeriodEquation

private lemma zmod_units_sum_pow_val_eq_neg_one {p : ℕ} [Fact p.Prime] [NeZero p]
    {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {m : (ZMod p)ˣ} (hm : orderOf m = p - 1) :
    ∑ u : (ZMod p)ˣ, ζ ^ (u : ZMod p).val = -1 := by
  have hp : p.Prime := Fact.out
  have hgp := ZMod.gaussianPeriod_one_mid hζ hm
  rw [ZMod.gaussianPeriod_eq_sum_pow_eq_one ζ (one_dvd _) hm, Nat.div_one] at hgp
  have hfilt : Finset.univ.filter (fun u : (ZMod p)ˣ ↦ u ^ (p - 1) = 1) = Finset.univ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [show p - 1 = Fintype.card (ZMod p)ˣ by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]]
    exact pow_card_eq_one (x := u)
  rwa [hfilt] at hgp

private lemma exists_cubic_char_of_primitive_root {p : ℕ} [Fact p.Prime] [NeZero p]
    (hp3 : p % 3 = 1) {m : (ZMod p)ˣ} (hm : orderOf m = p - 1) :
    ∃ χ₀ : MulChar (ZMod p) (𝓞 (CyclotomicField 3 ℚ)),
      orderOf χ₀ = 3 ∧ χ₀ ^ 3 = 1 ∧
      ∀ u : (ZMod p)ˣ, χ₀ (u : ZMod p) = 1 ↔ u ^ ((p - 1) / 3) = 1 := by
  classical
  have hp : p.Prime := Fact.out
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  let ω_E : CyclotomicField 3 ℚ := IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)
  have hω_E : IsPrimitiveRoot ω_E 3 := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  let ω₀ : 𝓞 (CyclotomicField 3 ℚ) := hω_E.toInteger
  have hω₀ : IsPrimitiveRoot ω₀ 3 := hω_E.toInteger_isPrimitiveRoot
  let uω₀ : (𝓞 (CyclotomicField 3 ℚ))ˣ := (hω₀.isUnit (by decide)).unit
  have huω₀_val : (uω₀ : 𝓞 (CyclotomicField 3 ℚ)) = ω₀ := rfl
  have huω₀_cube : uω₀ ^ 3 = 1 := Units.ext (by simpa [huω₀_val] using hω₀.pow_eq_one)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have huω₀_mem : uω₀ ∈ rootsOfUnity (Fintype.card (ZMod p)ˣ) (𝓞 (CyclotomicField 3 ℚ)) := by
    rw [mem_rootsOfUnity, hcard]
    obtain ⟨d, hd⟩ : 3 ∣ p - 1 := by omega
    rw [hd, pow_mul, huω₀_cube, one_pow]
  have hm_gen : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers m := fun x ↦ by
    rw [(ZMod.orderOf_eq_pred_iff_zpowers_eq_top m).mp hm]
    trivial
  let χ₀ : MulChar (ZMod p) (𝓞 (CyclotomicField 3 ℚ)) := MulChar.ofRootOfUnity huω₀_mem hm_gen
  have hχ₀_m : χ₀ (m : ZMod p) = ω₀ := by
    rw [MulChar.ofRootOfUnity_spec huω₀_mem hm_gen, huω₀_val]
  have hχ₀_cube : χ₀ ^ 3 = 1 := by
    rw [MulChar.eq_iff hm_gen, MulChar.pow_apply_coe, MulChar.one_apply_coe, hχ₀_m,
      hω₀.pow_eq_one]
  have hχ₀_ne : χ₀ ≠ 1 := by
    intro h1
    have h1m : χ₀ (m : ZMod p) = 1 := by rw [h1, MulChar.one_apply_coe]
    rw [hχ₀_m] at h1m
    exact hω₀.ne_one (by decide) h1m
  have hχ₀_ord : orderOf χ₀ = 3 := orderOf_eq_prime hχ₀_cube hχ₀_ne
  refine ⟨χ₀, hχ₀_ord, hχ₀_cube, fun u ↦ ?_⟩
  rw [← ZMod.mem_zpowers_pow_iff_pow_div_eq_one (by omega : 3 ∣ p - 1) hm u]
  have hχ_m3 : χ₀.toUnitHom (m ^ 3) = 1 := by
    apply Units.ext
    simp only [MulChar.coe_toUnitHom, Units.val_one]
    rw [Units.val_pow_eq_pow_val, map_pow, hχ₀_m, hω₀.pow_eq_one]
  constructor
  · intro hu
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hm_gen u)
    let r : ℕ := (a % 3).toNat
    have hr3 : r < 3 := by
      have h0 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
      have hlt : a % 3 < 3 := Int.emod_lt_of_pos a (by decide)
      omega
    have ha_eq : a = 3 * (a / 3) + (r : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod a 3
      have h0 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
      omega
    have hu_fac : u = (m ^ 3) ^ (a / 3) * m ^ r := by
      conv_lhs => rw [← ha, ha_eq]
      rw [zpow_add, zpow_mul, zpow_natCast]
      simp
    have hχu : χ₀ (u : ZMod p) = ω₀ ^ r := by
      have hunit :
          χ₀.toUnitHom u = (χ₀.toUnitHom (m ^ 3)) ^ (a / 3) * (χ₀.toUnitHom m) ^ r := by
        rw [hu_fac, map_mul, map_zpow, map_pow, map_pow]
      have hval := congrArg Units.val hunit
      simp only [MulChar.coe_toUnitHom, hχ_m3, one_zpow, one_mul,
        Units.val_pow_eq_pow_val, hχ₀_m] at hval
      exact hval
    rw [hu] at hχu
    have hr0 : r = 0 := by
      have hd := hω₀.dvd_of_pow_eq_one r hχu.symm
      omega
    have ha3 : 3 ∣ a := by
      have h0 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
      omega
    obtain ⟨b, hb⟩ := ha3
    refine Subgroup.mem_zpowers_iff.mpr ⟨b, ?_⟩
    rw [← ha, hb, zpow_mul]
    norm_cast
  · intro hu
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    have hval := congrArg Units.val (map_zpow χ₀.toUnitHom (m ^ 3) b)
    rw [MulChar.coe_toUnitHom, hχ_m3, one_zpow, Units.val_one] at hval
    simpa [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val] using hval

private lemma exists_eisenstein_jacobiSum_rel {p : ℕ} [Fact p.Prime] [NeZero p] (hp3 : p % 3 = 1)
    {m : (ZMod p)ˣ} (hm : orderOf m = p - 1) :
    ∃ (χ₀ : MulChar (ZMod p) (𝓞 (CyclotomicField 3 ℚ))) (L M : ℤ),
      orderOf χ₀ = 3 ∧ 4 * (p : ℤ) = L ^ 2 + 27 * M ^ 2 ∧ L % 3 = 1 ∧
      jacobiSum χ₀ χ₀ + jacobiSum χ₀⁻¹ χ₀⁻¹ = (L : 𝓞 (CyclotomicField 3 ℚ)) ∧
      ∀ u : (ZMod p)ˣ, χ₀ (u : ZMod p) = 1 ↔ u ^ ((p - 1) / 3) = 1 := by
  classical
  have hp : p.Prime := Fact.out
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  let ω_E : CyclotomicField 3 ℚ := IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)
  have hω_E : IsPrimitiveRoot ω_E 3 := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  let ω₀ : 𝓞 (CyclotomicField 3 ℚ) := hω_E.toInteger
  have hω₀ : IsPrimitiveRoot ω₀ 3 := hω_E.toInteger_isPrimitiveRoot
  obtain ⟨χ₀, hχ₀_ord, hχ₀_cube, hχ₀_one_iff⟩ := exists_cubic_char_of_primitive_root hp3 hm
  obtain ⟨a₀, b₀, hab⟩ := hω_E.exists_intCast_add_intCast_mul_toInteger_eq (by decide)
    (jacobiSum χ₀ χ₀)
  have hab' : (a₀ : 𝓞 (CyclotomicField 3 ℚ)) + (b₀ : 𝓞 (CyclotomicField 3 ℚ)) * ω₀ =
      jacobiSum χ₀ χ₀ := hab
  have hdvd3 : (3 : 𝓞 (CyclotomicField 3 ℚ)) ∣ jacobiSum χ₀ χ₀ + 1 :=
    TauCeti.three_dvd_jacobiSum_add_one hχ₀_ord
  have hdvd3' : (3 : 𝓞 (CyclotomicField 3 ℚ)) ∣ ((a₀ + 1 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) +
      (b₀ : ℤ) * ω₀ := by
    convert hdvd3 using 1
    rw [← hab']
    push_cast
    ring
  have hdvd_ab : (3 : ℤ) ∣ a₀ + 1 ∧ (3 : ℤ) ∣ b₀ :=
    (hω_E.intCast_dvd_intCast_add_intCast_mul_toInteger_iff (by decide)).mp hdvd3'
  let L : ℤ := 2 * a₀ - b₀
  let M : ℤ := b₀ / 3
  have hM : b₀ = 3 * M := by omega
  have hL3 : L % 3 = 1 := by
    dsimp [L]
    omega
  let σ₃ : 𝓞 (CyclotomicField 3 ℚ) ≃+* 𝓞 (CyclotomicField 3 ℚ) :=
    MulSemiringAction.toRingEquiv Gal((CyclotomicField 3 ℚ)/ℚ) (𝓞 (CyclotomicField 3 ℚ))
      ((IsCyclotomicExtension.Rat.galEquivZMod 3 (CyclotomicField 3 ℚ)).symm (-1))
  have hσ₃ (x : 𝓞 (CyclotomicField 3 ℚ)) (hx : x ^ 3 = 1) : σ₃ x = x ^ 2 := by
    rw [MulSemiringAction.toRingEquiv_apply_apply,
      IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq 3 (CyclotomicField 3 ℚ) _ hx,
      MulEquiv.apply_symm_apply]
    rfl
  have hχ₀_inv : χ₀⁻¹ = χ₀.ringHomComp σ₃.toRingHom := by
    refine MulChar.ext fun u ↦ ?_
    rw [MulChar.ringHomComp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    have hcu : χ₀ (u : ZMod p) ^ 3 = 1 := by
      rw [← MulChar.pow_apply_coe, hχ₀_cube, MulChar.one_apply_coe]
    rw [hσ₃ _ hcu]
    have hinv_eq : χ₀⁻¹ = χ₀ ^ 2 :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hχ₀_cube])
    rw [hinv_eq, MulChar.pow_apply_coe]
  have hJ_inv : jacobiSum χ₀⁻¹ χ₀⁻¹ = σ₃ (jacobiSum χ₀ χ₀) := by
    rw [hχ₀_inv, jacobiSum_ringHomComp, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  have hω₀_sq : ω₀ ^ 2 = -ω₀ - 1 := by
    have h0 := hω₀.geom_sum_eq_zero (by decide)
    iterate 2 rw [Finset.sum_range_succ] at h0
    rw [Finset.sum_range_one, pow_zero, pow_one] at h0
    linear_combination h0
  have hJ_inv_eq : jacobiSum χ₀⁻¹ χ₀⁻¹ =
      (a₀ : 𝓞 (CyclotomicField 3 ℚ)) + (b₀ : 𝓞 (CyclotomicField 3 ℚ)) * (-ω₀ - 1) := by
    rw [hJ_inv, ← hab', map_add, map_mul, map_intCast, map_intCast,
      hσ₃ ω₀ hω₀.pow_eq_one, hω₀_sq]
  have hJ_sum : jacobiSum χ₀ χ₀ + jacobiSum χ₀⁻¹ χ₀⁻¹ = (L : 𝓞 (CyclotomicField 3 ℚ)) := by
    rw [← hab', hJ_inv_eq]
    dsimp [L]
    push_cast
    ring
  have hJ_prod_ring :
      jacobiSum χ₀ χ₀ * jacobiSum χ₀⁻¹ χ₀⁻¹ =
        ((a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) := by
    rw [← hab', hJ_inv_eq]
    calc
      ((a₀ : 𝓞 (CyclotomicField 3 ℚ)) + (b₀ : 𝓞 (CyclotomicField 3 ℚ)) * ω₀) *
          ((a₀ : 𝓞 (CyclotomicField 3 ℚ)) + (b₀ : 𝓞 (CyclotomicField 3 ℚ)) * (-ω₀ - 1))
          = (a₀ : 𝓞 (CyclotomicField 3 ℚ)) ^ 2 -
              (a₀ : 𝓞 (CyclotomicField 3 ℚ)) * (b₀ : 𝓞 (CyclotomicField 3 ℚ)) -
              (b₀ : 𝓞 (CyclotomicField 3 ℚ)) ^ 2 * (ω₀ ^ 2 + ω₀) := by ring
      _ = (a₀ : 𝓞 (CyclotomicField 3 ℚ)) ^ 2 -
            (a₀ : 𝓞 (CyclotomicField 3 ℚ)) * (b₀ : 𝓞 (CyclotomicField 3 ℚ)) -
            (b₀ : 𝓞 (CyclotomicField 3 ℚ)) ^ 2 * (-1) := by
          rw [show ω₀ ^ 2 + ω₀ = -1 by linear_combination hω₀_sq]
      _ = ((a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) := by
          push_cast
          ring
  have hJ_prod_E : jacobiSum χ₀ χ₀ * jacobiSum χ₀⁻¹ χ₀⁻¹ = (p : 𝓞 (CyclotomicField 3 ℚ)) := by
    let fE : 𝓞 (CyclotomicField 3 ℚ) →+* CyclotomicField 3 ℚ :=
      algebraMap (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)
    have hfE_inj : Function.Injective fE :=
      FaithfulSMul.algebraMap_injective (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)
    let χE : MulChar (ZMod p) (CyclotomicField 3 ℚ) := χ₀.ringHomComp fE
    have hχE_ord : orderOf χE = 3 := by
      rw [MulChar.orderOf_ringHomComp hfE_inj χ₀, hχ₀_ord]
    have hχE_ne : χE ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at hχE_ord
      omega
    have hχE2_ne : χE * χE ≠ 1 := by
      intro h1
      rw [← sq] at h1
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [hχE_ord] at hdvd
      omega
    have hchar : ringChar (CyclotomicField 3 ℚ) ≠ ringChar (ZMod p) := by
      rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
      exact hp.ne_zero.symm
    have hcard_mul := jacobiSum_mul_jacobiSum_inv hchar hχE_ne hχE_ne hχE2_ne
    rw [MulChar.ringHomComp_inv, jacobiSum_ringHomComp, jacobiSum_ringHomComp,
      ← map_mul, ZMod.card, ← map_natCast fE] at hcard_mul
    exact hfE_inj hcard_mul
  have hab_norm : a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 = (p : ℤ) := by
    have heq :
        ((a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) =
          ((p : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) := by
      rw [← hJ_prod_ring, hJ_prod_E, Int.cast_natCast]
    exact FaithfulSMul.algebraMap_injective ℤ (𝓞 (CyclotomicField 3 ℚ)) heq
  have h4p : 4 * (p : ℤ) = L ^ 2 + 27 * M ^ 2 := by
    calc
      4 * (p : ℤ) = 4 * (a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2) := by rw [hab_norm]
      _ = 4 * (a₀ ^ 2 - a₀ * (3 * M) + (3 * M) ^ 2) := by rw [hM]
      _ = (2 * a₀ - 3 * M) ^ 2 + 27 * M ^ 2 := by ring
      _ = (2 * a₀ - b₀) ^ 2 + 27 * M ^ 2 := by rw [← hM]
      _ = L ^ 2 + 27 * M ^ 2 := rfl
  exact ⟨χ₀, L, M, hχ₀_ord, h4p, hL3, hJ_sum, hχ₀_one_iff⟩

/-- **Gauss's cubic period equation**: for a prime `p ≡ 1 (mod 3)`, a `p`-th cyclotomic
extension `K/ℚ`, a primitive `p`-th root `ζ ∈ K`, and a primitive root `m ∈ (ZMod p)ˣ`, the
degree-`3` Gaussian period `η₀ = ZMod.gaussianPeriod ζ p 3 m` satisfies
`(3 * η₀ + 1) ^ 3 - 3 * p * (3 * η₀ + 1) - p * L = 0` for integers `L, M` with
`4 * p = L ^ 2 + 27 * M ^ 2` and `L % 3 = 1`. -/
theorem gaussianPeriod_three_cubic_eq {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {m : (ZMod p)ˣ} (hm : orderOf m = p - 1) :
    let η₀ : K := ZMod.gaussianPeriod ζ p 3 m
    ∃ L M : ℤ, 4 * (p : ℤ) = L ^ 2 + 27 * M ^ 2 ∧ L % 3 = 1 ∧
      (3 * η₀ + 1) ^ 3 - 3 * (p : K) * (3 * η₀ + 1) - (p : K) * (L : K) = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (3 * p) := ⟨mul_ne_zero (by decide) hp.ne_zero⟩
  have : NeZero (3 : ℕ) := ⟨by decide⟩
  have : IsCyclotomicExtension {3 * p} ℚ (CyclotomicField (3 * p) ℚ) :=
    CyclotomicField.isCyclotomicExtension (3 * p) ℚ
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  obtain ⟨χ₀, L, M, hχ₀_ord, h4p, hL3, hJ_sum, hχ₀_one_iff⟩ :=
    exists_eisenstein_jacobiSum_rel hp3 hm
  refine ⟨L, M, h4p, hL3, ?_⟩
  let ζ₃ₚ : CyclotomicField (3 * p) ℚ :=
    IsCyclotomicExtension.zeta (3 * p) ℚ (CyclotomicField (3 * p) ℚ)
  have hζ₃ₚ : IsPrimitiveRoot ζ₃ₚ (3 * p) :=
    IsCyclotomicExtension.zeta_spec (3 * p) ℚ (CyclotomicField (3 * p) ℚ)
  have hζp_M : IsPrimitiveRoot (ζ₃ₚ ^ 3) p := hζ₃ₚ.pow (mul_pos (by decide) hp.pos) rfl
  have hω_M : IsPrimitiveRoot (ζ₃ₚ ^ p) 3 :=
    hζ₃ₚ.pow (mul_pos (by decide) hp.pos) (mul_comm 3 p)
  let hirrp : Irreducible (cyclotomic p ℚ) := Polynomial.cyclotomic.irreducible_rat hp.pos
  let ιK : K →ₐ[ℚ] CyclotomicField (3 * p) ℚ :=
    (hζ.embeddingsEquivPrimitiveRoots (CyclotomicField (3 * p) ℚ) hirrp).symm
      ⟨ζ₃ₚ ^ 3, (mem_primitiveRoots hp.pos).mpr hζp_M⟩
  have hιK_inj : Function.Injective ιK := ιK.injective
  have hζ_M : IsPrimitiveRoot (ιK ζ) p := hζ.map_of_injective hιK_inj
  let ω_E : CyclotomicField 3 ℚ := IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)
  have hω_E : IsPrimitiveRoot ω_E 3 := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  let hirr3 : Irreducible (cyclotomic 3 ℚ) := Polynomial.cyclotomic.irreducible_rat (by decide)
  let ιE : CyclotomicField 3 ℚ →ₐ[ℚ] CyclotomicField (3 * p) ℚ :=
    (hω_E.embeddingsEquivPrimitiveRoots (CyclotomicField (3 * p) ℚ) hirr3).symm
      ⟨ζ₃ₚ ^ p, (mem_primitiveRoots (by decide)).mpr hω_M⟩
  let ιE_int : 𝓞 (CyclotomicField 3 ℚ) →+* CyclotomicField (3 * p) ℚ :=
    ιE.toRingHom.comp (algebraMap (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ))
  have hιE_int_inj : Function.Injective ιE_int :=
    ιE.injective.comp (FaithfulSMul.algebraMap_injective _ _)
  let χ : MulChar (ZMod p) (CyclotomicField (3 * p) ℚ) := χ₀.ringHomComp ιE_int
  have hχ_ord : orderOf χ = 3 := by
    rw [MulChar.orderOf_ringHomComp hιE_int_inj χ₀, hχ₀_ord]
  have hχ_cube : χ ^ 3 = 1 := by
    have h0 : χ ^ orderOf χ = 1 := pow_orderOf_eq_one χ
    rwa [hχ_ord] at h0
  have hχ_ne : χ ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hχ_ord
    omega
  let ψ : AddChar (ZMod p) (CyclotomicField (3 * p) ℚ) := AddChar.zmodChar p hζ_M.pow_eq_one
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hζ_M
  let η₀ : K := ZMod.gaussianPeriod ζ p 3 m
  have hsum_neg1 : ∑ u : (ZMod p)ˣ, ψ (u : ZMod p) = -1 := by
    have h1 := congrArg ιK (zmod_units_sum_pow_val_eq_neg_one hζ hm)
    rw [map_sum, map_neg, map_one] at h1
    convert h1 using 2 with u
    rw [AddChar.zmodChar_apply, map_pow]
  have hgauss_units (φ : MulChar (ZMod p) (CyclotomicField (3 * p) ℚ)) :
      gaussSum φ ψ = ∑ u : (ZMod p)ˣ, φ (u : ZMod p) * ψ (u : ZMod p) := by
    rw [gaussSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
      φ.map_zero, zero_mul, zero_add]
    refine Finset.sum_bij (fun a ha ↦ Units.mk0 a (Finset.mem_erase.mp ha).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ h ↦ ?_) (fun u _ ↦ ?_) (fun a _ ↦ ?_)
    · exact (Units.val_mk0 _).symm.trans ((congrArg Units.val h).trans (Units.val_mk0 _))
    · refine ⟨(u : ZMod p), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, ?_⟩
      ext
      simp
    · simp
  have hη_gp :
      3 * ιK η₀ =
        ∑ u : (ZMod p)ˣ,
          (if u ^ ((p - 1) / 3) = 1 then (3 : CyclotomicField (3 * p) ℚ) else 0) *
            ψ (u : ZMod p) := by
    have hdef : η₀ =
        ∑ u ∈ Finset.univ.filter (fun u : (ZMod p)ˣ ↦ u ^ ((p - 1) / 3) = 1),
          ζ ^ (u : ZMod p).val :=
      ZMod.gaussianPeriod_eq_sum_pow_eq_one ζ (by omega : 3 ∣ p - 1) hm
    rw [hdef, map_sum, Finset.mul_sum]
    simp only [ite_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [AddChar.zmodChar_apply, map_pow]
  have hterm (u : (ZMod p)ˣ) :
      (1 + χ (u : ZMod p) + χ⁻¹ (u : ZMod p)) =
        if u ^ ((p - 1) / 3) = 1 then (3 : CyclotomicField (3 * p) ℚ) else 0 := by
    have hinv_eq : χ⁻¹ = χ ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hχ_cube])
    have hcu : χ (u : ZMod p) ^ 3 = 1 := by
      rw [← MulChar.pow_apply_coe, hχ_cube, MulChar.one_apply_coe]
    have hχ_iff : χ (u : ZMod p) = 1 ↔ u ^ ((p - 1) / 3) = 1 := by
      rw [← hχ₀_one_iff u]
      dsimp [χ]
      rw [MulChar.ringHomComp_apply, ← map_one ιE_int]
      exact hιE_int_inj.eq_iff
    by_cases hu : u ^ ((p - 1) / 3) = 1
    · simp only [hu, ↓reduceIte]
      have h1 : χ (u : ZMod p) = 1 := hχ_iff.mpr hu
      rw [hinv_eq, MulChar.pow_apply_coe, h1]
      ring
    · simp only [hu, ↓reduceIte]
      have hne1 : χ (u : ZMod p) ≠ 1 := fun h ↦ hu (hχ_iff.mp h)
      have hfac : (χ (u : ZMod p) - 1) * (1 + χ (u : ZMod p) + χ (u : ZMod p) ^ 2) = 0 := by
        linear_combination hcu
      have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
      rwa [hinv_eq, MulChar.pow_apply_coe]
  have hZ₀ : 3 * ιK η₀ + 1 = gaussSum χ ψ + gaussSum χ⁻¹ ψ := by
    have hsum :
        ∑ u : (ZMod p)ˣ, (1 + χ (u : ZMod p) + χ⁻¹ (u : ZMod p)) * ψ (u : ZMod p) =
          3 * ιK η₀ := by
      rw [hη_gp]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hterm u]
    simp_rw [add_mul, one_mul, Finset.sum_add_distrib] at hsum
    rw [hsum_neg1, ← hgauss_units χ, ← hgauss_units χ⁻¹] at hsum
    linear_combination -hsum
  have hχ_neg1 : χ⁻¹ (-1) = 1 := by
    have hχinv_cube : χ⁻¹ ^ 3 = 1 := by rw [inv_pow, hχ_cube, inv_one]
    exact MulChar.val_neg_one_eq_one_of_odd_order (by decide : Odd 3) hχinv_cube
  have hAB : gaussSum χ ψ * gaussSum χ⁻¹ ψ = (p : CyclotomicField (3 * p) ℚ) := by
    have h := gaussSum_mul_gaussSum_eq_card hχ_ne hψ
    have hinv_g := mul_gaussSum_inv_eq_gaussSum χ⁻¹ ψ
    rw [hχ_neg1, one_mul] at hinv_g
    rw [hinv_g, ZMod.card] at h
    exact h
  have hχinv_ord : orderOf χ⁻¹ = 3 := by rw [orderOf_inv, hχ_ord]
  have hA3 : gaussSum χ ψ ^ 3 = (p : CyclotomicField (3 * p) ℚ) * ιE_int (jacobiSum χ₀ χ₀) := by
    rw [TauCeti.gaussSum_pow_three_eq_card_mul_jacobiSum hχ_ord hψ, ZMod.card]
    dsimp [χ]
    rw [jacobiSum_ringHomComp]
  have hB3 :
      gaussSum χ⁻¹ ψ ^ 3 = (p : CyclotomicField (3 * p) ℚ) * ιE_int (jacobiSum χ₀⁻¹ χ₀⁻¹) := by
    rw [TauCeti.gaussSum_pow_three_eq_card_mul_jacobiSum hχinv_ord hψ, ZMod.card]
    dsimp [χ]
    rw [MulChar.ringHomComp_inv, jacobiSum_ringHomComp]
  have hA3B3 :
      gaussSum χ ψ ^ 3 + gaussSum χ⁻¹ ψ ^ 3 =
        (p : CyclotomicField (3 * p) ℚ) * (L : CyclotomicField (3 * p) ℚ) := by
    rw [hA3, hB3, ← mul_add, ← map_add, hJ_sum, map_intCast]
  have hcube_M :
      ιK ((3 * η₀ + 1) ^ 3 - 3 * (p : K) * (3 * η₀ + 1) - (p : K) * (L : K)) = 0 := by
    simp only [map_sub, map_pow, map_add, map_mul, map_natCast, map_intCast, map_ofNat, map_one]
    rw [hZ₀]
    linear_combination hA3B3 + 3 * (gaussSum χ ψ + gaussSum χ⁻¹ ψ) * hAB
  exact hιK_inj (hcube_M.trans (map_zero ιK).symm)

end CubicPeriodEquation

/-! ### 3. Explicit Isomorphism with `ZMod.gaussianPeriodField` -/

section PeriodFieldIsomorphism

private lemma paramA_prime_data {k : ℤ} (ha : (paramA k).natAbs.Prime) :
    let a := (paramA k).natAbs
    let L₀ : ℤ := if k % 3 = 1 then 2 * k - 1 else 1 - 2 * k
    let t : ℤ := (L₀ - 1) / 6
    (a : ℤ) = paramA k ∧ a % 3 = 1 ∧ L₀ % 3 = 1 ∧ L₀ = 6 * t + 1 ∧
      paramA k = 9 * t ^ 2 + 3 * t + 7 ∧ 4 * (a : ℤ) = L₀ ^ 2 + 27 * 1 ^ 2 := by
  have h7 : 7 ≤ paramA k := seven_le_paramA k
  have ha_eq : ((paramA k).natAbs : ℤ) = paramA k := Int.natAbs_of_nonneg (by omega)
  have ha_toNat : (paramA k).natAbs = (paramA k).toNat := by omega
  have h3dvd : 3 ∣ (paramA k).natAbs - 1 := by
    rw [ha_toNat]
    exact three_dvd_paramA_toNat_sub_one_of_prime ha
  have ha_mod3 : (paramA k).natAbs % 3 = 1 := by omega
  have hk_mod := paramA_mod_three_eq_one_of_prime ha
  have hk_div : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
  dsimp only
  rcases hk_mod with hk0 | hk1
  · have hnot : k % 3 ≠ 1 := by omega
    have hL₀ : (if k % 3 = 1 then 2 * k - 1 else 1 - 2 * k) = 1 - 2 * k := by
      simp only [hnot, ↓reduceIte]
    have ht : (1 - 2 * k - 1) / 6 = -(k / 3) := by omega
    have hk_eq : k = 3 * (k / 3) := by omega
    refine ⟨ha_eq, ha_mod3, by omega, by rw [hL₀, ht]; omega, ?_, ?_⟩
    · rw [hL₀, ht, paramA_def]
      conv_lhs => rw [hk_eq]
      ring
    · rw [ha_eq, hL₀, paramA_def]
      conv_lhs => rw [hk_eq]
      conv_rhs => rw [hk_eq]
      ring
  · have hL₀ : (if k % 3 = 1 then 2 * k - 1 else 1 - 2 * k) = 2 * k - 1 := by
      simp only [hk1, ↓reduceIte]
    have ht : (2 * k - 1 - 1) / 6 = k / 3 := by omega
    have hk_eq : k = 3 * (k / 3) + 1 := by omega
    refine ⟨ha_eq, ha_mod3, by omega, by rw [hL₀, ht]; omega, ?_, ?_⟩
    · rw [hL₀, ht, paramA_def]
      conv_lhs => rw [hk_eq]
      ring
    · rw [ha_eq, hL₀, paramA_def]
      conv_lhs => rw [hk_eq]
      conv_rhs => rw [hk_eq]
      ring

/-- Explicit root of `depressedCubic (paramA k)` inside the cubic Gaussian period field
`ZMod.gaussianPeriodField ζ a 3 m`. -/
noncomputable def gaussianPeriodCubicRoot {a : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (ζ : K) (m : (ZMod a)ˣ) (k : ℤ) : ZMod.gaussianPeriodField ζ a 3 m :=
  let L₀ : ℤ := if k % 3 = 1 then 2 * k - 1 else 1 - 2 * k
  let t : ℤ := (L₀ - 1) / 6
  let η : ZMod.gaussianPeriodField ζ a 3 m :=
    ⟨ZMod.gaussianPeriod ζ a 3 m, ZMod.gaussianPeriod_mem_gaussianPeriodField ζ a 3 m⟩
  η ^ 2 + (2 - (t : ZMod.gaussianPeriodField ζ a 3 m)) * η -
    (2 * (t : ZMod.gaussianPeriodField ζ a 3 m) ^ 2 +
      (t : ZMod.gaussianPeriodField ζ a 3 m) + 1)

/-- Definitional expansion of `CubicCompositeTest.gaussianPeriodCubicRoot`. -/
theorem gaussianPeriodCubicRoot_def {a : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (ζ : K) (m : (ZMod a)ˣ) (k : ℤ) :
    gaussianPeriodCubicRoot ζ m k =
      let L₀ : ℤ := if k % 3 = 1 then 2 * k - 1 else 1 - 2 * k
      let t : ℤ := (L₀ - 1) / 6
      let η : ZMod.gaussianPeriodField ζ a 3 m :=
        ⟨ZMod.gaussianPeriod ζ a 3 m, ZMod.gaussianPeriod_mem_gaussianPeriodField ζ a 3 m⟩
      η ^ 2 + (2 - (t : ZMod.gaussianPeriodField ζ a 3 m)) * η -
        (2 * (t : ZMod.gaussianPeriodField ζ a 3 m) ^ 2 +
          (t : ZMod.gaussianPeriodField ζ a 3 m) + 1) := rfl

/-- When `a = (paramA k).natAbs` is prime, `gaussianPeriodCubicRoot ζ m k` is a root of
`depressedCubic (paramA k)` in `ZMod.gaussianPeriodField ζ a 3 m`. -/
theorem aeval_gaussianPeriodCubicRoot_eq_zero {k : ℤ} (ha : (paramA k).natAbs.Prime)
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {(paramA k).natAbs} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (paramA k).natAbs)
    {m : (ZMod (paramA k).natAbs)ˣ} (hm : orderOf m = (paramA k).natAbs - 1) :
    Polynomial.aeval (gaussianPeriodCubicRoot ζ m k) (depressedCubic (paramA k)) = 0 := by
  let a : ℕ := (paramA k).natAbs
  let F := ZMod.gaussianPeriodField ζ a 3 m
  let L₀ : ℤ := if k % 3 = 1 then 2 * k - 1 else 1 - 2 * k
  let t : ℤ := (L₀ - 1) / 6
  obtain ⟨ha_eq, ha_mod3, hL₀_mod3, hL₀_eq, hparam_eq, h4a⟩ := paramA_prime_data ha
  obtain ⟨L, M, h4p, hL3, hcubic_K⟩ := gaussianPeriod_three_cubic_eq ha ha_mod3 hζ hm
  have hL_eq : L = L₀ :=
    (int_norm_four_mul_prime_unique ha h4p h4a hL3 hL₀_mod3).1
  rw [hL_eq] at hcubic_K
  let η : F := ⟨ZMod.gaussianPeriod ζ a 3 m, ZMod.gaussianPeriod_mem_gaussianPeriodField ζ a 3 m⟩
  let Z : F := 3 * η + 1
  have hZ3_K :
      algebraMap F K (Z ^ 3 - 3 * (paramA k : F) * Z - (paramA k : F) * (L₀ : F)) = 0 := by
    simp only [map_sub, map_pow, map_mul, map_add, map_intCast, map_ofNat, map_one,
      IntermediateField.algebraMap_apply, Z, η]
    rw [← ha_eq]
    simpa only [Int.cast_natCast] using hcubic_K
  have hZ3 : Z ^ 3 = 3 * (paramA k : F) * Z + (paramA k : F) * (L₀ : F) :=
    sub_eq_zero.mp ((algebraMap F K).injective (hZ3_K.trans (map_zero _).symm)) |>
      fun h ↦ by linear_combination h
  have hZ4 : Z ^ 4 = 3 * (paramA k : F) * Z ^ 2 + (paramA k : F) * (L₀ : F) * Z := by
    linear_combination Z * hZ3
  let α : F := gaussianPeriodCubicRoot ζ m k
  have hp_F : (paramA k : F) = 9 * (t : F) ^ 2 + 3 * (t : F) + 7 := by
    exact_mod_cast congrArg (Int.cast : ℤ → F) hparam_eq
  have hL_F : (L₀ : F) = 6 * (t : F) + 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → F) hL₀_eq
  have h9a : 9 * α = Z ^ 2 + (4 - 3 * (t : F)) * Z - 2 * (paramA k : F) := by
    dsimp only [α, gaussianPeriodCubicRoot, Z, η, t, L₀, F, a]
    rw [hp_F]
    dsimp only [t, L₀]
    ring
  have h9a2_mul :
      9 * (9 * α ^ 2) =
        9 * ((1 - 3 * (t : F)) * Z ^ 2 + (paramA k : F) * Z +
          2 * (paramA k : F) * (3 * (t : F) + 2)) := by
    have hsq : 81 * α ^ 2 = (Z ^ 2 + (4 - 3 * (t : F)) * Z - 2 * (paramA k : F)) ^ 2 := by
      linear_combination (9 * α + Z ^ 2 + (4 - 3 * (t : F)) * Z - 2 * (paramA k : F)) * h9a
    calc
      9 * (9 * α ^ 2) = 81 * α ^ 2 := by ring
      _ = (Z ^ 2 + (4 - 3 * (t : F)) * Z - 2 * (paramA k : F)) ^ 2 := hsq
      _ = Z ^ 4 + 2 * (4 - 3 * (t : F)) * Z ^ 3 +
            ((4 - 3 * (t : F)) ^ 2 - 4 * (paramA k : F)) * Z ^ 2 -
            4 * (4 - 3 * (t : F)) * (paramA k : F) * Z + 4 * (paramA k : F) ^ 2 := by ring
      _ = 9 * ((1 - 3 * (t : F)) * Z ^ 2 + (paramA k : F) * Z +
            2 * (paramA k : F) * (3 * (t : F) + 2)) := by
          rw [hZ4, hZ3, hL_F, hp_F]
          ring
  have h9F : (9 : F) ≠ 0 := by norm_num
  have h9a2 :
      9 * α ^ 2 =
        (1 - 3 * (t : F)) * Z ^ 2 + (paramA k : F) * Z +
          2 * (paramA k : F) * (3 * (t : F) + 2) :=
    mul_left_cancel₀ h9F h9a2_mul
  have h81 : 81 * (α ^ 3 - (paramA k : F) * α - (paramA k : F)) = 0 := by
    calc
      81 * (α ^ 3 - (paramA k : F) * α - (paramA k : F))
          = (9 * α ^ 2) * (9 * α) - 9 * (paramA k : F) * (9 * α + 9) := by ring
      _ = ((1 - 3 * (t : F)) * Z ^ 2 + (paramA k : F) * Z +
            2 * (paramA k : F) * (3 * (t : F) + 2)) *
            (Z ^ 2 + (4 - 3 * (t : F)) * Z - 2 * (paramA k : F)) -
            9 * (paramA k : F) * (Z ^ 2 + (4 - 3 * (t : F)) * Z - 2 * (paramA k : F) + 9) := by
          rw [h9a2, h9a]
      _ = (1 - 3 * (t : F)) * Z ^ 4 +
            ((1 - 3 * (t : F)) * (4 - 3 * (t : F)) + (paramA k : F)) * Z ^ 3 +
            ((paramA k : F) * (4 - 3 * (t : F)) - 2 * (paramA k : F) * (1 - 3 * (t : F)) +
              2 * (paramA k : F) * (3 * (t : F) + 2) - 9 * (paramA k : F)) * Z ^ 2 +
            (2 * (paramA k : F) * (3 * (t : F) + 2) * (4 - 3 * (t : F)) -
              2 * (paramA k : F) ^ 2 - 9 * (paramA k : F) * (4 - 3 * (t : F))) * Z -
            4 * (paramA k : F) ^ 2 * (3 * (t : F) + 2) +
            18 * (paramA k : F) ^ 2 - 81 * (paramA k : F) := by ring
      _ = 0 := by
          rw [hZ4, hZ3, hL_F, hp_F]
          ring
  have h81F : (81 : F) ≠ 0 := by norm_num
  have hα_root : α ^ 3 - (paramA k : F) * α - (paramA k : F) = 0 :=
    (mul_eq_zero.mp h81).resolve_left h81F
  simpa [depressedCubic_def, α] using hα_root

/-- When `a = (paramA k).natAbs` is prime, `gaussianPeriodCubicRoot ζ m k` is integral over
`ℤ`. -/
theorem isIntegral_gaussianPeriodCubicRoot {k : ℤ} (ha : (paramA k).natAbs.Prime)
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {(paramA k).natAbs} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (paramA k).natAbs)
    {m : (ZMod (paramA k).natAbs)ˣ} (hm : orderOf m = (paramA k).natAbs - 1) :
    IsIntegral ℤ (gaussianPeriodCubicRoot ζ m k) :=
  ⟨depressedCubic (paramA k), monic_depressedCubic _,
    aeval_gaussianPeriodCubicRoot_eq_zero ha hζ hm⟩

/-- When `a = (paramA k).natAbs` is prime, `gaussianPeriodCubicRoot ζ m k` generates
`ZMod.gaussianPeriodField ζ a 3 m` over `ℚ`. -/
theorem adjoin_gaussianPeriodCubicRoot_eq_top {k : ℤ} (ha : (paramA k).natAbs.Prime)
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {(paramA k).natAbs} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (paramA k).natAbs)
    {m : (ZMod (paramA k).natAbs)ˣ} (hm : orderOf m = (paramA k).natAbs - 1) :
    Algebra.adjoin ℚ {gaussianPeriodCubicRoot ζ m k} = ⊤ := by
  let a : ℕ := (paramA k).natAbs
  let F := ZMod.gaussianPeriodField ζ a 3 m
  let α : F := gaussianPeriodCubicRoot ζ m k
  have : Fact a.Prime := ⟨ha⟩
  have h_finK : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {a} ℚ K
  have h_finF : FiniteDimensional ℚ F := Module.Finite.left ℚ F K
  have ha_mod3 : a % 3 = 1 := (paramA_prime_data ha).2.1
  have hfin_F : Module.finrank ℚ F = 3 :=
    ZMod.finrank_gaussianPeriodField (r := a) (k := 3) (by omega) hζ hm
  have hint : IsIntegral ℚ α := (isIntegral_gaussianPeriodCubicRoot ha hζ hm).tower_top
  have halg : IsAlgebraic ℚ α := hint.isAlgebraic
  let P_Q : ℚ[X] := X ^ 3 - C (paramA k : ℚ) * X - C (paramA k : ℚ)
  have hP_eq : P_Q = (depressedCubic (paramA k)).map (algebraMap ℤ ℚ) := by
    simp [P_Q, depressedCubic_def]
  have haeval_Q : Polynomial.aeval α P_Q = 0 := by
    rw [hP_eq, aeval_map_algebraMap]
    exact aeval_gaussianPeriodCubicRoot_eq_zero ha hζ hm
  have hP_monic : P_Q.Monic := by
    rw [hP_eq]
    exact (monic_depressedCubic (paramA k)).map (algebraMap ℤ ℚ)
  have hP_irr : Irreducible P_Q := irreducible_depressedCubic_paramA_rat k
  have hmin : minpoly ℚ α = P_Q :=
    (minpoly.eq_of_irreducible_of_monic hP_irr haeval_Q hP_monic).symm
  have hdeg : (minpoly ℚ α).natDegree = 3 := by
    rw [hmin, hP_eq, (monic_depressedCubic (paramA k)).natDegree_map, natDegree_depressedCubic]
  have h_if_top : IntermediateField.adjoin ℚ {α} = ⊤ :=
    (Field.primitive_element_iff_minpoly_natDegree_eq ℚ α).mpr (hdeg.trans hfin_F.symm)
  have h_alg_top := congrArg IntermediateField.toSubalgebra h_if_top
  rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
    IntermediateField.top_toSubalgebra] at h_alg_top

/-- When `a = (paramA k).natAbs` is prime, the cubic Gaussian period field
`ZMod.gaussianPeriodField ζ a 3 m` admits an integral primitive element `θ` whose minimal
polynomial over `ℤ` is `depressedCubic (paramA k)`. -/
theorem exists_integralPrimitiveElement_gaussianPeriodField {k : ℤ}
    (ha : (paramA k).natAbs.Prime) {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {(paramA k).natAbs} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (paramA k).natAbs) {m : (ZMod (paramA k).natAbs)ˣ}
    (hm : orderOf m = (paramA k).natAbs - 1) :
    ∃ θ : TauCeti.NumberField.IntegralPrimitiveElement
        (ZMod.gaussianPeriodField ζ (paramA k).natAbs 3 m),
      minpoly ℤ θ.1 = depressedCubic (paramA k) := by
  let a : ℕ := (paramA k).natAbs
  let F := ZMod.gaussianPeriodField ζ a 3 m
  let αInt : 𝓞 F := ⟨gaussianPeriodCubicRoot ζ m k, isIntegral_gaussianPeriodCubicRoot ha hζ hm⟩
  have hadj : Algebra.adjoin ℚ {(αInt : F)} = ⊤ := adjoin_gaussianPeriodCubicRoot_eq_top ha hζ hm
  let θ : TauCeti.NumberField.IntegralPrimitiveElement F := ⟨αInt, hadj⟩
  have haeval : Polynomial.aeval αInt (depressedCubic (paramA k)) = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 F) F
    rw [map_zero, ← aeval_algebraMap_apply]
    exact aeval_gaussianPeriodCubicRoot_eq_zero ha hζ hm
  have hP_eq :
      (X ^ 3 - C (paramA k : ℚ) * X - C (paramA k : ℚ)) =
        (depressedCubic (paramA k)).map (algebraMap ℤ ℚ) := by
    simp [depressedCubic_def]
  have hP_monic : ((depressedCubic (paramA k)).map (algebraMap ℤ ℚ)).Monic :=
    (monic_depressedCubic (paramA k)).map _
  have hmin_Q : minpoly ℚ (αInt : F) = (depressedCubic (paramA k)).map (algebraMap ℤ ℚ) :=
    (minpoly.eq_of_irreducible_of_monic
      (by rw [← hP_eq]; exact irreducible_depressedCubic_paramA_rat k)
      (by rw [aeval_map_algebraMap]; exact aeval_gaussianPeriodCubicRoot_eq_zero ha hζ hm)
      hP_monic).symm
  have hdeg_minQ : (minpoly ℚ (αInt : F)).natDegree = 3 := by
    rw [hmin_Q, (monic_depressedCubic (paramA k)).natDegree_map, natDegree_depressedCubic]
  have hmin : minpoly ℤ αInt = depressedCubic (paramA k) := by
    refine (minpoly.unique' ℤ αInt (monic_depressedCubic _) haeval fun q hq_deg ↦ ?_).symm
    refine or_iff_not_imp_left.mpr fun hq0 hq_aeval ↦ hq_deg.not_ge ?_
    have hinj := (algebraMap ℤ ℚ).injective_int
    have hq_map_ne : q.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hq0
    have hq_map_aeval : Polynomial.aeval (αInt : F) (q.map (algebraMap ℤ ℚ)) = 0 := by
      rw [aeval_map_algebraMap]
      change Polynomial.aeval (algebraMap (𝓞 F) F αInt) q = 0
      rw [Polynomial.aeval_algebraMap_apply, hq_aeval, map_zero]
    have hle : (minpoly ℚ (αInt : F)).degree ≤ (q.map (algebraMap ℤ ℚ)).degree :=
      minpoly.degree_le_of_ne_zero ℚ (αInt : F) hq_map_ne hq_map_aeval
    rw [degree_map_eq_of_injective hinj,
      degree_eq_natDegree (minpoly.ne_zero (IsIntegral.of_finite ℚ (αInt : F))), hdeg_minQ,
      ← natDegree_depressedCubic (paramA k),
      ← degree_eq_natDegree (depressedCubic_ne_zero (paramA k))] at hle
    exact hle
  exact ⟨θ, hmin⟩

end PeriodFieldIsomorphism

/-! ### 4. Kummer–Dedekind, Conductor Bound, and Section 6 Screening Theorem -/

section Screening

private lemma gcd_discr_eq_one_of_modX_pow_sub_one_eq_one {k : ℤ} {n : ℕ} (hn : n.Prime)
    (hB : modX n (depressedCubic (paramA k)) ^ (n - 1) = 1) :
    Int.gcd (paramA k * (2 * k - 1)) n = 1 := by
  have : Fact n.Prime := ⟨hn⟩
  have hmk : AdjoinRoot.mk (modPoly n (depressedCubic (paramA k))) (X ^ (n - 1) - 1) = 0 := by
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, ← modX_def, hB, sub_self]
  have hdvd1 : modPoly n (depressedCubic (paramA k)) ∣ X ^ (n - 1) - 1 :=
    AdjoinRoot.mk_eq_zero.mp hmk
  have hdvd2 : (X ^ (n - 1) - 1 : (ZMod n)[X]) ∣ X ^ n - X := by
    refine ⟨X, ?_⟩
    rw [sub_mul, ← pow_succ, Nat.sub_add_cancel hn.one_le, one_mul]
  have hsep_big : (X ^ n - X : (ZMod n)[X]).Separable := by
    rw [Polynomial.separable_def]
    have hder : derivative (X ^ n - X : (ZMod n)[X]) = -1 := by
      simp [derivative_sub, derivative_X_pow, derivative_X]
    rw [hder]
    exact ⟨0, -1, by ring⟩
  have hsep : (modPoly n (depressedCubic (paramA k))).Separable :=
    hsep_big.of_dvd (hdvd1.trans hdvd2)
  have hndvd_discr : ¬ (n : ℤ) ∣ (depressedCubic (paramA k)).discr := by
    rw [← (monic_depressedCubic (paramA k)).separable_map_zmod_iff_not_dvd_discr n]
    simpa [modPoly_def] using hsep
  have hdiscr : (depressedCubic (paramA k)).discr = (paramA k * (2 * k - 1)) ^ 2 := by
    rw [depressedCubic_eq_cubic_toPoly, Cubic.toPoly_discr one_ne_zero, discr_depressedCubic_paramA]
  rw [hdiscr] at hndvd_discr
  have hndvd_base : ¬ (n : ℤ) ∣ paramA k * (2 * k - 1) :=
    fun h ↦ hndvd_discr (dvd_trans h (dvd_pow_self _ two_ne_zero))
  have hcop : Nat.Coprime (paramA k * (2 * k - 1)).natAbs n :=
    (hn.coprime_iff_not_dvd.mpr fun h ↦ hndvd_base (Int.natCast_dvd.mpr h)).symm
  rw [Int.gcd_def, Int.natAbs_natCast]
  exact hcop

private lemma not_isRoot_modPoly_two_paramA (k : ℤ) (r : ZMod 2) :
    ¬ (modPoly 2 (depressedCubic (paramA k))).IsRoot r := by
  obtain ⟨m, hm⟩ := odd_paramA k
  have ham : (paramA k : ZMod 2) = 1 := by
    rw [hm]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  have hpoly : modPoly 2 (depressedCubic (paramA k)) = X ^ 3 - X - 1 := by
    rw [depressedCubic_def, modPoly_sub, modPoly_sub, modPoly_pow, modPoly_mul, modPoly_X,
      modPoly_C, ham, C_1, one_mul]
  rw [hpoly, IsRoot.def]
  simp only [eval_sub, eval_pow, eval_X, eval_one]
  fin_cases r <;> decide

private lemma modPoly_paramA_splits_three_distinct_of_isRoot {n : ℕ} [Fact n.Prime]
    {k : ℤ} (hgcd : Int.gcd (paramA k * (2 * k - 1)) n = 1) {r₁ : ZMod n}
    (hr₁ : (modPoly n (depressedCubic (paramA k))).IsRoot r₁) :
    ∃ r₂ r₃ : ZMod n,
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      modPoly n (depressedCubic (paramA k)) = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  have hn2 : n ≠ 2 := by
    rintro rfl
    exact not_isRoot_modPoly_two_paramA k r₁ hr₁
  have hcop : IsCoprime (paramA k * (2 * k - 1)) (n : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  have hgcd_a : Int.gcd (paramA k) n = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp hcop.of_mul_left_left
  have hgcd_k : Int.gcd (2 * k - 1) n = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp hcop.of_mul_left_right
  set am : ZMod n := (paramA k : ZMod n)
  have ham0 : am ≠ 0 := by
    have hu : IsUnit am := by
      rw [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
      exact hgcd_a
    exact hu.ne_zero
  have hdisc0 : 2 * (k : ZMod n) - 1 ≠ 0 := by
    have hu : IsUnit ((2 * k - 1 : ℤ) : ZMod n) := by
      rw [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
      exact hgcd_k
    simpa using hu.ne_zero
  have h2 : (2 : ZMod n) ≠ 0 := by
    intro h20
    have hdvd : n ∣ 2 := (CharP.cast_eq_zero_iff (ZMod n) n 2).mp h20
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with hn1 | rfl
    · exact (Fact.out : n.Prime).ne_one hn1
    · exact hn2 rfl
  have hpoly : modPoly n (depressedCubic (paramA k)) = X ^ 3 - C am * X - C am := by
    simp [modPoly_def, depressedCubic_def, am]
  have hr₁_eq : r₁ ^ 3 - am * r₁ - am = 0 := by
    have h := hr₁
    rw [hpoly, IsRoot.def] at h
    simpa using h
  have hsyz :
      (3 * r₁ ^ 2 - am) ^ 2 * (4 * am - 3 * r₁ ^ 2) = (am * (2 * (k : ZMod n) - 1)) ^ 2 := by
    rw [depressedCubic_root_quadDisc_syzygy hr₁_eq,
      show am = (paramA k : ZMod n) from rfl, four_mul_paramA_cast_sub_twentySeven]
    ring
  have hrhs_ne : (am * (2 * (k : ZMod n) - 1)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero ham0 hdisc0)
  have h3r_ne : 3 * r₁ ^ 2 - am ≠ 0 := by
    intro h0
    apply hrhs_ne
    rw [← hsyz, h0, zero_pow (by decide), zero_mul]
  let δ : ZMod n := am * (2 * (k : ZMod n) - 1) / (3 * r₁ ^ 2 - am)
  have hδ_ne : δ ≠ 0 := div_ne_zero (mul_ne_zero ham0 hdisc0) h3r_ne
  have hδ_sq : δ ^ 2 = 4 * am - 3 * r₁ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h3r_ne)
    calc
      (3 * r₁ ^ 2 - am) ^ 2 * δ ^ 2 = ((3 * r₁ ^ 2 - am) * δ) ^ 2 := by ring
      _ = (am * (2 * (k : ZMod n) - 1)) ^ 2 := by rw [mul_div_cancel₀ _ h3r_ne]
      _ = (3 * r₁ ^ 2 - am) ^ 2 * (4 * am - 3 * r₁ ^ 2) := hsyz.symm
  let r₂ : ZMod n := (-r₁ + δ) / 2
  let r₃ : ZMod n := (-r₁ - δ) / 2
  have hsum : r₂ + r₃ = -r₁ := by
    dsimp [r₂, r₃]
    field_simp [h2]
    ring
  have hprod : r₂ * r₃ = r₁ ^ 2 - am := by
    apply mul_left_cancel₀ (mul_ne_zero h2 h2)
    have hr2 : 2 * r₂ = -r₁ + δ := mul_div_cancel₀ _ h2
    have hr3 : 2 * r₃ = -r₁ - δ := mul_div_cancel₀ _ h2
    calc
      2 * 2 * (r₂ * r₃) = (2 * r₂) * (2 * r₃) := by ring
      _ = (-r₁ + δ) * (-r₁ - δ) := by rw [hr2, hr3]
      _ = r₁ ^ 2 - δ ^ 2 := by ring
      _ = r₁ ^ 2 - (4 * am - 3 * r₁ ^ 2) := by rw [hδ_sq]
      _ = 2 * 2 * (r₁ ^ 2 - am) := by ring
  have hquad : X ^ 2 + C r₁ * X + C (r₁ ^ 2 - am) = (X - C r₂) * (X - C r₃) := by
    have hc1 : C r₁ = -C (r₂ + r₃) := by
      have hr₁_sum : r₁ = -(r₂ + r₃) := by linear_combination hsum
      rw [hr₁_sum, map_neg]
    have hc0 : C (r₁ ^ 2 - am) = C (r₂ * r₃) := by rw [hprod]
    rw [hc1, hc0, map_add, map_mul]
    ring
  have hfac : modPoly n (depressedCubic (paramA k)) = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    rw [hpoly, depressedCubic_factor_of_root hr₁_eq, hquad, mul_assoc]
  have h1_ne : ∀ r : ZMod n, 2 * r = -r₁ + δ ∨ 2 * r = -r₁ - δ → r₁ ≠ r := by
    intro r hr heq
    have hsq : 9 * r₁ ^ 2 = 4 * am - 3 * r₁ ^ 2 := by
      rcases hr with hrpos | hrneg
      · rw [← heq] at hrpos
        have h3r : 3 * r₁ = δ := by linear_combination hrpos
        calc
          9 * r₁ ^ 2 = (3 * r₁) ^ 2 := by ring
          _ = δ ^ 2 := by rw [h3r]
          _ = 4 * am - 3 * r₁ ^ 2 := hδ_sq
      · rw [← heq] at hrneg
        have h3r : 3 * r₁ = -δ := by linear_combination hrneg
        calc
          9 * r₁ ^ 2 = (3 * r₁) ^ 2 := by ring
          _ = (-δ) ^ 2 := by rw [h3r]
          _ = δ ^ 2 := by ring
          _ = 4 * am - 3 * r₁ ^ 2 := hδ_sq
    have h40 : (2 : ZMod n) * 2 * (3 * r₁ ^ 2 - am) = 0 := by linear_combination hsq
    exact h3r_ne ((mul_eq_zero.mp h40).resolve_left (mul_ne_zero h2 h2))
  have h12 : r₁ ≠ r₂ := h1_ne r₂ (Or.inl (mul_div_cancel₀ _ h2))
  have h13 : r₁ ≠ r₃ := h1_ne r₃ (Or.inr (mul_div_cancel₀ _ h2))
  have h23 : r₂ ≠ r₃ := by
    intro heq
    have hr2 : 2 * r₂ = -r₁ + δ := mul_div_cancel₀ _ h2
    have hr3 : 2 * r₃ = -r₁ - δ := mul_div_cancel₀ _ h2
    rw [heq] at hr2
    have h2δ : 2 * δ = 0 := by linear_combination hr3 - hr2
    exact hδ_ne ((mul_eq_zero.mp h2δ).resolve_left h2)
  exact ⟨r₂, r₃, h12, h13, h23, hfac⟩

private lemma card_monicFactorsMod_eq_three_of_splits {F : Type*} [Field F]
    (θ : 𝓞 F) {n : ℕ} [Fact n.Prime] {r₁ r₂ r₃ : ZMod n}
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hfac : (minpoly ℤ θ).map (Int.castRingHom (ZMod n)) =
      (X - C r₁) * (X - C r₂) * (X - C r₃)) :
    (NumberField.RingOfIntegers.monicFactorsMod θ n).card = 3 := by
  classical
  have hlin (c : ZMod n) :
      UniqueFactorizationMonoid.normalizedFactors (X - C c) = {X - C c} := by
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible (irreducible_X_sub_C _),
      (monic_X_sub_C _).normalize_eq_self]
  rw [NumberField.RingOfIntegers.monicFactorsMod, hfac,
    UniqueFactorizationMonoid.normalizedFactors_mul
      (mul_ne_zero (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂)) (X_sub_C_ne_zero r₃),
    UniqueFactorizationMonoid.normalizedFactors_mul (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂),
    hlin, hlin, hlin]
  simp only [Multiset.toFinset_add, Multiset.toFinset_singleton]
  have hne12 : (X - C r₁ : (ZMod n)[X]) ≠ X - C r₂ := by simp [h12]
  have hne13 : (X - C r₁ : (ZMod n)[X]) ≠ X - C r₃ := by simp [h13]
  have hne23 : (X - C r₂ : (ZMod n)[X]) ≠ X - C r₃ := by simp [h23]
  rw [Finset.singleton_union, Finset.union_comm, Finset.singleton_union,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hne12]
  · simp [hne13.symm, hne23.symm]

private lemma exists_isRoot_of_card_monicFactorsMod_eq_three {F : Type*} [Field F]
    {θ : 𝓞 F} {k : ℤ} (hmin : minpoly ℤ θ = depressedCubic (paramA k))
    {n : ℕ} [Fact n.Prime] (hcard : (NumberField.RingOfIntegers.monicFactorsMod θ n).card = 3) :
    ∃ r : ZMod n, (modPoly n (depressedCubic (paramA k))).IsRoot r := by
  classical
  let f_n : (ZMod n)[X] := modPoly n (depressedCubic (paramA k))
  have hf_eq : (minpoly ℤ θ).map (Int.castRingHom (ZMod n)) = f_n := by
    rw [hmin]
    rfl
  let S := NumberField.RingOfIntegers.monicFactorsMod θ n
  have hS_def : S = (UniqueFactorizationMonoid.normalizedFactors f_n).toFinset := by
    dsimp [S, NumberField.RingOfIntegers.monicFactorsMod]
    rw [hf_eq]
  have hf_ne : f_n ≠ 0 := modPoly_depressedCubic_ne_zero (paramA k)
  have hf_deg : f_n.natDegree = 3 := modPoly_depressedCubic_natDegree (paramA k)
  have hassoc : Associated (UniqueFactorizationMonoid.normalizedFactors f_n).prod f_n :=
    UniqueFactorizationMonoid.prod_normalizedFactors hf_ne
  have hnz : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors f_n, q ≠ 0 :=
    fun q hq ↦ ((Polynomial.mem_normalizedFactors_iff hf_ne).mp hq).1.ne_zero
  have hprod_ne : (UniqueFactorizationMonoid.normalizedFactors f_n).prod ≠ 0 :=
    fun h0 ↦ hf_ne (zero_dvd_iff.mp (h0 ▸ hassoc.dvd))
  have hprod_deg : (UniqueFactorizationMonoid.normalizedFactors f_n).prod.natDegree = 3 := by
    rw [← hf_deg]
    exact le_antisymm (natDegree_le_of_dvd hassoc.dvd hf_ne)
      (natDegree_le_of_dvd hassoc.symm.dvd hprod_ne)
  have hle : S.val ≤ UniqueFactorizationMonoid.normalizedFactors f_n := by
    rw [hS_def]
    exact Multiset.dedup_le _
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
  have hsum_le : ∑ Q ∈ S, Q.natDegree ≤ 3 := by
    have h1 : (S.val.map natDegree).sum ≤
        ((UniqueFactorizationMonoid.normalizedFactors f_n).map natDegree).sum := by
      rw [ht, Multiset.map_add, Multiset.sum_add]
      exact Nat.le_add_right _ _
    have hdeg_total :
        ((UniqueFactorizationMonoid.normalizedFactors f_n).map natDegree).sum = 3 := by
      rw [← natDegree_multiset_prod _ (fun h0 ↦ hnz 0 h0 rfl), hprod_deg]
    exact h1.trans_eq hdeg_total
  have hpos : ∀ Q ∈ S, 1 ≤ Q.natDegree := by
    intro Q hQ
    have hQ' := (NumberField.RingOfIntegers.mem_monicFactorsMod_iff.mp hQ)
    by_contra hlt
    have h0 : Q.natDegree = 0 := by omega
    have hQ1 : Q = 1 := eq_one_of_monic_natDegree_zero hQ'.2.1 h0
    exact hQ'.1.not_isUnit (hQ1 ▸ isUnit_one)
  have hex : ∃ Q ∈ S, Q.natDegree = 1 := by
    by_contra hno
    push Not at hno
    have hge2 : ∀ Q ∈ S, 2 ≤ Q.natDegree := fun Q hQ ↦ by
      have h1 := hpos Q hQ
      have hne1 := hno Q hQ
      omega
    have hsum_ge6 : S.card * 2 ≤ ∑ Q ∈ S, Q.natDegree := by
      simpa using Finset.sum_le_sum hge2
    have hScard : S.card = 3 := hcard
    omega
  obtain ⟨Q, hQS, hQdeg⟩ := hex
  have hQ_info := NumberField.RingOfIntegers.mem_monicFactorsMod_iff.mp hQS
  have hQ_eq : Q = X + C (Q.coeff 0) := by
    ext i
    rcases i with _ | _ | i
    · simp
    · simp [hQdeg ▸ hQ_info.2.1.coeff_natDegree]
    · simp [coeff_X, Q.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i + 2)]
  have hQ_root : Q.IsRoot (-Q.coeff 0) := by
    rw [hQ_eq, IsRoot.def]
    simp
  have hdvd : Q ∣ f_n := by
    rw [← hf_eq]
    exact hQ_info.2.2
  exact ⟨-Q.coeff 0, hQ_root.dvd hdvd⟩

private lemma prime_screening_setup {k : ℤ} (ha : (paramA k).natAbs.Prime) {n : ℕ} (hn : n.Prime)
    (hgcd : Int.gcd (paramA k * (2 * k - 1)) n = 1) :
    n ≠ (paramA k).natAbs ∧
      ((n : ZMod (paramA k).natAbs) ^ (((paramA k).natAbs - 1) / 3) = 1 ↔
        ∃ r : ZMod n, (modPoly n (depressedCubic (paramA k))).IsRoot r) := by
  let a : ℕ := (paramA k).natAbs
  have : Fact a.Prime := ⟨ha⟩
  have : Fact n.Prime := ⟨hn⟩
  have : IsCyclotomicExtension {a} ℚ (CyclotomicField a ℚ) :=
    CyclotomicField.isCyclotomicExtension a ℚ
  let ζ := IsCyclotomicExtension.zeta a ℚ (CyclotomicField a ℚ)
  have hζ : IsPrimitiveRoot ζ a := IsCyclotomicExtension.zeta_spec a ℚ (CyclotomicField a ℚ)
  obtain ⟨m, hm⟩ := IsCyclic.exists_generator (α := (ZMod a)ˣ)
  have hm_ord : orderOf m = a - 1 :=
    (ZMod.orderOf_eq_pred_iff_zpowers_eq_top m).mpr <| by ext x; simpa using hm x
  have ha_mod3 : a % 3 = 1 := (paramA_prime_data ha).2.1
  have ha_eq : (a : ℤ) = paramA k := (paramA_prime_data ha).1
  have hcop : IsCoprime (paramA k * (2 * k - 1)) (n : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  have hgcd_a : Int.gcd (paramA k) n = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp hcop.of_mul_left_left
  have hna : n ≠ a := by
    intro hna_eq
    have hdvd : (n : ℤ) ∣ paramA k := by rw [hna_eq, ha_eq]
    have hnat : n ∣ (paramA k).natAbs := Int.natCast_dvd.mp hdvd
    have hgcd_eq : Int.gcd (paramA k) n = n := by
      rw [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_eq_right hnat]
    rw [hgcd_a] at hgcd_eq
    exact hn.ne_one hgcd_eq.symm
  obtain ⟨θ, hmin⟩ := exists_integralPrimitiveElement_gaussianPeriodField ha hζ hm_ord
  have hndvd_discr : ¬ (n : ℤ) ∣ (minpoly ℤ θ.1).discr := by
    rw [hmin, depressedCubic_eq_cubic_toPoly, Cubic.toPoly_discr one_ne_zero,
      discr_depressedCubic_paramA]
    intro hdvd
    have hn_int : Prime (n : ℤ) := Nat.prime_iff_prime_int.mp hn
    have hdvd1 : (n : ℤ) ∣ paramA k * (2 * k - 1) := hn_int.dvd_of_dvd_pow hdvd
    have hnat : n ∣ (paramA k * (2 * k - 1)).natAbs := Int.natCast_dvd.mp hdvd1
    have hgcd_n : Int.gcd (paramA k * (2 * k - 1)) n = n := by
      rw [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_eq_right hnat]
    rw [hgcd] at hgcd_n
    exact hn.ne_one hgcd_n.symm
  have hndvd_exp : ¬ n ∣ NumberField.RingOfIntegers.exponent θ.1 :=
    TauCeti.NumberField.IntegralPrimitiveElement.not_dvd_exponent_of_not_dvd_discr_minpoly θ
      hndvd_discr
  have hkd :
      ((Ideal.span {(n : ℤ)}).primesOver (𝓞 (ZMod.gaussianPeriodField ζ a 3 m))).ncard =
        (NumberField.RingOfIntegers.monicFactorsMod θ.1 n).card :=
    RingOfIntegers.ncard_primesOver_eq_card_monicFactorsMod θ.1 hndvd_exp
  have hsplit_iff :
      ((Ideal.span {(n : ℤ)}).primesOver (𝓞 (ZMod.gaussianPeriodField ζ a 3 m))).ncard = 3 ↔
        (n : ZMod a) ^ ((a - 1) / 3) = 1 :=
    ZMod.ncard_primesOver_gaussianPeriodField_iff_pow_eq_one (by omega : 3 ∣ a - 1) hζ hm_ord hna
  refine ⟨hna, ?_⟩
  rw [← hsplit_iff, hkd]
  constructor
  · intro hcard
    exact exists_isRoot_of_card_monicFactorsMod_eq_three hmin hcard
  · rintro ⟨r₁, hr₁⟩
    obtain ⟨r₂, r₃, h12, h13, h23, hfac⟩ := modPoly_paramA_splits_three_distinct_of_isRoot hgcd hr₁
    have hfac' : (minpoly ℤ θ.1).map (Int.castRingHom (ZMod n)) =
        (X - C r₁) * (X - C r₂) * (X - C r₃) := by
      rw [hmin]
      exact hfac
    exact card_monicFactorsMod_eq_three_of_splits θ.1 h12 h13 h23 hfac'

/-- **Section 6 Unconditional Cubic Screening Theorem**: for every integer `k : ℤ` such that
`a = (paramA k).natAbs` is prime and every prime `n : ℕ`, if
`modX n (depressedCubic (paramA k)) ^ (n - 1) = 1` in `ModRing n (depressedCubic (paramA k))`,
then `n ^ ((a - 1) / 3) ≡ 1 [MOD a]`. -/
theorem screening_pow_modEq_one_of_modX_pow_sub_one_eq_one {k : ℤ}
    (ha : (paramA k).natAbs.Prime) {n : ℕ} (hn : n.Prime)
    (hB : modX n (depressedCubic (paramA k)) ^ (n - 1) = 1) :
    n ^ (((paramA k).natAbs - 1) / 3) ≡ 1 [MOD (paramA k).natAbs] := by
  have : Fact n.Prime := ⟨hn⟩
  have hgcd := gcd_discr_eq_one_of_modX_pow_sub_one_eq_one hn hB
  have hroot := exists_isRoot_modPoly_of_modX_pow_sub_one_eq_one hB
  have hpow : (n : ZMod (paramA k).natAbs) ^ (((paramA k).natAbs - 1) / 3) = 1 :=
    (prime_screening_setup ha hn hgcd).2.mpr hroot
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod (paramA k).natAbs),
    ZMod.natCast_eq_natCast_iff] at hpow
  exact hpow

/-- **Exact Section 6 Screening Equivalence**: when `a = (paramA k).natAbs` is prime, `n` is
prime, and `Int.gcd (paramA k * (2 * k - 1)) n = 1`, we have
`modX n (depressedCubic (paramA k)) ^ (n - 1) = 1 ↔ n ^ ((a - 1) / 3) ≡ 1 [MOD a]`. -/
theorem modX_pow_sub_one_eq_one_iff_pow_modEq_one {k : ℤ}
    (ha : (paramA k).natAbs.Prime) {n : ℕ} (hn : n.Prime)
    (hgcd : Int.gcd (paramA k * (2 * k - 1)) n = 1) :
    modX n (depressedCubic (paramA k)) ^ (n - 1) = 1 ↔
      n ^ (((paramA k).natAbs - 1) / 3) ≡ 1 [MOD (paramA k).natAbs] := by
  have : Fact n.Prime := ⟨hn⟩
  rw [prime_modX_pow_sub_one_eq_one_iff_exists_isRoot hgcd,
    ← (prime_screening_setup ha hn hgcd).2, ← Nat.cast_pow,
    ← Nat.cast_one (R := ZMod (paramA k).natAbs), ZMod.natCast_eq_natCast_iff]

/-- **Section 6 screening pass forces Section 5 reinforcement**: when `a = (paramA k).natAbs` is
prime, `n` is prime, `Int.gcd (paramA k * (2 * k - 1)) n = 1`, and
`¬ (n ^ ((a - 1) / 3) ≡ 1 [MOD a])`, then `B = x ^ (n - 1) ≠ 1` in
`ModRing n (depressedCubic (paramA k))` and the Section 5 reinforcement identity
`B ^ 2 + B + 1 = -x ^ 2 + x + paramA k` holds. -/
theorem reinforcement_of_not_pow_modEq_one {k : ℤ} (ha : (paramA k).natAbs.Prime)
    {n : ℕ} (hn : n.Prime) (hgcd : Int.gcd (paramA k * (2 * k - 1)) n = 1)
    (hnot : ¬ n ^ (((paramA k).natAbs - 1) / 3) ≡ 1 [MOD (paramA k).natAbs]) :
    let B := modX n (depressedCubic (paramA k)) ^ (n - 1)
    B ≠ 1 ∧
      B ^ 2 + B + 1 =
        -(modX n (depressedCubic (paramA k)) ^ 2) + modX n (depressedCubic (paramA k)) +
          (paramA k : ModRing n (depressedCubic (paramA k))) := by
  have : Fact n.Prime := ⟨hn⟩
  have hne : modX n (depressedCubic (paramA k)) ^ (n - 1) ≠ 1 := fun hB ↦
    hnot (screening_pow_modEq_one_of_modX_pow_sub_one_eq_one ha hn hB)
  exact ⟨hne, prime_reinforcement_of_ne_one hgcd hne⟩

/-! ### 5. Concrete Screening Witnesses and Hypothesis Sharpness -/

/-- Concrete screening witness at `n = 13`, `k = 0` (`a = paramA 0 = 7`):
`modX 13 (depressedCubic (paramA 0)) ^ 12 = 1` and `13 ^ 2 ≡ 1 [MOD 7]`. -/
theorem witness_screening_13_0 :
    Nat.Prime (paramA 0).natAbs ∧
      Nat.Prime 13 ∧
      modX 13 (depressedCubic (paramA 0)) ^ 12 = 1 ∧
      13 ^ (((paramA 0).natAbs - 1) / 3) ≡ 1 [MOD (paramA 0).natAbs] := by
  have ha : Nat.Prime (paramA 0).natAbs := by
    rw [paramA_zero]
    decide
  have h13 : Nat.Prime 13 := by decide
  have hB1 : modX 13 (depressedCubic (paramA 0)) ^ 12 = 1 :=
    witness_prime_dichotomy_split_13_0.2.2.2.1
  exact ⟨ha, h13, hB1, screening_pow_modEq_one_of_modX_pow_sub_one_eq_one ha h13 hB1⟩

/-- Sharpness of `Int.gcd (paramA k * (2 * k - 1)) n = 1` in the converse of the screening
equivalence: at `n = 5`, `k = 3` (`a = paramA 3 = 13`, prime), `5 ^ 4 ≡ 1 [MOD 13]` holds, yet
`modX 5 (depressedCubic 13) ^ 4 ≠ 1` because `5 ∣ 2 * 3 - 1`. -/
theorem witness_screening_converse_fails_5_3 :
    Nat.Prime (paramA 3).natAbs ∧
      Nat.Prime 5 ∧
      (paramA 3).natAbs = 13 ∧
      5 ^ (((paramA 3).natAbs - 1) / 3) ≡ 1 [MOD (paramA 3).natAbs] ∧
      modX 5 (depressedCubic 13) ^ 4 ≠ 1 := by
  have ha3 : paramA 3 = 13 := by
    rw [paramA_def]
    norm_num
  have hnat : (paramA 3).natAbs = 13 := by
    rw [ha3]
    decide
  have ha : Nat.Prime (paramA 3).natAbs := by
    rw [hnat]
    decide
  have h5 : Nat.Prime 5 := by decide
  have hmod : 5 ^ (((paramA 3).natAbs - 1) / 3) ≡ 1 [MOD (paramA 3).natAbs] := by
    rw [hnat]
    decide
  have hB_ne : modX 5 (depressedCubic 13) ^ 4 ≠ 1 := by
    have h := witness_gcd_disc_fails_dichotomy_5_3.2.2.2.1
    rwa [ha3] at h
  exact ⟨ha, h5, hnat, hmod, hB_ne⟩

/-- Concrete witness of a screening pass at `n = 11`, `k = 0` (`a = 7`):
`11 ^ 2 ≢ 1 [MOD 7]`, so `modX 11 (depressedCubic (paramA 0)) ^ 10 ≠ 1` and the Section 5
reinforcement congruence holds. -/
theorem witness_screening_rejects_11_0 :
    Nat.Prime (paramA 0).natAbs ∧
      Nat.Prime 11 ∧
      ¬ (11 ^ (((paramA 0).natAbs - 1) / 3) ≡ 1 [MOD (paramA 0).natAbs]) ∧
      modX 11 (depressedCubic (paramA 0)) ^ 10 ≠ 1 ∧
      let B := modX 11 (depressedCubic (paramA 0)) ^ 10
      B ^ 2 + B + 1 =
        -(modX 11 (depressedCubic (paramA 0)) ^ 2) + modX 11 (depressedCubic (paramA 0)) +
          (paramA 0 : ModRing 11 (depressedCubic (paramA 0))) := by
  have ha : Nat.Prime (paramA 0).natAbs := by
    rw [paramA_zero]
    decide
  have h11 : Nat.Prime 11 := by decide
  have hgcd : Int.gcd (paramA 0 * (2 * 0 - 1)) 11 = 1 := by
    rw [paramA_zero]
    decide
  have hnot : ¬ (11 ^ (((paramA 0).natAbs - 1) / 3) ≡ 1 [MOD (paramA 0).natAbs]) := by
    rw [paramA_zero]
    decide
  have hreinf := reinforcement_of_not_pow_modEq_one ha h11 hgcd hnot
  exact ⟨ha, h11, hnot, hreinf.1, hreinf.2⟩

end Screening

end Papers.arxiv_2505_02167
