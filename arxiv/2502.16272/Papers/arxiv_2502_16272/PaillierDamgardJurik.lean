module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William J Buchanan, Jamie Gilchrist, Zakwan
   Jaroucheh, Dmitri Timosenko, Nanik Ramchandani, Hisham Ali, "Privacy-Aware White and Black
   List Searching for Fraud Analysis", arXiv:2502.16272, https://arxiv.org/abs/2502.16272.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Crypto.Computational.Paillier.Finite
public import CslibFrontier.Crypto.Computational.Paillier.Security
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Paillier and Damgård–Jurik Homomorphic Encryption

This module formalizes Sections 3.1 (`main.tex:246-296`) and 3.6 (`main.tex:444-494`) of
`arXiv:2502.16272`:

- Direct reuse of `CslibFrontier.Crypto.Computational.Paillier` (`ciphertext`, `decryptNat`,
  `addCiphertexts`, `keyGen`, `encrypt`, `decrypt`, and IND-CPA security under DCR via
  `Cslib.Crypto.Paillier.DCR.indcpaOn_paillier`), extended with homomorphic subtraction and
  scalar multiplication (`main.tex:250-255`).
- General-base Paillier (`main.tex:257-295`) with Carmichael exponent `λ = lcm(p - 1, q - 1)`,
  arbitrary valid generator `g ∈ (ZMod (N^2))ˣ`, and `μ = L(g^λ mod N^2)⁻¹ mod N`, proving
  decryption correctness together with additive, subtractive, and scalar-multiplicative
  homomorphism.
- Concrete counterexample (`damgardJurik_literal_s_ge_two_counterexample`) showing that the
  compiled Eq. (39)–(40) expressions (`main.tex:465, 470`) fail for `s ≥ 2` (both `r^n` vs
  `r^(n^s)` and reducing `c^λ` modulo `n^2` instead of `n^(s+1)`).
- Full repaired general-`s` Damgård–Jurik cryptosystem (`s ≥ 1`) with recursive discrete-log
  extraction over `(ZMod (n^(s+1)))ˣ`, exact decryption correctness, additive/subtractive/scalar
  homomorphism for all `s ≥ 1`, and coincidence with Paillier at `s = 1` (`main.tex:473-493`).
-/

public section

namespace Papers.arxiv_2502_16272

open Cslib.Crypto

/-! ### Shared Semiprime Carmichael / Euler Exponentiation Lemma -/

private lemma pow_totient_modEq_one {r m : ℕ} (hm : 0 < m) (hcop : r.Coprime m) :
    r ^ m.totient ≡ 1 [MOD m] := by
  have : NeZero m := ⟨hm.ne'⟩
  have h1 : (ZMod.unitOfCoprime r hcop) ^ m.totient = 1 := ZMod.pow_totient _
  have h2 : ((r ^ m.totient : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    have hval := congrArg Units.val h1
    simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one,
      Nat.cast_pow, Nat.cast_one] using hval
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h2

/-- For distinct primes `p, q`, `n = p * q`, `λ = lcm (p - 1) (q - 1)`, any `s : ℕ`, and any
`r` coprime to `n`, we have `r ^ (n ^ s * λ) ≡ 1 [MOD n ^ (s + 1)]`.
Specializing `s = 0` yields Carmichael's theorem mod `n`, `s = 1` yields Paillier's noise
cancellation mod `n ^ 2`, and arbitrary `s ≥ 1` yields Damgård–Jurik's noise cancellation
mod `n ^ (s + 1)`. -/
theorem pow_semiprime_pow_mul_lcm_modEq_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (s : ℕ) {r : ℕ} (hr : r.Coprime (p * q)) :
    r ^ ((p * q) ^ s * Nat.lcm (p - 1) (q - 1)) ≡ 1 [MOD (p * q) ^ (s + 1)] := by
  have hpow_side : ∀ {a b : ℕ}, a.Prime → r.Coprime a →
      r ^ ((a * b) ^ s * Nat.lcm (a - 1) (b - 1)) ≡ 1 [MOD a ^ (s + 1)] := by
    intro a b ha hra
    have hra_pow : r.Coprime (a ^ (s + 1)) := hra.pow_right (s + 1)
    have heuler : r ^ (a ^ (s + 1)).totient ≡ 1 [MOD a ^ (s + 1)] :=
      pow_totient_modEq_one (pow_pos ha.pos (s + 1)) hra_pow
    have htot : (a ^ (s + 1)).totient = a ^ s * (a - 1) := by
      rw [Nat.totient_prime_pow ha (Nat.succ_pos s), Nat.succ_sub_one]
    have hdvd : a ^ s * (a - 1) ∣ (a * b) ^ s * Nat.lcm (a - 1) (b - 1) := by
      rw [mul_pow]
      exact mul_dvd_mul (dvd_mul_right (a ^ s) (b ^ s)) (Nat.dvd_lcm_left (a - 1) (b - 1))
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul]
    rw [htot] at heuler
    simpa only [one_pow] using heuler.pow k
  have hp_mod : r ^ ((p * q) ^ s * Nat.lcm (p - 1) (q - 1)) ≡ 1 [MOD p ^ (s + 1)] :=
    hpow_side hp (Nat.Coprime.coprime_mul_right_right hr)
  have hq_mod : r ^ ((p * q) ^ s * Nat.lcm (p - 1) (q - 1)) ≡ 1 [MOD q ^ (s + 1)] := by
    have hcomm : (p * q) ^ s * Nat.lcm (p - 1) (q - 1) =
        (q * p) ^ s * Nat.lcm (q - 1) (p - 1) := by
      rw [mul_comm p q, Nat.lcm_comm]
    rw [hcomm]
    exact hpow_side hq (Nat.Coprime.coprime_mul_left_right hr)
  have hcop_pq : (p ^ (s + 1)).Coprime (q ^ (s + 1)) :=
    ((Nat.coprime_primes hp hq).mpr hne).pow (s + 1) (s + 1)
  rw [mul_pow]
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_pq).mp ⟨hp_mod, hq_mod⟩

/-- The Paillier/Damgård–Jurik quotient function `L_N(x) = (x - 1) / N` (`main.tex:273, 462`). -/
def paillierL (N x : ℕ) : ℕ :=
  (x - 1) / N

/-! ### Section 3.1: `CslibFrontier` Paillier Recall, Subtraction, Scalar Mul & IND-CPA -/

/-- Recall of `CslibFrontier` Paillier IND-CPA privacy under DCR (`main.tex:246-256`). -/
theorem paillier_indcpa_of_dcr {gen : ℕ → Cslib.ProbComp BalancedModulus.Desc}
    (hsize : ∀ n, ∀ d ∈ (Cslib.ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n ↦ Cslib.ProbComp.eval (gen n)) :
    Encryption.INDCPAOn Paillier.validMessages Turing.MultiTapeTM.encNat
      (Paillier.keyGen gen) Paillier.encrypt :=
  Paillier.DCR.indcpaOn_paillier hsize hDCR

/-- Homomorphic subtraction on fixed-modulus `CslibFrontier` Paillier ciphertexts
(`main.tex:251, 255`): multiplying `c₁` by `c₂⁻¹` in `(ZMod (N ^ 2))ˣ` decrypts to
`m₁ - m₂` in `ZMod N`. -/
theorem paillierDecrypt_div {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    {m₁ m₂ : ZMod N} {c₁ c₂ : (ZMod (N ^ 2))ˣ}
    (hc₁ : c₁ ∈ (Cslib.ProbComp.eval (paillierEncrypt N m₁)).support)
    (hc₂ : c₂ ∈ (Cslib.ProbComp.eval (paillierEncrypt N m₂)).support) :
    paillierDecrypt N N.totient (c₁ * c₂⁻¹) = m₁ - m₂ := by
  have : NeZero (N ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne N)⟩
  obtain ⟨r₁, rfl⟩ := mem_support_paillierEncrypt.mp hc₁
  obtain ⟨r₂, rfl⟩ := mem_support_paillierEncrypt.mp hc₂
  have hmul :
      Paillier.oneAddPowHom N (.ofAdd m₁) * Paillier.powSelfHom N r₁ *
        (Paillier.oneAddPowHom N (.ofAdd m₂) * Paillier.powSelfHom N r₂)⁻¹ =
      Paillier.oneAddPowHom N (.ofAdd (m₁ - m₂)) * Paillier.powSelfHom N (r₁ * r₂⁻¹) := by
    rw [mul_inv, map_mul, map_inv, sub_eq_add_neg, ofAdd_add, map_mul, ofAdd_neg, map_inv]
    rw [mul_mul_mul_comm]
  rw [hmul]
  exact paillierDecrypt_oneAddPowHom_mul hcop (.ofAdd (m₁ - m₂)) (r₁ * r₂⁻¹)

/-- Homomorphic scalar multiplication on fixed-modulus `CslibFrontier` Paillier ciphertexts
(`main.tex:252, 255`): raising `c` to the power `k` in `(ZMod (N ^ 2))ˣ` decrypts to `k * m`
in `ZMod N`. -/
theorem paillierDecrypt_pow {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    {m : ZMod N} {c : (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (Cslib.ProbComp.eval (paillierEncrypt N m)).support) (k : ℕ) :
    paillierDecrypt N N.totient (c ^ k) = (k : ZMod N) * m := by
  have : NeZero (N ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne N)⟩
  obtain ⟨r, rfl⟩ := mem_support_paillierEncrypt.mp hc
  have hpow :
      (Paillier.oneAddPowHom N (.ofAdd m) * Paillier.powSelfHom N r) ^ k =
        Paillier.oneAddPowHom N (.ofAdd ((k : ZMod N) * m)) * Paillier.powSelfHom N (r ^ k) := by
    rw [mul_pow, ← map_pow (Paillier.oneAddPowHom N), ← map_pow (Paillier.powSelfHom N),
      ← ofAdd_nsmul, nsmul_eq_mul]
  rw [hpow]
  exact paillierDecrypt_oneAddPowHom_mul hcop (.ofAdd ((k : ZMod N) * m)) (r ^ k)

/-- Arithmetic Paillier subtraction `c₁ * c₂⁻¹ mod N ^ 2` on natural numbers. -/
def paillierSubNat (N c₁ c₂ : ℕ) : ℕ :=
  c₁ * ((c₂ : ZMod (N ^ 2))⁻¹).val % N ^ 2

/-- Word-level Paillier homomorphic subtraction (`main.tex:251, 255`): multiplies `ct₁` by the
modular inverse of `ct₂` modulo `N ^ 2` for public key `pk = N`. -/
def paillierSubCiphertexts (pk ct₁ ct₂ : List Bool) : List Bool :=
  Turing.MultiTapeTM.encNat
    (paillierSubNat (Turing.MultiTapeTM.ofBits pk) (Turing.MultiTapeTM.ofBits ct₁)
      (Turing.MultiTapeTM.ofBits ct₂))

/-- Word-level Paillier homomorphic scalar multiplication (`main.tex:252, 255`): raises `ct` to
the power `k` modulo `N ^ 2` for public key `pk = N`. -/
def paillierSmulCiphertext (pk ct : List Bool) (k : ℕ) : List Bool :=
  let N := Turing.MultiTapeTM.ofBits pk
  let c := Turing.MultiTapeTM.ofBits ct
  Turing.MultiTapeTM.encNat (c ^ k % N ^ 2)

/-- Canonical residue of `m₁ - m₂` in `ZMod N`, as a natural number in `[0, N)`. -/
def zmodSubVal (N m₁ m₂ : ℕ) : ℕ :=
  ((m₁ : ZMod N) - (m₂ : ZMod N)).val

/-- `zmodSubVal N m₁ m₂ = 0` iff `(m₁ : ZMod N) - (m₂ : ZMod N) = 0`. -/
theorem zmodSubVal_eq_zero_iff {N m₁ m₂ : ℕ} :
    zmodSubVal N m₁ m₂ = 0 ↔ (m₁ : ZMod N) - (m₂ : ZMod N) = 0 :=
  ZMod.val_eq_zero _

/-- Correctness of word-level Paillier homomorphic subtraction on `CslibFrontier.Paillier`
(`main.tex:251, 255`): decrypting `paillierSubCiphertexts pk ct₁ ct₂` returns
`((m₁ : ZMod N) - (m₂ : ZMod N)).val`. -/
theorem paillier_decrypt_subCiphertexts {gen : ℕ → Cslib.ProbComp BalancedModulus.Desc} {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (Cslib.ProbComp.eval (Paillier.keyGen gen n)).support)
    {m₁ m₂ : ℕ} {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (Cslib.ProbComp.eval (Paillier.encrypt n keys.1 m₁)).support)
    (hct₂ : ct₂ ∈ (Cslib.ProbComp.eval (Paillier.encrypt n keys.1 m₂)).support) :
    Paillier.decrypt keys.2 (paillierSubCiphertexts keys.1 ct₁ ct₂) =
      Turing.MultiTapeTM.encNat (zmodSubVal (Turing.MultiTapeTM.ofBits keys.1) m₁ m₂) := by
  obtain ⟨d, hk⟩ := Paillier.exists_of_mem_support_keyGen hkeys
  simp only [hk] at hct₁ hct₂ ⊢
  obtain ⟨r₁, hr₁, hct₁_eq⟩ := Paillier.exists_of_mem_support_encrypt hct₁
  obtain ⟨r₂, hr₂, hct₂_eq⟩ := Paillier.exists_of_mem_support_encrypt hct₂
  have hN0 : d.modulus ≠ 0 := NeZero.ne _
  have hN20 : d.modulus ^ 2 ≠ 0 := pow_ne_zero 2 hN0
  have : NeZero (d.modulus ^ 2) := ⟨hN20⟩
  let u₂ : (ZMod (d.modulus ^ 2))ˣ :=
    Paillier.oneAddUnit d.modulus ^ m₂ * (ZMod.unitOfCoprime r₂ (hr₂.pow_right 2)) ^ d.modulus
  have hc₂_eq : (Paillier.ciphertext d.modulus m₂ r₂ : ZMod (d.modulus ^ 2)) = (u₂ : ZMod _) := by
    rw [Paillier.natCast_ciphertext hN0]
    simp only [u₂, Units.val_mul, Units.val_pow_eq_pow_val, Paillier.coe_oneAddUnit,
      ZMod.coe_unitOfCoprime]
  have hinv_eq :
      (((Paillier.ciphertext d.modulus m₂ r₂ : ZMod (d.modulus ^ 2))⁻¹).val : ZMod (d.modulus ^ 2))
        = (u₂⁻¹ : (ZMod (d.modulus ^ 2))ˣ) := by
    rw [ZMod.natCast_zmod_val, hc₂_eq, ZMod.inv_coe_unit]
  set r₂_inv : ℕ := ((ZMod.unitOfCoprime r₂ (hr₂.pow_right 2))⁻¹ : (ZMod (d.modulus ^ 2))ˣ).val.val
  have hr₂_inv_cop : r₂_inv.Coprime d.modulus := by
    have hunit : IsUnit ((r₂_inv : ZMod (d.modulus ^ 2))) := by
      have hcast : (r₂_inv : ZMod (d.modulus ^ 2)) =
          ((ZMod.unitOfCoprime r₂ (hr₂.pow_right 2))⁻¹ : (ZMod (d.modulus ^ 2))ˣ) := by
        simp [r₂_inv]
      rw [hcast]
      exact Units.isUnit _
    have hcop2 : r₂_inv.Coprime (d.modulus ^ 2) := (ZMod.isUnit_iff_coprime _ _).mp hunit
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self d.modulus (by decide)) hcop2
  let mdiff : ℕ := ((m₁ : ZMod d.modulus) - (m₂ : ZMod d.modulus)).val
  have hmdiff_lt : mdiff < d.modulus := ZMod.val_lt _
  have hcast_prod :
      ((Paillier.ciphertext d.modulus m₁ r₁ *
          ((Paillier.ciphertext d.modulus m₂ r₂ : ZMod (d.modulus ^ 2))⁻¹).val %
            d.modulus ^ 2 : ℕ) : ZMod (d.modulus ^ 2)) =
        (1 + d.modulus) ^ mdiff * ((r₁ * r₂_inv : ℕ) : ZMod (d.modulus ^ 2)) ^ d.modulus := by
    rw [ZMod.natCast_mod, Nat.cast_mul, Paillier.natCast_ciphertext hN0, hinv_eq]
    have hu₂_inv : ((u₂⁻¹ : (ZMod (d.modulus ^ 2))ˣ) : ZMod (d.modulus ^ 2)) =
        ((Paillier.oneAddUnit d.modulus ^ m₂)⁻¹ : (ZMod (d.modulus ^ 2))ˣ) *
          (r₂_inv : ZMod (d.modulus ^ 2)) ^ d.modulus := by
      have hr2_pow_inv :
          (((ZMod.unitOfCoprime r₂ (hr₂.pow_right 2) ^ d.modulus)⁻¹ :
            (ZMod (d.modulus ^ 2))ˣ) : ZMod (d.modulus ^ 2)) =
            (r₂_inv : ZMod (d.modulus ^ 2)) ^ d.modulus := by
        rw [← inv_pow, Units.val_pow_eq_pow_val]
        simp only [r₂_inv, ZMod.natCast_zmod_val]
      simp only [u₂, mul_inv, Units.val_mul, hr2_pow_inv]
    have hpow_diff :
        (1 + (d.modulus : ZMod (d.modulus ^ 2))) ^ m₁ *
          ((Paillier.oneAddUnit d.modulus ^ m₂)⁻¹ : (ZMod (d.modulus ^ 2))ˣ) =
        (1 + (d.modulus : ZMod (d.modulus ^ 2))) ^ mdiff := by
      have h1 : (1 + (d.modulus : ZMod (d.modulus ^ 2))) ^ m₁ =
          ((Paillier.oneAddUnit d.modulus ^ m₁ : (ZMod (d.modulus ^ 2))ˣ) : ZMod (d.modulus ^ 2)) :=
        by simp [Paillier.coe_oneAddUnit]
      have h2 : (1 + (d.modulus : ZMod (d.modulus ^ 2))) ^ mdiff =
          ((Paillier.oneAddUnit d.modulus ^ mdiff : (ZMod (d.modulus ^ 2))ˣ) :
            ZMod (d.modulus ^ 2)) :=
        by simp [Paillier.coe_oneAddUnit]
      rw [h1, h2, ← Units.val_mul]
      congr 1
      have hhom : ∀ a : ℕ, Paillier.oneAddUnit d.modulus ^ a =
          Paillier.oneAddPowHom d.modulus (.ofAdd (a : ZMod d.modulus)) := by
        intro a
        rw [Paillier.oneAddPowHom_apply, toAdd_ofAdd, ZMod.val_natCast,
          Paillier.oneAddUnit_pow_mod]
      rw [hhom m₁, hhom m₂, hhom mdiff, ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add]
      congr 2
      simp only [mdiff, ZMod.natCast_zmod_val, sub_eq_add_neg]
    rw [hu₂_inv]
    calc (1 + (d.modulus : ZMod (d.modulus ^ 2))) ^ m₁ * (r₁ : ZMod (d.modulus ^ 2)) ^ d.modulus *
          (((Paillier.oneAddUnit d.modulus ^ m₂)⁻¹ : (ZMod (d.modulus ^ 2))ˣ) *
            (r₂_inv : ZMod (d.modulus ^ 2)) ^ d.modulus)
        = ((1 + (d.modulus : ZMod (d.modulus ^ 2))) ^ m₁ *
            ((Paillier.oneAddUnit d.modulus ^ m₂)⁻¹ : (ZMod (d.modulus ^ 2))ˣ)) *
          ((r₁ : ZMod (d.modulus ^ 2)) ^ d.modulus *
            (r₂_inv : ZMod (d.modulus ^ 2)) ^ d.modulus) := by ring
      _ = (1 + (d.modulus : ZMod (d.modulus ^ 2))) ^ mdiff *
          ((r₁ * r₂_inv : ℕ) : ZMod (d.modulus ^ 2)) ^ d.modulus := by
            rw [hpow_diff, ← mul_pow, ← Nat.cast_mul]
  simp only [hct₁_eq, hct₂_eq, paillierSubCiphertexts, Paillier.decrypt,
    Turing.MultiTapeTM.unframe_encPair, Turing.MultiTapeTM.dropFrame_encPair,
    Turing.MultiTapeTM.ofBits_encNat, d.totient_eq]
  dsimp only [paillierSubNat, zmodSubVal]
  congr 1
  exact (Paillier.decryptNat_eq d.one_lt_modulus d.coprime_totient
    (Nat.Coprime.mul_left hr₁ hr₂_inv_cop) hcast_prod).trans (Nat.mod_eq_of_lt hmdiff_lt)

/-- Correctness of word-level Paillier homomorphic scalar multiplication on
`CslibFrontier.Paillier` (`main.tex:252, 255`). -/
theorem paillier_decrypt_smulCiphertext {gen : ℕ → Cslib.ProbComp BalancedModulus.Desc} {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (Cslib.ProbComp.eval (Paillier.keyGen gen n)).support)
    {m : ℕ} {ct : List Bool}
    (hct : ct ∈ (Cslib.ProbComp.eval (Paillier.encrypt n keys.1 m)).support) (k : ℕ) :
    Paillier.decrypt keys.2 (paillierSmulCiphertext keys.1 ct k) =
      Turing.MultiTapeTM.encNat ((k * m) % Turing.MultiTapeTM.ofBits keys.1) := by
  obtain ⟨d, hk⟩ := Paillier.exists_of_mem_support_keyGen hkeys
  simp only [hk] at hct ⊢
  simp only [Turing.MultiTapeTM.ofBits_encNat]
  obtain ⟨r, hr, hct_eq⟩ := Paillier.exists_of_mem_support_encrypt hct
  have hN0 : d.modulus ≠ 0 := NeZero.ne _
  simp only [hct_eq, paillierSmulCiphertext, Paillier.decrypt,
    Turing.MultiTapeTM.unframe_encPair, Turing.MultiTapeTM.dropFrame_encPair,
    Turing.MultiTapeTM.ofBits_encNat, d.totient_eq]
  rw [Paillier.decryptNat_eq (m := k * m) (r := r ^ k) d.one_lt_modulus d.coprime_totient
    (hr.pow_left k)]
  rw [ZMod.natCast_mod, Nat.cast_pow, Paillier.natCast_ciphertext hN0]
  rw [mul_pow ((1 + (d.modulus : ZMod (d.modulus ^ 2))) ^ m)
    ((r : ZMod (d.modulus ^ 2)) ^ d.modulus) k,
    ← pow_mul, ← pow_mul, mul_comm m k, mul_comm d.modulus k, pow_mul, pow_mul, Nat.cast_pow]

/-! ### Section 3.1: General-Base Paillier (`main.tex:257-295`) -/

/-- General-base Paillier key pair matching `main.tex:257-273` (`N = p * q`,
`λ = lcm(p - 1, q - 1)`, arbitrary `g ∈ (ZMod (N^2))ˣ` such that `L(g^λ mod N^2)` is invertible
modulo `N`). -/
@[ext]
structure PaillierGeneralKey where
  /-- First prime factor `p`. -/
  p : ℕ
  /-- Second prime factor `q`. -/
  q : ℕ
  /-- Base generator `g ∈ (ZMod (N^2))ˣ`. -/
  g : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Primality of `q`. -/
  hq : q.Prime
  /-- Distinctness of `p` and `q`. -/
  hne : p ≠ q
  /-- `g` is coprime to `N = p * q` (hence a unit modulo `N ^ 2`). -/
  hg : g.Coprime (p * q)
  /-- Invertibility of `L(g^λ mod N^2)` modulo `N` (`main.tex:271`). -/
  hL_coprime : (paillierL (p * q) (g ^ Nat.lcm (p - 1) (q - 1) % (p * q) ^ 2)).Coprime (p * q)

namespace PaillierGeneralKey

/-- Public modulus `N = p * q` (`main.tex:259`). -/
def N (K : PaillierGeneralKey) : ℕ :=
  K.p * K.q

/-- Carmichael exponent `λ = lcm(p - 1, q - 1)` (`main.tex:261`). -/
def lambda (K : PaillierGeneralKey) : ℕ :=
  Nat.lcm (K.p - 1) (K.q - 1)

/-- `1 < K.N`. -/
theorem one_lt_N (K : PaillierGeneralKey) : 1 < K.N := by
  have hp2 := K.hp.two_le
  have hq2 := K.hq.two_le
  unfold N
  nlinarith

/-- `0 < K.N`. -/
theorem N_pos (K : PaillierGeneralKey) : 0 < K.N :=
  lt_trans Nat.zero_lt_one K.one_lt_N

/-- Private modular inverse `μ = (L(g^λ mod N^2))⁻¹ mod N` (`main.tex:271`). -/
def mu (K : PaillierGeneralKey) : ZMod K.N :=
  (paillierL K.N (K.g ^ K.lambda % K.N ^ 2) : ZMod K.N)⁻¹

/-- General-base Paillier encryption `c = g^m * r^N mod N^2` (`main.tex:277`). -/
def encrypt (K : PaillierGeneralKey) (m r : ℕ) : ZMod (K.N ^ 2) :=
  (K.g : ZMod (K.N ^ 2)) ^ m * (r : ZMod (K.N ^ 2)) ^ K.N

/-- Every valid general-base Paillier ciphertext is a unit in `ZMod (K.N ^ 2)`. -/
theorem isUnit_encrypt (K : PaillierGeneralKey) (m : ℕ) {r : ℕ} (hr : r.Coprime K.N) :
    IsUnit (K.encrypt m r) := by
  have : NeZero (K.N ^ 2) := ⟨(pow_pos K.N_pos 2).ne'⟩
  have hu_g : IsUnit (K.g : ZMod (K.N ^ 2)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (K.hg.pow_right 2)
  exact (hu_g.pow m).mul (((ZMod.isUnit_iff_coprime _ _).mpr (hr.pow_right 2)).pow K.N)

/-- General-base Paillier decryption `m = L(c^λ mod N^2) * μ mod N` (`main.tex:282`). -/
def decrypt (K : PaillierGeneralKey) (c : ZMod (K.N ^ 2)) : ZMod K.N :=
  (paillierL K.N (c ^ K.lambda).val : ZMod K.N) * K.mu

private lemma one_add_mul_pow_zmod_sq {N k : ℕ} (m : ℕ) :
    ((1 + (k : ZMod (N ^ 2)) * (N : ZMod (N ^ 2))) ^ m) =
      1 + ((m * k : ℕ) : ZMod (N ^ 2)) * (N : ZMod (N ^ 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ _ m, ih]
    have hN2 : (N : ZMod (N ^ 2)) * (N : ZMod (N ^ 2)) = 0 := by
      rw [← pow_two, ← Nat.cast_pow, ZMod.natCast_self]
    push_cast
    calc (1 + (m : ZMod (N ^ 2)) * k * N) * (1 + k * N)
        = 1 + ((m : ZMod (N ^ 2)) + 1) * k * N +
            (m : ZMod (N ^ 2)) * k * k * ((N : ZMod (N ^ 2)) * N) := by ring
      _ = 1 + ((m : ZMod (N ^ 2)) + 1) * k * N := by rw [hN2, mul_zero, add_zero]

private lemma paillierL_one_add_mul {N : ℕ} (hN : 1 < N) (k : ℕ) :
    (paillierL N ((1 + (k : ZMod (N ^ 2)) * (N : ZMod (N ^ 2))).val) : ZMod N) = (k : ZMod N) := by
  have hN0 : N ≠ 0 := by omega
  have : NeZero N := ⟨hN0⟩
  have : NeZero (N ^ 2) := ⟨pow_ne_zero 2 hN0⟩
  have hval : (1 + (k : ZMod (N ^ 2)) * (N : ZMod (N ^ 2))).val = 1 + (k % N) * N := by
    have hlt : 1 + (k % N) * N < N ^ 2 := by
      have hmod : k % N + 1 ≤ N := Nat.mod_lt k (by omega)
      have hmul : (k % N + 1) * N ≤ N * N := Nat.mul_le_mul_right N hmod
      rw [pow_two]
      nlinarith
    have hcast : ((1 + (k % N) * N : ℕ) : ZMod (N ^ 2)) =
        1 + (k : ZMod (N ^ 2)) * (N : ZMod (N ^ 2)) := by
      have hdiv : k = N * (k / N) + k % N := (Nat.div_add_mod k N).symm
      have hN2 : (N : ZMod (N ^ 2)) * (N : ZMod (N ^ 2)) = 0 := by
        rw [← pow_two, ← Nat.cast_pow, ZMod.natCast_self]
      conv_rhs => rw [hdiv]
      push_cast
      calc 1 + (k % N : ZMod (N ^ 2)) * N
          = 1 + ((N : ZMod (N ^ 2)) * N) * (k / N : ZMod (N ^ 2)) +
              (k % N : ZMod (N ^ 2)) * N := by rw [hN2, zero_mul, add_zero]
        _ = 1 + (N * (k / N : ZMod (N ^ 2)) + (k % N : ZMod (N ^ 2))) * N := by ring
    rw [← hcast, ZMod.val_natCast_of_lt hlt]
  rw [hval, paillierL, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by omega : 0 < N),
    ZMod.natCast_mod]

private lemma g_pow_lambda_eq_one_add_mul (K : PaillierGeneralKey) :
    ((K.g : ZMod (K.N ^ 2)) ^ K.lambda) =
      1 + ((paillierL K.N (K.g ^ K.lambda % K.N ^ 2) : ℕ) : ZMod (K.N ^ 2)) *
        (K.N : ZMod (K.N ^ 2)) := by
  have hmod1 : K.g ^ K.lambda ≡ 1 [MOD K.N] := by
    have h0 := pow_semiprime_pow_mul_lcm_modEq_one K.hp K.hq K.hne 0 K.hg
    simpa only [N, lambda, pow_zero, one_mul, zero_add, pow_one] using h0
  have hN_pos : 0 < K.N := K.N_pos
  have hN2_pos : 0 < K.N ^ 2 := pow_pos hN_pos 2
  have h1_le : 1 ≤ K.g ^ K.lambda % K.N ^ 2 := by
    have hrem : (K.g ^ K.lambda % K.N ^ 2) % K.N = 1 := by
      have hdvd : K.N ∣ K.N ^ 2 := dvd_pow_self K.N (by decide)
      rw [Nat.mod_mod_of_dvd _ hdvd]
      exact Eq.trans hmod1 (Nat.mod_eq_of_lt K.one_lt_N)
    by_contra h0
    have hz : K.g ^ K.lambda % K.N ^ 2 = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [hz, Nat.zero_mod] at hrem
    exact Nat.zero_ne_one hrem
  have hdvd_sub : K.N ∣ K.g ^ K.lambda % K.N ^ 2 - 1 := by
    have hdvd : K.N ∣ K.N ^ 2 := dvd_pow_self K.N (by decide)
    have hmod : K.g ^ K.lambda % K.N ^ 2 ≡ 1 [MOD K.N] :=
      (Nat.mod_modEq (K.g ^ K.lambda) (K.N ^ 2)).of_dvd hdvd |>.trans hmod1
    exact (Nat.modEq_iff_dvd' h1_le).mp hmod.symm
  have hnat_eq : K.g ^ K.lambda % K.N ^ 2 =
      1 + paillierL K.N (K.g ^ K.lambda % K.N ^ 2) * K.N := by
    rw [paillierL, Nat.div_mul_cancel hdvd_sub]
    omega
  have : NeZero (K.N ^ 2) := ⟨hN2_pos.ne'⟩
  calc ((K.g : ZMod (K.N ^ 2)) ^ K.lambda)
      = ((K.g ^ K.lambda % K.N ^ 2 : ℕ) : ZMod (K.N ^ 2)) := by
          rw [ZMod.natCast_mod, Nat.cast_pow]
    _ = ((1 + paillierL K.N (K.g ^ K.lambda % K.N ^ 2) * K.N : ℕ) : ZMod (K.N ^ 2)) :=
          congrArg (Nat.cast : ℕ → ZMod (K.N ^ 2)) hnat_eq
    _ = 1 + ((paillierL K.N (K.g ^ K.lambda % K.N ^ 2) : ℕ) : ZMod (K.N ^ 2)) *
          (K.N : ZMod (K.N ^ 2)) := by
          push_cast
          rfl

private lemma r_pow_N_pow_lambda_eq_one (K : PaillierGeneralKey) {r : ℕ} (hr : r.Coprime K.N) :
    ((r : ZMod (K.N ^ 2)) ^ K.N) ^ K.lambda = 1 := by
  have hmod : r ^ (K.N * K.lambda) ≡ 1 [MOD K.N ^ 2] := by
    have h1 := pow_semiprime_pow_mul_lcm_modEq_one K.hp K.hq K.hne 1 hr
    simpa only [N, lambda, pow_one] using h1
  have : NeZero (K.N ^ 2) := ⟨(pow_pos K.N_pos 2).ne'⟩
  rw [← pow_mul, ← Nat.cast_pow]
  have hcast : ((r ^ (K.N * K.lambda) : ℕ) : ZMod (K.N ^ 2)) = ((1 : ℕ) : ZMod (K.N ^ 2)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  simpa only [Nat.cast_one] using hcast

/-- **Correctness of general-base Paillier decryption (`main.tex:277-283`)**: for every message
`m : ℕ` and randomizer `r` coprime to `N`, `decrypt K (encrypt K m r) = (m : ZMod K.N)`. -/
theorem decrypt_encrypt (K : PaillierGeneralKey) (m : ℕ) {r : ℕ} (hr : r.Coprime K.N) :
    K.decrypt (K.encrypt m r) = (m : ZMod K.N) := by
  have : NeZero K.N := ⟨K.N_pos.ne'⟩
  have hpow : (K.encrypt m r) ^ K.lambda =
      1 + ((m * paillierL K.N (K.g ^ K.lambda % K.N ^ 2) : ℕ) : ZMod (K.N ^ 2)) *
        (K.N : ZMod (K.N ^ 2)) := by
    rw [encrypt, mul_pow, r_pow_N_pow_lambda_eq_one K hr, mul_one, ← pow_mul, mul_comm m K.lambda,
      pow_mul, g_pow_lambda_eq_one_add_mul K, one_add_mul_pow_zmod_sq]
  rw [decrypt, hpow, paillierL_one_add_mul K.one_lt_N, Nat.cast_mul, mul_assoc, mu]
  have hunit : IsUnit (paillierL K.N (K.g ^ K.lambda % K.N ^ 2) : ZMod K.N) :=
    (ZMod.isUnit_iff_coprime _ _).mpr K.hL_coprime
  rw [ZMod.mul_inv_of_unit _ hunit, mul_one]

/-- Additive homomorphism of general-base Paillier (`main.tex:250, 293-295`). -/
theorem decrypt_mul (K : PaillierGeneralKey) (m₁ m₂ : ℕ) {r₁ r₂ : ℕ}
    (hr₁ : r₁.Coprime K.N) (hr₂ : r₂.Coprime K.N) :
    K.decrypt (K.encrypt m₁ r₁ * K.encrypt m₂ r₂) = (m₁ : ZMod K.N) + (m₂ : ZMod K.N) := by
  have hprod : K.encrypt m₁ r₁ * K.encrypt m₂ r₂ = K.encrypt (m₁ + m₂) (r₁ * r₂) := by
    simp only [encrypt, pow_add, Nat.cast_mul, mul_pow]
    ring
  rw [hprod, decrypt_encrypt K (m₁ + m₂) (hr₁.mul_left hr₂), Nat.cast_add]

/-- Subtractive homomorphism of general-base Paillier (`main.tex:251, 255`): multiplying by the
modular inverse of `c₂` in `ZMod (K.N ^ 2)` decrypts to `(m₁ : ZMod K.N) - (m₂ : ZMod K.N)`. -/
theorem decrypt_div (K : PaillierGeneralKey) (m₁ m₂ : ℕ) {r₁ r₂ : ℕ}
    (hr₁ : r₁.Coprime K.N) (hr₂ : r₂.Coprime K.N) :
    K.decrypt (K.encrypt m₁ r₁ * (K.encrypt m₂ r₂)⁻¹) = (m₁ : ZMod K.N) - (m₂ : ZMod K.N) := by
  have : NeZero K.N := ⟨K.N_pos.ne'⟩
  have : NeZero (K.N ^ 2) := ⟨(pow_pos K.N_pos 2).ne'⟩
  have hunit₂ : IsUnit (K.encrypt m₂ r₂) := by
    have hg_u : IsUnit (K.g : ZMod (K.N ^ 2)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (K.hg.pow_right 2)
    have hr₂_u : IsUnit (r₂ : ZMod (K.N ^ 2)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (hr₂.pow_right 2)
    exact (hg_u.pow m₂).mul (hr₂_u.pow K.N)
  obtain ⟨u₂, hu₂⟩ := hunit₂
  have hinv_pow : ((K.encrypt m₂ r₂)⁻¹) ^ K.lambda = ((K.encrypt m₂ r₂) ^ K.lambda)⁻¹ := by
    rw [← hu₂, ZMod.inv_coe_unit, ← Units.val_pow_eq_pow_val, inv_pow, ← ZMod.inv_coe_unit,
      Units.val_pow_eq_pow_val]
  have hpow₂ : (K.encrypt m₂ r₂) ^ K.lambda =
      1 + ((m₂ * paillierL K.N (K.g ^ K.lambda % K.N ^ 2) : ℕ) : ZMod (K.N ^ 2)) *
        (K.N : ZMod (K.N ^ 2)) := by
    rw [encrypt, mul_pow, r_pow_N_pow_lambda_eq_one K hr₂, mul_one, ← pow_mul, mul_comm m₂ K.lambda,
      pow_mul, g_pow_lambda_eq_one_add_mul K, one_add_mul_pow_zmod_sq]
  let Lval : ℕ := paillierL K.N (K.g ^ K.lambda % K.N ^ 2)
  have hinv_one_add :
      (1 + ((m₂ * Lval : ℕ) : ZMod (K.N ^ 2)) * (K.N : ZMod (K.N ^ 2)))⁻¹ =
        1 + (((K.N - (m₂ * Lval) % K.N) : ℕ) : ZMod (K.N ^ 2)) * (K.N : ZMod (K.N ^ 2)) := by
    have hmul_one :
        (1 + ((m₂ * Lval : ℕ) : ZMod (K.N ^ 2)) * (K.N : ZMod (K.N ^ 2))) *
          (1 + (((K.N - (m₂ * Lval) % K.N) : ℕ) : ZMod (K.N ^ 2)) * (K.N : ZMod (K.N ^ 2))) =
            1 := by
      have hN2 : (K.N : ZMod (K.N ^ 2)) * (K.N : ZMod (K.N ^ 2)) = 0 := by
        rw [← pow_two, ← Nat.cast_pow, ZMod.natCast_self]
      have hsum_dvd : K.N ∣ m₂ * Lval + (K.N - (m₂ * Lval) % K.N) := by
        have hlt : (m₂ * Lval) % K.N < K.N := Nat.mod_lt _ K.N_pos
        have hdiv : m₂ * Lval = K.N * (m₂ * Lval / K.N) + (m₂ * Lval) % K.N :=
          (Nat.div_add_mod _ _).symm
        refine ⟨m₂ * Lval / K.N + 1, ?_⟩
        rw [mul_add, mul_one]
        omega
      obtain ⟨t, ht⟩ := hsum_dvd
      have hterm_zero :
          (((m₂ * Lval : ℕ) : ZMod (K.N ^ 2)) + ((K.N - (m₂ * Lval) % K.N : ℕ) : ZMod (K.N ^ 2))) *
            (K.N : ZMod (K.N ^ 2)) = 0 := by
        rw [← Nat.cast_add, ht, Nat.cast_mul, mul_assoc, mul_comm (t : ZMod (K.N ^ 2)),
          ← mul_assoc, hN2, zero_mul]
      calc (1 + ((m₂ * Lval : ℕ) : ZMod (K.N ^ 2)) * K.N) *
            (1 + ((K.N - (m₂ * Lval) % K.N : ℕ) : ZMod (K.N ^ 2)) * K.N)
          = 1 + (((m₂ * Lval : ℕ) : ZMod (K.N ^ 2)) +
              ((K.N - (m₂ * Lval) % K.N : ℕ) : ZMod (K.N ^ 2))) * K.N +
              ((m₂ * Lval : ℕ) : ZMod (K.N ^ 2)) *
              ((K.N - (m₂ * Lval) % K.N : ℕ) : ZMod (K.N ^ 2)) * (K.N * K.N) := by ring
        _ = 1 := by rw [hterm_zero, hN2, mul_zero, add_zero, add_zero]
    obtain ⟨v, hv⟩ := IsUnit.of_mul_eq_one _ hmul_one
    rw [← hv, ZMod.inv_coe_unit]
    have hmul_v : (v : ZMod (K.N ^ 2)) *
        (1 + (((K.N - (m₂ * Lval) % K.N) : ℕ) : ZMod (K.N ^ 2)) * (K.N : ZMod (K.N ^ 2))) = 1 := by
      rw [hv]; exact hmul_one
    calc ((v⁻¹ : (ZMod (K.N ^ 2))ˣ) : ZMod (K.N ^ 2))
        = (v⁻¹ : (ZMod (K.N ^ 2))ˣ) * ((v : ZMod (K.N ^ 2)) *
            (1 + (((K.N - (m₂ * Lval) % K.N) : ℕ) : ZMod (K.N ^ 2)) *
              (K.N : ZMod (K.N ^ 2)))) := by
            rw [hmul_v, mul_one]
      _ = 1 + (((K.N - (m₂ * Lval) % K.N) : ℕ) : ZMod (K.N ^ 2)) * (K.N : ZMod (K.N ^ 2)) := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hpow₁ : (K.encrypt m₁ r₁) ^ K.lambda =
      1 + ((m₁ * Lval : ℕ) : ZMod (K.N ^ 2)) * (K.N : ZMod (K.N ^ 2)) := by
    rw [encrypt, mul_pow, r_pow_N_pow_lambda_eq_one K hr₁, mul_one, ← pow_mul, mul_comm m₁ K.lambda,
      pow_mul, g_pow_lambda_eq_one_add_mul K, one_add_mul_pow_zmod_sq]
  have hpow_comb : (K.encrypt m₁ r₁ * (K.encrypt m₂ r₂)⁻¹) ^ K.lambda =
      1 + (((m₁ * Lval + (K.N - (m₂ * Lval) % K.N)) : ℕ) : ZMod (K.N ^ 2)) *
        (K.N : ZMod (K.N ^ 2)) := by
    rw [mul_pow, hinv_pow, hpow₁, hpow₂, hinv_one_add]
    have hN2 : (K.N : ZMod (K.N ^ 2)) * (K.N : ZMod (K.N ^ 2)) = 0 := by
      rw [← pow_two, ← Nat.cast_pow, ZMod.natCast_self]
    push_cast
    calc (1 + (m₁ : ZMod (K.N ^ 2)) * Lval * K.N) *
          (1 + ((K.N - (m₂ * Lval) % K.N : ℕ) : ZMod (K.N ^ 2)) * K.N)
        = 1 + ((m₁ : ZMod (K.N ^ 2)) * Lval +
            ((K.N - (m₂ * Lval) % K.N : ℕ) : ZMod (K.N ^ 2))) * K.N +
            (m₁ : ZMod (K.N ^ 2)) * Lval *
            ((K.N - (m₂ * Lval) % K.N : ℕ) : ZMod (K.N ^ 2)) * (K.N * K.N) := by ring
      _ = 1 + ((m₁ : ZMod (K.N ^ 2)) * Lval +
            ((K.N - (m₂ * Lval) % K.N : ℕ) : ZMod (K.N ^ 2))) * K.N := by
            rw [hN2, mul_zero, add_zero]
  rw [decrypt, hpow_comb, paillierL_one_add_mul K.one_lt_N, Nat.cast_add]
  have hsub_cast : ((K.N - (m₂ * Lval) % K.N : ℕ) : ZMod K.N) = -((m₂ * Lval : ℕ) : ZMod K.N) := by
    have hlt : (m₂ * Lval) % K.N ≤ K.N := (Nat.mod_lt _ K.N_pos).le
    rw [Nat.cast_sub hlt, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
  rw [hsub_cast, Nat.cast_mul, Nat.cast_mul, ← sub_eq_add_neg, ← sub_mul, mul_assoc, mu]
  have hunit : IsUnit (Lval : ZMod K.N) := (ZMod.isUnit_iff_coprime _ _).mpr K.hL_coprime
  rw [ZMod.mul_inv_of_unit _ hunit, mul_one]

/-- Scalar multiplication homomorphism of general-base Paillier (`main.tex:252, 255`). -/
theorem decrypt_pow (K : PaillierGeneralKey) (m k : ℕ) {r : ℕ} (hr : r.Coprime K.N) :
    K.decrypt ((K.encrypt m r) ^ k) = (k : ZMod K.N) * (m : ZMod K.N) := by
  have hpow : (K.encrypt m r) ^ k = K.encrypt (k * m) (r ^ k) := by
    simp only [encrypt]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m k, mul_comm K.N k, pow_mul, pow_mul,
      Nat.cast_pow]
  rw [hpow, decrypt_encrypt K (k * m) (hr.pow_left k), Nat.cast_mul]

end PaillierGeneralKey

/-! ### Section 3.6: Damgård–Jurik Counterexample (`s ≥ 2`) and Repaired General-`s` Scheme -/

/-- **Counterexample to compiled Damgård–Jurik Eqs. (39)–(40) (`main.tex:465, 470`) for `s ≥ 2`**:
with `p = 3`, `q = 5`, `n = 15`, `λ = lcm(2, 4) = 4`, `s = 2`, `g = 16`, and `μ = 4 mod 15`:
1. Encrypting `m = 15 < n ^ 2 = 225` with `r = 1` produces `c = 16 ^ 15 mod 15 ^ 3`, for which
   the literal decryption `L(c ^ λ mod n ^ 2) * μ mod n ^ 2` outputs `0 ≠ 15`.
2. For `r = 2` (coprime to `15`), `(r ^ n) ^ λ = 2 ^ 60 ≡ 226 ≠ 1 [MOD 15 ^ 3]`, showing that
   randomizing with `r ^ n` instead of `r ^ (n ^ s)` fails to cancel modulo `n ^ (s + 1)`. -/
theorem damgardJurik_literal_s_ge_two_counterexample :
    let p := 3
    let q := 5
    let n := p * q
    let lam := Nat.lcm (p - 1) (q - 1)
    let s := 2
    let g := 16
    let mu := 4
    p.Prime ∧ q.Prime ∧ p ≠ q ∧
    (paillierL n (g ^ lam % n ^ 2) * mu) % n = 1 ∧
    15 < n ^ s ∧
    (let c := g ^ 15 * 1 ^ n % n ^ (s + 1)
     paillierL n (c ^ lam % n ^ 2) * mu % n ^ s ≠ 15) ∧
    (Nat.Coprime 2 n ∧ (2 ^ n) ^ lam % n ^ (s + 1) ≠ 1) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  decide

/-- General-`s` Damgård–Jurik key pair (`s ≥ 1`) for odd distinct primes `p, q` with
`gcd(n, λ) = 1` (`main.tex:444-494`, repaired for arbitrary `s ≥ 1`). -/
@[ext]
structure DamgardJurikKey where
  /-- First odd prime `p`. -/
  p : ℕ
  /-- Second odd prime `q`. -/
  q : ℕ
  /-- Expansion parameter `s ≥ 1` (plaintext space `ZMod (n ^ s)`, ciphertext space
  `ZMod (n ^ (s + 1))`). -/
  s : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Primality of `q`. -/
  hq : q.Prime
  /-- Distinctness of `p` and `q`. -/
  hne : p ≠ q
  /-- `p` is odd (`2 < p`). -/
  hp2 : 2 < p
  /-- `q` is odd (`2 < q`). -/
  hq2 : 2 < q
  /-- `s ≥ 1`. -/
  hs : 1 ≤ s
  /-- `gcd(p * q, lcm(p - 1, q - 1)) = 1`. -/
  hcop : (p * q).Coprime (Nat.lcm (p - 1) (q - 1))

private lemma one_add_mul_pow_modEq_two_mul {n k m j : ℕ} :
    (1 + k * n ^ j) ^ m ≡ 1 + m * k * n ^ j [MOD n ^ (2 * j)] := by
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    have hstep :
        (1 + m * k * n ^ j) * (1 + k * n ^ j) =
          1 + (m + 1) * k * n ^ j + m * k * k * n ^ (2 * j) := by
      rw [two_mul, pow_add]
      ring
    have hmul : (1 + k * n ^ j) ^ (m + 1) ≡ (1 + m * k * n ^ j) * (1 + k * n ^ j)
        [MOD n ^ (2 * j)] := by
      rw [pow_succ]
      exact ih.mul_right (1 + k * n ^ j)
    refine hmul.trans ?_
    rw [hstep, Nat.ModEq, Nat.add_mul_mod_self_right]

private lemma one_add_pow_odd_modEq (n : ℕ) (hodd : Odd n) :
    (1 + n) ^ n ≡ 1 + n ^ 2 [MOD n ^ 3] := by
  rw [add_comm 1 n, add_pow]
  simp only [Nat.cast_id]
  have hge3 : 3 ≤ n + 1 ∨ n = 1 := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  rcases hge3 with h3 | rfl
  · have hsum_split :
        ∑ m ∈ Finset.range (n + 1), n ^ m * 1 ^ (n - m) * n.choose m =
          (1 + n ^ 2 + n.choose 2 * n ^ 2) +
            ∑ m ∈ (Finset.range (n + 1)).filter (3 ≤ ·), n ^ m * n.choose m := by
      have hdisj : Disjoint (Finset.range 3) ((Finset.range (n + 1)).filter (3 ≤ ·)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_range] at hx1
        rw [Finset.mem_filter] at hx2
        omega
      have hunion : Finset.range (n + 1) =
          Finset.range 3 ∪ (Finset.range (n + 1)).filter (3 ≤ ·) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
        omega
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj]
      have hfirst :
          ∑ m ∈ Finset.range 3, n ^ m * 1 ^ (n - m) * n.choose m =
            1 + n ^ 2 + n.choose 2 * n ^ 2 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          one_pow, mul_one, pow_zero, Nat.choose_zero_right, pow_one, Nat.choose_one_right]
        ring
      have hrest :
          ∑ m ∈ (Finset.range (n + 1)).filter (3 ≤ ·), n ^ m * 1 ^ (n - m) * n.choose m =
            ∑ m ∈ (Finset.range (n + 1)).filter (3 ≤ ·), n ^ m * n.choose m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [one_pow, mul_one]
      rw [hfirst, hrest]
    rw [hsum_split]
    have hchoose2 : n ^ 3 ∣ n.choose 2 * n ^ 2 := by
      obtain ⟨k, rfl⟩ := hodd
      have hc : (2 * k + 1).choose 2 = (2 * k + 1) * k := by
        rw [Nat.choose_two_right]
        have hsub : 2 * k + 1 - 1 = 2 * k := by omega
        rw [hsub, ← mul_assoc, mul_comm (2 * k + 1) 2, mul_assoc,
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      rw [hc]
      refine ⟨k, ?_⟩
      ring
    have htail : n ^ 3 ∣ ∑ m ∈ (Finset.range (n + 1)).filter (3 ≤ ·), n ^ m * n.choose m := by
      refine Finset.dvd_sum fun m hm ↦ ?_
      have hm3 : 3 ≤ m := (Finset.mem_filter.mp hm).2
      exact dvd_mul_of_dvd_left (pow_dvd_pow n hm3) _
    obtain ⟨a, ha⟩ := hchoose2
    obtain ⟨b, hb⟩ := htail
    rw [ha, hb]
    have htot : 1 + n ^ 2 + n ^ 3 * a + n ^ 3 * b = (1 + n ^ 2) + (a + b) * n ^ 3 := by ring
    rw [htot, Nat.ModEq, Nat.add_mul_mod_self_right]
  · decide

private lemma bernoulli_nat_le (n k : ℕ) : 1 + k * n ≤ (1 + n) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : (1 + k * n) * (1 + n) ≤ (1 + n) ^ k * (1 + n) := Nat.mul_le_mul_right _ ih
    have h2 : 1 + (k + 1) * n ≤ (1 + k * n) * (1 + n) := by
      have heq : (1 + k * n) * (1 + n) = 1 + (k + 1) * n + k * n * n := by ring
      omega
    exact le_trans h2 h1

private lemma one_add_pow_pow_modEq {n : ℕ} (hodd : Odd n) :
    ∀ j : ℕ, (1 + n) ^ (n ^ j) ≡ 1 + n ^ (j + 1) [MOD n ^ (j + 2)]
  | 0 => by simp [Nat.ModEq]
  | 1 => by simpa only [pow_one] using one_add_pow_odd_modEq n hodd
  | j + 2 => by
    have ih := one_add_pow_pow_modEq hodd (j + 1)
    have hpow_eq : (1 + n) ^ (n ^ (j + 2)) = ((1 + n) ^ (n ^ (j + 1))) ^ n := by
      rw [← pow_mul, ← pow_succ]
    rw [hpow_eq]
    have h1_le : 1 + n ^ (j + 2) ≤ (1 + n) ^ (n ^ (j + 1)) := by
      have hbin := bernoulli_nat_le n (n ^ (j + 1))
      simpa only [pow_succ] using hbin
    have hdvd : n ^ (j + 3) ∣ (1 + n) ^ (n ^ (j + 1)) - (1 + n ^ (j + 2)) :=
      (Nat.modEq_iff_dvd' h1_le).mp ih.symm
    obtain ⟨c, hc⟩ := hdvd
    have hexpr : (1 + n) ^ (n ^ (j + 1)) = 1 + (1 + c * n) * n ^ (j + 2) := by
      have hsub : (1 + n) ^ (n ^ (j + 1)) = 1 + n ^ (j + 2) + n ^ (j + 3) * c := by omega
      rw [hsub, pow_succ]
      ring
    rw [hexpr]
    have hstep : (1 + (1 + c * n) * n ^ (j + 2)) ^ n ≡
        1 + n * (1 + c * n) * n ^ (j + 2) [MOD n ^ (2 * (j + 2))] :=
      one_add_mul_pow_modEq_two_mul
    have hdvd_exp : n ^ (j + 4) ∣ n ^ (2 * (j + 2)) := pow_dvd_pow n (by omega)
    have hstep' := hstep.of_dvd hdvd_exp
    refine hstep'.trans ?_
    have hsimp : 1 + n * (1 + c * n) * n ^ (j + 2) = 1 + n ^ (j + 3) + c * n ^ (j + 4) := by
      rw [pow_succ _ (j + 3), pow_succ _ (j + 2)]
      ring
    rw [hsimp, Nat.ModEq, Nat.add_mul_mod_self_right]

private lemma one_add_pow_mul_pow_modEq {n : ℕ} (hodd : Odd n) (j q : ℕ) :
    (1 + n) ^ (q * n ^ j) ≡ 1 + q * n ^ (j + 1) [MOD n ^ (j + 2)] := by
  rw [mul_comm q (n ^ j), pow_mul]
  have h1 := (one_add_pow_pow_modEq hodd j).pow q
  have h2 : (1 + 1 * n ^ (j + 1)) ^ q ≡ 1 + q * 1 * n ^ (j + 1) [MOD n ^ (2 * (j + 1))] :=
    one_add_mul_pow_modEq_two_mul
  have h2' : (1 + n ^ (j + 1)) ^ q ≡ 1 + q * n ^ (j + 1) [MOD n ^ (j + 2)] := by
    simpa only [one_mul, mul_one] using
      h2.of_dvd (pow_dvd_pow n (by omega : j + 2 ≤ 2 * (j + 1)))
  exact h1.trans h2'

/-- Recursive Damgård–Jurik discrete-logarithm extraction (`main.tex:444-471`, repaired for
arbitrary `s ≥ 1`): given `y ≡ (1 + n)^x [MOD n^(j + 1)]`, recovers `x mod n^j`. -/
def djLog (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, y =>
    let a := djLog n j y
    let inv := (((1 + (n : ZMod (n ^ (j + 2)))) ^ a)⁻¹).val
    let u := (y * inv) % n ^ (j + 2)
    let d := (u - 1) / n ^ (j + 1) % n
    a + d * n ^ j

private lemma nat_mod_mul_split (x a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    x % (a * b) = x % a + (x / a % b) * a := by
  have h1 : x = a * (x / a) + x % a := (Nat.div_add_mod x a).symm
  have h2 : x / a = b * (x / a / b) + x / a % b := (Nat.div_add_mod (x / a) b).symm
  have hlt : x % a + (x / a % b) * a < a * b := by
    have hma : x % a < a := Nat.mod_lt x ha
    have hmb : x / a % b + 1 ≤ b := Nat.mod_lt (x / a) hb
    have hmul : (x / a % b + 1) * a ≤ b * a := Nat.mul_le_mul_right a hmb
    nlinarith
  have hx : x = (x % a + (x / a % b) * a) + (a * b) * (x / a / b) := by
    conv_lhs => rw [h1, h2]
    ring
  conv_lhs => rw [hx]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma djLog_eq_mod {n : ℕ} (hodd : Odd n) (hn : 2 < n) :
    ∀ (j y x : ℕ), y ≡ (1 + n) ^ x [MOD n ^ (j + 1)] → djLog n j y = x % n ^ j
  | 0, _, _, _ => by simp [djLog, Nat.mod_one]
  | j + 1, y, x, hy => by
    have hy_prev : y ≡ (1 + n) ^ x [MOD n ^ (j + 1)] :=
      hy.of_dvd (pow_dvd_pow n (Nat.le_succ (j + 1)))
    have ha : djLog n j y = x % n ^ j := djLog_eq_mod hodd hn j y x hy_prev
    set a := djLog n j y
    set q := x / n ^ j
    have hx_split : x = a + q * n ^ j := by
      rw [ha, mul_comm q (n ^ j)]
      exact (Nat.mod_add_div x (n ^ j)).symm
    have hpow_pos : 0 < n ^ (j + 2) := pow_pos (by omega) (j + 2)
    have : NeZero (n ^ (j + 2)) := ⟨hpow_pos.ne'⟩
    have hcop_base : (1 + n).Coprime (n ^ (j + 2)) := by
      rw [add_comm 1 n]
      exact (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left n)).pow_right (j + 2)
    have hu_base : IsUnit ((1 + (n : ZMod (n ^ (j + 2)))) ^ a) := by
      have h1 : IsUnit (((1 + n : ℕ) : ZMod (n ^ (j + 2)))) :=
        (ZMod.isUnit_iff_coprime _ _).mpr hcop_base
      simpa only [Nat.cast_add, Nat.cast_one] using h1.pow a
    let inv := (((1 + (n : ZMod (n ^ (j + 2)))) ^ a)⁻¹).val
    have hinv_mul :
        ((1 + (n : ZMod (n ^ (j + 2)))) ^ a) * (inv : ZMod (n ^ (j + 2))) = 1 := by
      simpa only [inv, ZMod.natCast_zmod_val] using ZMod.mul_inv_of_unit _ hu_base
    have hy_zmod : (y : ZMod (n ^ (j + 2))) = (1 + (n : ZMod (n ^ (j + 2)))) ^ x := by
      have := (ZMod.natCast_eq_natCast_iff y ((1 + n) ^ x) (n ^ (j + 2))).mpr hy
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using this
    have hu_zmod : ((y * inv % n ^ (j + 2) : ℕ) : ZMod (n ^ (j + 2))) =
        ((1 + (q % n) * n ^ (j + 1) : ℕ) : ZMod (n ^ (j + 2))) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, hy_zmod, hx_split,
        pow_add (1 + (n : ZMod (n ^ (j + 2)))) a (q * n ^ j)]
      have hcancel :
          (1 + (n : ZMod (n ^ (j + 2)))) ^ a * (1 + (n : ZMod (n ^ (j + 2)))) ^ (q * n ^ j) *
            (inv : ZMod (n ^ (j + 2))) =
          (1 + (n : ZMod (n ^ (j + 2)))) ^ (q * n ^ j) := by
        calc (1 + (n : ZMod (n ^ (j + 2)))) ^ a *
              (1 + (n : ZMod (n ^ (j + 2)))) ^ (q * n ^ j) * (inv : ZMod (n ^ (j + 2)))
            = ((1 + (n : ZMod (n ^ (j + 2)))) ^ a * (inv : ZMod (n ^ (j + 2)))) *
              (1 + (n : ZMod (n ^ (j + 2)))) ^ (q * n ^ j) := by ring
          _ = (1 + (n : ZMod (n ^ (j + 2)))) ^ (q * n ^ j) := by rw [hinv_mul, one_mul]
      rw [hcancel]
      have hlin := one_add_pow_mul_pow_modEq hodd j q
      have hlin_zmod : ((1 + (n : ZMod (n ^ (j + 2)))) ^ (q * n ^ j)) =
          ((1 + q * n ^ (j + 1) : ℕ) : ZMod (n ^ (j + 2))) := by
        have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hlin
        simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using this
      rw [hlin_zmod]
      have hq_div : q = n * (q / n) + q % n := (Nat.div_add_mod q n).symm
      have hmod_eq : 1 + q * n ^ (j + 1) ≡ 1 + (q % n) * n ^ (j + 1) [MOD n ^ (j + 2)] := by
        conv_lhs => rw [hq_div]
        have hrw : 1 + (n * (q / n) + q % n) * n ^ (j + 1) =
            1 + (q % n) * n ^ (j + 1) + (q / n) * n ^ (j + 2) := by
          rw [pow_succ]
          ring
        rw [hrw, Nat.ModEq, Nat.add_mul_mod_self_right]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_eq
    have hu_lt : 1 + (q % n) * n ^ (j + 1) < n ^ (j + 2) := by
      have hq_le : q % n + 1 ≤ n := Nat.mod_lt q (by omega)
      have hpow_ge : 2 ≤ n ^ (j + 1) := by
        calc 2 ≤ n := by omega
          _ = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ (j + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos j)
      have hstep : (q % n + 1) * n ^ (j + 1) ≤ n ^ (j + 2) := by
        conv_rhs => rw [pow_succ']
        exact Nat.mul_le_mul_right (n ^ (j + 1)) hq_le
      nlinarith
    have hu_eq : y * inv % n ^ (j + 2) = 1 + (q % n) * n ^ (j + 1) := by
      have h1 := congrArg ZMod.val hu_zmod
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hpow_pos), ZMod.val_natCast_of_lt hu_lt] at h1
      exact h1
    have hd_eq : (y * inv % n ^ (j + 2) - 1) / n ^ (j + 1) % n = q % n := by
      rw [hu_eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (pow_pos (by omega) (j + 1)),
        Nat.mod_mod]
    simp only [djLog]
    change a + ((y * inv % n ^ (j + 2) - 1) / n ^ (j + 1) % n) * n ^ j = x % n ^ (j + 1)
    rw [hd_eq, ha, pow_succ]
    exact (nat_mod_mul_split x (n ^ j) n (pow_pos (by omega) j) (by omega)).symm

namespace DamgardJurikKey

/-- Public modulus `n = p * q` (`main.tex:447`). -/
def n (K : DamgardJurikKey) : ℕ :=
  K.p * K.q

/-- Carmichael exponent `λ = lcm(p - 1, q - 1)` (`main.tex:449`). -/
def lambda (K : DamgardJurikKey) : ℕ :=
  Nat.lcm (K.p - 1) (K.q - 1)

/-- `K.n` is odd. -/
theorem n_odd (K : DamgardJurikKey) : Odd K.n :=
  (K.hp.odd_of_ne_two (by have := K.hp2; omega)).mul
    (K.hq.odd_of_ne_two (by have := K.hq2; omega))

/-- `2 < K.n`. -/
theorem two_lt_n (K : DamgardJurikKey) : 2 < K.n := by
  have hp2 := K.hp2
  have hq2 := K.hq2
  unfold n
  nlinarith

/-- `0 < K.n ^ K.s`. -/
theorem n_pow_s_pos (K : DamgardJurikKey) : 0 < K.n ^ K.s :=
  pow_pos (by have := K.two_lt_n; omega) K.s

/-- `0 < K.n ^ (K.s + 1)`. -/
theorem n_pow_succ_pos (K : DamgardJurikKey) : 0 < K.n ^ (K.s + 1) :=
  pow_pos (by have := K.two_lt_n; omega) (K.s + 1)

/-- Repaired general-`s` Damgård–Jurik encryption (`main.tex:465` repaired with `r ^ (n ^ s)`):
`c = (1 + n)^m * r^(n^s) mod n^(s+1)`. -/
def encrypt (K : DamgardJurikKey) (m r : ℕ) : ZMod (K.n ^ (K.s + 1)) :=
  (1 + (K.n : ZMod (K.n ^ (K.s + 1)))) ^ m * (r : ZMod (K.n ^ (K.s + 1))) ^ (K.n ^ K.s)

/-- Repaired general-`s` Damgård–Jurik decryption (`main.tex:470` repaired with recursive
extraction over `ZMod (n^(s+1))`): extracts `m * λ mod n^s` from `c^λ` and multiplies by
`λ⁻¹ mod n^s`. -/
def decrypt (K : DamgardJurikKey) (c : ZMod (K.n ^ (K.s + 1))) : ZMod (K.n ^ K.s) :=
  (djLog K.n K.s (c ^ K.lambda).val : ZMod (K.n ^ K.s)) * (K.lambda : ZMod (K.n ^ K.s))⁻¹

private lemma r_pow_ns_pow_lambda_eq_one (K : DamgardJurikKey) {r : ℕ} (hr : r.Coprime K.n) :
    ((r : ZMod (K.n ^ (K.s + 1))) ^ (K.n ^ K.s)) ^ K.lambda = 1 := by
  have hmod : r ^ (K.n ^ K.s * K.lambda) ≡ 1 [MOD K.n ^ (K.s + 1)] :=
    pow_semiprime_pow_mul_lcm_modEq_one K.hp K.hq K.hne K.s hr
  have : NeZero (K.n ^ (K.s + 1)) := ⟨K.n_pow_succ_pos.ne'⟩
  rw [← pow_mul, ← Nat.cast_pow]
  have h1 : ((r ^ (K.n ^ K.s * K.lambda) : ℕ) : ZMod (K.n ^ (K.s + 1))) =
      ((1 : ℕ) : ZMod (K.n ^ (K.s + 1))) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  simpa only [Nat.cast_one] using h1

/-- **Correctness of general-`s` Damgård–Jurik decryption** for every `s ≥ 1`, every plaintext
`m : ℕ`, and every randomizer `r` coprime to `n`. -/
theorem decrypt_encrypt (K : DamgardJurikKey) (m : ℕ) {r : ℕ} (hr : r.Coprime K.n) :
    K.decrypt (K.encrypt m r) = (m : ZMod (K.n ^ K.s)) := by
  have : NeZero (K.n ^ K.s) := ⟨K.n_pow_s_pos.ne'⟩
  have : NeZero (K.n ^ (K.s + 1)) := ⟨K.n_pow_succ_pos.ne'⟩
  have hpow : (K.encrypt m r) ^ K.lambda =
      (1 + (K.n : ZMod (K.n ^ (K.s + 1)))) ^ (m * K.lambda) := by
    rw [encrypt, mul_pow, r_pow_ns_pow_lambda_eq_one K hr, mul_one, ← pow_mul]
  have hval_mod : ((K.encrypt m r) ^ K.lambda).val ≡ (1 + K.n) ^ (m * K.lambda)
      [MOD K.n ^ (K.s + 1)] := by
    rw [hpow]
    have hcast : (((1 + K.n) ^ (m * K.lambda) : ℕ) : ZMod (K.n ^ (K.s + 1))) =
        (1 + (K.n : ZMod (K.n ^ (K.s + 1)))) ^ (m * K.lambda) := by
      push_cast; rfl
    rw [← hcast, ZMod.val_natCast]
    exact Nat.mod_modEq _ _
  rw [decrypt, djLog_eq_mod K.n_odd K.two_lt_n K.s _ (m * K.lambda) hval_mod,
    ZMod.natCast_mod, Nat.cast_mul, mul_assoc]
  have hunit : IsUnit (K.lambda : ZMod (K.n ^ K.s)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (K.hcop.symm.pow_right K.s)
  rw [ZMod.mul_inv_of_unit _ hunit, mul_one]

/-- Additive homomorphism of general-`s` Damgård–Jurik (`main.tex:482-484`). -/
theorem decrypt_mul (K : DamgardJurikKey) (m₁ m₂ : ℕ) {r₁ r₂ : ℕ}
    (hr₁ : r₁.Coprime K.n) (hr₂ : r₂.Coprime K.n) :
    K.decrypt (K.encrypt m₁ r₁ * K.encrypt m₂ r₂) =
      (m₁ : ZMod (K.n ^ K.s)) + (m₂ : ZMod (K.n ^ K.s)) := by
  have hprod : K.encrypt m₁ r₁ * K.encrypt m₂ r₂ = K.encrypt (m₁ + m₂) (r₁ * r₂) := by
    simp only [encrypt, pow_add, Nat.cast_mul, mul_pow]
    ring
  rw [hprod, decrypt_encrypt K (m₁ + m₂) (hr₁.mul_left hr₂), Nat.cast_add]

/-- Subtractive homomorphism of general-`s` Damgård–Jurik (`main.tex:488-493`): modular division
`C₁ * C₂⁻¹` in `ZMod (n ^ (s + 1))` decrypts to `m₁ - m₂` in `ZMod (n ^ s)`. -/
theorem decrypt_div (K : DamgardJurikKey) (m₁ m₂ : ℕ) {r₁ r₂ : ℕ}
    (hr₁ : r₁.Coprime K.n) (hr₂ : r₂.Coprime K.n) :
    K.decrypt (K.encrypt m₁ r₁ * (K.encrypt m₂ r₂)⁻¹) =
      (m₁ : ZMod (K.n ^ K.s)) - (m₂ : ZMod (K.n ^ K.s)) := by
  have : NeZero (K.n ^ K.s) := ⟨K.n_pow_s_pos.ne'⟩
  have : NeZero (K.n ^ (K.s + 1)) := ⟨K.n_pow_succ_pos.ne'⟩
  have hord : (1 + (K.n : ZMod (K.n ^ (K.s + 1)))) ^ (K.n ^ K.s) = 1 := by
    have h1 := one_add_pow_pow_modEq K.n_odd K.s
    have hdvd : K.n ^ (K.s + 1) ∣ K.n ^ (K.s + 2) := pow_dvd_pow K.n (Nat.le_succ _)
    have h2 : (1 + K.n) ^ (K.n ^ K.s) ≡ 1 [MOD K.n ^ (K.s + 1)] := by
      refine (h1.of_dvd hdvd).trans ?_
      rw [Nat.ModEq, Nat.add_mod_right]
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hcast
  let m₂_neg : ℕ := K.n ^ K.s - m₂ % K.n ^ K.s
  have hcop_r₂ : r₂.Coprime (K.n ^ (K.s + 1)) := hr₂.pow_right (K.s + 1)
  let r₂_inv : ℕ := ((ZMod.unitOfCoprime r₂ hcop_r₂)⁻¹ : (ZMod (K.n ^ (K.s + 1)))ˣ).val.val
  have hr₂_inv_cop : r₂_inv.Coprime K.n := by
    have hu : IsUnit (r₂_inv : ZMod (K.n ^ (K.s + 1))) := by
      have hcast : (r₂_inv : ZMod (K.n ^ (K.s + 1))) =
          ((ZMod.unitOfCoprime r₂ hcop_r₂)⁻¹ : (ZMod (K.n ^ (K.s + 1)))ˣ) := by
        simp [r₂_inv]
      rw [hcast]
      exact Units.isUnit _
    exact ((ZMod.isUnit_iff_coprime _ _).mp hu).coprime_dvd_right (dvd_pow_self K.n (by omega))
  have hinv_eq : (K.encrypt m₂ r₂)⁻¹ = K.encrypt m₂_neg r₂_inv := by
    have hmul_one : K.encrypt m₂ r₂ * K.encrypt m₂_neg r₂_inv = 1 := by
      have hsum_dvd : K.n ^ K.s ∣ m₂ + m₂_neg := by
        have hlt : m₂ % K.n ^ K.s < K.n ^ K.s := Nat.mod_lt _ K.n_pow_s_pos
        have hdiv : m₂ = K.n ^ K.s * (m₂ / K.n ^ K.s) + m₂ % K.n ^ K.s :=
          (Nat.div_add_mod _ _).symm
        refine ⟨m₂ / K.n ^ K.s + 1, ?_⟩
        rw [mul_add, mul_one]
        omega
      obtain ⟨t, ht⟩ := hsum_dvd
      have hbase_one : (1 + (K.n : ZMod (K.n ^ (K.s + 1)))) ^ (m₂ + m₂_neg) = 1 := by
        rw [ht, pow_mul, hord, one_pow]
      have hr_one : (r₂ : ZMod (K.n ^ (K.s + 1))) * (r₂_inv : ZMod (K.n ^ (K.s + 1))) = 1 := by
        have h1 : (r₂ : ZMod (K.n ^ (K.s + 1))) = (ZMod.unitOfCoprime r₂ hcop_r₂ : ZMod _) :=
          (ZMod.coe_unitOfCoprime r₂ hcop_r₂).symm
        have h2 : (r₂_inv : ZMod (K.n ^ (K.s + 1))) =
            ((ZMod.unitOfCoprime r₂ hcop_r₂)⁻¹ : (ZMod (K.n ^ (K.s + 1)))ˣ) := by
          simp [r₂_inv]
        rw [h1, h2, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      simp only [encrypt]
      calc (1 + (K.n : ZMod (K.n ^ (K.s + 1)))) ^ m₂ * (r₂ : ZMod _) ^ (K.n ^ K.s) *
            ((1 + (K.n : ZMod _)) ^ m₂_neg * (r₂_inv : ZMod _) ^ (K.n ^ K.s))
          = (1 + (K.n : ZMod _)) ^ (m₂ + m₂_neg) *
            ((r₂ : ZMod _) * (r₂_inv : ZMod _)) ^ (K.n ^ K.s) := by
              rw [pow_add, mul_pow]; ring
        _ = 1 := by rw [hbase_one, hr_one, one_pow, mul_one]
    obtain ⟨u, hu⟩ := IsUnit.of_mul_eq_one _ hmul_one
    rw [← hu, ZMod.inv_coe_unit]
    calc ((u⁻¹ : (ZMod (K.n ^ (K.s + 1)))ˣ) : ZMod (K.n ^ (K.s + 1)))
        = ((u⁻¹ : (ZMod (K.n ^ (K.s + 1)))ˣ) : ZMod (K.n ^ (K.s + 1))) *
            ((u : ZMod (K.n ^ (K.s + 1))) * K.encrypt m₂_neg r₂_inv) := by
            rw [hu, hmul_one, mul_one]
      _ = K.encrypt m₂_neg r₂_inv := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [hinv_eq, decrypt_mul K m₁ m₂_neg hr₁ hr₂_inv_cop]
  have hneg : (m₂_neg : ZMod (K.n ^ K.s)) = -(m₂ : ZMod (K.n ^ K.s)) := by
    have hlt : m₂ % K.n ^ K.s ≤ K.n ^ K.s := (Nat.mod_lt _ K.n_pow_s_pos).le
    simp only [m₂_neg, Nat.cast_sub hlt, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
  rw [hneg, sub_eq_add_neg]

/-- Scalar multiplication homomorphism of general-`s` Damgård–Jurik. -/
theorem decrypt_pow (K : DamgardJurikKey) (m k : ℕ) {r : ℕ} (hr : r.Coprime K.n) :
    K.decrypt ((K.encrypt m r) ^ k) = (k : ZMod (K.n ^ K.s)) * (m : ZMod (K.n ^ K.s)) := by
  have hpow : (K.encrypt m r) ^ k = K.encrypt (k * m) (r ^ k) := by
    simp only [encrypt]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m k, mul_comm (K.n ^ K.s) k, pow_mul, pow_mul,
      Nat.cast_pow]
  rw [hpow, decrypt_encrypt K (k * m) (hr.pow_left k), Nat.cast_mul]

end DamgardJurikKey

/-! ### Concrete Non-Degenerate Witnesses -/

/-- Non-degenerate intended-domain witness for `PaillierGeneralKey` with `p = 65537`,
`q = 65539` (so `N = 4295229443 > 2 ^ 32` supports 32-bit IPv4 matching) and `g = 1 + N`. -/
def paillierIPv4Key : PaillierGeneralKey where
  p := 65537
  q := 65539
  g := 1 + 65537 * 65539
  hp := by norm_num
  hq := by norm_num
  hne := by decide
  hg := by decide
  hL_coprime := by
    have hN : (65537 : ℕ) * 65539 = 4295229443 := by norm_num
    have hlam : Nat.lcm (65537 - 1) (65539 - 1) = 2147549184 := by decide
    have hbin : (1 + 4295229443) ^ 2147549184 % 4295229443 ^ 2 =
        1 + 2147549184 * 4295229443 := by
      have hmod := one_add_mul_pow_modEq_two_mul (n := 4295229443) (k := 1)
        (m := 2147549184) (j := 1)
      simp only [one_mul, mul_one, pow_one] at hmod
      have hlt : 1 + 2147549184 * 4295229443 < 4295229443 ^ 2 := by norm_num
      exact Eq.trans hmod (Nat.mod_eq_of_lt hlt)
    rw [hN, hlam, hbin, paillierL]
    decide

/-- `paillierIPv4Key.N` strictly exceeds `2 ^ 32`. -/
theorem paillierIPv4Key_N_gt_two_pow_32 : 2 ^ 32 < paillierIPv4Key.N := by
  unfold paillierIPv4Key PaillierGeneralKey.N
  norm_num

/-- Non-degenerate intended-domain witness for `DamgardJurikKey` with `s = 2`, `p = 257`,
`q = 263`, so `n ^ 2 = 4568545801 > 2 ^ 32` supports 32-bit IPv4 matching even with small
primes via higher-order expansion `s = 2`. -/
def damgardJurikIPv4Key : DamgardJurikKey where
  p := 257
  q := 263
  s := 2
  hp := by norm_num
  hq := by norm_num
  hne := by decide
  hp2 := by decide
  hq2 := by decide
  hs := by decide
  hcop := by decide

/-- `damgardJurikIPv4Key.n ^ 2` strictly exceeds `2 ^ 32`. -/
theorem damgardJurikIPv4Key_plaintext_gt_two_pow_32 :
    2 ^ 32 < damgardJurikIPv4Key.n ^ damgardJurikIPv4Key.s := by
  unfold damgardJurikIPv4Key DamgardJurikKey.n
  norm_num

end Papers.arxiv_2502_16272
