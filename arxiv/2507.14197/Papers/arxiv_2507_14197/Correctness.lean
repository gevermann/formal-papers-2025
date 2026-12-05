module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andriamifidisoa Ramamonjy, Rufine Marius
   Lalasoa, "DM-RSA: An Extension of RSA with Dual Modulus", arXiv:2507.14197 (v1),
   https://arxiv.org/abs/2507.14197v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2507_14197.DualModulusRSA

/-!
# DM-RSA Correctness, Factorization Equivalence, and Classical RSA Reduction

This module formalizes Point 3 (Correctness via CRT), Point 1 (Factorization Difficulty / Totient
Equivalence), and the black-box classical RSA security reduction of Theorem 2.3 (*DM-RSA Security*)
in Andriamifidisoa Ramamonjy and Rufine Marius Lalasoa, *DM-RSA: An Extension of RSA with Dual
Modulus* (`arXiv:2507.14197v1`).

Note that the computational-hardness assumption ("factoring $N_1$ or $N_2$ is computationally
difficult") is stated informally in the source preprint without a formal computational model; this
module proves the exact algebraic, number-theoretic, and black-box reduction theorems underlying
Theorem 2.3 (main statement and Points 1 and 3).

## Main declarations

- `Papers.arxiv_2507_14197.pow_modEq_self_of_prime_mul` and
  `Papers.arxiv_2507_14197.rsa_recover_mod`: single-modulus RSA recovery for all
  $z \in \mathbb{N}$.
- `Papers.arxiv_2507_14197.decrypt_encrypt_eq` and
  `Papers.arxiv_2507_14197.decrypt_encrypt_eq_of_primes`: Theorem 2.3 (Point 3),
  $D_{d_1, d_2}(E_k(z)) = z$ for all $z < N_1 N_2$.
- `Papers.arxiv_2507_14197.dmRsaEquiv`: bundled multiplicative equivalence
  $\mathbb{Z}/(N_1 N_2)\mathbb{Z} \simeq^* (\mathbb{Z}/N_1\mathbb{Z}) \times
  (\mathbb{Z}/N_2\mathbb{Z})$.
- `Papers.arxiv_2507_14197.prime_factors_eq_of_mul_and_totient` and
  `Papers.arxiv_2507_14197.recover_primes_of_mul_and_totient`: Theorem 2.3 (Point 1),
  uniqueness and constructive recovery of distinct prime factors $p < q$ from $(p q, \varphi(p q))$.
- `Papers.arxiv_2507_14197.rsa_invert_left_of_dmRsa_invert`,
  `Papers.arxiv_2507_14197.rsa_invert_right_of_dmRsa_invert`,
  `Papers.arxiv_2507_14197.exists_rsa_advantage_left_of_dmRsa_advantage`, and
  `Papers.arxiv_2507_14197.exists_rsa_advantage_right_of_dmRsa_advantage`: Theorem 2.3
  black-box reductions showing DM-RSA inversion is at least as hard as classical RSA inversion on
  each modulus.

## Source correspondence

- Theorem 2.3 (`DRSA-ENG-2.tex`, lines 106–120):
  - Main statement (lines 106–109): `rsa_invert_left_of_dmRsa_invert`,
    `rsa_invert_right_of_dmRsa_invert`, `exists_rsa_advantage_left_of_dmRsa_advantage`,
    `exists_rsa_advantage_right_of_dmRsa_advantage`.
  - Point 1 (Factorization Difficulty, line 114): `prime_sum_eq_of_totient`,
    `prime_factors_eq_of_mul_and_totient`, `prime_diff_sq_eq_of_totient`,
    `recover_primes_of_mul_and_totient`.
  - Point 3 (Correctness via CRT, line 116): `pow_modEq_self_of_prime_mul`, `rsa_recover_mod`,
    `decrypt_encrypt_mod`, `decrypt_encrypt_eq`, `decrypt_encrypt_eq_of_primes`,
    `encrypt_decrypt_eq`, `decryptZMod_encryptZMod`, `encryptZMod_decryptZMod`, `dmRsaEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_14197

/-! ### Single-Modulus RSA Correctness for Arbitrary Messages -/

/-- For a prime number $p$ and any nonzero exponent $m \equiv 1 \pmod{p - 1}$, every natural number
$z$ satisfies $z^m \equiv z \pmod p$. -/
theorem pow_modEq_self_of_prime {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hmod : m ≡ 1 [MOD p - 1]) (z : ℕ) :
    z ^ m ≡ z [MOD p] := by
  have h1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have hdvd : p - 1 ∣ m - 1 := (Nat.modEq_iff_dvd' h1).mp hmod.symm
  have hint := Int.ModEq.pow_eq_pow hp hdvd h1 Nat.zero_lt_one (z : ℤ)
  rw [pow_one, ← Nat.cast_pow, Int.natCast_modEq_iff] at hint
  exact hint

/-- If $p \neq q$ are distinct prime numbers and $k d \equiv 1 \pmod{(p - 1)(q - 1)}$, then
$k d \neq 0$. -/
theorem mul_ne_zero_of_modEq_one_of_prime_ne {p q k d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hkd : k * d ≡ 1 [MOD (p - 1) * (q - 1)]) :
    k * d ≠ 0 := by
  intro hzero
  have h2 : 2 ≤ (p - 1) * (q - 1) := two_le_sub_one_mul_sub_one_of_prime_ne hp hq hne
  rw [hzero, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at hkd
  omega

/-- Single-modulus RSA congruence: for any distinct prime numbers $p \neq q$ and exponents $k, d$
satisfying $k d \equiv 1 \pmod{(p - 1)(q - 1)}$, every natural number $z$ satisfies
$z^{k d} \equiv z \pmod{p q}$. -/
theorem pow_modEq_self_of_prime_mul {p q k d : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hkd : k * d ≡ 1 [MOD (p - 1) * (q - 1)]) (z : ℕ) :
    z ^ (k * d) ≡ z [MOD p * q] := by
  have hne0 : k * d ≠ 0 := mul_ne_zero_of_modEq_one_of_prime_ne hp hq hne hkd
  have hp_mod : z ^ (k * d) ≡ z [MOD p] :=
    pow_modEq_self_of_prime hp hne0 (hkd.of_dvd (dvd_mul_right (p - 1) (q - 1))) z
  have hq_mod : z ^ (k * d) ≡ z [MOD q] :=
    pow_modEq_self_of_prime hq hne0 (hkd.of_dvd (dvd_mul_left (q - 1) (p - 1))) z
  exact (Nat.modEq_and_modEq_iff_modEq_mul (coprime_of_prime_ne hp hq hne)).mp ⟨hp_mod, hq_mod⟩

/-- Single-modulus RSA decryption recovery on natural numbers: for distinct prime numbers $p \neq q$
and exponents $k, d$ with $k d \equiv 1 \pmod{(p - 1)(q - 1)}$, the ciphertext
$w = z^k \bmod (p q)$ satisfies $w^d \equiv z \pmod{p q}$. -/
theorem rsa_recover_modEq {p q k d : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hkd : k * d ≡ 1 [MOD (p - 1) * (q - 1)]) (z : ℕ) :
    (z ^ k % (p * q)) ^ d ≡ z [MOD p * q] := by
  calc
    (z ^ k % (p * q)) ^ d ≡ (z ^ k) ^ d [MOD p * q] := (Nat.mod_modEq (z ^ k) (p * q)).pow d
    _ = z ^ (k * d) := by rw [← pow_mul]
    _ ≡ z [MOD p * q] := pow_modEq_self_of_prime_mul hp hq hne hkd z

/-- Single-modulus RSA remainder identity: for distinct prime numbers $p \neq q$ and
$k d \equiv 1 \pmod{(p - 1)(q - 1)}$, $(z^k \bmod (p q))^d \bmod (p q) = z \bmod (p q)$. -/
theorem rsa_recover_mod {p q k d : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hkd : k * d ≡ 1 [MOD (p - 1) * (q - 1)]) (z : ℕ) :
    (z ^ k % (p * q)) ^ d % (p * q) = z % (p * q) :=
  rsa_recover_modEq hp hq hne hkd z

/-- Single-modulus RSA identity in the residue ring $\mathbb{Z}/(p q)\mathbb{Z}$: for distinct
primes $p \neq q$ and $k d \equiv 1 \pmod{(p - 1)(q - 1)}$, every residue
$x \in \mathbb{Z}/(p q)\mathbb{Z}$ satisfies $(x^k)^d = x$. -/
theorem zmod_pow_mul_eq_self {p q k d : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hkd : k * d ≡ 1 [MOD (p - 1) * (q - 1)]) (x : ZMod (p * q)) :
    (x ^ k) ^ d = x := by
  have : NeZero (p * q) := ⟨prime_mul_ne_zero hp hq⟩
  rw [← ZMod.natCast_zmod_val x, ← pow_mul, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
  exact pow_modEq_self_of_prime_mul hp hq hne hkd x.val

/-- Commuted single-modulus RSA identity in $\mathbb{Z}/(p q)\mathbb{Z}$: $(x^d)^k = x$. -/
theorem zmod_pow_mul_eq_self' {p q k d : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hkd : k * d ≡ 1 [MOD (p - 1) * (q - 1)]) (x : ZMod (p * q)) :
    (x ^ d) ^ k = x := by
  rw [← pow_mul, mul_comm d k, pow_mul]
  exact zmod_pow_mul_eq_self hp hq hne hkd x

/-! ### Theorem 2.3 (Point 3): DM-RSA Decryption Correctness via CRT -/

/-- **DM-RSA Decryption Congruence (Theorem 2.3, Point 3)**: For distinct prime pairs
$p_1 \neq q_1$ and $p_2 \neq q_2$ with coprime moduli $N_1 = p_1 q_1$ and $N_2 = p_2 q_2$, and
exponents $k, d_1, d_2$ satisfying $k d_1 \equiv 1 \pmod{(p_1 - 1)(q_1 - 1)}$ and
$k d_2 \equiv 1 \pmod{(p_2 - 1)(q_2 - 1)}$, decrypting the DM-RSA ciphertext $E_k(z)$ recovers $z$
modulo $N_1 N_2$. -/
theorem decrypt_encrypt_modEq {p₁ q₁ p₂ q₂ k d₁ d₂ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)]) (z : ℕ) :
    decrypt hcop d₁ d₂ (encrypt (p₁ * q₁) (p₂ * q₂) k z).1
      (encrypt (p₁ * q₁) (p₂ * q₂) k z).2 ≡ z [MOD (p₁ * q₁) * (p₂ * q₂)] := by
  apply (decrypt_modEq_unique hcop d₁ d₂
    (encrypt (p₁ * q₁) (p₂ * q₂) k z).1 (encrypt (p₁ * q₁) (p₂ * q₂) k z).2 z ?_ ?_).symm
  · rw [encrypt_fst]
    exact (rsa_recover_modEq hp₁ hq₁ hp₁q₁ hkd₁ z).symm
  · rw [encrypt_snd]
    exact (rsa_recover_modEq hp₂ hq₂ hp₂q₂ hkd₂ z).symm

/-- **DM-RSA Remainder Recovery (Theorem 2.3, Point 3)**: Under the DM-RSA key conditions,
$D_{d_1, d_2}(E_k(z)) = z \bmod (N_1 N_2)$ for every natural number $z$. -/
theorem decrypt_encrypt_mod {p₁ q₁ p₂ q₂ k d₁ d₂ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)]) (z : ℕ) :
    decrypt hcop d₁ d₂ (encrypt (p₁ * q₁) (p₂ * q₂) k z).1
      (encrypt (p₁ * q₁) (p₂ * q₂) k z).2 = z % ((p₁ * q₁) * (p₂ * q₂)) := by
  have hmod := decrypt_encrypt_modEq hp₁ hq₁ hp₁q₁ hp₂ hq₂ hp₂q₂ hcop hkd₁ hkd₂ z
  have hlt := decrypt_lt_mul hcop (prime_mul_ne_zero hp₁ hq₁) (prime_mul_ne_zero hp₂ hq₂) d₁ d₂
    (encrypt (p₁ * q₁) (p₂ * q₂) k z).1 (encrypt (p₁ * q₁) (p₂ * q₂) k z).2
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hmod

/-- **DM-RSA Exact Decryption Correctness (Theorem 2.3, Point 3)**: For any message
$z < N_1 N_2 = (p_1 q_1)(p_2 q_2)$, $D_{d_1, d_2}(E_k(z)) = z$. -/
theorem decrypt_encrypt_eq {p₁ q₁ p₂ q₂ k d₁ d₂ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    {z : ℕ} (hz : z < (p₁ * q₁) * (p₂ * q₂)) :
    decrypt hcop d₁ d₂ (encrypt (p₁ * q₁) (p₂ * q₂) k z).1
      (encrypt (p₁ * q₁) (p₂ * q₂) k z).2 = z := by
  rw [decrypt_encrypt_mod hp₁ hq₁ hp₁q₁ hp₂ hq₂ hp₂q₂ hcop hkd₁ hkd₂ z, Nat.mod_eq_of_lt hz]

/-- **End-to-End DM-RSA Correctness from Definition 2.1 Parameters**: Starting directly from four
pairwise distinct primes $p_1, q_1, p_2, q_2$ and a public exponent $k$ coprime to $\varphi(N_1)$
and $\varphi(N_2)$, the canonical private exponents $d_i = \mathrm{privateExponent}(\varphi(N_i),
k)$ invert encryption on every message $z < N_1 N_2$. -/
theorem decrypt_encrypt_eq_of_primes {p₁ q₁ p₂ q₂ k : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₂ : p₂.Prime) (hq₂ : q₂.Prime)
    (hp₁q₁ : p₁ ≠ q₁) (hp₂q₂ : p₂ ≠ q₂)
    (hp₁p₂ : p₁ ≠ p₂) (hp₁q₂ : p₁ ≠ q₂) (hq₁p₂ : q₁ ≠ p₂) (hq₁q₂ : q₁ ≠ q₂)
    (hk₁ : k.Coprime (p₁ * q₁).totient) (hk₂ : k.Coprime (p₂ * q₂).totient)
    {z : ℕ} (hz : z < (p₁ * q₁) * (p₂ * q₂)) :
    let hcop := coprime_prime_mul_prime_mul hp₁ hq₁ hp₂ hq₂ hp₁p₂ hp₁q₂ hq₁p₂ hq₁q₂
    let d₁ := privateExponent (p₁ * q₁).totient k
    let d₂ := privateExponent (p₂ * q₂).totient k
    let pk := publicKey p₁ q₁ p₂ q₂ k
    let sk := privateKey p₁ q₁ p₂ q₂ d₁ d₂
    decrypt hcop sk.2.2.1 sk.2.2.2
      (encrypt pk.1 pk.2.1 pk.2.2 z).1 (encrypt pk.1 pk.2.1 pk.2.2 z).2 = z := by
  have hkd₁ : k * privateExponent (p₁ * q₁).totient k ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)] := by
    rw [← totient_prime_mul hp₁ hq₁ hp₁q₁]
    exact mul_privateExponent_modEq_one hk₁
  have hkd₂ : k * privateExponent (p₂ * q₂).totient k ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)] := by
    rw [← totient_prime_mul hp₂ hq₂ hp₂q₂]
    exact mul_privateExponent_modEq_one hk₂
  dsimp only
  rw [publicKey_def, privateKey_def]
  exact decrypt_encrypt_eq hp₁ hq₁ hp₁q₁ hp₂ hq₂ hp₂q₂
    (coprime_prime_mul_prime_mul hp₁ hq₁ hp₂ hq₂ hp₁p₂ hp₁q₂ hq₁p₂ hq₁q₂) hkd₁ hkd₂ hz

/-- **DM-RSA Exact Encryption-of-Decryption Identity**: For any valid ciphertext pair
$(w_1, w_2)$ with $w_1 < N_1 = p_1 q_1$ and $w_2 < N_2 = p_2 q_2$,
$E_k(D_{d_1, d_2}(w_1, w_2)) = (w_1, w_2)$. -/
theorem encrypt_decrypt_eq {p₁ q₁ p₂ q₂ k d₁ d₂ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    {w₁ w₂ : ℕ} (hw₁ : w₁ < p₁ * q₁) (hw₂ : w₂ < p₂ * q₂) :
    encrypt (p₁ * q₁) (p₂ * q₂) k (decrypt hcop d₁ d₂ w₁ w₂) = (w₁, w₂) := by
  have hkd₁' : d₁ * k ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)] := by rwa [mul_comm d₁ k]
  have hkd₂' : d₂ * k ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)] := by rwa [mul_comm d₂ k]
  ext
  · simp only [encrypt_fst]
    calc
      (decrypt hcop d₁ d₂ w₁ w₂) ^ k % (p₁ * q₁)
        = (decrypt hcop d₁ d₂ w₁ w₂ % (p₁ * q₁)) ^ k % (p₁ * q₁) := by rw [Nat.pow_mod]
      _ = (w₁ ^ d₁ % (p₁ * q₁)) ^ k % (p₁ * q₁) := by rw [decrypt_mod_left]
      _ = w₁ % (p₁ * q₁) := rsa_recover_mod hp₁ hq₁ hp₁q₁ hkd₁' w₁
      _ = w₁ := Nat.mod_eq_of_lt hw₁
  · simp only [encrypt_snd]
    calc
      (decrypt hcop d₁ d₂ w₁ w₂) ^ k % (p₂ * q₂)
        = (decrypt hcop d₁ d₂ w₁ w₂ % (p₂ * q₂)) ^ k % (p₂ * q₂) := by rw [Nat.pow_mod]
      _ = (w₂ ^ d₂ % (p₂ * q₂)) ^ k % (p₂ * q₂) := by rw [decrypt_mod_right]
      _ = w₂ % (p₂ * q₂) := rsa_recover_mod hp₂ hq₂ hp₂q₂ hkd₂' w₂
      _ = w₂ := Nat.mod_eq_of_lt hw₂

/-- **Residue-Ring Left Inverse (`decryptZMod ∘ encryptZMod = id`)**: On
$\mathbb{Z}/(N_1 N_2)\mathbb{Z}$, `decryptZMod` is a left inverse to `encryptZMod`. -/
@[simp]
theorem decryptZMod_encryptZMod {p₁ q₁ p₂ q₂ k d₁ d₂ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    (z : ZMod ((p₁ * q₁) * (p₂ * q₂))) :
    decryptZMod hcop d₁ d₂ (encryptZMod (p₁ * q₁) (p₂ * q₂) k z) = z := by
  apply (ZMod.chineseRemainder hcop).injective
  rw [chineseRemainder_decryptZMod, encryptZMod_eq_chineseRemainder hcop]
  ext
  · exact zmod_pow_mul_eq_self hp₁ hq₁ hp₁q₁ hkd₁ (ZMod.chineseRemainder hcop z).1
  · exact zmod_pow_mul_eq_self hp₂ hq₂ hp₂q₂ hkd₂ (ZMod.chineseRemainder hcop z).2

/-- **Residue-Ring Right Inverse (`encryptZMod ∘ decryptZMod = id`)**: On
$(\mathbb{Z}/N_1\mathbb{Z}) \times (\mathbb{Z}/N_2\mathbb{Z})$, `encryptZMod` is a right inverse to
`decryptZMod`. -/
@[simp]
theorem encryptZMod_decryptZMod {p₁ q₁ p₂ q₂ k d₁ d₂ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    (w : ZMod (p₁ * q₁) × ZMod (p₂ * q₂)) :
    encryptZMod (p₁ * q₁) (p₂ * q₂) k (decryptZMod hcop d₁ d₂ w) = w := by
  rw [encryptZMod_eq_chineseRemainder hcop, chineseRemainder_decryptZMod]
  ext
  · exact zmod_pow_mul_eq_self' hp₁ hq₁ hp₁q₁ hkd₁ w.1
  · exact zmod_pow_mul_eq_self' hp₂ hq₂ hp₂q₂ hkd₂ w.2

/-- Bundled multiplicative equivalence
$\mathbb{Z}/(N_1 N_2)\mathbb{Z} \simeq^* (\mathbb{Z}/N_1\mathbb{Z}) \times
(\mathbb{Z}/N_2\mathbb{Z})$ induced by DM-RSA encryption and CRT decryption. -/
def dmRsaEquiv {p₁ q₁ p₂ q₂ k d₁ d₂ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)]) :
    ZMod ((p₁ * q₁) * (p₂ * q₂)) ≃* ZMod (p₁ * q₁) × ZMod (p₂ * q₂) where
  toFun := encryptZMod (p₁ * q₁) (p₂ * q₂) k
  invFun := decryptZMod hcop d₁ d₂
  left_inv := decryptZMod_encryptZMod hp₁ hq₁ hp₁q₁ hp₂ hq₂ hp₂q₂ hcop hkd₁ hkd₂
  right_inv := encryptZMod_decryptZMod hp₁ hq₁ hp₁q₁ hp₂ hq₂ hp₂q₂ hcop hkd₁ hkd₂
  map_mul' x y := by
    ext <;> simp [mul_pow]

@[simp, grind =]
lemma dmRsaEquiv_apply {p₁ q₁ p₂ q₂ k d₁ d₂ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    (z : ZMod ((p₁ * q₁) * (p₂ * q₂))) :
    dmRsaEquiv hp₁ hq₁ hp₁q₁ hp₂ hq₂ hp₂q₂ hcop hkd₁ hkd₂ z =
      encryptZMod (p₁ * q₁) (p₂ * q₂) k z := by rfl

@[simp, grind =]
lemma dmRsaEquiv_symm_apply {p₁ q₁ p₂ q₂ k d₁ d₂ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    (w : ZMod (p₁ * q₁) × ZMod (p₂ * q₂)) :
    (dmRsaEquiv hp₁ hq₁ hp₁q₁ hp₂ hq₂ hp₂q₂ hcop hkd₁ hkd₂).symm w =
      decryptZMod hcop d₁ d₂ w := by rfl

/-! ### Theorem 2.3 (Point 1): Factorization and Totient Equivalence -/

/-- **Sum of Prime Factors from Modulus and Totient (Theorem 2.3, Point 1)**: For distinct primes
$p \neq q$, the sum of the prime factors is determined by the modulus $N = p q$ and Euler's totient
$\varphi(N) = (p - 1)(q - 1)$ via $p + q = p q + 1 - \varphi(p q)$. -/
theorem prime_sum_eq_of_totient {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p + q = p * q + 1 - (p * q).totient := by
  rw [totient_prime_mul hp hq hne]
  have hp1 : 1 ≤ p := hp.one_le
  have hq1 : 1 ≤ q := hq.one_le
  have hle : (p - 1) * (q - 1) ≤ p * q + 1 := by
    calc
      (p - 1) * (q - 1) ≤ p * q := Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1)
      _ ≤ p * q + 1 := Nat.le_succ (p * q)
  zify [hle, hp1, hq1]
  ring

/-- **Uniqueness of Factorization from $(N, \varphi(N))$ (Theorem 2.3, Point 1)**: Any positive
integers $(p, q)$ and $(p', q')$ sharing the same product $p' q' = p q$ and the same totient factor
product $(p' - 1)(q' - 1) = (p - 1)(q - 1)$ consist of the exact same pair of factors. -/
theorem prime_factors_eq_of_mul_and_totient {p q p' q' : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hp' : 1 ≤ p') (hq' : 1 ≤ q')
    (hmul : p' * q' = p * q)
    (htot : (p' - 1) * (q' - 1) = (p - 1) * (q - 1)) :
    (p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p) := by
  have hmulZ : (p' : ℤ) * (q' : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hmul
  have htotZ : ((p' : ℤ) - 1) * ((q' : ℤ) - 1) = ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
    zify [hp, hq, hp', hq'] at htot
    exact htot
  have hsumZ : (p' : ℤ) + (q' : ℤ) = (p : ℤ) + (q : ℤ) := by
    linarith
  have hfactor : ((p' : ℤ) - (p : ℤ)) * ((p' : ℤ) - (q : ℤ)) = 0 := by
    calc
      ((p' : ℤ) - (p : ℤ)) * ((p' : ℤ) - (q : ℤ))
        = (p' : ℤ) * ((p' : ℤ) - ((p : ℤ) + (q : ℤ))) + (p : ℤ) * (q : ℤ) := by ring
      _ = (p' : ℤ) * ((p' : ℤ) - ((p' : ℤ) + (q' : ℤ))) + (p' : ℤ) * (q' : ℤ) := by
          rw [← hsumZ, ← hmulZ]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hfactor with h1 | h2
  · left
    have hp_eq : p' = p := by omega
    refine ⟨hp_eq, ?_⟩
    omega
  · right
    have hp_eq : p' = q := by omega
    refine ⟨hp_eq, ?_⟩
    omega

/-- **Discriminant Identity for Semiprime Factorization (Theorem 2.3, Point 1)**: For primes
$p < q$ with $N = p q$ and $s = N + 1 - \varphi(N)$, the quadratic discriminant satisfies
$s^2 - 4 N = (q - p)^2$. -/
theorem prime_diff_sq_eq_of_totient {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    (p * q + 1 - (p * q).totient) ^ 2 - 4 * (p * q) = (q - p) ^ 2 := by
  rw [← prime_sum_eq_of_totient hp hq (Nat.ne_of_lt hlt)]
  have hle : 4 * (p * q) ≤ (p + q) ^ 2 := by
    zify
    nlinarith
  zify [hle, Nat.le_of_lt hlt]
  ring

/-- **Constructive Factorization from $(N, \varphi(N))$ (Theorem 2.3, Point 1)**: Given $N = p q$
and Euler's totient $\varphi(N)$ for distinct primes $p < q$, letting $s = N + 1 - \varphi(N)$ and
$\delta = \lfloor \sqrt{s^2 - 4 N} \rfloor$, the prime factors are recovered directly by
$p = (s - \delta)/2$ and $q = (s + \delta)/2$. -/
theorem recover_primes_of_mul_and_totient {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    let s := p * q + 1 - (p * q).totient
    let δ := Nat.sqrt (s ^ 2 - 4 * (p * q))
    (s - δ) / 2 = p ∧ (s + δ) / 2 = q := by
  have hs : p * q + 1 - (p * q).totient = p + q :=
    (prime_sum_eq_of_totient hp hq (Nat.ne_of_lt hlt)).symm
  have hδ : Nat.sqrt ((p * q + 1 - (p * q).totient) ^ 2 - 4 * (p * q)) = q - p := by
    rw [prime_diff_sq_eq_of_totient hp hq hlt, sq, Nat.sqrt_eq]
  dsimp only
  rw [hδ, hs]
  omega

/-! ### Theorem 2.3: Black-Box Reduction from Classical RSA to DM-RSA -/

/-- **Exact Single-Query Reduction from Classical RSA on $N_1$ to DM-RSA (Theorem 2.3)**: If
$\gcd(N_1, N_2) = 1$ and `A` inverts DM-RSA encryption on $\mathbb{Z}/(N_1 N_2)\mathbb{Z}$, then
for any chosen $r_2 \in \mathbb{Z}/N_2\mathbb{Z}$, projecting `A (w₁, r₂ ^ k)` modulo $N_1$
inverts classical RSA encryption $x \mapsto x^k$ on $\mathbb{Z}/N_1\mathbb{Z}$. -/
theorem rsa_invert_left_of_dmRsa_invert {N₁ N₂ k : ℕ} (hcop : N₁.Coprime N₂)
    (A : ZMod N₁ × ZMod N₂ → ZMod (N₁ * N₂))
    (hA : ∀ z : ZMod (N₁ * N₂), A (encryptZMod N₁ N₂ k z) = z)
    (r₂ : ZMod N₂) (x : ZMod N₁) :
    ZMod.castHom (dvd_mul_right N₁ N₂) (ZMod N₁) (A (x ^ k, r₂ ^ k)) = x := by
  let z := (ZMod.chineseRemainder hcop).symm (x, r₂)
  have hz : encryptZMod N₁ N₂ k z = (x ^ k, r₂ ^ k) := by
    rw [encryptZMod_eq_chineseRemainder hcop]
    simp [z]
  rw [← hz, hA z, ← chineseRemainder_fst hcop z]
  simp [z]

/-- **Exact Single-Query Reduction from Classical RSA on $N_2$ to DM-RSA (Theorem 2.3)**:
Symmetric reduction recovering classical RSA plaintexts modulo $N_2$ from any DM-RSA inverter. -/
theorem rsa_invert_right_of_dmRsa_invert {N₁ N₂ k : ℕ} (hcop : N₁.Coprime N₂)
    (A : ZMod N₁ × ZMod N₂ → ZMod (N₁ * N₂))
    (hA : ∀ z : ZMod (N₁ * N₂), A (encryptZMod N₁ N₂ k z) = z)
    (r₁ : ZMod N₁) (x : ZMod N₂) :
    ZMod.castHom (dvd_mul_left N₂ N₁) (ZMod N₂) (A (r₁ ^ k, x ^ k)) = x := by
  let z := (ZMod.chineseRemainder hcop).symm (r₁, x)
  have hz : encryptZMod N₁ N₂ k z = (r₁ ^ k, x ^ k) := by
    rw [encryptZMod_eq_chineseRemainder hcop]
    simp [z]
  rw [← hz, hA z, ← chineseRemainder_snd hcop z]
  simp [z]

/-- **Quantitative Advantage Reduction for First Modulus $N_1$ (Theorem 2.3)**: For any adversary
`A : ZMod N₁ × ZMod N₂ → ZMod (N₁ * N₂)` with coprime nonzero moduli $N_1, N_2$, there exists
$r_2 \in \mathbb{Z}/N_2\mathbb{Z}$ such that the single-query reduction
$w_1 \mapsto A(w_1, r_2^k) \bmod N_1$ inverts classical RSA on $\mathbb{Z}/N_1\mathbb{Z}$ with
uniform success fraction at least that of `A` on DM-RSA:
$\#\{z \mid A(E_k(z)) = z\} \le N_2 \cdot \#\{x \mid A(x^k, r_2^k) \bmod N_1 = x\}$. -/
theorem exists_rsa_advantage_left_of_dmRsa_advantage {N₁ N₂ k : ℕ}
    (hN₁ : N₁ ≠ 0) (hN₂ : N₂ ≠ 0) (hcop : N₁.Coprime N₂)
    (A : ZMod N₁ × ZMod N₂ → ZMod (N₁ * N₂)) :
    ∃ r₂ : ZMod N₂,
      Nat.card {z : ZMod (N₁ * N₂) // A (encryptZMod N₁ N₂ k z) = z} ≤
        N₂ * Nat.card {x : ZMod N₁ //
          ZMod.castHom (dvd_mul_right N₁ N₂) (ZMod N₁) (A (x ^ k, r₂ ^ k)) = x} := by
  have : NeZero N₁ := ⟨hN₁⟩
  have : NeZero N₂ := ⟨hN₂⟩
  have : NeZero (N₁ * N₂) := ⟨mul_ne_zero hN₁ hN₂⟩
  let e := (ZMod.chineseRemainder hcop).toEquiv
  let f : ZMod N₂ → ℕ := fun r₂ =>
    (Finset.univ.filter fun x : ZMod N₁ =>
      ZMod.castHom (dvd_mul_right N₁ N₂) (ZMod N₁) (A (x ^ k, r₂ ^ k)) = x).card
  have hsum :
      (Finset.univ.filter fun z : ZMod (N₁ * N₂) => A (encryptZMod N₁ N₂ k z) = z).card ≤
        ∑ r₂ : ZMod N₂, f r₂ := by
    have hcard :
        (Finset.univ.filter fun z : ZMod (N₁ * N₂) => A (encryptZMod N₁ N₂ k z) = z).card =
          (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ =>
            A (p.1 ^ k, p.2 ^ k) = e.symm p).card := by
      refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        change A ((ZMod.chineseRemainder hcop z).1 ^ k, (ZMod.chineseRemainder hcop z).2 ^ k) =
          e.symm (e z)
        rw [← encryptZMod_eq_chineseRemainder hcop k z, hz]
        exact (e.symm_apply_apply z).symm
      · intro z₁ _ z₂ _ h
        exact e.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [encryptZMod_eq_chineseRemainder hcop]
        simpa [e] using hp
    have hsub :
        (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ =>
          A (p.1 ^ k, p.2 ^ k) = e.symm p) ⊆
        (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ =>
          ZMod.castHom (dvd_mul_right N₁ N₂) (ZMod N₁) (A (p.1 ^ k, p.2 ^ k)) = p.1) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [hp, ← chineseRemainder_fst hcop (e.symm p)]
      exact congr_arg Prod.fst (e.apply_symm_apply p)
    rw [hcard]
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    exact (Finset.card_filter _ _).symm
  obtain ⟨r₂, _, hr₂⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod N₂)) f
    Finset.univ_nonempty
  refine ⟨r₂, ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine hsum.trans ?_
  calc
    ∑ r : ZMod N₂, f r ≤ ∑ _r : ZMod N₂, f r₂ := Finset.sum_le_sum fun r _ => hr₂ r (by simp)
    _ = N₂ * f r₂ := by simp [ZMod.card]

/-- **Quantitative Advantage Reduction for Second Modulus $N_2$ (Theorem 2.3)**: Symmetric
single-query advantage reduction onto classical RSA modulo $N_2$. -/
theorem exists_rsa_advantage_right_of_dmRsa_advantage {N₁ N₂ k : ℕ}
    (hN₁ : N₁ ≠ 0) (hN₂ : N₂ ≠ 0) (hcop : N₁.Coprime N₂)
    (A : ZMod N₁ × ZMod N₂ → ZMod (N₁ * N₂)) :
    ∃ r₁ : ZMod N₁,
      Nat.card {z : ZMod (N₁ * N₂) // A (encryptZMod N₁ N₂ k z) = z} ≤
        N₁ * Nat.card {x : ZMod N₂ //
          ZMod.castHom (dvd_mul_left N₂ N₁) (ZMod N₂) (A (r₁ ^ k, x ^ k)) = x} := by
  have : NeZero N₁ := ⟨hN₁⟩
  have : NeZero N₂ := ⟨hN₂⟩
  have : NeZero (N₁ * N₂) := ⟨mul_ne_zero hN₁ hN₂⟩
  let e := (ZMod.chineseRemainder hcop).toEquiv
  let f : ZMod N₁ → ℕ := fun r₁ =>
    (Finset.univ.filter fun x : ZMod N₂ =>
      ZMod.castHom (dvd_mul_left N₂ N₁) (ZMod N₂) (A (r₁ ^ k, x ^ k)) = x).card
  have hsum :
      (Finset.univ.filter fun z : ZMod (N₁ * N₂) => A (encryptZMod N₁ N₂ k z) = z).card ≤
        ∑ r₁ : ZMod N₁, f r₁ := by
    have hcard :
        (Finset.univ.filter fun z : ZMod (N₁ * N₂) => A (encryptZMod N₁ N₂ k z) = z).card =
          (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ =>
            A (p.1 ^ k, p.2 ^ k) = e.symm p).card := by
      refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        change A ((ZMod.chineseRemainder hcop z).1 ^ k, (ZMod.chineseRemainder hcop z).2 ^ k) =
          e.symm (e z)
        rw [← encryptZMod_eq_chineseRemainder hcop k z, hz]
        exact (e.symm_apply_apply z).symm
      · intro z₁ _ z₂ _ h
        exact e.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [encryptZMod_eq_chineseRemainder hcop]
        simpa [e] using hp
    have hsub :
        (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ =>
          A (p.1 ^ k, p.2 ^ k) = e.symm p) ⊆
        (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ =>
          ZMod.castHom (dvd_mul_left N₂ N₁) (ZMod N₂) (A (p.1 ^ k, p.2 ^ k)) = p.2) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [hp, ← chineseRemainder_snd hcop (e.symm p)]
      exact congr_arg Prod.snd (e.apply_symm_apply p)
    rw [hcard]
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    exact (Finset.card_filter _ _).symm
  obtain ⟨r₁, _, hr₁⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod N₁)) f
    Finset.univ_nonempty
  refine ⟨r₁, ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine hsum.trans ?_
  calc
    ∑ r : ZMod N₁, f r ≤ ∑ _r : ZMod N₁, f r₁ := Finset.sum_le_sum fun r _ => hr₁ r (by simp)
    _ = N₁ * f r₁ := by simp [ZMod.card]

end Papers.arxiv_2507_14197
