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

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic

/-!
# The DM-RSA Cryptosystem: Dual Moduli, Encryption, and CRT Decryption

This module formalizes the core definitions and structural properties of the Dual Modulus RSA
(DM-RSA) cryptosystem introduced in Section 2 of Andriamifidisoa Ramamonjy and Rufine Marius
Lalasoa, *DM-RSA: An Extension of RSA with Dual Modulus* (`arXiv:2507.14197v1`).

Given four distinct prime numbers $p_1, q_1, p_2, q_2$, DM-RSA defines two semiprime moduli
$N_1 = p_1 q_1$ and $N_2 = p_2 q_2$ with Euler totients $\varphi(N_i) = (p_i - 1)(q_i - 1)$
($i = 1, 2$), public key $(N_1, N_2, k)$ with $\gcd(k, \varphi(N_1)) = \gcd(k, \varphi(N_2)) = 1$,
and private key $(N_1, N_2, d_1, d_2)$ with $k d_i \equiv 1 \pmod{\varphi(N_i)}$. Encryption maps a
message $z$ to the ciphertext pair $E_k(z) = (z^k \bmod N_1, z^k \bmod N_2)$, and decryption
recombines the component decryptions $w_1^{d_1} \bmod N_1$ and $w_2^{d_2} \bmod N_2$ via the
Chinese Remainder Theorem.

## Main declarations

- `Papers.arxiv_2507_14197.publicKey`: the DM-RSA public key triple $(p_1 q_1, p_2 q_2, k)$.
- `Papers.arxiv_2507_14197.privateKey`: the DM-RSA private key quadruple
  $(p_1 q_1, p_2 q_2, d_1, d_2)$.
- `Papers.arxiv_2507_14197.totient_prime_mul`: Euler's totient $\varphi(p q) = (p - 1)(q - 1)$
  for distinct prime numbers $p \neq q$.
- `Papers.arxiv_2507_14197.coprime_prime_mul_prime_mul`: automatic coprimality
  $\gcd(p_1 q_1, p_2 q_2) = 1$ for four distinct primes $p_1, q_1, p_2, q_2$.
- `Papers.arxiv_2507_14197.exists_privateExponent`: existence of a private exponent
  $d < \varphi(N)$ satisfying $k d \equiv 1 \pmod{\varphi(N)}$ whenever $\gcd(k, \varphi(N)) = 1$.
- `Papers.arxiv_2507_14197.encrypt`: the natural-number DM-RSA encryption map
  $E_k(z) = (z^k \bmod N_1, z^k \bmod N_2)$.
- `Papers.arxiv_2507_14197.decrypt`: the natural-number DM-RSA decryption map
  $D_{d_1, d_2}(w_1, w_2) = \mathrm{CRT}(w_1^{d_1} \bmod N_1, w_2^{d_2} \bmod N_2)$ via
  `Nat.chineseRemainder`.
- `Papers.arxiv_2507_14197.encryptZMod`: the residue-ring DM-RSA encryption map
  $\mathbb{Z}/(N_1 N_2)\mathbb{Z} \to (\mathbb{Z}/N_1\mathbb{Z}) \times (\mathbb{Z}/N_2\mathbb{Z})$.
- `Papers.arxiv_2507_14197.decryptZMod`: the residue-ring DM-RSA decryption map
  $(\mathbb{Z}/N_1\mathbb{Z}) \times (\mathbb{Z}/N_2\mathbb{Z}) \to \mathbb{Z}/(N_1 N_2)\mathbb{Z}$
  via `(ZMod.chineseRemainder hcop).symm`.

## Source correspondence

- Definition 2.1 (`DRSA-ENG-2.tex`, lines 52–63):
  `publicKey`, `privateKey`, `coprime_of_prime_ne`, `one_lt_prime_mul`, `prime_mul_pos`,
  `prime_mul_ne_zero`, `totient_prime_mul`, `coprime_prime_mul_prime_mul`,
  `exists_privateExponent`, `encrypt`, `decrypt`, `encryptZMod`, `decryptZMod`,
  `decrypt_lt_mul`, `decrypt_modEq_unique`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_14197

/-! ### Semiprime Moduli, Euler's Totient, and Dual-Modulus Coprimality -/

/-- The DM-RSA public key triple $(N_1, N_2, k) = (p_1 q_1, p_2 q_2, k)$ built from prime pairs
$(p_1, q_1)$ and $(p_2, q_2)$ and public exponent $k$. -/
def publicKey (p₁ q₁ p₂ q₂ k : ℕ) : ℕ × ℕ × ℕ :=
  (p₁ * q₁, p₂ * q₂, k)

lemma publicKey_def (p₁ q₁ p₂ q₂ k : ℕ) :
    publicKey p₁ q₁ p₂ q₂ k = (p₁ * q₁, p₂ * q₂, k) := by rfl

/-- The DM-RSA private key quadruple $(N_1, N_2, d_1, d_2) = (p_1 q_1, p_2 q_2, d_1, d_2)$ built
from prime pairs $(p_1, q_1)$ and $(p_2, q_2)$ and private exponents $(d_1, d_2)$. -/
def privateKey (p₁ q₁ p₂ q₂ d₁ d₂ : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (p₁ * q₁, p₂ * q₂, d₁, d₂)

lemma privateKey_def (p₁ q₁ p₂ q₂ d₁ d₂ : ℕ) :
    privateKey p₁ q₁ p₂ q₂ d₁ d₂ = (p₁ * q₁, p₂ * q₂, d₁, d₂) := by rfl

/-- Two distinct prime numbers are coprime. -/
theorem coprime_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p.Coprime q :=
  (Nat.coprime_primes hp hq).mpr hne

/-- The product of two prime numbers is strictly greater than $1$. -/
theorem one_lt_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : 1 < p * q :=
  calc
    1 < 2 * 2 := by decide
    _ ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le

/-- The product of two prime numbers is positive. -/
theorem prime_mul_pos {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : 0 < p * q :=
  Nat.pos_of_ne_zero (by have := one_lt_prime_mul hp hq; omega)

/-- The product of two prime numbers is nonzero. -/
theorem prime_mul_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : p * q ≠ 0 :=
  Nat.ne_of_gt (prime_mul_pos hp hq)

/-- For distinct prime numbers $p \neq q$, Euler's totient of the semiprime modulus $N = p q$
satisfies $\varphi(p q) = (p - 1)(q - 1)$. -/
theorem totient_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p * q).totient = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul (coprime_of_prime_ne hp hq hne), Nat.totient_prime hp, Nat.totient_prime hq]

/-- For distinct prime numbers $p \neq q$, the totient $(p - 1)(q - 1)$ is at least $2$. -/
theorem two_le_sub_one_mul_sub_one_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : 2 ≤ (p - 1) * (q - 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  rcases eq_or_lt_of_le hp2 with rfl | hp3
  · omega
  · calc
      2 = 2 * 1 := by decide
      _ ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)

/-- For distinct prime numbers $p \neq q$, Euler's totient $\varphi(p q)$ is at least $2$. -/
theorem two_le_totient_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    2 ≤ (p * q).totient := by
  rw [totient_prime_mul hp hq hne]
  exact two_le_sub_one_mul_sub_one_of_prime_ne hp hq hne

/-- If $p_1, q_1, p_2, q_2$ are prime numbers such that $\{p_1, q_1\}$ and $\{p_2, q_2\}$ are
disjoint, then the dual moduli $N_1 = p_1 q_1$ and $N_2 = p_2 q_2$ are coprime:
$\gcd(p_1 q_1, p_2 q_2) = 1$. -/
theorem coprime_prime_mul_prime_mul {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₂ : p₂.Prime) (hq₂ : q₂.Prime)
    (hp₁p₂ : p₁ ≠ p₂) (hp₁q₂ : p₁ ≠ q₂) (hq₁p₂ : q₁ ≠ p₂) (hq₁q₂ : q₁ ≠ q₂) :
    (p₁ * q₁).Coprime (p₂ * q₂) :=
  ((coprime_of_prime_ne hp₁ hp₂ hp₁p₂).mul_right
    (coprime_of_prime_ne hp₁ hq₂ hp₁q₂)).mul_left
    ((coprime_of_prime_ne hq₁ hp₂ hq₁p₂).mul_right
      (coprime_of_prime_ne hq₁ hq₂ hq₁q₂))

/-! ### Private Key Exponent Existence and Uniqueness Modulo $\varphi(N_i)$ -/

/-- For any modulus $m > 1$ and public exponent $k$ coprime to $m$, the modular inverse
$d = (k^{-1} \bmod m)$ in $\mathbb{Z}/m\mathbb{Z}$ satisfies $d < m$ and $k d \equiv 1 \pmod m$. -/
def privateExponent (m k : ℕ) : ℕ :=
  ((k : ZMod m)⁻¹).val

lemma privateExponent_def (m k : ℕ) :
    privateExponent m k = ((k : ZMod m)⁻¹).val := by rfl

/-- When $m > 0$, `privateExponent m k` lies strictly below $m$. -/
theorem privateExponent_lt {m : ℕ} (hm : 0 < m) (k : ℕ) :
    privateExponent m k < m := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  exact ZMod.val_lt ((k : ZMod m)⁻¹)

/-- When $\gcd(k, m) = 1$, `privateExponent m k` is a modular inverse of $k$ modulo $m$:
$k \cdot \mathrm{privateExponent}(m, k) \equiv 1 \pmod m$. -/
theorem mul_privateExponent_modEq_one {m k : ℕ} (hcop : k.Coprime m) :
    k * privateExponent m k ≡ 1 [MOD m] := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Nat.coprime_zero_right] at hcop
    subst hcop
    simp [privateExponent, Nat.ModEq]
  · have : NeZero m := ⟨hm0⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [privateExponent, ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit (k : ZMod m) ((ZMod.isUnit_iff_coprime k m).mpr hcop)

/-- Uniqueness of `privateExponent`: if $m > 0$, $\gcd(k, m) = 1$, $d < m$, and
$k d \equiv 1 \pmod m$, then $d = \mathrm{privateExponent}(m, k)$. -/
theorem privateExponent_eq_of_modEq {m k d : ℕ} (hm : 0 < m) (hcop : k.Coprime m)
    (hd : d < m) (hkd : k * d ≡ 1 [MOD m]) :
    d = privateExponent m k := by
  have h1 : k * d ≡ k * privateExponent m k [MOD m] :=
    hkd.trans (mul_privateExponent_modEq_one hcop).symm
  have h2 : d ≡ privateExponent m k [MOD m] := Nat.ModEq.cancel_left_of_coprime hcop.symm h1
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (privateExponent_lt hm k)] at h2

/-- Existence and uniqueness modulo $m$ of the private exponent $d < m$ satisfying
$k d \equiv 1 \pmod m$ whenever $m > 0$ and $\gcd(k, m) = 1$. -/
theorem exists_privateExponent {m k : ℕ} (hm : 0 < m) (hcop : k.Coprime m) :
    ∃ d < m, k * d ≡ 1 [MOD m] ∧ ∀ d' < m, k * d' ≡ 1 [MOD m] → d' = d :=
  ⟨privateExponent m k, privateExponent_lt hm k, mul_privateExponent_modEq_one hcop,
    fun _ hd' hkd' => privateExponent_eq_of_modEq hm hcop hd' hkd'⟩

/-! ### Natural-Number DM-RSA Encryption and Decryption Functions -/

/-- The DM-RSA encryption function on natural numbers:
$E_k(z) = (z^k \bmod N_1, z^k \bmod N_2)$. -/
def encrypt (N₁ N₂ k z : ℕ) : ℕ × ℕ :=
  (z ^ k % N₁, z ^ k % N₂)

lemma encrypt_def (N₁ N₂ k z : ℕ) :
    encrypt N₁ N₂ k z = (z ^ k % N₁, z ^ k % N₂) := by rfl

@[simp, grind =]
lemma encrypt_fst (N₁ N₂ k z : ℕ) :
    (encrypt N₁ N₂ k z).1 = z ^ k % N₁ := by rfl

@[simp, grind =]
lemma encrypt_snd (N₁ N₂ k z : ℕ) :
    (encrypt N₁ N₂ k z).2 = z ^ k % N₂ := by rfl

/-- When $N_1 > 0$, the first ciphertext component of `encrypt N₁ N₂ k z` is strictly less than
$N_1$. -/
theorem encrypt_fst_lt {N₁ : ℕ} (hN₁ : 0 < N₁) (N₂ k z : ℕ) :
    (encrypt N₁ N₂ k z).1 < N₁ :=
  Nat.mod_lt _ hN₁

/-- When $N_2 > 0$, the second ciphertext component of `encrypt N₁ N₂ k z` is strictly less than
$N_2$. -/
theorem encrypt_snd_lt (N₁ : ℕ) {N₂ : ℕ} (hN₂ : 0 < N₂) (k z : ℕ) :
    (encrypt N₁ N₂ k z).2 < N₂ :=
  Nat.mod_lt _ hN₂

/-- The DM-RSA decryption function on natural numbers for coprime moduli $\gcd(N_1, N_2) = 1$:
$D_{d_1, d_2}(w_1, w_2) = \mathrm{CRT}(w_1^{d_1} \bmod N_1, w_2^{d_2} \bmod N_2)$. -/
def decrypt {N₁ N₂ : ℕ} (hcop : N₁.Coprime N₂) (d₁ d₂ w₁ w₂ : ℕ) : ℕ :=
  (Nat.chineseRemainder hcop (w₁ ^ d₁ % N₁) (w₂ ^ d₂ % N₂)).val

lemma decrypt_def {N₁ N₂ : ℕ} (hcop : N₁.Coprime N₂) (d₁ d₂ w₁ w₂ : ℕ) :
    decrypt hcop d₁ d₂ w₁ w₂ =
      (Nat.chineseRemainder hcop (w₁ ^ d₁ % N₁) (w₂ ^ d₂ % N₂)).val := by rfl

/-- The decrypted message `decrypt hcop d₁ d₂ w₁ w₂` is congruent to $w_1^{d_1}$ modulo $N_1$. -/
theorem decrypt_modEq_left {N₁ N₂ : ℕ} (hcop : N₁.Coprime N₂) (d₁ d₂ w₁ w₂ : ℕ) :
    decrypt hcop d₁ d₂ w₁ w₂ ≡ w₁ ^ d₁ [MOD N₁] := by
  have h := (Nat.chineseRemainder hcop (w₁ ^ d₁ % N₁) (w₂ ^ d₂ % N₂)).property.1
  exact h.trans (Nat.mod_modEq (w₁ ^ d₁) N₁)

/-- The decrypted message `decrypt hcop d₁ d₂ w₁ w₂` is congruent to $w_2^{d_2}$ modulo $N_2$. -/
theorem decrypt_modEq_right {N₁ N₂ : ℕ} (hcop : N₁.Coprime N₂) (d₁ d₂ w₁ w₂ : ℕ) :
    decrypt hcop d₁ d₂ w₁ w₂ ≡ w₂ ^ d₂ [MOD N₂] := by
  have h := (Nat.chineseRemainder hcop (w₁ ^ d₁ % N₁) (w₂ ^ d₂ % N₂)).property.2
  exact h.trans (Nat.mod_modEq (w₂ ^ d₂) N₂)

@[simp]
theorem decrypt_mod_left {N₁ N₂ : ℕ} (hcop : N₁.Coprime N₂) (d₁ d₂ w₁ w₂ : ℕ) :
    decrypt hcop d₁ d₂ w₁ w₂ % N₁ = w₁ ^ d₁ % N₁ :=
  decrypt_modEq_left hcop d₁ d₂ w₁ w₂

@[simp]
theorem decrypt_mod_right {N₁ N₂ : ℕ} (hcop : N₁.Coprime N₂) (d₁ d₂ w₁ w₂ : ℕ) :
    decrypt hcop d₁ d₂ w₁ w₂ % N₂ = w₂ ^ d₂ % N₂ :=
  decrypt_modEq_right hcop d₁ d₂ w₁ w₂

/-- When $N_1 \neq 0$ and $N_2 \neq 0$ are coprime, the CRT-decrypted value
`decrypt hcop d₁ d₂ w₁ w₂` lies strictly in $\{0, \dots, N_1 N_2 - 1\}$. -/
theorem decrypt_lt_mul {N₁ N₂ : ℕ} (hcop : N₁.Coprime N₂) (hN₁ : N₁ ≠ 0) (hN₂ : N₂ ≠ 0)
    (d₁ d₂ w₁ w₂ : ℕ) :
    decrypt hcop d₁ d₂ w₁ w₂ < N₁ * N₂ :=
  Nat.chineseRemainder_lt_mul hcop (w₁ ^ d₁ % N₁) (w₂ ^ d₂ % N₂) hN₁ hN₂

/-- Uniqueness of CRT reconstruction modulo $N_1 N_2$: any natural number $z$ satisfying
$z \equiv w_1^{d_1} \pmod{N_1}$ and $z \equiv w_2^{d_2} \pmod{N_2}$ is congruent to
`decrypt hcop d₁ d₂ w₁ w₂` modulo $N_1 N_2$. -/
theorem decrypt_modEq_unique {N₁ N₂ : ℕ} (hcop : N₁.Coprime N₂) (d₁ d₂ w₁ w₂ z : ℕ)
    (hz₁ : z ≡ w₁ ^ d₁ [MOD N₁]) (hz₂ : z ≡ w₂ ^ d₂ [MOD N₂]) :
    z ≡ decrypt hcop d₁ d₂ w₁ w₂ [MOD N₁ * N₂] := by
  apply Nat.chineseRemainder_modEq_unique hcop
  · exact hz₁.trans (Nat.mod_modEq (w₁ ^ d₁) N₁).symm
  · exact hz₂.trans (Nat.mod_modEq (w₂ ^ d₂) N₂).symm

/-- Exact uniqueness of CRT reconstruction on $\{0, \dots, N_1 N_2 - 1\}$: if $z < N_1 N_2$
satisfies $z \equiv w_1^{d_1} \pmod{N_1}$ and $z \equiv w_2^{d_2} \pmod{N_2}$, then
`decrypt hcop d₁ d₂ w₁ w₂ = z`. -/
theorem decrypt_eq_of_modEq {N₁ N₂ : ℕ} (hcop : N₁.Coprime N₂) (d₁ d₂ w₁ w₂ z : ℕ)
    (hz : z < N₁ * N₂) (hz₁ : z ≡ w₁ ^ d₁ [MOD N₁]) (hz₂ : z ≡ w₂ ^ d₂ [MOD N₂]) :
    decrypt hcop d₁ d₂ w₁ w₂ = z := by
  have hN₁ : N₁ ≠ 0 := by intro h; simp [h] at hz
  have hN₂ : N₂ ≠ 0 := by intro h; simp [h] at hz
  have hmod := (decrypt_modEq_unique hcop d₁ d₂ w₁ w₂ z hz₁ hz₂).symm
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (decrypt_lt_mul hcop hN₁ hN₂ d₁ d₂ w₁ w₂),
    Nat.mod_eq_of_lt hz] at hmod

/-! ### Residue-Ring (`ZMod`) Formulation of DM-RSA Encryption and Decryption -/

/-- The first component of `ZMod.chineseRemainder hcop z` agrees with `ZMod.castHom` onto
`ZMod N₁`. -/
theorem chineseRemainder_fst {N₁ N₂ : ℕ} (hcop : N₁.Coprime N₂) (z : ZMod (N₁ * N₂)) :
    (ZMod.chineseRemainder hcop z).1 = ZMod.castHom (dvd_mul_right N₁ N₂) (ZMod N₁) z := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
  change ((RingHom.fst (ZMod N₁) (ZMod N₂)).comp (ZMod.chineseRemainder hcop).toRingHom)
      (m : ZMod (N₁ * N₂)) =
    ZMod.castHom (dvd_mul_right N₁ N₂) (ZMod N₁) (m : ZMod (N₁ * N₂))
  rw [map_intCast, map_intCast]

/-- The second component of `ZMod.chineseRemainder hcop z` agrees with `ZMod.castHom` onto
`ZMod N₂`. -/
theorem chineseRemainder_snd {N₁ N₂ : ℕ} (hcop : N₁.Coprime N₂) (z : ZMod (N₁ * N₂)) :
    (ZMod.chineseRemainder hcop z).2 = ZMod.castHom (dvd_mul_left N₂ N₁) (ZMod N₂) z := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
  change ((RingHom.snd (ZMod N₁) (ZMod N₂)).comp (ZMod.chineseRemainder hcop).toRingHom)
      (m : ZMod (N₁ * N₂)) =
    ZMod.castHom (dvd_mul_left N₂ N₁) (ZMod N₂) (m : ZMod (N₁ * N₂))
  rw [map_intCast, map_intCast]

/-- The DM-RSA encryption map on canonical residue rings:
$E_k : \mathbb{Z}/(N_1 N_2)\mathbb{Z} \to (\mathbb{Z}/N_1\mathbb{Z}) \times
(\mathbb{Z}/N_2\mathbb{Z})$, sending $z \bmod N_1 N_2$ to
$((z \bmod N_1)^k, (z \bmod N_2)^k)$. -/
def encryptZMod (N₁ N₂ k : ℕ) (z : ZMod (N₁ * N₂)) : ZMod N₁ × ZMod N₂ :=
  ((ZMod.castHom (dvd_mul_right N₁ N₂) (ZMod N₁) z) ^ k,
   (ZMod.castHom (dvd_mul_left N₂ N₁) (ZMod N₂) z) ^ k)

lemma encryptZMod_def (N₁ N₂ k : ℕ) (z : ZMod (N₁ * N₂)) :
    encryptZMod N₁ N₂ k z =
      ((ZMod.castHom (dvd_mul_right N₁ N₂) (ZMod N₁) z) ^ k,
       (ZMod.castHom (dvd_mul_left N₂ N₁) (ZMod N₂) z) ^ k) := by rfl

@[simp, grind =]
lemma encryptZMod_fst (N₁ N₂ k : ℕ) (z : ZMod (N₁ * N₂)) :
    (encryptZMod N₁ N₂ k z).1 = (ZMod.castHom (dvd_mul_right N₁ N₂) (ZMod N₁) z) ^ k := by rfl

@[simp, grind =]
lemma encryptZMod_snd (N₁ N₂ k : ℕ) (z : ZMod (N₁ * N₂)) :
    (encryptZMod N₁ N₂ k z).2 = (ZMod.castHom (dvd_mul_left N₂ N₁) (ZMod N₂) z) ^ k := by rfl

@[simp]
lemma encryptZMod_natCast (N₁ N₂ k z : ℕ) :
    encryptZMod N₁ N₂ k (z : ZMod (N₁ * N₂)) =
      (((z ^ k : ℕ) : ZMod N₁), ((z ^ k : ℕ) : ZMod N₂)) := by
  ext <;> simp [encryptZMod]

/-- Compatibility between `encrypt` on `ℕ` and `encryptZMod` on `ZMod`: casting the natural-number
ciphertext pair `(encrypt N₁ N₂ k z)` into `ZMod N₁ × ZMod N₂` yields
`encryptZMod N₁ N₂ k (z : ZMod (N₁ * N₂))`. -/
theorem encryptZMod_eq_of_encrypt (N₁ N₂ k z : ℕ) :
    encryptZMod N₁ N₂ k (z : ZMod (N₁ * N₂)) =
      (((encrypt N₁ N₂ k z).1 : ZMod N₁), ((encrypt N₁ N₂ k z).2 : ZMod N₂)) := by
  ext <;> simp [encryptZMod, encrypt]

/-- When $\gcd(N_1, N_2) = 1$, `encryptZMod N₁ N₂ k` factors through the Chinese Remainder Theorem
ring equivalence `ZMod.chineseRemainder hcop : ZMod (N₁ * N₂) ≃+* ZMod N₁ × ZMod N₂` followed by
componentwise $k$-th powers. -/
theorem encryptZMod_eq_chineseRemainder {N₁ N₂ : ℕ} (hcop : N₁.Coprime N₂) (k : ℕ)
    (z : ZMod (N₁ * N₂)) :
    encryptZMod N₁ N₂ k z =
      ((ZMod.chineseRemainder hcop z).1 ^ k, (ZMod.chineseRemainder hcop z).2 ^ k) := by
  ext
  · simp [chineseRemainder_fst]
  · simp [chineseRemainder_snd]

/-- The DM-RSA decryption map on canonical residue rings for coprime moduli $\gcd(N_1, N_2) = 1$:
$D_{d_1, d_2} : (\mathbb{Z}/N_1\mathbb{Z}) \times (\mathbb{Z}/N_2\mathbb{Z}) \to
\mathbb{Z}/(N_1 N_2)\mathbb{Z}$, sending $(w_1, w_2)$ to the inverse Chinese Remainder isomorphism
of $(w_1^{d_1}, w_2^{d_2})$. -/
def decryptZMod {N₁ N₂ : ℕ} (hcop : N₁.Coprime N₂) (d₁ d₂ : ℕ)
    (w : ZMod N₁ × ZMod N₂) : ZMod (N₁ * N₂) :=
  (ZMod.chineseRemainder hcop).symm (w.1 ^ d₁, w.2 ^ d₂)

lemma decryptZMod_def {N₁ N₂ : ℕ} (hcop : N₁.Coprime N₂) (d₁ d₂ : ℕ)
    (w : ZMod N₁ × ZMod N₂) :
    decryptZMod hcop d₁ d₂ w = (ZMod.chineseRemainder hcop).symm (w.1 ^ d₁, w.2 ^ d₂) := by rfl

@[simp, grind =]
theorem chineseRemainder_decryptZMod {N₁ N₂ : ℕ} (hcop : N₁.Coprime N₂) (d₁ d₂ : ℕ)
    (w : ZMod N₁ × ZMod N₂) :
    ZMod.chineseRemainder hcop (decryptZMod hcop d₁ d₂ w) = (w.1 ^ d₁, w.2 ^ d₂) :=
  (ZMod.chineseRemainder hcop).apply_symm_apply (w.1 ^ d₁, w.2 ^ d₂)

/-- Compatibility between `decrypt` on `ℕ` and `decryptZMod` on `ZMod`: casting the natural-number
CRT decryption `decrypt hcop d₁ d₂ w₁ w₂` to `ZMod (N₁ * N₂)` coincides with
`decryptZMod hcop d₁ d₂ (w₁, w₂)`. -/
theorem natCast_decrypt_eq_decryptZMod {N₁ N₂ : ℕ} (hcop : N₁.Coprime N₂)
    (d₁ d₂ w₁ w₂ : ℕ) :
    (decrypt hcop d₁ d₂ w₁ w₂ : ZMod (N₁ * N₂)) =
      decryptZMod hcop d₁ d₂ ((w₁ : ZMod N₁), (w₂ : ZMod N₂)) := by
  apply (ZMod.chineseRemainder hcop).injective
  rw [chineseRemainder_decryptZMod]
  ext
  · rw [chineseRemainder_fst, map_natCast,
      ← ZMod.natCast_mod (decrypt hcop d₁ d₂ w₁ w₂) N₁,
      decrypt_mod_left, ZMod.natCast_mod, Nat.cast_pow]
  · rw [chineseRemainder_snd, map_natCast,
      ← ZMod.natCast_mod (decrypt hcop d₁ d₂ w₁ w₂) N₂,
      decrypt_mod_right, ZMod.natCast_mod, Nat.cast_pow]

end Papers.arxiv_2507_14197
