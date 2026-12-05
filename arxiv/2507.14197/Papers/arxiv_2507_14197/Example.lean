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

public import Papers.arxiv_2507_14197.Redundancy

/-!
# Worked Verification of Example 2.2, Discrepancy Disproofs, and Non-Vacuity

This module formalizes Example 2.2 of Andriamifidisoa Ramamonjy and Rufine Marius Lalasoa,
*DM-RSA: An Extension of RSA with Dual Modulus* (`arXiv:2507.14197v1`), verifying all key-generation
parameters ($p_1 = 53$, $q_1 = 97$, $N_1 = 5141$, $\varphi(N_1) = 4992$, $p_2 = 61$, $q_2 = 89$,
$N_2 = 5429$, $\varphi(N_2) = 5280$, $k = 7$, $d_1 = 4279$, $d_2 = 2263$, $z = 65$), proving the
arithmetic discrepancy on the printed first ciphertext residue, establishing the repaired
encryption and CRT decryption calculations, and instantiating the main Definition 2.1 and
Theorem 2.3 theorems on this concrete intended-domain parameter set.

## Main declarations

- `Papers.arxiv_2507_14197.example_publicKey` and
  `Papers.arxiv_2507_14197.example_privateKey`: Example 2.2 public and private key tuples.
- `Papers.arxiv_2507_14197.example_N₁_eq`, `Papers.arxiv_2507_14197.example_phi₁_eq`,
  `Papers.arxiv_2507_14197.example_N₂_eq`, `Papers.arxiv_2507_14197.example_phi₂_eq`,
  `Papers.arxiv_2507_14197.example_coprime_moduli`, `Papers.arxiv_2507_14197.example_k_coprime`,
  `Papers.arxiv_2507_14197.example_d₁_inv`, `Papers.arxiv_2507_14197.example_d₂_inv`,
  `Papers.arxiv_2507_14197.example_d₁_eq`, `Papers.arxiv_2507_14197.example_d₂_eq`: exact
  parameter verification.
- `Papers.arxiv_2507_14197.example_pow_65_7_mod_5141_ne_2979`,
  `Papers.arxiv_2507_14197.example_encrypt_65_ne_2979_3757`,
  `Papers.arxiv_2507_14197.example_pow_2979_4279_mod_5141_eq_2211`,
  `Papers.arxiv_2507_14197.example_pow_2979_4279_mod_5141_ne_65`, and
  `Papers.arxiv_2507_14197.example_decrypt_2979_3757_ne_65`: disproofs of the printed first
  ciphertext residue $2979$ and its decryption in Example 2.2.
- `Papers.arxiv_2507_14197.example_encrypt_65`,
  `Papers.arxiv_2507_14197.example_branch₁_recover`,
  `Papers.arxiv_2507_14197.example_branch₂_recover`, and
  `Papers.arxiv_2507_14197.example_decrypt_787_3757`: repaired Example 2.2 encryption and CRT
  decryption returning $z = 65$.
- `Papers.arxiv_2507_14197.example_decrypt_encrypt_of_primes`,
  `Papers.arxiv_2507_14197.example_recover_primes₁`,
  `Papers.arxiv_2507_14197.example_card_messages_first_ciphertext`, and
  `Papers.arxiv_2507_14197.example_card_messages_second_ciphertext`: concrete intended-domain
  instantiations of Theorem 2.3.

## Source correspondence

- Example 2.2 (`DRSA-ENG-2.tex`, lines 65–104):
  `example_N₁_eq`, `example_phi₁_eq`, `example_N₂_eq`, `example_phi₂_eq`, `example_publicKey`,
  `example_privateKey`, `example_coprime_moduli`, `example_k_coprime`, `example_d₁_inv`,
  `example_d₂_inv`, `example_d₁_eq`, `example_d₂_eq`, `example_pow_65_7_mod_5141_ne_2979`,
  `example_encrypt_65_ne_2979_3757`, `example_pow_2979_4279_mod_5141_eq_2211`,
  `example_pow_2979_4279_mod_5141_ne_65`, `example_decrypt_2979_3757_ne_65`, `example_encrypt_65`,
  `example_branch₁_recover`, `example_branch₂_recover`, `example_decrypt_787_3757`,
  `example_decrypt_encrypt_of_primes`, `example_recover_primes₁`,
  `example_card_messages_first_ciphertext`, `example_card_messages_second_ciphertext`.

## Formalization Notes

In Example 2.2 (`DRSA-ENG-2.tex`, lines 86, 92, 97, 101, and 102 of
`arXiv:2507.14197v1`), for $N_1 = 53 \times 97 = 5141$, $k = 7$, $d_1 = 4279$, and message
$z = 65$, the first ciphertext component $65^7 \bmod 5141$ is written as $2979$ and its decryption
$2979^{4279} \bmod 5141$ is written as $65$. Direct arithmetic shows $65^7 \bmod 5141 = 787$
(while $2979 = 2211^7 \bmod 5141$, so $2979^{4279} \bmod 5141 = 2211 \neq 65$, and CRT decryption
of $(2979, 3757)$ does not return $65$). All other numerical values in Example 2.2 are exact, and
with the corrected first ciphertext component $w_1 = 787$, $787^{4279} \bmod 5141 = 65$ and
$D_{4279, 2263}(787, 3757) = 65$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2507_14197

private lemma example_prime_53 : Nat.Prime 53 := by decide

private lemma example_prime_97 : Nat.Prime 97 := by decide

private lemma example_prime_61 : Nat.Prime 61 := by decide

private lemma example_prime_89 : Nat.Prime 89 := by decide

/-- In Example 2.2, $N_1 = p_1 q_1 = 53 \times 97 = 5141$. -/
theorem example_N₁_eq : 53 * 97 = 5141 := by decide

/-- In Example 2.2, $\varphi(N_1) = (53 - 1)(97 - 1) = 4992$. -/
theorem example_phi₁_eq : (53 * 97).totient = 4992 := by
  rw [totient_prime_mul example_prime_53 example_prime_97 (by decide)]

/-- In Example 2.2, $N_2 = p_2 q_2 = 61 \times 89 = 5429$. -/
theorem example_N₂_eq : 61 * 89 = 5429 := by decide

/-- In Example 2.2, $\varphi(N_2) = (61 - 1)(89 - 1) = 5280$. -/
theorem example_phi₂_eq : (61 * 89).totient = 5280 := by
  rw [totient_prime_mul example_prime_61 example_prime_89 (by decide)]

/-- In Example 2.2, the public key is $(5141, 5429, 7)$. -/
theorem example_publicKey : publicKey 53 97 61 89 7 = (5141, 5429, 7) := by
  rw [publicKey_def]

/-- In Example 2.2, the private key is $(5141, 5429, 4279, 2263)$. -/
theorem example_privateKey : privateKey 53 97 61 89 4279 2263 = (5141, 5429, 4279, 2263) := by
  rw [privateKey_def]

/-- In Example 2.2, the dual moduli $N_1 = 5141$ and $N_2 = 5429$ are coprime. -/
theorem example_coprime_moduli : (5141 : ℕ).Coprime 5429 := by
  have h := coprime_prime_mul_prime_mul
    example_prime_53 example_prime_97 example_prime_61 example_prime_89
    (by decide) (by decide) (by decide) (by decide)
  rwa [example_N₁_eq, example_N₂_eq] at h

/-- In Example 2.2, the public exponent $k = 7$ is coprime with $\varphi(N_1) = 4992$ and
$\varphi(N_2) = 5280$. -/
theorem example_k_coprime : (7 : ℕ).Coprime 4992 ∧ (7 : ℕ).Coprime 5280 := by decide

/-- In Example 2.2, $d_1 = 4279$ satisfies $7 \times 4279 \equiv 1 \pmod{4992}$. -/
theorem example_d₁_inv : 7 * 4279 ≡ 1 [MOD (53 - 1) * (97 - 1)] := by decide

/-- In Example 2.2, $d_2 = 2263$ satisfies $7 \times 2263 \equiv 1 \pmod{5280}$. -/
theorem example_d₂_inv : 7 * 2263 ≡ 1 [MOD (61 - 1) * (89 - 1)] := by decide

/-- In Example 2.2, the canonical private exponent `privateExponent (53 * 97).totient 7` equals
$4279$. -/
theorem example_d₁_eq : privateExponent (53 * 97).totient 7 = 4279 := by
  rw [example_phi₁_eq]
  exact (privateExponent_eq_of_modEq (by decide) example_k_coprime.1 (by decide) (by decide)).symm

/-- In Example 2.2, the canonical private exponent `privateExponent (61 * 89).totient 7` equals
$2263$. -/
theorem example_d₂_eq : privateExponent (61 * 89).totient 7 = 2263 := by
  rw [example_phi₂_eq]
  exact (privateExponent_eq_of_modEq (by decide) example_k_coprime.2 (by decide) (by decide)).symm

/-- **Example 2.2 Discrepancy Disproof 1 (`DRSA-ENG-2.tex`, line 86)**: For message $z = 65$ and
first modulus $N_1 = 5141$, the first ciphertext residue $(E_7(65))_1 = 65^7 \bmod 5141$ is not the
printed value $2979$. -/
theorem example_pow_65_7_mod_5141_ne_2979 :
    (encrypt 5141 5429 7 65).1 = 65 ^ 7 % 5141 ∧ 65 ^ 7 % 5141 ≠ 2979 := by
  rw [encrypt_fst]
  decide

/-- **Example 2.2 Discrepancy Disproof 2 (`DRSA-ENG-2.tex`, lines 86 and 101)**:
$E_7(65) \neq (2979, 3757)$ under $N_1 = 5141$ and $N_2 = 5429$. -/
theorem example_encrypt_65_ne_2979_3757 : encrypt 5141 5429 7 65 ≠ (2979, 3757) := by
  rw [encrypt_def]
  decide

/-- **Example 2.2 Discrepancy Origin (`DRSA-ENG-2.tex`, line 92)**: The printed residue $2979$
is the encryption of $z = 2211$ modulo $5141$ ($2211^7 \bmod 5141 = 2979$), and therefore
$2979^{4279} \bmod 5141 = 2211$. -/
theorem example_pow_2979_4279_mod_5141_eq_2211 : 2979 ^ 4279 % 5141 = 2211 := by
  have h2979 : 2979 = 2211 ^ 7 % (53 * 97) := by decide
  have h := rsa_recover_mod example_prime_53 example_prime_97 (by decide) example_d₁_inv 2211
  rw [← h2979, example_N₁_eq] at h
  exact h

/-- **Example 2.2 Discrepancy Disproof 3 (`DRSA-ENG-2.tex`, line 92)**:
$2979^{4279} \bmod 5141 \neq 65$. -/
theorem example_pow_2979_4279_mod_5141_ne_65 : 2979 ^ 4279 % 5141 ≠ 65 := by
  rw [example_pow_2979_4279_mod_5141_eq_2211]
  decide

/-- **Example 2.2 Discrepancy Disproof 4 (`DRSA-ENG-2.tex`, lines 97 and 102)**: Applying CRT
decryption to the printed ciphertext $(2979, 3757)$ does not recover $z = 65$. -/
theorem example_decrypt_2979_3757_ne_65 :
    decrypt example_coprime_moduli 4279 2263 2979 3757 ≠ 65 := by
  intro h
  have hmod := congrArg (· % 5141) h
  rw [decrypt_mod_left, example_pow_2979_4279_mod_5141_eq_2211] at hmod
  exact absurd hmod (by decide)

/-- **Repaired Example 2.2 Encryption**: For message $z = 65$ and public key $(5141, 5429, 7)$,
$E_7(65) = (65^7 \bmod 5141, 65^7 \bmod 5429) = (787, 3757)$. -/
theorem example_encrypt_65 : encrypt 5141 5429 7 65 = (787, 3757) := by
  rw [encrypt_def]
  decide

/-- **Repaired Example 2.2 First-Branch Decryption**: $787^{4279} \bmod 5141 = 65$. -/
theorem example_branch₁_recover : 787 ^ 4279 % 5141 = 65 := by
  have h787 : 787 = 65 ^ 7 % (53 * 97) := by decide
  have h := rsa_recover_mod example_prime_53 example_prime_97 (by decide) example_d₁_inv 65
  rw [← h787, example_N₁_eq] at h
  exact h

/-- **Example 2.2 Second-Branch Decryption**: $3757^{2263} \bmod 5429 = 65$. -/
theorem example_branch₂_recover : 3757 ^ 2263 % 5429 = 65 := by
  have h3757 : 3757 = 65 ^ 7 % (61 * 89) := by decide
  have h := rsa_recover_mod example_prime_61 example_prime_89 (by decide) example_d₂_inv 65
  rw [← h3757, example_N₂_eq] at h
  exact h

/-- **Repaired Example 2.2 CRT Decryption**: For the true ciphertext $(787, 3757) = E_7(65)$ and
private exponents $(d_1, d_2) = (4279, 2263)$, $D_{4279, 2263}(787, 3757) = 65$. -/
theorem example_decrypt_787_3757 :
    decrypt example_coprime_moduli 4279 2263 787 3757 = 65 := by
  apply decrypt_eq_of_modEq example_coprime_moduli 4279 2263 787 3757 65 (by decide)
  · rw [Nat.ModEq, example_branch₁_recover]
  · rw [Nat.ModEq, example_branch₂_recover]

/-- **Intended-Domain Non-Vacuity for Definition 2.1 and Theorem 2.3 (Point 3)**: Instantiating
`decrypt_encrypt_eq_of_primes` directly on Example 2.2's four primes and message $z = 65$. -/
theorem example_decrypt_encrypt_of_primes :
    let hcop : (53 * 97).Coprime (61 * 89) := by decide
    let d₁ := privateExponent (53 * 97).totient 7
    let d₂ := privateExponent (61 * 89).totient 7
    let pk := publicKey 53 97 61 89 7
    let sk := privateKey 53 97 61 89 d₁ d₂
    decrypt hcop sk.2.2.1 sk.2.2.2
      (encrypt pk.1 pk.2.1 pk.2.2 65).1 (encrypt pk.1 pk.2.1 pk.2.2 65).2 = 65 :=
  decrypt_encrypt_eq_of_primes
    example_prime_53 example_prime_97 example_prime_61 example_prime_89
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [example_phi₁_eq]; exact example_k_coprime.1)
    (by rw [example_phi₂_eq]; exact example_k_coprime.2)
    (by decide)

/-- **Example 2.2 Constructive Prime Recovery (Theorem 2.3, Point 1)**: Knowing $N_1 = 5141$ and
$\varphi(N_1) = 4992$ constructively recovers $p_1 = 53$ and $q_1 = 97$. -/
theorem example_recover_primes₁ :
    let s := (53 * 97) + 1 - (53 * 97).totient
    let δ := Nat.sqrt (s ^ 2 - 4 * (53 * 97))
    (s - δ) / 2 = 53 ∧ (s + δ) / 2 = 97 :=
  recover_primes_of_mul_and_totient example_prime_53 example_prime_97 (by decide)

/-- **Example 2.2 First-Modulus Redundancy Fiber Size**: Compromising $N_1 = 5141$ and observing
the first ciphertext $w_1 = 787$ leaves exactly $N_2 = 5429$ distinct messages in
$\mathbb{Z}/(5141 \times 5429)\mathbb{Z}$ with first ciphertext $787$. -/
theorem example_card_messages_first_ciphertext :
    Nat.card {z : ZMod ((53 * 97) * (61 * 89)) //
      (encryptZMod (53 * 97) (61 * 89) 7 z).1 = (787 : ZMod (53 * 97))} = 5429 := by
  have hcop' : (53 * 97).Coprime (61 * 89) :=
    coprime_prime_mul_prime_mul
      example_prime_53 example_prime_97 example_prime_61 example_prime_89
      (by decide) (by decide) (by decide) (by decide)
  rw [card_messages_with_first_ciphertext
    example_prime_53 example_prime_97 (by decide)
    hcop' example_d₁_inv (787 : ZMod (53 * 97)), example_N₂_eq]

/-- **Example 2.2 Second-Modulus Redundancy Fiber Size**: Compromising $N_2 = 5429$ and observing
the second ciphertext $w_2 = 3757$ leaves exactly $N_1 = 5141$ distinct messages in
$\mathbb{Z}/(5141 \times 5429)\mathbb{Z}$ with second ciphertext $3757$. -/
theorem example_card_messages_second_ciphertext :
    Nat.card {z : ZMod ((53 * 97) * (61 * 89)) //
      (encryptZMod (53 * 97) (61 * 89) 7 z).2 = (3757 : ZMod (61 * 89))} = 5141 := by
  have hcop' : (53 * 97).Coprime (61 * 89) :=
    coprime_prime_mul_prime_mul
      example_prime_53 example_prime_97 example_prime_61 example_prime_89
      (by decide) (by decide) (by decide) (by decide)
  rw [card_messages_with_second_ciphertext
    example_prime_61 example_prime_89 (by decide)
    hcop' example_d₂_inv (3757 : ZMod (61 * 89)), example_N₁_eq]

end Papers.arxiv_2507_14197
