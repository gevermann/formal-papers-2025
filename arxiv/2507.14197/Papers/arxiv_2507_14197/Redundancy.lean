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

public import Papers.arxiv_2507_14197.Correctness

/-!
# DM-RSA Moduli Redundancy and Statistical Branch Independence

This module formalizes Points 2 and 4 of Theorem 2.3 (*DM-RSA Security*) in Andriamifidisoa
Ramamonjy and Rufine Marius Lalasoa, *DM-RSA: An Extension of RSA with Dual Modulus*
(`arXiv:2507.14197v1`).

Note that physical timing side-channel models are discussed informally in the source preprint; this
module proves the exact algebraic fiber-cardinality and uniform-distribution statistical
independence theorems underlying Points 2 and 4:

1. **Moduli Redundancy Under Partial Compromise (Point 2)**: Observing one ciphertext component
   $w_1$ (and even compromising $N_1$ to learn $d_1$ and $z \bmod N_1 = w_1^{d_1}$) leaves a fiber
   of exactly $N_2 = p_2 q_2 > 1$ indistinguishable messages in $\mathbb{Z}/(N_1 N_2)\mathbb{Z}$
   (one for each residue $r_2 \in \mathbb{Z}/N_2\mathbb{Z}$), and symmetrically for $N_2$.
2. **Exact Statistical Branch Independence (Point 4)**: Under the uniform distribution on
   $\mathbb{Z}/(N_1 N_2)\mathbb{Z}$, any event $A \subseteq \mathbb{Z}/N_1\mathbb{Z}$ on the
   first modulus branch is statistically independent of any event
   $B \subseteq \mathbb{Z}/N_2\mathbb{Z}$ on the second modulus branch (both between ciphertext and
   opposite plaintext residue, and between the two ciphertext components).

## Main declarations

- `Papers.arxiv_2507_14197.exists_unique_message_of_first_ciphertext` and
  `Papers.arxiv_2507_14197.exists_unique_message_of_second_ciphertext`: natural-number partial
  compromise ambiguity on $\{0, \dots, N_1 N_2 - 1\}$.
- `Papers.arxiv_2507_14197.firstCiphertext_eq_iff_castHom_eq`: compromising $N_1$ to learn $d_1$
  determines only $z \bmod N_1 = w_1^{d_1}$, preserving the exact fiber over $w_1$.
- `Papers.arxiv_2507_14197.firstCiphertextSecondResidueEquiv` and
  `Papers.arxiv_2507_14197.secondCiphertextFirstResidueEquiv`: canonical bijections
  $\mathbb{Z}/(N_1 N_2)\mathbb{Z} \simeq (\mathbb{Z}/N_1\mathbb{Z}) \times
  (\mathbb{Z}/N_2\mathbb{Z})$ decoupling the two branches.
- `Papers.arxiv_2507_14197.card_messages_with_first_ciphertext`,
  `Papers.arxiv_2507_14197.one_lt_card_messages_with_first_ciphertext`,
  `Papers.arxiv_2507_14197.card_messages_with_second_ciphertext`, and
  `Papers.arxiv_2507_14197.one_lt_card_messages_with_second_ciphertext`: exact fiber sizes $N_2$
  and $N_1$ (both $> 1$).
- `Papers.arxiv_2507_14197.branch_independence_firstCiphertext_secondResidue`,
  `Papers.arxiv_2507_14197.branch_independence_firstResidue_secondCiphertext`, and
  `Papers.arxiv_2507_14197.branch_independence_ciphertexts`: exact combinatorial/statistical
  independence of the two modulus branches under the uniform message distribution.

## Source correspondence

- Theorem 2.3 (`DRSA-ENG-2.tex`, lines 106–120):
  - Point 2 (Moduli Redundancy, line 115): `exists_unique_message_of_first_ciphertext`,
    `exists_unique_message_of_second_ciphertext`, `firstCiphertext_eq_iff_castHom_eq`,
    `firstCiphertextFiberEquiv`, `secondCiphertextFiberEquiv`,
    `card_messages_with_first_ciphertext`, `one_lt_card_messages_with_first_ciphertext`,
    `card_messages_with_second_ciphertext`, `one_lt_card_messages_with_second_ciphertext`.
  - Point 4 (Side-Channel Branch Independence, line 117):
    `firstCiphertextSecondResidueEquiv`, `secondCiphertextFirstResidueEquiv`,
    `card_firstCiphertext_and_secondResidue`, `branch_independence_firstCiphertext_secondResidue`,
    `card_firstResidue_and_secondCiphertext`, `branch_independence_firstResidue_secondCiphertext`,
    `card_ciphertexts`, `branch_independence_ciphertexts`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_14197

/-! ### Theorem 2.3 (Point 2): Moduli Redundancy Under Partial Compromise -/

/-- **Partial Compromise Leaves Full Second-Modulus Ambiguity (Theorem 2.3, Point 2)**: Suppose an
attacker compromises the first modulus $N_1 = p_1 q_1$ and observes the first ciphertext component
$w_1 < N_1$. Then for every candidate second plaintext residue $r_2 < N_2 = p_2 q_2$, there exists a
unique message $z < N_1 N_2$ whose first ciphertext component is $(E_k(z))_1 = w_1$ and whose
residue modulo $N_2$ is $z \bmod N_2 = r_2$. -/
theorem exists_unique_message_of_first_ciphertext {p₁ q₁ p₂ q₂ k d₁ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    {w₁ r₂ : ℕ} (hw₁ : w₁ < p₁ * q₁) (hr₂ : r₂ < p₂ * q₂) :
    ∃! z, z < (p₁ * q₁) * (p₂ * q₂) ∧
      (encrypt (p₁ * q₁) (p₂ * q₂) k z).1 = w₁ ∧ z % (p₂ * q₂) = r₂ := by
  have hkd₁' : d₁ * k ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)] := by rwa [mul_comm d₁ k]
  refine ⟨decrypt hcop d₁ 1 w₁ r₂, ?_, ?_⟩
  · refine ⟨decrypt_lt_mul hcop (prime_mul_ne_zero hp₁ hq₁) (prime_mul_ne_zero hp₂ hq₂) d₁ 1 w₁ r₂,
      ?_, ?_⟩
    · simp only [encrypt_fst]
      calc
        (decrypt hcop d₁ 1 w₁ r₂) ^ k % (p₁ * q₁)
          = (decrypt hcop d₁ 1 w₁ r₂ % (p₁ * q₁)) ^ k % (p₁ * q₁) := by rw [Nat.pow_mod]
        _ = (w₁ ^ d₁ % (p₁ * q₁)) ^ k % (p₁ * q₁) := by rw [decrypt_mod_left]
        _ = w₁ % (p₁ * q₁) := rsa_recover_mod hp₁ hq₁ hp₁q₁ hkd₁' w₁
        _ = w₁ := Nat.mod_eq_of_lt hw₁
    · rw [decrypt_mod_right, pow_one, Nat.mod_eq_of_lt hr₂]
  · rintro z ⟨hzlt, hzfst, hzsnd⟩
    symm
    apply decrypt_eq_of_modEq hcop d₁ 1 w₁ r₂ z hzlt
    · rw [← hzfst, encrypt_fst]
      exact (rsa_recover_modEq hp₁ hq₁ hp₁q₁ hkd₁ z).symm
    · rw [pow_one, Nat.ModEq, hzsnd, Nat.mod_eq_of_lt hr₂]

/-- **Symmetric Partial Compromise on Second Modulus (Theorem 2.3, Point 2)**: Given any second
ciphertext component $w_2 < N_2 = p_2 q_2$ and any candidate first plaintext residue
$r_1 < N_1 = p_1 q_1$, there exists a unique message $z < N_1 N_2$ with $z \bmod N_1 = r_1$ and
$(E_k(z))_2 = w_2$. -/
theorem exists_unique_message_of_second_ciphertext {p₁ q₁ p₂ q₂ k d₂ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    {r₁ w₂ : ℕ} (hr₁ : r₁ < p₁ * q₁) (hw₂ : w₂ < p₂ * q₂) :
    ∃! z, z < (p₁ * q₁) * (p₂ * q₂) ∧
      z % (p₁ * q₁) = r₁ ∧ (encrypt (p₁ * q₁) (p₂ * q₂) k z).2 = w₂ := by
  have hkd₂' : d₂ * k ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)] := by rwa [mul_comm d₂ k]
  refine ⟨decrypt hcop 1 d₂ r₁ w₂, ?_, ?_⟩
  · refine ⟨decrypt_lt_mul hcop (prime_mul_ne_zero hp₁ hq₁) (prime_mul_ne_zero hp₂ hq₂) 1 d₂ r₁ w₂,
      ?_, ?_⟩
    · rw [decrypt_mod_left, pow_one, Nat.mod_eq_of_lt hr₁]
    · simp only [encrypt_snd]
      calc
        (decrypt hcop 1 d₂ r₁ w₂) ^ k % (p₂ * q₂)
          = (decrypt hcop 1 d₂ r₁ w₂ % (p₂ * q₂)) ^ k % (p₂ * q₂) := by rw [Nat.pow_mod]
        _ = (w₂ ^ d₂ % (p₂ * q₂)) ^ k % (p₂ * q₂) := by rw [decrypt_mod_right]
        _ = w₂ % (p₂ * q₂) := rsa_recover_mod hp₂ hq₂ hp₂q₂ hkd₂' w₂
        _ = w₂ := Nat.mod_eq_of_lt hw₂
  · rintro z ⟨hzlt, hzfst, hzsnd⟩
    symm
    apply decrypt_eq_of_modEq hcop 1 d₂ r₁ w₂ z hzlt
    · rw [pow_one, Nat.ModEq, hzfst, Nat.mod_eq_of_lt hr₁]
    · rw [← hzsnd, encrypt_snd]
      exact (rsa_recover_modEq hp₂ hq₂ hp₂q₂ hkd₂ z).symm

/-- **First-Branch Compromise Equivalence (Theorem 2.3, Point 2)**: Knowing the first private
exponent $d_1$ converts observing $(E_k(z))_1 = w_1$ into knowing the first plaintext residue
$z \bmod N_1 = w_1^{d_1}$, leaving the exact same fiber of messages in
$\mathbb{Z}/(N_1 N_2)\mathbb{Z}$. -/
theorem firstCiphertext_eq_iff_castHom_eq {p₁ q₁ p₂ q₂ k d₁ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (z : ZMod ((p₁ * q₁) * (p₂ * q₂))) (w₁ : ZMod (p₁ * q₁)) :
    (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).1 = w₁ ↔
      ZMod.castHom (dvd_mul_right (p₁ * q₁) (p₂ * q₂)) (ZMod (p₁ * q₁)) z = w₁ ^ d₁ := by
  rw [encryptZMod_fst]
  constructor
  · intro h
    rw [← h, zmod_pow_mul_eq_self hp₁ hq₁ hp₁q₁ hkd₁]
  · intro h
    rw [h, zmod_pow_mul_eq_self' hp₁ hq₁ hp₁q₁ hkd₁]

/-- **Side-Channel Branch Independence Equivalence (Theorem 2.3, Points 2 and 4)**: The map sending
a message $z \in \mathbb{Z}/(N_1 N_2)\mathbb{Z}$ to its first ciphertext component
$(E_k(z))_1 \in \mathbb{Z}/N_1\mathbb{Z}$ paired with its second plaintext residue
$(z \bmod N_2) \in \mathbb{Z}/N_2\mathbb{Z}$ is a bijection. -/
def firstCiphertextSecondResidueEquiv {p₁ q₁ p₂ q₂ k d₁ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)]) :
    ZMod ((p₁ * q₁) * (p₂ * q₂)) ≃ ZMod (p₁ * q₁) × ZMod (p₂ * q₂) where
  toFun z := ((encryptZMod (p₁ * q₁) (p₂ * q₂) k z).1,
    ZMod.castHom (dvd_mul_left (p₂ * q₂) (p₁ * q₁)) (ZMod (p₂ * q₂)) z)
  invFun p := decryptZMod hcop d₁ 1 p
  left_inv z := by
    apply (ZMod.chineseRemainder hcop).injective
    dsimp only
    rw [chineseRemainder_decryptZMod, encryptZMod_fst,
      ← chineseRemainder_fst hcop z, ← chineseRemainder_snd hcop z]
    ext
    · exact zmod_pow_mul_eq_self hp₁ hq₁ hp₁q₁ hkd₁ (ZMod.chineseRemainder hcop z).1
    · exact pow_one (ZMod.chineseRemainder hcop z).2
  right_inv p := by
    ext
    · dsimp only
      rw [encryptZMod_fst, ← chineseRemainder_fst hcop (decryptZMod hcop d₁ 1 p),
        chineseRemainder_decryptZMod]
      exact zmod_pow_mul_eq_self' hp₁ hq₁ hp₁q₁ hkd₁ p.1
    · dsimp only
      rw [← chineseRemainder_snd hcop (decryptZMod hcop d₁ 1 p),
        chineseRemainder_decryptZMod, pow_one]

@[simp, grind =]
lemma firstCiphertextSecondResidueEquiv_apply {p₁ q₁ p₂ q₂ k d₁ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (z : ZMod ((p₁ * q₁) * (p₂ * q₂))) :
    firstCiphertextSecondResidueEquiv hp₁ hq₁ hp₁q₁ hcop hkd₁ z =
      ((encryptZMod (p₁ * q₁) (p₂ * q₂) k z).1,
       ZMod.castHom (dvd_mul_left (p₂ * q₂) (p₁ * q₁)) (ZMod (p₂ * q₂)) z) := by rfl

@[simp, grind =]
lemma firstCiphertextSecondResidueEquiv_symm_apply {p₁ q₁ p₂ q₂ k d₁ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (p : ZMod (p₁ * q₁) × ZMod (p₂ * q₂)) :
    (firstCiphertextSecondResidueEquiv hp₁ hq₁ hp₁q₁ hcop hkd₁).symm p =
      decryptZMod hcop d₁ 1 p := by rfl

/-- **Symmetric Second-Branch Independence Equivalence (Theorem 2.3, Points 2 and 4)**: The map
sending $z \in \mathbb{Z}/(N_1 N_2)\mathbb{Z}$ to $((z \bmod N_1), (E_k(z))_2)$ is a bijection
$\mathbb{Z}/(N_1 N_2)\mathbb{Z} \simeq (\mathbb{Z}/N_1\mathbb{Z}) \times
(\mathbb{Z}/N_2\mathbb{Z})$. -/
def secondCiphertextFirstResidueEquiv {p₁ q₁ p₂ q₂ k d₂ : ℕ}
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)]) :
    ZMod ((p₁ * q₁) * (p₂ * q₂)) ≃ ZMod (p₁ * q₁) × ZMod (p₂ * q₂) where
  toFun z := (ZMod.castHom (dvd_mul_right (p₁ * q₁) (p₂ * q₂)) (ZMod (p₁ * q₁)) z,
    (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).2)
  invFun p := decryptZMod hcop 1 d₂ p
  left_inv z := by
    apply (ZMod.chineseRemainder hcop).injective
    dsimp only
    rw [chineseRemainder_decryptZMod, encryptZMod_snd,
      ← chineseRemainder_fst hcop z, ← chineseRemainder_snd hcop z]
    ext
    · exact pow_one (ZMod.chineseRemainder hcop z).1
    · exact zmod_pow_mul_eq_self hp₂ hq₂ hp₂q₂ hkd₂ (ZMod.chineseRemainder hcop z).2
  right_inv p := by
    ext
    · dsimp only
      rw [← chineseRemainder_fst hcop (decryptZMod hcop 1 d₂ p),
        chineseRemainder_decryptZMod, pow_one]
    · dsimp only
      rw [encryptZMod_snd, ← chineseRemainder_snd hcop (decryptZMod hcop 1 d₂ p),
        chineseRemainder_decryptZMod]
      exact zmod_pow_mul_eq_self' hp₂ hq₂ hp₂q₂ hkd₂ p.2

@[simp, grind =]
lemma secondCiphertextFirstResidueEquiv_apply {p₁ q₁ p₂ q₂ k d₂ : ℕ}
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    (z : ZMod ((p₁ * q₁) * (p₂ * q₂))) :
    secondCiphertextFirstResidueEquiv hp₂ hq₂ hp₂q₂ hcop hkd₂ z =
      (ZMod.castHom (dvd_mul_right (p₁ * q₁) (p₂ * q₂)) (ZMod (p₁ * q₁)) z,
       (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).2) := by rfl

@[simp, grind =]
lemma secondCiphertextFirstResidueEquiv_symm_apply {p₁ q₁ p₂ q₂ k d₂ : ℕ}
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    (p : ZMod (p₁ * q₁) × ZMod (p₂ * q₂)) :
    (secondCiphertextFirstResidueEquiv hp₂ hq₂ hp₂q₂ hcop hkd₂).symm p =
      decryptZMod hcop 1 d₂ p := by rfl

/-- **First-Modulus Compromise Fiber Equivalence (Theorem 2.3, Point 2)**: For any fixed first
ciphertext $w_1 \in \mathbb{Z}/N_1\mathbb{Z}$, the fiber of messages
$z \in \mathbb{Z}/(N_1 N_2)\mathbb{Z}$ with first ciphertext $(E_k(z))_1 = w_1$ is in canonical
bijection with $\mathbb{Z}/N_2\mathbb{Z}$ via the second plaintext residue projection
$z \mapsto (z \bmod N_2)$. -/
def firstCiphertextFiberEquiv {p₁ q₁ p₂ q₂ k d₁ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (w₁ : ZMod (p₁ * q₁)) :
    {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).1 = w₁} ≃ ZMod (p₂ * q₂) where
  toFun z := (firstCiphertextSecondResidueEquiv hp₁ hq₁ hp₁q₁ hcop hkd₁ z.1).2
  invFun r₂ := ⟨(firstCiphertextSecondResidueEquiv hp₁ hq₁ hp₁q₁ hcop hkd₁).symm (w₁, r₂), by
    have h := (firstCiphertextSecondResidueEquiv hp₁ hq₁ hp₁q₁ hcop hkd₁).apply_symm_apply (w₁, r₂)
    exact congr_arg Prod.fst h⟩
  left_inv := by
    rintro ⟨z, hz⟩
    ext
    dsimp only
    have hfst : (firstCiphertextSecondResidueEquiv hp₁ hq₁ hp₁q₁ hcop hkd₁ z).1 = w₁ := hz
    rw [← hfst, Prod.mk.eta,
      (firstCiphertextSecondResidueEquiv hp₁ hq₁ hp₁q₁ hcop hkd₁).symm_apply_apply]
  right_inv r₂ := by
    dsimp only
    have h := (firstCiphertextSecondResidueEquiv hp₁ hq₁ hp₁q₁ hcop hkd₁).apply_symm_apply (w₁, r₂)
    exact congr_arg Prod.snd h

lemma firstCiphertextFiberEquiv_apply {p₁ q₁ p₂ q₂ k d₁ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (w₁ : ZMod (p₁ * q₁))
    (z : {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).1 = w₁}) :
    firstCiphertextFiberEquiv hp₁ hq₁ hp₁q₁ hcop hkd₁ w₁ z =
      ZMod.castHom (dvd_mul_left (p₂ * q₂) (p₁ * q₁)) (ZMod (p₂ * q₂)) z.1 := by rfl

lemma firstCiphertextFiberEquiv_symm_coe {p₁ q₁ p₂ q₂ k d₁ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (w₁ : ZMod (p₁ * q₁)) (r₂ : ZMod (p₂ * q₂)) :
    ((firstCiphertextFiberEquiv hp₁ hq₁ hp₁q₁ hcop hkd₁ w₁).symm r₂ :
      ZMod ((p₁ * q₁) * (p₂ * q₂))) = decryptZMod hcop d₁ 1 (w₁, r₂) := by rfl

/-- **Fiber Cardinality Under First-Modulus Compromise (Theorem 2.3, Point 2)**: For any fixed
first ciphertext $w_1 \in \mathbb{Z}/N_1\mathbb{Z}$, the set of messages
$z \in \mathbb{Z}/(N_1 N_2)\mathbb{Z}$ whose first ciphertext component equals $w_1$ has
cardinality exactly $N_2 = p_2 q_2$. -/
theorem card_messages_with_first_ciphertext {p₁ q₁ p₂ q₂ k d₁ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (w₁ : ZMod (p₁ * q₁)) :
    Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).1 = w₁} = p₂ * q₂ := by
  rw [Nat.card_congr (firstCiphertextFiberEquiv hp₁ hq₁ hp₁q₁ hcop hkd₁ w₁), Nat.card_zmod]

/-- **Strict Ambiguity Under First-Modulus Compromise (Theorem 2.3, Point 2)**: When $p_2, q_2$ are
prime, strictly more than one message in $\mathbb{Z}/(N_1 N_2)\mathbb{Z}$ shares any given first
ciphertext $w_1$. -/
theorem one_lt_card_messages_with_first_ciphertext {p₁ q₁ p₂ q₂ k d₁ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (w₁ : ZMod (p₁ * q₁)) :
    1 < Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).1 = w₁} := by
  rw [card_messages_with_first_ciphertext hp₁ hq₁ hp₁q₁ hcop hkd₁ w₁]
  exact one_lt_prime_mul hp₂ hq₂

/-- **Second-Modulus Compromise Fiber Equivalence (Theorem 2.3, Point 2)**: For any fixed second
ciphertext $w_2 \in \mathbb{Z}/N_2\mathbb{Z}$, the fiber of messages
$z \in \mathbb{Z}/(N_1 N_2)\mathbb{Z}$ with second ciphertext $(E_k(z))_2 = w_2$ is in canonical
bijection with $\mathbb{Z}/N_1\mathbb{Z}$ via the first plaintext residue projection
$z \mapsto (z \bmod N_1)$. -/
def secondCiphertextFiberEquiv {p₁ q₁ p₂ q₂ k d₂ : ℕ}
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    (w₂ : ZMod (p₂ * q₂)) :
    {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).2 = w₂} ≃ ZMod (p₁ * q₁) where
  toFun z := (secondCiphertextFirstResidueEquiv hp₂ hq₂ hp₂q₂ hcop hkd₂ z.1).1
  invFun r₁ := ⟨(secondCiphertextFirstResidueEquiv hp₂ hq₂ hp₂q₂ hcop hkd₂).symm (r₁, w₂), by
    have h := (secondCiphertextFirstResidueEquiv hp₂ hq₂ hp₂q₂ hcop hkd₂).apply_symm_apply (r₁, w₂)
    exact congr_arg Prod.snd h⟩
  left_inv := by
    rintro ⟨z, hz⟩
    ext
    dsimp only
    have hsnd : (secondCiphertextFirstResidueEquiv hp₂ hq₂ hp₂q₂ hcop hkd₂ z).2 = w₂ := hz
    rw [← hsnd, Prod.mk.eta,
      (secondCiphertextFirstResidueEquiv hp₂ hq₂ hp₂q₂ hcop hkd₂).symm_apply_apply]
  right_inv r₁ := by
    dsimp only
    have h := (secondCiphertextFirstResidueEquiv hp₂ hq₂ hp₂q₂ hcop hkd₂).apply_symm_apply (r₁, w₂)
    exact congr_arg Prod.fst h

lemma secondCiphertextFiberEquiv_apply {p₁ q₁ p₂ q₂ k d₂ : ℕ}
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    (w₂ : ZMod (p₂ * q₂))
    (z : {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).2 = w₂}) :
    secondCiphertextFiberEquiv hp₂ hq₂ hp₂q₂ hcop hkd₂ w₂ z =
      ZMod.castHom (dvd_mul_right (p₁ * q₁) (p₂ * q₂)) (ZMod (p₁ * q₁)) z.1 := by rfl

lemma secondCiphertextFiberEquiv_symm_coe {p₁ q₁ p₂ q₂ k d₂ : ℕ}
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    (w₂ : ZMod (p₂ * q₂)) (r₁ : ZMod (p₁ * q₁)) :
    ((secondCiphertextFiberEquiv hp₂ hq₂ hp₂q₂ hcop hkd₂ w₂).symm r₁ :
      ZMod ((p₁ * q₁) * (p₂ * q₂))) = decryptZMod hcop 1 d₂ (r₁, w₂) := by rfl

/-- **Fiber Cardinality Under Second-Modulus Compromise (Theorem 2.3, Point 2)**: For any fixed
second ciphertext $w_2 \in \mathbb{Z}/N_2\mathbb{Z}$, the set of messages
$z \in \mathbb{Z}/(N_1 N_2)\mathbb{Z}$ whose second ciphertext component equals $w_2$ has
cardinality exactly $N_1 = p_1 q_1$. -/
theorem card_messages_with_second_ciphertext {p₁ q₁ p₂ q₂ k d₂ : ℕ}
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    (w₂ : ZMod (p₂ * q₂)) :
    Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).2 = w₂} = p₁ * q₁ := by
  rw [Nat.card_congr (secondCiphertextFiberEquiv hp₂ hq₂ hp₂q₂ hcop hkd₂ w₂), Nat.card_zmod]

/-- **Strict Ambiguity Under Second-Modulus Compromise (Theorem 2.3, Point 2)**: When $p_1, q_1$
are prime, strictly more than one message in $\mathbb{Z}/(N_1 N_2)\mathbb{Z}$ shares any given
second ciphertext $w_2$. -/
theorem one_lt_card_messages_with_second_ciphertext {p₁ q₁ p₂ q₂ k d₂ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    (w₂ : ZMod (p₂ * q₂)) :
    1 < Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).2 = w₂} := by
  rw [card_messages_with_second_ciphertext hp₂ hq₂ hp₂q₂ hcop hkd₂ w₂]
  exact one_lt_prime_mul hp₁ hq₁

/-! ### Theorem 2.3 (Point 4): Exact Statistical Independence of the Two Modulus Branches -/

private def prodSubtypeEquiv {α β γ : Type*} (e : α ≃ β × γ) (A : Set β) (B : Set γ) :
    {x : α // (e x).1 ∈ A ∧ (e x).2 ∈ B} ≃ ↥A × ↥B where
  toFun x := (⟨(e x.1).1, x.2.1⟩, ⟨(e x.1).2, x.2.2⟩)
  invFun p := ⟨e.symm (p.1.1, p.2.1), by
    simp [e.apply_symm_apply]⟩
  left_inv x := by
    ext
    exact e.symm_apply_apply x.1
  right_inv p := by
    ext <;> simp [e.apply_symm_apply]

private lemma natCard_prod_of_equiv {α β γ : Type*} (e : α ≃ β × γ)
    (A : Finset β) (B : Finset γ) :
    Nat.card {x : α // (e x).1 ∈ A ∧ (e x).2 ∈ B} = A.card * B.card := by
  have h := Nat.card_congr (prodSubtypeEquiv e (A : Set β) (B : Set γ))
  simpa [Nat.card_prod, Nat.card_coe_set_eq] using h

private lemma natCard_fst_of_equiv {α β γ : Type*} (e : α ≃ β × γ) (A : Finset β) :
    Nat.card {x : α // (e x).1 ∈ A} = A.card * Nat.card γ := by
  let e' : {x : α // (e x).1 ∈ A} ≃ ↥A × γ :=
    { toFun := fun x => (⟨(e x.1).1, x.2⟩, (e x.1).2)
      invFun := fun p => ⟨e.symm (p.1.1, p.2), by simp [e.apply_symm_apply]⟩
      left_inv := fun x => by ext; exact e.symm_apply_apply x.1
      right_inv := fun p => by
        rcases p with ⟨⟨b, hb⟩, c⟩
        ext <;> simp [e.apply_symm_apply] }
  simpa [Nat.card_prod, Nat.card_eq_fintype_card] using Nat.card_congr e'

private lemma natCard_snd_of_equiv {α β γ : Type*} (e : α ≃ β × γ) (B : Finset γ) :
    Nat.card {x : α // (e x).2 ∈ B} = Nat.card β * B.card := by
  let e' : {x : α // (e x).2 ∈ B} ≃ β × ↥B :=
    { toFun := fun x => ((e x.1).1, ⟨(e x.1).2, x.2⟩)
      invFun := fun p => ⟨e.symm (p.1, p.2.1), by simp [e.apply_symm_apply]⟩
      left_inv := fun x => by ext; exact e.symm_apply_apply x.1
      right_inv := fun p => by
        rcases p with ⟨b, ⟨c, hc⟩⟩
        ext <;> simp [e.apply_symm_apply] }
  simpa [Nat.card_prod, Nat.card_eq_fintype_card] using Nat.card_congr e'

/-- **Product Count for First Ciphertext and Second Residue (Theorem 2.3, Point 4)**: For any
events $A \subseteq \mathbb{Z}/N_1\mathbb{Z}$ and $B \subseteq \mathbb{Z}/N_2\mathbb{Z}$, the
number of messages $z \in \mathbb{Z}/(N_1 N_2)\mathbb{Z}$ with $(E_k(z))_1 \in A$ and
$(z \bmod N_2) \in B$ equals $|A| \cdot |B|$. -/
theorem card_firstCiphertext_and_secondResidue {p₁ q₁ p₂ q₂ k d₁ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (A : Finset (ZMod (p₁ * q₁))) (B : Finset (ZMod (p₂ * q₂))) :
    Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).1 ∈ A ∧
        ZMod.castHom (dvd_mul_left (p₂ * q₂) (p₁ * q₁)) (ZMod (p₂ * q₂)) z ∈ B} =
      A.card * B.card := by
  simpa [firstCiphertextSecondResidueEquiv_apply] using
    natCard_prod_of_equiv (firstCiphertextSecondResidueEquiv hp₁ hq₁ hp₁q₁ hcop hkd₁) A B

/-- **Statistical Branch Independence for First Ciphertext vs. Second Residue (Theorem 2.3,
Point 4)**: Under the uniform distribution on $\mathbb{Z}/(N_1 N_2)\mathbb{Z}$, any observable
event $A \subseteq \mathbb{Z}/N_1\mathbb{Z}$ on the first ciphertext branch is statistically
independent of any event $B \subseteq \mathbb{Z}/N_2\mathbb{Z}$ on the second plaintext residue. -/
theorem branch_independence_firstCiphertext_secondResidue {p₁ q₁ p₂ q₂ k d₁ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (A : Finset (ZMod (p₁ * q₁))) (B : Finset (ZMod (p₂ * q₂))) :
    Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).1 ∈ A ∧
        ZMod.castHom (dvd_mul_left (p₂ * q₂) (p₁ * q₁)) (ZMod (p₂ * q₂)) z ∈ B} *
      ((p₁ * q₁) * (p₂ * q₂)) =
    Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).1 ∈ A} *
    Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      ZMod.castHom (dvd_mul_left (p₂ * q₂) (p₁ * q₁)) (ZMod (p₂ * q₂)) z ∈ B} := by
  let e := firstCiphertextSecondResidueEquiv hp₁ hq₁ hp₁q₁ hcop hkd₁
  have hAB : Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).1 ∈ A ∧
        ZMod.castHom (dvd_mul_left (p₂ * q₂) (p₁ * q₁)) (ZMod (p₂ * q₂)) z ∈ B} =
      A.card * B.card :=
    card_firstCiphertext_and_secondResidue hp₁ hq₁ hp₁q₁ hcop hkd₁ A B
  have hA : Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).1 ∈ A} = A.card * (p₂ * q₂) := by
    simpa [e, firstCiphertextSecondResidueEquiv_apply, Nat.card_zmod] using
      natCard_fst_of_equiv e A
  have hB : Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      ZMod.castHom (dvd_mul_left (p₂ * q₂) (p₁ * q₁)) (ZMod (p₂ * q₂)) z ∈ B} =
      (p₁ * q₁) * B.card := by
    simpa [e, firstCiphertextSecondResidueEquiv_apply, Nat.card_zmod] using
      natCard_snd_of_equiv e B
  rw [hAB, hA, hB]
  ring

/-- **Symmetric Product Count for First Residue and Second Ciphertext (Theorem 2.3, Point 4)**. -/
theorem card_firstResidue_and_secondCiphertext {p₁ q₁ p₂ q₂ k d₂ : ℕ}
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    (A : Finset (ZMod (p₁ * q₁))) (B : Finset (ZMod (p₂ * q₂))) :
    Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      ZMod.castHom (dvd_mul_right (p₁ * q₁) (p₂ * q₂)) (ZMod (p₁ * q₁)) z ∈ A ∧
        (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).2 ∈ B} =
      A.card * B.card := by
  simpa [secondCiphertextFirstResidueEquiv_apply] using
    natCard_prod_of_equiv (secondCiphertextFirstResidueEquiv hp₂ hq₂ hp₂q₂ hcop hkd₂) A B

/-- **Symmetric Statistical Branch Independence for First Residue vs. Second Ciphertext
(Theorem 2.3, Point 4)**. -/
theorem branch_independence_firstResidue_secondCiphertext {p₁ q₁ p₂ q₂ k d₂ : ℕ}
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    (A : Finset (ZMod (p₁ * q₁))) (B : Finset (ZMod (p₂ * q₂))) :
    Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      ZMod.castHom (dvd_mul_right (p₁ * q₁) (p₂ * q₂)) (ZMod (p₁ * q₁)) z ∈ A ∧
        (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).2 ∈ B} *
      ((p₁ * q₁) * (p₂ * q₂)) =
    Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      ZMod.castHom (dvd_mul_right (p₁ * q₁) (p₂ * q₂)) (ZMod (p₁ * q₁)) z ∈ A} *
    Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).2 ∈ B} := by
  let e := secondCiphertextFirstResidueEquiv hp₂ hq₂ hp₂q₂ hcop hkd₂
  have hAB : Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      ZMod.castHom (dvd_mul_right (p₁ * q₁) (p₂ * q₂)) (ZMod (p₁ * q₁)) z ∈ A ∧
        (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).2 ∈ B} =
      A.card * B.card :=
    card_firstResidue_and_secondCiphertext hp₂ hq₂ hp₂q₂ hcop hkd₂ A B
  have hA : Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      ZMod.castHom (dvd_mul_right (p₁ * q₁) (p₂ * q₂)) (ZMod (p₁ * q₁)) z ∈ A} =
      A.card * (p₂ * q₂) := by
    simpa [e, secondCiphertextFirstResidueEquiv_apply, Nat.card_zmod] using
      natCard_fst_of_equiv e A
  have hB : Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).2 ∈ B} = (p₁ * q₁) * B.card := by
    simpa [e, secondCiphertextFirstResidueEquiv_apply, Nat.card_zmod] using
      natCard_snd_of_equiv e B
  rw [hAB, hA, hB]
  ring

/-- **Product Count for Both Ciphertext Components (Theorem 2.3, Point 4)**: For any events
$A \subseteq \mathbb{Z}/N_1\mathbb{Z}$ and $B \subseteq \mathbb{Z}/N_2\mathbb{Z}$, the number of
messages $z \in \mathbb{Z}/(N_1 N_2)\mathbb{Z}$ with $(E_k(z))_1 \in A$ and $(E_k(z))_2 \in B$
equals $|A| \cdot |B|$. -/
theorem card_ciphertexts {p₁ q₁ p₂ q₂ k d₁ d₂ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    (A : Finset (ZMod (p₁ * q₁))) (B : Finset (ZMod (p₂ * q₂))) :
    Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).1 ∈ A ∧
        (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).2 ∈ B} =
      A.card * B.card := by
  simpa [dmRsaEquiv_apply] using
    natCard_prod_of_equiv (dmRsaEquiv hp₁ hq₁ hp₁q₁ hp₂ hq₂ hp₂q₂ hcop hkd₁ hkd₂).toEquiv A B

/-- **Statistical Independence of the Two Ciphertext Branches (Theorem 2.3, Point 4)**: Under the
uniform distribution on $\mathbb{Z}/(N_1 N_2)\mathbb{Z}$, the two ciphertext components
$(E_k(z))_1 \in \mathbb{Z}/N_1\mathbb{Z}$ and $(E_k(z))_2 \in \mathbb{Z}/N_2\mathbb{Z}$ are
statistically independent. -/
theorem branch_independence_ciphertexts {p₁ q₁ p₂ q₂ k d₁ d₂ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hp₁q₁ : p₁ ≠ q₁)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hp₂q₂ : p₂ ≠ q₂)
    (hcop : (p₁ * q₁).Coprime (p₂ * q₂))
    (hkd₁ : k * d₁ ≡ 1 [MOD (p₁ - 1) * (q₁ - 1)])
    (hkd₂ : k * d₂ ≡ 1 [MOD (p₂ - 1) * (q₂ - 1)])
    (A : Finset (ZMod (p₁ * q₁))) (B : Finset (ZMod (p₂ * q₂))) :
    Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).1 ∈ A ∧
        (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).2 ∈ B} *
      ((p₁ * q₁) * (p₂ * q₂)) =
    Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).1 ∈ A} *
    Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).2 ∈ B} := by
  let e := (dmRsaEquiv hp₁ hq₁ hp₁q₁ hp₂ hq₂ hp₂q₂ hcop hkd₁ hkd₂).toEquiv
  have hAB : Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).1 ∈ A ∧
        (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).2 ∈ B} =
      A.card * B.card :=
    card_ciphertexts hp₁ hq₁ hp₁q₁ hp₂ hq₂ hp₂q₂ hcop hkd₁ hkd₂ A B
  have hA : Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).1 ∈ A} = A.card * (p₂ * q₂) := by
    simpa [e, dmRsaEquiv_apply, Nat.card_zmod] using natCard_fst_of_equiv e A
  have hB : Nat.card {z : ZMod ((p₁ * q₁) * (p₂ * q₂)) //
      (encryptZMod (p₁ * q₁) (p₂ * q₂) k z).2 ∈ B} = (p₁ * q₁) * B.card := by
    simpa [e, dmRsaEquiv_apply, Nat.card_zmod] using natCard_snd_of_equiv e B
  rw [hAB, hA, hB]
  ring

end Papers.arxiv_2507_14197
