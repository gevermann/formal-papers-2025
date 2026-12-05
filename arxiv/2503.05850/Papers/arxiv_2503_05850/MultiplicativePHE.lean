module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sefik Serengil, Alper Ozpinar, "Encrypted
   Vector Similarity Computations Using Partially Homomorphic Encryption: Applications and
   Performance Analysis", arXiv:2503.05850, https://arxiv.org/abs/2503.05850. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import Papers.arxiv_2503_05850.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Multiplicatively Homomorphic Encryption: RSA and ElGamal

This module formalizes the multiplicative homomorphism examples in Section 2 of Serengil and
Ozpinar (`arXiv:2503.05850`, `main.tex:146-151`, Equation `eq:homomorphic_computation_multiply`),
reusing upstream `CslibFrontier` RSA (`Cslib.Crypto.RSADesc`, `rsaEval`, `rsaInvert`) and ElGamal
(`Cslib.Crypto.PrimeOrderGroupFamily.elGamalEncrypt`, `elGamalDecrypt`) definitions alongside
standard multiplicative-group ElGamal.

## Main definitions

* `Papers.arxiv_2503_05850.rsaMultiplicativePHE`: RSA as a `MultiplicativePHE` over
  `ZMod desc.modulus`, backed by `Cslib.Crypto.RSADesc`.
* `Papers.arxiv_2503_05850.elGamalMultiplicativePHE`: `CslibFrontier` prime-order-group ElGamal
  as a `MultiplicativePHE` over `Multiplicative (F.Carrier d)`.
* `Papers.arxiv_2503_05850.groupElGamalMultiplicativePHE`: ElGamal over an arbitrary
  multiplicative commutative group `G`.

## Main results

* `Papers.arxiv_2503_05850.rsaEval_mul_mod`: multiplicativity of textbook RSA encryption.
* `Papers.arxiv_2503_05850.rsaInvert_mul_rsaEval`: Equation `eq:homomorphic_computation_multiply`
  for `Cslib.Crypto.rsaEval` / `rsaInvert`.
* `Papers.arxiv_2503_05850.elGamalDecrypt_add`: homomorphic decryption for
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalEncrypt` / `elGamalDecrypt`.
* `Papers.arxiv_2503_05850.rsa_nonvacuity_witness`: unconditional witness at `p = 5, q = 7,
  e = 5, d = 5`.
-/

public section

namespace Papers.arxiv_2503_05850

open Cslib.Crypto

/-! ### RSA Multiplicative Homomorphism (`main.tex:146-151`) -/

/-- Textbook RSA encryption `m ↦ m ^ e mod N` is multiplicative modulo `N`. -/
theorem rsaEval_mul_mod (N e a b : ℕ) :
    rsaEval N e (a * b) = rsaEval N e a * rsaEval N e b % N := by
  simp only [rsaEval, Nat.mul_mod_mod, Nat.mod_mul_mod, mul_pow]

/-- **Equation `eq:homomorphic_computation_multiply`** (`main.tex:148-151`) for upstream
`Cslib.Crypto.RSADesc`: multiplying RSA ciphertexts modulo `N` and decrypting recovers
`a * b mod N`. -/
theorem rsaInvert_mul_rsaEval (desc : RSADesc) (a b : ℕ) :
    rsaInvert desc.modulus desc.d
        (rsaEval desc.modulus desc.e a * rsaEval desc.modulus desc.e b % desc.modulus) =
      a * b % desc.modulus := by
  rw [← rsaEval_mul_mod, rsaInvert, rsaEval, ← Nat.pow_mod, ← pow_mul]
  exact rsa_pow_mul_modEq desc (a * b)

/-- RSA as a `MultiplicativePHE` over `ZMod desc.modulus`, backed by `Cslib.Crypto.RSADesc`. -/
def rsaMultiplicativePHE (desc : RSADesc) :
    MultiplicativePHE (ZMod desc.modulus) Unit (ZMod desc.modulus) where
  enc m _ := m ^ desc.e
  dec c := c ^ desc.d
  cMul := (· * ·)
  dec_enc m _ := by
    rw [← pow_mul]
    have hmod := rsa_pow_mul_modEq desc m.val
    have hcast : ((m.val ^ (desc.e * desc.d) : ℕ) : ZMod desc.modulus) =
        (m.val : ZMod desc.modulus) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using hcast
  dec_cMul c₁ c₂ := mul_pow c₁ c₂ desc.d

/-! ### ElGamal Multiplicative Homomorphism (`main.tex:146-151`) -/

/-- Homomorphic decryption for upstream `Cslib.Crypto.PrimeOrderGroupFamily.elGamalEncrypt` /
`elGamalDecrypt`: componentwise group addition of ciphertexts decrypts to the group sum of
messages (multiplicative homomorphism in additive group notation). -/
theorem elGamalDecrypt_add (F : PrimeOrderGroupFamily) (d : F.Desc)
    (α β₁ β₂ : ZMod (F.order d)) (m₁ m₂ : F.Carrier d) :
    let u := α • F.generator d
    let c₁ := F.elGamalEncrypt d u m₁ β₁
    let c₂ := F.elGamalEncrypt d u m₂ β₂
    F.elGamalDecrypt d α (c₁.1 + c₂.1, c₁.2 + c₂.2) = m₁ + m₂ := by
  simp only [PrimeOrderGroupFamily.elGamalDecrypt, PrimeOrderGroupFamily.elGamalEncrypt, smul_add,
    smul_smul, mul_comm β₁ α, mul_comm β₂ α]
  abel

/-- Upstream `CslibFrontier` ElGamal packaged as a `MultiplicativePHE` over
`Multiplicative (F.Carrier d)`. -/
def elGamalMultiplicativePHE (F : PrimeOrderGroupFamily) (d : F.Desc)
    (α : ZMod (F.order d)) :
    MultiplicativePHE (Multiplicative (F.Carrier d)) (ZMod (F.order d))
      (F.Carrier d × F.Carrier d) where
  enc m β := F.elGamalEncrypt d (α • F.generator d) (Multiplicative.toAdd m) β
  dec ct := Multiplicative.ofAdd (F.elGamalDecrypt d α ct)
  cMul c₁ c₂ := (c₁.1 + c₂.1, c₁.2 + c₂.2)
  dec_enc m β := by
    simp only [PrimeOrderGroupFamily.elGamalDecrypt_elGamalEncrypt, ofAdd_toAdd]
  dec_cMul c₁ c₂ := by
    simp only [PrimeOrderGroupFamily.elGamalDecrypt, smul_add, ← ofAdd_add]
    congr 1
    abel

/-- Standard multiplicative-group ElGamal encryption over any commutative group `G` as a
`MultiplicativePHE` (`eq:homomorphic_computation_multiply`). -/
def groupElGamalMultiplicativePHE {G : Type*} [CommGroup G] (g : G) (sk : ℤ) :
    MultiplicativePHE G ℤ (G × G) where
  enc m r := (g ^ r, (g ^ sk) ^ r * m)
  dec ct := ct.2 * (ct.1 ^ sk)⁻¹
  cMul c₁ c₂ := (c₁.1 * c₂.1, c₁.2 * c₂.2)
  dec_enc m r := by
    simp only [← zpow_mul, mul_comm sk r, mul_comm _ m, mul_inv_cancel_right]
  dec_cMul c₁ c₂ := by
    rw [mul_zpow, mul_inv]
    ac_rfl

/-! ### Non-Vacuity Witnesses -/

/-- Unconditional non-degenerate RSA witness: `p = 5, q = 7, N = 35, e = 5, d = 5`
(`e * d = 25 ≡ 1 (mod 24)`). -/
theorem rsa_nonvacuity_witness :
    ∃ desc : RSADesc,
      desc.modulus = 35 ∧
      let S := rsaMultiplicativePHE desc
      S.dec (S.cMul (S.enc 3 ()) (S.enc 4 ())) = (12 : ZMod desc.modulus) := by
  let desc : RSADesc :=
    { p := 5
      q := 7
      e := 5
      d := 5
      hp := by decide
      hq := by decide
      hpq := by decide
      he := by decide
      hed := by decide }
  refine ⟨desc, rfl, ?_⟩
  simp only [MultiplicativePHE.dec_cMul, MultiplicativePHE.dec_enc]
  decide

/-- Unconditional non-degenerate multiplicative-group ElGamal witness in `(ZMod 11)ˣ`. -/
theorem groupElGamal_nonvacuity_witness :
    let g : (ZMod 11)ˣ := ZMod.unitOfCoprime 2 (by decide)
    let S := groupElGamalMultiplicativePHE g 3
    let a : (ZMod 11)ˣ := ZMod.unitOfCoprime 3 (by decide)
    let b : (ZMod 11)ˣ := ZMod.unitOfCoprime 4 (by decide)
    S.dec (S.cMul (S.enc a 2) (S.enc b 5)) = a * b := by
  intro g S a b
  exact S.dec_cMul_enc a b 2 5

end Papers.arxiv_2503_05850
