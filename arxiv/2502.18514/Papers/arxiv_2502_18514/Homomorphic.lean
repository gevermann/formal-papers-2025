module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sefik Serengil, Alper Ozpinar, "CipherFace:
   A Fully Homomorphic Encryption-Driven Framework for Secure Cloud-Based Facial Recognition",
   arXiv:2502.18514, https://arxiv.org/abs/2502.18514. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18514.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import CslibFrontier.Crypto.Computational.Paillier.Finite
public import CslibFrontier.Crypto.Computational.ElGamal.Homomorphism
import Mathlib.FieldTheory.Finite.Basic

/-!
# CipherFace: Homomorphic Encryption Constructions and Upstream Bridges

Algebraic properties of `RingFHE`, lifting from scalar `RingFHE` to `VectorFHE`, concrete
partially homomorphic instantiations matching Section 4 of `arXiv:2502.18514` (`main.tex:126-147`)
— Paillier (`CslibFrontier.Crypto.Computational.Paillier.Finite`), ElGamal
(`CslibFrontier.Crypto.Computational.ElGamal.Homomorphism`), and textbook RSA — and a genuinely
randomized, key-sensitive polynomial ideal-masking `RingFHE` / `VectorFHE` over any commutative
ring (in particular `ℝ`).

## Main definitions

* `RingFHE.toAdditiveHE`, `RingFHE.toMultiplicativeHE`: every FHE scheme supports both additive
  and multiplicative homomorphisms (`main.tex:146`).
* `RingFHE.sumCipher`, `RingFHE.sumFin`, `RingFHE.toVectorFHE`: homomorphic finite summation and
  lifting of a scalar `RingFHE` over `ℝ` to `VectorFHE`.
* `paillierAdditiveHE`: Paillier additive HE backed by `CslibFrontier` (`main.tex:130`).
* `elGamalMultiplicativeHE`: ElGamal multiplicative HE backed by `CslibFrontier` (`main.tex:139`).
* `rsaMultiplicativeHE`: RSA multiplicative HE on `(ZMod N)ˣ` (`main.tex:76, 139`).
* `polyIdealFHE`, `polyIdealVectorFHE`: concrete randomized, key-sensitive polynomial ideal-masking
  FHE scheme over any commutative ring `P` and lifted to `EuclideanSpace ℝ (Fin n)`.

## Main results

* `RingFHE.decrypt_add_encrypt`, `RingFHE.decrypt_mul_encrypt`: Equations (1) and (2)
  (`eq:homomorphic_computation`, `eq:homomorphic_computation_multiply`) for any `RingFHE`.
* `paillier_probabilistic_add_hom`, `elGamal_encrypt_hom`, `paillier_mod15_witness`,
  `rsa_mod15_witness`, `polyIdealFHE_encrypt_injective_rand`, `polyIdealFHE_wrong_key_ne`:
  upstream homomorphism bridges and concrete non-degenerate witnesses for all encryption structures.
-/

public section

namespace Papers.arxiv_2502_18514

/-! ### General `RingFHE` Theory and Lifting to `VectorFHE` (`main.tex:126-147`) -/

section RingFHE

variable {PK SK Rand P C : Type*} [CommRing P]

/-- Every `RingFHE` scheme is an `AdditiveHE` scheme (`main.tex:146`). -/
def RingFHE.toAdditiveHE (S : RingFHE PK SK Rand P C) : AdditiveHE PK SK Rand P C where
  validKey := S.validKey
  encrypt := S.encrypt
  decrypt := S.decrypt
  addCipher := S.addCipher
  decrypt_encrypt := S.decrypt_encrypt
  decrypt_addCipher := S.decrypt_addCipher

/-- Every `RingFHE` scheme is a `MultiplicativeHE` scheme (`main.tex:146`). -/
def RingFHE.toMultiplicativeHE (S : RingFHE PK SK Rand P C) :
    MultiplicativeHE PK SK Rand P C where
  validKey := S.validKey
  encrypt := S.encrypt
  decrypt := S.decrypt
  mulCipher := S.mulCipher
  decrypt_encrypt := S.decrypt_encrypt
  decrypt_mulCipher := S.decrypt_mulCipher

/-- **Equation (1) (`eq:homomorphic_computation`, `main.tex:132-135`)** for any `RingFHE`:
`D(E(A) + E(B)) = A + B`. -/
theorem RingFHE.decrypt_add_encrypt (S : RingFHE PK SK Rand P C) {pk : PK} {sk : SK}
    (hk : S.validKey pk sk) (r₁ r₂ : Rand) (a b : P) :
    S.decrypt sk (S.addCipher pk (S.encrypt pk r₁ a) (S.encrypt pk r₂ b)) = a + b :=
  S.toAdditiveHE.decrypt_add_encrypt hk r₁ r₂ a b

/-- **Equation (2) (`eq:homomorphic_computation_multiply`, `main.tex:141-144`)** for any `RingFHE`:
`D(E(A) · E(B)) = A * B`. -/
theorem RingFHE.decrypt_mul_encrypt (S : RingFHE PK SK Rand P C) {pk : PK} {sk : SK}
    (hk : S.validKey pk sk) (r₁ r₂ : Rand) (a b : P) :
    S.decrypt sk (S.mulCipher pk (S.encrypt pk r₁ a) (S.encrypt pk r₂ b)) = a * b :=
  S.toMultiplicativeHE.decrypt_mul_encrypt hk r₁ r₂ a b

/-- Homomorphic subtraction of fresh ciphertexts in any `RingFHE`: `D(E(A) - E(B)) = A - B`. -/
theorem RingFHE.decrypt_sub_encrypt (S : RingFHE PK SK Rand P C) {pk : PK} {sk : SK}
    (hk : S.validKey pk sk) (r₁ r₂ : Rand) (a b : P) :
    S.decrypt sk (S.subCipher pk (S.encrypt pk r₁ a) (S.encrypt pk r₂ b)) = a - b := by
  rw [S.decrypt_subCipher hk, S.decrypt_encrypt hk, S.decrypt_encrypt hk]

/-- Homomorphic sum of a list of ciphertexts via `addCipher` and `zeroCipher`. -/
def RingFHE.sumCipher (S : RingFHE PK SK Rand P C) (pk : PK) : List C → C
  | [] => S.zeroCipher pk
  | c :: cs => S.addCipher pk c (S.sumCipher pk cs)

/-- Decryption commutes with `RingFHE.sumCipher`. -/
theorem RingFHE.decrypt_sumCipher (S : RingFHE PK SK Rand P C) {pk : PK} {sk : SK}
    (hk : S.validKey pk sk) (cs : List C) :
    S.decrypt sk (S.sumCipher pk cs) = (cs.map (S.decrypt sk)).sum := by
  induction cs with
  | nil =>
    simp [RingFHE.sumCipher, S.decrypt_zeroCipher hk]
  | cons c cs ih =>
    simp [RingFHE.sumCipher, S.decrypt_addCipher hk, ih]

/-- Homomorphic finite sum over `Fin n`. -/
def RingFHE.sumFin (S : RingFHE PK SK Rand P C) (pk : PK) {n : ℕ} (f : Fin n → C) : C :=
  S.sumCipher pk ((List.finRange n).map f)

/-- Decryption commutes with `RingFHE.sumFin`. -/
theorem RingFHE.decrypt_sumFin (S : RingFHE PK SK Rand P C) {pk : PK} {sk : SK}
    (hk : S.validKey pk sk) {n : ℕ} (f : Fin n → C) :
    S.decrypt sk (S.sumFin pk f) = ∑ i : Fin n, S.decrypt sk (f i) := by
  rw [RingFHE.sumFin, S.decrypt_sumCipher hk, List.map_map]
  exact Fin.sum_univ_def (fun i : Fin n ↦ S.decrypt sk (f i)) |>.symm

end RingFHE

/-- Canonical coordinatewise lift of any real scalar `RingFHE` scheme to a `VectorFHE` scheme on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def RingFHE.toVectorFHE {PK SK Rand C : Type*}
    (S : RingFHE PK SK Rand ℝ C) (n : ℕ) :
    VectorFHE PK SK (Fin n → Rand) Rand n (Fin n → C) C where
  validKey := S.validKey
  encryptVec pk r v := fun i ↦ S.encrypt pk (r i) (v i)
  encryptScalar := S.encrypt
  decryptVec sk c := WithLp.toLp 2 (fun i : Fin n ↦ S.decrypt sk (c i))
  decryptScalar := S.decrypt
  subVec pk c₁ c₂ := fun i ↦ S.subCipher pk (c₁ i) (c₂ i)
  dotVec pk c₁ c₂ := S.sumFin pk (fun i ↦ S.mulCipher pk (c₁ i) (c₂ i))
  subScalar := S.subCipher
  decryptVec_encryptVec hk r v := by
    ext i
    exact S.decrypt_encrypt hk (r i) (v i)
  decryptScalar_encryptScalar := S.decrypt_encrypt
  decryptVec_subVec hk c₁ c₂ := by
    ext i
    exact S.decrypt_subCipher hk (c₁ i) (c₂ i)
  decryptScalar_dotVec hk c₁ c₂ := by
    rw [S.decrypt_sumFin hk, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, S.decrypt_mulCipher hk, mul_comm]
  decryptScalar_subScalar := S.decrypt_subCipher

/-- Projection lemma: `validKey` on `S.toVectorFHE n` is `S.validKey`. -/
@[simp]
theorem RingFHE.toVectorFHE_validKey {PK SK Rand C : Type*}
    (S : RingFHE PK SK Rand ℝ C) (n : ℕ) (pk : PK) (sk : SK) :
    (S.toVectorFHE n).validKey pk sk ↔ S.validKey pk sk := by rfl

/-! ### Upstream `CslibFrontier` PHE Instantiations (`main.tex:76, 130, 139`) -/

/-- **Paillier additive homomorphic encryption (`main.tex:130`, Equation (1))**, directly
instantiated from `CslibFrontier.Crypto.Computational.Paillier.Finite`. -/
def paillierAdditiveHE (N : ℕ) [NeZero N] :
    AdditiveHE Unit ℕ (ZMod N)ˣ (ZMod N) (ZMod (N ^ 2))ˣ where
  validKey _ sk := N.Coprime N.totient ∧ sk = N.totient
  encrypt _ r m :=
    Cslib.Crypto.Paillier.oneAddPowHom N (.ofAdd m) * Cslib.Crypto.Paillier.powSelfHom N r
  decrypt sk c := Cslib.Crypto.paillierDecrypt N sk c
  addCipher _ c₁ c₂ := c₁ * c₂
  decrypt_encrypt hk r m := by
    rcases hk with ⟨hcop, rfl⟩
    exact Cslib.Crypto.paillierDecrypt_oneAddPowHom_mul hcop (.ofAdd m) r
  decrypt_addCipher hk c₁ c₂ := by
    rcases hk with ⟨hcop, rfl⟩
    have hbij := Cslib.Crypto.Paillier.bijective_coprod N hcop
    obtain ⟨⟨a₁, r₁⟩, hc₁⟩ := hbij.2 c₁
    obtain ⟨⟨a₂, r₂⟩, hc₂⟩ := hbij.2 c₂
    change Cslib.Crypto.Paillier.oneAddPowHom N a₁ * Cslib.Crypto.Paillier.powSelfHom N r₁ = c₁
      at hc₁
    change Cslib.Crypto.Paillier.oneAddPowHom N a₂ * Cslib.Crypto.Paillier.powSelfHom N r₂ = c₂
      at hc₂
    rw [← hc₁, ← hc₂, mul_mul_mul_comm, ← map_mul (Cslib.Crypto.Paillier.oneAddPowHom N),
      ← map_mul (Cslib.Crypto.Paillier.powSelfHom N),
      Cslib.Crypto.paillierDecrypt_oneAddPowHom_mul hcop,
      Cslib.Crypto.paillierDecrypt_oneAddPowHom_mul hcop,
      Cslib.Crypto.paillierDecrypt_oneAddPowHom_mul hcop]
    rfl

/-- Direct 1-to-1 bridge to `CslibFrontier`'s probabilistic Paillier additive homomorphism
(`Cslib.Crypto.paillierDecrypt_mul`, `main.tex:130-135`). -/
theorem paillier_probabilistic_add_hom {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    {m₁ m₂ : ZMod N} {c₁ c₂ : (ZMod (N ^ 2))ˣ}
    (hc₁ : c₁ ∈ (Cslib.ProbComp.eval (Cslib.Crypto.paillierEncrypt N m₁)).support)
    (hc₂ : c₂ ∈ (Cslib.ProbComp.eval (Cslib.Crypto.paillierEncrypt N m₂)).support) :
    Cslib.Crypto.paillierDecrypt N N.totient (c₁ * c₂) = m₁ + m₂ :=
  Cslib.Crypto.paillierDecrypt_mul hcop hc₁ hc₂

/-- Concrete non-degenerate witness for `paillierAdditiveHE` at modulus `N = 15 = 3 · 5`:
two distinct randomizers produce distinct ciphertexts of `3`, and multiplying encryptions of
`3` and `4` decrypts to `7 : ZMod 15`. -/
theorem paillier_mod15_witness :
    let H := paillierAdditiveHE 15
    ∃ (r₁ r₂ : (ZMod 15)ˣ),
      H.validKey () (Nat.totient 15) ∧
      H.encrypt () r₁ 3 ≠ H.encrypt () r₂ 3 ∧
      H.decrypt (Nat.totient 15) (H.addCipher () (H.encrypt () r₁ 3) (H.encrypt () r₂ 4)) = 7 := by
  intro H
  have hcop : Nat.Coprime 15 (Nat.totient 15) := by decide
  let r₁ : (ZMod 15)ˣ := 1
  let r₂ : (ZMod 15)ˣ := Units.mkOfMulEqOne (2 : ZMod 15) (8 : ZMod 15) (by decide)
  have hvalid : H.validKey () (Nat.totient 15) := ⟨hcop, rfl⟩
  have hne : H.encrypt () r₁ 3 ≠ H.encrypt () r₂ 3 := by
    intro heq
    have hinj := (Cslib.Crypto.Paillier.bijective_coprod 15 hcop).1
    have hpair : ((Multiplicative.ofAdd (3 : ZMod 15), r₁) :
        Multiplicative (ZMod 15) × (ZMod 15)ˣ) = (Multiplicative.ofAdd (3 : ZMod 15), r₂) :=
      hinj heq
    have hr : r₁ = r₂ := congrArg Prod.snd hpair
    have hval : (1 : ZMod 15) = (2 : ZMod 15) := congrArg Units.val hr
    exact absurd hval (by decide)
  have hsum :
      H.decrypt (Nat.totient 15) (H.addCipher () (H.encrypt () r₁ 3) (H.encrypt () r₂ 4)) = 7 := by
    rw [H.decrypt_add_encrypt hvalid r₁ r₂ 3 4]
    norm_num
  exact ⟨r₁, r₂, hvalid, hne, hsum⟩

/-- **ElGamal multiplicative homomorphic encryption (`main.tex:76, 139`, Equation (2))**, directly
instantiated from `CslibFrontier.Crypto.Computational.ElGamal.Homomorphism` (bridging its
additively written prime-order group `F.Carrier d` via `Multiplicative`). -/
def elGamalMultiplicativeHE (F : Cslib.Crypto.PrimeOrderGroupFamily) (d : F.Desc) :
    MultiplicativeHE (F.Carrier d) (ZMod (F.order d)) (ZMod (F.order d))
      (Multiplicative (F.Carrier d)) (F.Carrier d × F.Carrier d) where
  validKey pk sk := pk = sk • F.generator d
  encrypt pk r m := F.elGamalEncrypt d pk (Multiplicative.toAdd m) r
  decrypt sk ct := Multiplicative.ofAdd (F.elGamalDecrypt d sk ct)
  mulCipher _ c₁ c₂ := c₁ + c₂
  decrypt_encrypt hk r m := by
    rw [hk, F.elGamalDecrypt_elGamalEncrypt]
    rfl
  decrypt_mulCipher _ c₁ c₂ := by
    rw [F.elGamalDecrypt_add]
    rfl

/-- Ciphertext-level multiplicative homomorphism for `elGamalMultiplicativeHE`, proved directly
from `CslibFrontier`'s `Cslib.Crypto.PrimeOrderGroupFamily.elGamalEncrypt_add`. -/
theorem elGamal_encrypt_hom (F : Cslib.Crypto.PrimeOrderGroupFamily) (d : F.Desc)
    (u : F.Carrier d) (m₁ m₂ : Multiplicative (F.Carrier d)) (β₁ β₂ : ZMod (F.order d)) :
    (elGamalMultiplicativeHE F d).mulCipher u
        ((elGamalMultiplicativeHE F d).encrypt u β₁ m₁)
        ((elGamalMultiplicativeHE F d).encrypt u β₂ m₂) =
      (elGamalMultiplicativeHE F d).encrypt u (β₁ + β₂) (m₁ * m₂) := by
  exact F.elGamalEncrypt_add d u (Multiplicative.toAdd m₁) (Multiplicative.toAdd m₂) β₁ β₂

/-- **Textbook RSA multiplicative homomorphic encryption (`main.tex:76, 139`, Equation (2))** on
the unit group `(ZMod N)ˣ`. -/
def rsaMultiplicativeHE (N : ℕ) :
    MultiplicativeHE ℕ ℕ Unit (ZMod N)ˣ (ZMod N)ˣ where
  validKey e d := ∃ k : ℕ, e * d = 1 + k * N.totient
  encrypt e _ m := m ^ e
  decrypt d c := c ^ d
  mulCipher _ c₁ c₂ := c₁ * c₂
  decrypt_encrypt hk _ m := by
    rcases hk with ⟨k, hkd⟩
    rw [← pow_mul, hkd, pow_add, pow_one, mul_comm k N.totient, pow_mul, ZMod.pow_totient,
      one_pow, mul_one]
  decrypt_mulCipher _ c₁ c₂ := mul_pow c₁ c₂ _

/-- Concrete non-degenerate witness for `rsaMultiplicativeHE` at `N = 15, e = 3, d = 3`
(`3 · 3 = 1 + 1 · φ(15)`), verifying `D(E(2) · E(4)) = 8` in `(ZMod 15)ˣ`. -/
theorem rsa_mod15_witness :
    let H := rsaMultiplicativeHE 15
    let a : (ZMod 15)ˣ := Units.mkOfMulEqOne (2 : ZMod 15) (8 : ZMod 15) (by decide)
    let b : (ZMod 15)ˣ := Units.mkOfMulEqOne (4 : ZMod 15) (4 : ZMod 15) (by decide)
    H.validKey 3 3 ∧
      H.encrypt 3 () a ≠ a ∧
      H.decrypt 3 (H.mulCipher 3 (H.encrypt 3 () a) (H.encrypt 3 () b)) = a * b := by
  intro H a b
  have hvalid : H.validKey 3 3 := ⟨1, by decide⟩
  have hne : H.encrypt 3 () a ≠ a := by
    intro h
    have hv : (2 : ZMod 15) ^ 3 = (2 : ZMod 15) := congrArg Units.val h
    exact absurd hv (by decide)
  exact ⟨hvalid, hne, H.decrypt_mul_encrypt hvalid () () a b⟩

/-! ### Concrete Non-Degenerate Randomized `RingFHE` and `VectorFHE` over `ℝ` -/

/-- Polynomial ideal-masking fully homomorphic encryption over any commutative ring `P`:
a secret key is an evaluation point `sk : P`, a public key is a nonzero polynomial `pk : P[X]`
vanishing at `sk`, encryption masks `m` by adding `pk * r` for random `r : P[X]`, and decryption
evaluates at `sk`. -/
noncomputable def polyIdealFHE (P : Type*) [CommRing P] :
    RingFHE (Polynomial P) P (Polynomial P) P (Polynomial P) where
  validKey pk sk := pk.eval sk = 0 ∧ pk ≠ 0
  encrypt pk r m := Polynomial.C m + pk * r
  decrypt sk c := c.eval sk
  zeroCipher _ := 0
  addCipher _ c₁ c₂ := c₁ + c₂
  subCipher _ c₁ c₂ := c₁ - c₂
  mulCipher _ c₁ c₂ := c₁ * c₂
  decrypt_encrypt hk r m := by
    simp [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, hk.1]
  decrypt_zeroCipher _ := Polynomial.eval_zero
  decrypt_addCipher _ c₁ c₂ := Polynomial.eval_add
  decrypt_subCipher _ c₁ c₂ := Polynomial.eval_sub c₁ c₂ _
  decrypt_mulCipher _ c₁ c₂ := Polynomial.eval_mul

/-- For any nontrivial commutative ring `P` and any secret key `sk : P`, the linear polynomial
`X - C sk` is a valid public key for `polyIdealFHE P`. -/
theorem polyIdealFHE_validKey_X_sub_C {P : Type*} [CommRing P] [Nontrivial P] (sk : P) :
    (polyIdealFHE P).validKey (Polynomial.X - Polynomial.C sk) sk := by
  refine ⟨?_, ?_⟩
  · simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  · intro h
    have h1 := congrArg (Polynomial.eval (sk + 1)) h
    simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1

/-- `polyIdealFHE` is genuinely randomized over any integral domain: distinct randomness `r₁ ≠ r₂`
produces distinct ciphertexts of the same plaintext `m` that both decrypt to `m`. -/
theorem polyIdealFHE_encrypt_injective_rand {P : Type*} [CommRing P] [IsDomain P]
    {pk : Polynomial P} {sk : P} (hk : (polyIdealFHE P).validKey pk sk)
    {r₁ r₂ : Polynomial P} (hr : r₁ ≠ r₂) (m : P) :
    (polyIdealFHE P).encrypt pk r₁ m ≠ (polyIdealFHE P).encrypt pk r₂ m ∧
      (polyIdealFHE P).decrypt sk ((polyIdealFHE P).encrypt pk r₁ m) = m ∧
      (polyIdealFHE P).decrypt sk ((polyIdealFHE P).encrypt pk r₂ m) = m := by
  refine ⟨?_, (polyIdealFHE P).decrypt_encrypt hk r₁ m, (polyIdealFHE P).decrypt_encrypt hk r₂ m⟩
  intro heq
  change Polynomial.C m + pk * r₁ = Polynomial.C m + pk * r₂ at heq
  have hmul : pk * r₁ = pk * r₂ := add_left_cancel heq
  exact hr (mul_left_cancel₀ hk.2 hmul)

/-- `polyIdealFHE` is genuinely key-dependent: decrypting an encryption under `X - C sk₁` with
randomness `1` using a different key `sk₂ ≠ sk₁` does not recover the plaintext `m`. -/
theorem polyIdealFHE_wrong_key_ne {P : Type*} [CommRing P] {sk₁ sk₂ : P} (hne : sk₁ ≠ sk₂)
    (m : P) :
    (polyIdealFHE P).decrypt sk₂
      ((polyIdealFHE P).encrypt (Polynomial.X - Polynomial.C sk₁) 1 m) ≠ m := by
  change (Polynomial.C m + (Polynomial.X - Polynomial.C sk₁) * 1).eval sk₂ ≠ m
  simp only [mul_one, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X]
  intro h
  have hsub : sk₂ - sk₁ = 0 := by
    have := add_left_cancel (h.trans (add_zero m).symm)
    exact this
  exact hne (sub_eq_zero.mp hsub).symm

/-- Concrete randomized, key-sensitive `VectorFHE` over `EuclideanSpace ℝ (Fin n)` obtained by
lifting `polyIdealFHE ℝ`. -/
noncomputable def polyIdealVectorFHE (n : ℕ) :
    VectorFHE (Polynomial ℝ) ℝ (Fin n → Polynomial ℝ) (Polynomial ℝ) n
      (Fin n → Polynomial ℝ) (Polynomial ℝ) :=
  (polyIdealFHE ℝ).toVectorFHE n

/-- Key validity for `polyIdealVectorFHE n` holds for `pk = X - C sk` and any `sk : ℝ`. -/
theorem polyIdealVectorFHE_validKey_X_sub_C (n : ℕ) (sk : ℝ) :
    (polyIdealVectorFHE n).validKey (Polynomial.X - Polynomial.C sk) sk :=
  polyIdealFHE_validKey_X_sub_C sk

/-- `polyIdealVectorFHE n` is genuinely randomized: if two randomness vectors differ at any
coordinate `i`, they produce distinct encrypted vectors for the same plaintext embedding `v`. -/
theorem polyIdealVectorFHE_encryptVec_ne {n : ℕ} {pk : Polynomial ℝ} {sk : ℝ}
    (hk : (polyIdealVectorFHE n).validKey pk sk) {r₁ r₂ : Fin n → Polynomial ℝ}
    {i : Fin n} (hr : r₁ i ≠ r₂ i) (v : EuclideanSpace ℝ (Fin n)) :
    (polyIdealVectorFHE n).encryptVec pk r₁ v ≠ (polyIdealVectorFHE n).encryptVec pk r₂ v := by
  intro heq
  have hi : (polyIdealFHE ℝ).encrypt pk (r₁ i) (v i) = (polyIdealFHE ℝ).encrypt pk (r₂ i) (v i) :=
    congrFun heq i
  exact (polyIdealFHE_encrypt_injective_rand hk hr (v i)).1 hi

end Papers.arxiv_2502_18514
