module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William J Buchanan, Jamie Gilchrist,
   "Anamorphic Cryptography using Baby-Step Giant-Step Recovery", arXiv:2505.23772,
   https://arxiv.org/abs/2505.23772. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Computational.ElGamal.ExplicitCoin
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Module.NatInt

/-!
# Anamorphic ECC Encryption: Core Scheme and Algebraic Correctness

This module formalizes Section 3.1 (ElGamal encryption over an additive group), Section 3.2
(anamorphic encryption with elliptic curves), Section 3.4 (Algorithms 1, 2, and Stage 1 of
Algorithm 3), and Section 3.5 (key derivation and shared secret agreement) of
*Anamorphic Cryptography using Baby-Step Giant-Step Recovery* (`arXiv:2505.23772`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2505_23772.elGamalEncrypt`, `Papers.arxiv_2505_23772.elGamalDecrypt`:
  additive-group ElGamal encryption and decryption (`main.tex:97-121`).
* `Papers.arxiv_2505_23772.standardEncodedElGamalEncrypt`: standard ElGamal with an additive
  encoding map `intEnc : E → M` (`main.tex:147-151`).
* `Papers.arxiv_2505_23772.anamorphicEncrypt`: Algorithm 1 (`main.tex:215-228`), hiding a covert
  scalar `cm` in the ephemeral nonce `r = cm + t`.
* `Papers.arxiv_2505_23772.dictatorDecrypt`: Algorithm 2 (`main.tex:231-241`), recovering the
  cover message `m₀` using the Dictator's secret key `sk₀`.
* `Papers.arxiv_2505_23772.aliceRecoverPoint`: Stage 1 of Algorithm 3 (`main.tex:164-173`,
  `main.tex:249-250`, `main.tex:260-262`), isolating `cm • G = c₁ - t • G`.
* `Papers.arxiv_2505_23772.anamorphicEncryptZMod`,
  `Papers.arxiv_2505_23772.dictatorDecryptZMod`,
  `Papers.arxiv_2505_23772.aliceRecoverPointZMod`: finite-order `ZMod q`-module counterparts
  used for probabilistic security proofs over cyclic and prime-order groups.

## Main results

* `Papers.arxiv_2505_23772.elGamalDecrypt_elGamalEncrypt`: correctness of additive-group
  ElGamal (`main.tex:118-120`), paired with upstream `CslibFrontier` recalls
  `primeOrderElGamal_correct` and `explicitCoinElGamal_correct`.
* `Papers.arxiv_2505_23772.anamorphicEncrypt_eq_standardEncodedElGamalEncrypt`: Algorithm 1
  produces the exact same ciphertext structure as standard ElGamal with nonce `r = cm + t`.
* `Papers.arxiv_2505_23772.dictatorDecrypt_anamorphicEncrypt`: Algorithm 2 recovers `m₀` for
  every cover message `m₀`, covert scalar `cm`, and Alice key `t` (`main.tex:156-160`, `231-241`).
* `Papers.arxiv_2505_23772.aliceRecoverPoint_anamorphicEncrypt`: Stage 1 of Algorithm 3 recovers
  `cm • G` (`main.tex:171-173`, `250`, `261`).
* `Papers.arxiv_2505_23772.sharedSecret_agreement`: Bob and Alice derive identical shared secret
  points and KDF outputs (`main.tex:256-264`).
-/

public section

namespace Papers.arxiv_2505_23772

/-! ### Section 3.1: Standard Additive-Group ElGamal Encryption -/

section StandardElGamal

variable {E : Type*} [AddCommGroup E]

/-- Standard additive-group ElGamal encryption (`main.tex:97-109`): given base point `G`, public
key `Y`, ephemeral scalar `r : ℤ`, and group-element message `M`, outputs `(r • G, r • Y + M)`. -/
def elGamalEncrypt (G Y : E) (r : ℤ) (M : E) : E × E :=
  (r • G, r • Y + M)

/-- Standard additive-group ElGamal decryption (`main.tex:111-115`): given private key `x : ℤ` and
ciphertext `(C₁, C₂)`, outputs `C₂ - x • C₁`. -/
def elGamalDecrypt (x : ℤ) (ct : E × E) : E :=
  ct.2 - x • ct.1

/-- First ciphertext component of `elGamalEncrypt`. -/
@[simp] theorem elGamalEncrypt_fst (G Y : E) (r : ℤ) (M : E) :
    (elGamalEncrypt G Y r M).1 = r • G := by rfl

/-- Second ciphertext component of `elGamalEncrypt`. -/
@[simp] theorem elGamalEncrypt_snd (G Y : E) (r : ℤ) (M : E) :
    (elGamalEncrypt G Y r M).2 = r • Y + M := by rfl

/-- Decryption formula for an explicit pair `(C₁, C₂)`. -/
@[simp] theorem elGamalDecrypt_mk (x : ℤ) (C₁ C₂ : E) :
    elGamalDecrypt x (C₁, C₂) = C₂ - x • C₁ := by rfl

/-- **Correctness of ECC ElGamal encryption** (`main.tex:117-120`): with public key `Y = x • G`,
decrypting `elGamalEncrypt G Y r M` with private key `x` recovers `M`. -/
theorem elGamalDecrypt_elGamalEncrypt (G : E) (x r : ℤ) (M : E) :
    elGamalDecrypt x (elGamalEncrypt G (x • G) r M) = M := by
  simp only [elGamalDecrypt, elGamalEncrypt, smul_smul, mul_comm r x, add_sub_cancel_left]

end StandardElGamal

/-! ### Upstream `CslibFrontier` ElGamal Recalls -/

/-- Upstream recall of prime-order-group algebraic ElGamal encryption from
`CslibFrontier.Crypto.Computational.ElGamal` (`main.tex:97-109`). -/
abbrev primeOrderElGamalEncrypt (F : Cslib.Crypto.PrimeOrderGroupFamily) (d : F.Desc) :=
  F.elGamalEncrypt d

/-- Upstream recall of prime-order-group algebraic ElGamal decryption from
`CslibFrontier.Crypto.Computational.ElGamal` (`main.tex:111-115`). -/
abbrev primeOrderElGamalDecrypt (F : Cslib.Crypto.PrimeOrderGroupFamily) (d : F.Desc) :=
  F.elGamalDecrypt d

/-- Upstream recall of ElGamal decryption correctness over any `PrimeOrderGroupFamily`
(`main.tex:117-120`). -/
theorem primeOrderElGamal_correct (F : Cslib.Crypto.PrimeOrderGroupFamily) (d : F.Desc)
    (α β : ZMod (F.order d)) (m : F.Carrier d) :
    primeOrderElGamalDecrypt F d α (primeOrderElGamalEncrypt F d (α • F.generator d) m β) = m :=
  F.elGamalDecrypt_elGamalEncrypt d α β m

/-- Upstream recall of explicit-coin ElGamal PKE correctness over a `ZMod q`-module
(`main.tex:97-120`). -/
theorem explicitCoinElGamal_correct {G : Type} [AddCommGroup G] (q : ℕ) [Module (ZMod q) G]
    (g : G) (sample : Cslib.ProbComp (ZMod q)) :
    (Cslib.Crypto.elGamalExplicitCoinPKEWith q g sample).toPKE.Correct :=
  Cslib.Crypto.elGamalExplicitCoinPKEWith_correct q g sample

/-! ### Sections 3.2, 3.4, and 3.5: Anamorphic ECC Encryption (Integer Scalars) -/

section AnamorphicInt

variable {E M : Type*} [AddCommGroup E] [AddCommGroup M]

/-- Standard ElGamal encryption with an additive mask encoding `intEnc : E → M`
(`main.tex:147-152`): given base point `G`, encoding `intEnc`, public key `pk`, cover message
`m₀`, and ephemeral scalar `r : ℤ`, returns `(intEnc (r • pk) + m₀, r • G)`. -/
def standardEncodedElGamalEncrypt (G : E) (intEnc : E → M) (pk : E) (m₀ : M) (r : ℤ) : M × E :=
  (intEnc (r • pk) + m₀, r • G)

/-- First component `c₀` of `standardEncodedElGamalEncrypt`. -/
@[simp] theorem standardEncodedElGamalEncrypt_fst (G : E) (intEnc : E → M) (pk : E) (m₀ : M)
    (r : ℤ) : (standardEncodedElGamalEncrypt G intEnc pk m₀ r).1 = intEnc (r • pk) + m₀ := by rfl

/-- Second component `c₁` of `standardEncodedElGamalEncrypt`. -/
@[simp] theorem standardEncodedElGamalEncrypt_snd (G : E) (intEnc : E → M) (pk : E) (m₀ : M)
    (r : ℤ) : (standardEncodedElGamalEncrypt G intEnc pk m₀ r).2 = r • G := by rfl

/-- **Algorithm 1: Anamorphic ECC Encryption** (`main.tex:140-152`, `main.tex:215-228`).
Given base point `G`, point-to-message encoding `intEnc : E → M` (instantiated with `M = ℤ` in the
paper), Dictator public key `pk = sk₀ • G`, cover message `m₀`, covert scalar `cm : ℤ`, and Alice's
secret scalar `t : ℤ`, forms `r = cm + t`, `rG = r • G`, `rY = r • pk`, `c₀ = intEnc rY + m₀`, and
`c₁ = rG`, returning `(c₀, c₁)`. -/
def anamorphicEncrypt (G : E) (intEnc : E → M) (pk : E) (m₀ : M) (cm t : ℤ) : M × E :=
  let r := cm + t
  (intEnc (r • pk) + m₀, r • G)

/-- First ciphertext component `c₀` of Algorithm 1. -/
@[simp] theorem anamorphicEncrypt_fst (G : E) (intEnc : E → M) (pk : E) (m₀ : M) (cm t : ℤ) :
    (anamorphicEncrypt G intEnc pk m₀ cm t).1 = intEnc ((cm + t) • pk) + m₀ := by rfl

/-- Second ciphertext component `c₁` of Algorithm 1. -/
@[simp] theorem anamorphicEncrypt_snd (G : E) (intEnc : E → M) (pk : E) (m₀ : M) (cm t : ℤ) :
    (anamorphicEncrypt G intEnc pk m₀ cm t).2 = (cm + t) • G := by rfl

/-- **Structural equivalence with standard ElGamal** (`main.tex:62`, `main.tex:140-152`):
Algorithm 1 produces the exact same ciphertext as standard encoded ElGamal with ephemeral nonce
`r = cm + t`. -/
theorem anamorphicEncrypt_eq_standardEncodedElGamalEncrypt (G : E) (intEnc : E → M) (pk : E)
    (m₀ : M) (cm t : ℤ) :
    anamorphicEncrypt G intEnc pk m₀ cm t =
      standardEncodedElGamalEncrypt G intEnc pk m₀ (cm + t) := by rfl

/-- **Algorithm 2: Decryption by Dictator** (`main.tex:154-160`, `main.tex:231-241`).
Given encoding `intEnc : E → M`, Dictator secret key `sk₀ : ℤ`, and ciphertext `(c₀, c₁)`, computes
`yC = sk₀ • c₁` and returns `c₀ - intEnc yC`. -/
def dictatorDecrypt (intEnc : E → M) (sk₀ : ℤ) (ct : M × E) : M :=
  ct.1 - intEnc (sk₀ • ct.2)

/-- Decryption formula for Algorithm 2 on an explicit pair `(c₀, c₁)`. -/
@[simp] theorem dictatorDecrypt_mk (intEnc : E → M) (sk₀ : ℤ) (c₀ : M) (c₁ : E) :
    dictatorDecrypt intEnc sk₀ (c₀, c₁) = c₀ - intEnc (sk₀ • c₁) := by rfl

/-- General Dictator decryption formula on any Algorithm 1 ciphertext (even when `pk ≠ sk₀ • G`),
making the key-matching cancellation explicit. -/
theorem dictatorDecrypt_anamorphicEncrypt_eq (G : E) (intEnc : E → M) (pk : E) (sk₀ : ℤ)
    (m₀ : M) (cm t : ℤ) :
    dictatorDecrypt intEnc sk₀ (anamorphicEncrypt G intEnc pk m₀ cm t) =
      intEnc ((cm + t) • pk) + m₀ - intEnc ((sk₀ * (cm + t)) • G) := by
  simp only [dictatorDecrypt, anamorphicEncrypt, smul_smul]

/-- **Correctness of Algorithm 2 (Dictator Decryption)** (`main.tex:54`, `main.tex:87`,
`main.tex:154-160`, `main.tex:231-241`): for `pk = sk₀ • G`, the Dictator always recovers the exact
cover message `m₀`, independent of both the covert message `cm` and Alice's secret key `t`. -/
theorem dictatorDecrypt_anamorphicEncrypt (G : E) (intEnc : E → M) (sk₀ : ℤ) (m₀ : M) (cm t : ℤ) :
    dictatorDecrypt intEnc sk₀ (anamorphicEncrypt G intEnc (sk₀ • G) m₀ cm t) = m₀ := by
  rw [dictatorDecrypt_anamorphicEncrypt_eq, smul_smul, mul_comm (cm + t) sk₀, add_sub_cancel_left]

/-- **Algorithm 3 (Stage 1): Alice's Covert Point Recovery** (`main.tex:162-173`, `244-250`,
`256-264`). Given base point `G`, Alice's secret scalar `t : ℤ`, and ciphertext component
`c₁`, computes `tc = t • G` and returns `c₁ - tc`. -/
def aliceRecoverPoint (G : E) (t : ℤ) (c₁ : E) : E :=
  c₁ - t • G

/-- Point recovery using only Alice's public curve point `tc` (`main.tex:175-186`,
`main.tex:198-209`, `main.tex:266-274`): computes `c₁ - tc`. -/
def recoverPointFromPublicPoint (tc c₁ : E) : E :=
  c₁ - tc

/-- `aliceRecoverPoint` depends on Alice's scalar key `t` solely through the public point
`tc = t • G`. -/
theorem aliceRecoverPoint_eq_recoverPointFromPublicPoint (G : E) (t : ℤ) (c₁ : E) :
    aliceRecoverPoint G t c₁ = recoverPointFromPublicPoint (t • G) c₁ := by rfl

/-- **Correctness of Algorithm 3 Stage 1** (`main.tex:171-173`, `main.tex:250`, `main.tex:261`):
subtracting `t • G` from `c₁ = (cm + t) • G` isolates `cm • G`. -/
theorem aliceRecoverPoint_anamorphicEncrypt (G : E) (intEnc : E → M) (pk : E) (m₀ : M)
    (cm t : ℤ) :
    aliceRecoverPoint G t (anamorphicEncrypt G intEnc pk m₀ cm t).2 = cm • G := by
  simp only [aliceRecoverPoint, anamorphicEncrypt, add_zsmul, add_sub_cancel_right]

/-- Public-point compromise at the curve-point level (`main.tex:179-181`, `main.tex:200-202`,
`main.tex:270-272`): any party holding `(tc, c₁)` with `tc = t • G` isolates the exact same point
`cm • G` without knowing `t`. -/
theorem recoverPointFromPublicPoint_anamorphicEncrypt (G : E) (intEnc : E → M) (pk : E)
    (m₀ : M) (cm t : ℤ) :
    recoverPointFromPublicPoint (t • G) (anamorphicEncrypt G intEnc pk m₀ cm t).2 = cm • G :=
  aliceRecoverPoint_anamorphicEncrypt G intEnc pk m₀ cm t

/-- **Section 3.5: Shared Secret and Key Derivation Agreement** (`main.tex:256-264`): for any key
derivation function `kdf : E → K`, Alice derives the exact same symmetric key `kdf (cm • G)` as Bob
directly from `c₁ - t • G`, without needing to solve the discrete logarithm. -/
theorem sharedSecret_agreement {K : Type*} (kdf : E → K) (G : E) (intEnc : E → M) (pk : E)
    (m₀ : M) (cm t : ℤ) :
    kdf (aliceRecoverPoint G t (anamorphicEncrypt G intEnc pk m₀ cm t).2) = kdf (cm • G) := by
  rw [aliceRecoverPoint_anamorphicEncrypt]

end AnamorphicInt

/-! ### Finite-Order `ZMod q`-Module Formulation (for Probabilistic & Prime-Order Proofs) -/

section AnamorphicZMod

variable {q : ℕ} {E M : Type*} [AddCommGroup E] [Module (ZMod q) E] [AddCommGroup M]

/-- Standard encoded ElGamal encryption with scalar nonce `r : ZMod q`. -/
def standardEncodedElGamalZMod (G : E) (intEnc : E → M) (pk : E) (m₀ : M) (r : ZMod q) : M × E :=
  (intEnc (r • pk) + m₀, r • G)

/-- First component `c₀` of `standardEncodedElGamalZMod`. -/
@[simp] theorem standardEncodedElGamalZMod_fst (G : E) (intEnc : E → M) (pk : E) (m₀ : M)
    (r : ZMod q) :
    (standardEncodedElGamalZMod G intEnc pk m₀ r).1 = intEnc (r • pk) + m₀ := by rfl

/-- Second component `c₁` of `standardEncodedElGamalZMod`. -/
@[simp] theorem standardEncodedElGamalZMod_snd (G : E) (intEnc : E → M) (pk : E) (m₀ : M)
    (r : ZMod q) :
    (standardEncodedElGamalZMod G intEnc pk m₀ r).2 = r • G := by rfl

/-- Algorithm 1 (Anamorphic ECC Encryption) over a `ZMod q`-module (`main.tex:215-228`). -/
def anamorphicEncryptZMod (G : E) (intEnc : E → M) (pk : E) (m₀ : M) (cm t : ZMod q) : M × E :=
  standardEncodedElGamalZMod G intEnc pk m₀ (cm + t)

/-- Structural equality between `anamorphicEncryptZMod` and `standardEncodedElGamalZMod` with
ephemeral nonce `cm + t`. -/
theorem anamorphicEncryptZMod_eq_standardEncodedElGamalZMod (G : E) (intEnc : E → M) (pk : E)
    (m₀ : M) (cm t : ZMod q) :
    anamorphicEncryptZMod G intEnc pk m₀ cm t =
      standardEncodedElGamalZMod G intEnc pk m₀ (cm + t) := by rfl

/-- First component `c₀` of `anamorphicEncryptZMod`. -/
@[simp] theorem anamorphicEncryptZMod_fst (G : E) (intEnc : E → M) (pk : E) (m₀ : M)
    (cm t : ZMod q) :
    (anamorphicEncryptZMod G intEnc pk m₀ cm t).1 = intEnc ((cm + t) • pk) + m₀ := by rfl

/-- Second component `c₁` of `anamorphicEncryptZMod`. -/
@[simp] theorem anamorphicEncryptZMod_snd (G : E) (intEnc : E → M) (pk : E) (m₀ : M)
    (cm t : ZMod q) :
    (anamorphicEncryptZMod G intEnc pk m₀ cm t).2 = (cm + t) • G := by rfl

/-- Algorithm 2 (Dictator Decryption) over a `ZMod q`-module (`main.tex:231-241`). -/
def dictatorDecryptZMod (intEnc : E → M) (sk₀ : ZMod q) (ct : M × E) : M :=
  ct.1 - intEnc (sk₀ • ct.2)

/-- Decryption formula for `dictatorDecryptZMod` on an explicit pair. -/
@[simp] theorem dictatorDecryptZMod_mk (intEnc : E → M) (sk₀ : ZMod q) (c₀ : M) (c₁ : E) :
    dictatorDecryptZMod intEnc sk₀ (c₀, c₁) = c₀ - intEnc (sk₀ • c₁) := by rfl

/-- Algorithm 3 Stage 1 (Alice's Point Recovery) over a `ZMod q`-module (`main.tex:249-250`). -/
def aliceRecoverPointZMod (G : E) (t : ZMod q) (c₁ : E) : E :=
  c₁ - t • G

/-- Dictator decryption correctness over a `ZMod q`-module (`main.tex:231-241`). -/
theorem dictatorDecryptZMod_anamorphicEncryptZMod (G : E) (intEnc : E → M) (sk₀ : ZMod q)
    (m₀ : M) (cm t : ZMod q) :
    dictatorDecryptZMod intEnc sk₀
      (anamorphicEncryptZMod G intEnc (sk₀ • G) m₀ cm t) = m₀ := by
  simp only [dictatorDecryptZMod, anamorphicEncryptZMod, standardEncodedElGamalZMod, smul_smul,
    mul_comm (cm + t) sk₀, add_sub_cancel_left]

/-- Alice's covert point recovery over a `ZMod q`-module (`main.tex:171-173`, `250`, `261`). -/
theorem aliceRecoverPointZMod_anamorphicEncryptZMod (G : E) (intEnc : E → M) (pk : E) (m₀ : M)
    (cm t : ZMod q) :
    aliceRecoverPointZMod G t (anamorphicEncryptZMod G intEnc pk m₀ cm t).2 = cm • G := by
  simp only [aliceRecoverPointZMod, anamorphicEncryptZMod, standardEncodedElGamalZMod, add_smul,
    add_sub_cancel_right]

/-- Compatibility between integer-scalar `anamorphicEncrypt` and `ZMod q`-scalar
`anamorphicEncryptZMod` on any `ZMod q`-module. -/
theorem anamorphicEncrypt_eq_anamorphicEncryptZMod (G : E) (intEnc : E → M) (pk : E) (m₀ : M)
    (cm t : ℤ) :
    anamorphicEncrypt G intEnc pk m₀ cm t =
      anamorphicEncryptZMod G intEnc pk m₀ (cm : ZMod q) (t : ZMod q) := by
  simp only [anamorphicEncrypt, anamorphicEncryptZMod, standardEncodedElGamalZMod, ← Int.cast_add,
    Int.cast_smul_eq_zsmul]

end AnamorphicZMod

end Papers.arxiv_2505_23772
