module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Salleras, "Homomorphic
   Encryption-based Vaults for Anonymous Balances on VM-enabled Blockchains", arXiv:2511.17842,
   https://arxiv.org/abs/2511.17842. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.ElGamal.ExplicitCoin
public import Papers.arxiv_2511_17842.Curve
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Prod

/-!
# EC-ElGamal Additive Homomorphic Encryption (Hault Building Blocks)

Formalizes Section 2.2 ("Homomorphic Encryption", `main.tex:182-226`) of Xavier Salleras,
*Homomorphic Encryption-based Vaults for Anonymous Balances on VM-enabled Blockchains*
(`arXiv:2511.17842`), reusing `Cslib.Crypto.elGamalExplicitCoinPKE` from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2511_17842.Ciphertext`: EC-ElGamal ciphertext pair `(C_1, C_2) ∈ 𝔾 × 𝔾`.
* `Papers.arxiv_2511_17842.publicKey`: Hault public key `pk = sk • G` (`main.tex:186,280`).
* `Papers.arxiv_2511_17842.ecElGamalPKE`: specialization of `Cslib.Crypto.elGamalExplicitCoinPKE`
  to the elliptic curve subgroup `SubgroupPoint S`.
* `Papers.arxiv_2511_17842.enc`: Definition 2 (`Enc_pk(M; k) = (k • G, k • pk + M)`,
  `main.tex:188-194`).
* `Papers.arxiv_2511_17842.dec`: Definition 2 (`Dec_sk(C_1, C_2) = C_2 - sk • C_1`,
  `main.tex:197-202`).

## Main results

* `Papers.arxiv_2511_17842.ecElGamalPKE_correct`: probabilistic PKE correctness directly via
  `Cslib.Crypto.elGamalExplicitCoinPKEWith_correct`.
* `Papers.arxiv_2511_17842.dec_enc`: deterministic decryption correctness.
* `Papers.arxiv_2511_17842.enc_add`, `Papers.arxiv_2511_17842.enc_sub`,
  `Papers.arxiv_2511_17842.enc_sum`: additive homomorphism of EC-ElGamal (`main.tex:206-225`).
* `Papers.arxiv_2511_17842.enc_snd_of_fst_eq_zero`: zero first component forces zero randomness
  and transparently exposes the plaintext curve point (used by minting and force transfers).
-/

public section

namespace Papers.arxiv_2511_17842

variable {q r : ℕ} [Fact q.Prime] [Fact r.Prime]

/-- An EC-ElGamal ciphertext `(C_1, C_2) ∈ 𝔾 × 𝔾` (`main.tex:188-194`), equipped with componentwise
addition via Mathlib's `Prod` `AddCommGroup` instance. -/
abbrev Ciphertext (S : EllipticSubgroup q r) : Type :=
  SubgroupPoint S × SubgroupPoint S

/-- The Hault public key `pk = sk • G ∈ 𝔾` corresponding to a secret key `sk ∈ F_r`
(`main.tex:186,280`). -/
def publicKey (S : EllipticSubgroup q r) (sk : ZMod r) : SubgroupPoint S :=
  sk • S.genPoint

/-- `publicKey` agrees with `mapHomomorphic`. -/
theorem publicKey_eq_mapHomomorphic (S : EllipticSubgroup q r) (sk : ZMod r) :
    publicKey S sk = mapHomomorphic S sk := by
  rw [mapHomomorphic_apply]
  rfl

/-- Distinct secret keys produce distinct public keys. -/
theorem publicKey_injective (S : EllipticSubgroup q r) : Function.Injective (publicKey S) :=
  S.smul_genPoint_injective

/-- Specialization of `Cslib.Crypto.elGamalExplicitCoinPKE` to the elliptic curve subgroup `𝔾`
(`main.tex:186-204`). -/
noncomputable abbrev ecElGamalPKE (S : EllipticSubgroup q r) :
    Cslib.Crypto.Protocols.ExplicitCoinPKE (SubgroupPoint S) (ZMod r) (SubgroupPoint S)
      (ZMod r) (Ciphertext S) :=
  Cslib.Crypto.elGamalExplicitCoinPKE r S.genPoint

/-- Probabilistic correctness of `ecElGamalPKE`, directly instantiating `CslibFrontier`. -/
theorem ecElGamalPKE_correct (S : EllipticSubgroup q r) : (ecElGamalPKE S).toPKE.Correct :=
  Cslib.Crypto.elGamalExplicitCoinPKEWith_correct r S.genPoint _

/-- Definition 2 (`Enc`, `main.tex:188-194`): encrypt a curve point `M ∈ 𝔾` under public key `pk`
with randomness scalar `k ∈ F_r`, producing `(k • G, k • pk + M)`. -/
def enc (S : EllipticSubgroup q r) (pk M : SubgroupPoint S) (k : ZMod r) : Ciphertext S :=
  (k • S.genPoint, k • pk + M)

/-- `enc` equals the deterministic encryption routine of `ecElGamalPKE`. -/
theorem enc_eq_ecElGamalPKE_encDet (S : EllipticSubgroup q r) (pk M : SubgroupPoint S)
    (k : ZMod r) : enc S pk M k = (ecElGamalPKE S).encDet pk M k := by rfl

@[simp] theorem enc_fst (S : EllipticSubgroup q r) (pk M : SubgroupPoint S) (k : ZMod r) :
    (enc S pk M k).1 = k • S.genPoint := by rfl

@[simp] theorem enc_snd (S : EllipticSubgroup q r) (pk M : SubgroupPoint S) (k : ZMod r) :
    (enc S pk M k).2 = k • pk + M := by rfl

/-- Definition 2 (`Dec`, `main.tex:197-202`): decrypt a ciphertext `(C_1, C_2)` using secret key
`sk ∈ F_r`, returning `C_2 - sk • C_1`. -/
def dec (S : EllipticSubgroup q r) (sk : ZMod r) : Ciphertext S →+ SubgroupPoint S where
  toFun ct := ct.2 - sk • ct.1
  map_zero' := by simp only [Prod.snd_zero, Prod.fst_zero, smul_zero, sub_self]
  map_add' ct₁ ct₂ := by
    simp only [Prod.snd_add, Prod.fst_add, smul_add]
    abel

/-- `dec` matches the decryption routine of `ecElGamalPKE`. -/
theorem some_dec_eq_ecElGamalPKE_dec (S : EllipticSubgroup q r) (sk : ZMod r)
    (ct : Ciphertext S) : some (dec S sk ct) = (ecElGamalPKE S).dec sk ct := by rfl

theorem dec_apply (S : EllipticSubgroup q r) (sk : ZMod r) (ct : Ciphertext S) :
    dec S sk ct = ct.2 - sk • ct.1 := by rfl

/-- Decryption correctness for EC-ElGamal (`main.tex:186-204`). -/
@[simp] theorem dec_enc (S : EllipticSubgroup q r) (sk k : ZMod r) (M : SubgroupPoint S) :
    dec S sk (enc S (publicKey S sk) M k) = M := by
  simp only [dec_apply, enc_snd, enc_fst, publicKey, smul_smul, mul_comm k sk, add_sub_cancel_left]

/-- Additive homomorphism of EC-ElGamal (`main.tex:206-225`): componentwise addition of ciphertexts
under the same public key yields an encryption of the sum of plaintexts with summed randomness. -/
theorem enc_add (S : EllipticSubgroup q r) (pk M₁ M₂ : SubgroupPoint S) (k₁ k₂ : ZMod r) :
    enc S pk M₁ k₁ + enc S pk M₂ k₂ = enc S pk (M₁ + M₂) (k₁ + k₂) := by
  ext <;> simp only [Prod.fst_add, Prod.snd_add, enc_fst, enc_snd, add_smul,
    SubgroupPoint.add_val]
  rw [add_add_add_comm]

/-- Additive negation property of EC-ElGamal ciphertexts. -/
theorem enc_neg (S : EllipticSubgroup q r) (pk M : SubgroupPoint S) (k : ZMod r) :
    -enc S pk M k = enc S pk (-M) (-k) := by
  ext <;> simp only [Prod.fst_neg, Prod.snd_neg, enc_fst, enc_snd, neg_smul, neg_add,
    SubgroupPoint.neg_val, SubgroupPoint.add_val]

/-- Subtractive homomorphism of EC-ElGamal (`main.tex:356,456`): componentwise subtraction yields
an encryption of `M₁ - M₂` with randomness `k₁ - k₂`. -/
theorem enc_sub (S : EllipticSubgroup q r) (pk M₁ M₂ : SubgroupPoint S) (k₁ k₂ : ZMod r) :
    enc S pk M₁ k₁ - enc S pk M₂ k₂ = enc S pk (M₁ - M₂) (k₁ - k₂) := by
  rw [sub_eq_add_neg, enc_neg, enc_add, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- Zero plaintext with zero randomness encrypts to `(0, 0)`. -/
theorem enc_zero_zero (S : EllipticSubgroup q r) (pk : SubgroupPoint S) :
    enc S pk 0 0 = 0 := by
  ext <;> simp only [enc_fst, enc_snd, zero_smul, add_zero, Prod.fst_zero, Prod.snd_zero]

/-- Finite-sum homomorphism of EC-ElGamal ciphertexts. -/
theorem enc_sum {ι : Type*} (S : EllipticSubgroup q r) (pk : SubgroupPoint S)
    (s : Finset ι) (M : ι → SubgroupPoint S) (k : ι → ZMod r) :
    ∑ i ∈ s, enc S pk (M i) (k i) = enc S pk (∑ i ∈ s, M i) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, enc_zero_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, enc_add]

/-- Decryption commutes with componentwise ciphertext subtraction. -/
theorem dec_enc_sub (S : EllipticSubgroup q r) (sk : ZMod r) (ct : Ciphertext S)
    (M : SubgroupPoint S) (k : ZMod r) :
    dec S sk (ct - enc S (publicKey S sk) M k) = dec S sk ct - M := by
  rw [map_sub, dec_enc]

/-- Decryption commutes with list sums of ciphertexts. -/
theorem dec_list_sum (S : EllipticSubgroup q r) (sk : ZMod r) (l : List (Ciphertext S)) :
    dec S sk l.sum = (l.map (dec S sk)).sum :=
  map_list_sum (dec S sk) l

/-! ### Transparent encryption (`k = 0`, `main.tex:473,479,495-497`) -/

/-- Encrypting with zero randomness produces `(0, M)`, revealing `M` transparently. -/
@[simp] theorem enc_zero_rand (S : EllipticSubgroup q r) (pk M : SubgroupPoint S) :
    enc S pk M 0 = (0, M) := by
  simp only [enc, zero_smul, zero_add]

/-- The first component `(k • G)` of an EC-ElGamal ciphertext vanishes iff `k = 0`. -/
theorem enc_fst_eq_zero_iff (S : EllipticSubgroup q r) (pk M : SubgroupPoint S) (k : ZMod r) :
    (enc S pk M k).1 = 0 ↔ k = 0 := by
  rw [enc_fst]
  constructor
  · intro hk
    have h0 : k • S.genPoint = (0 : ZMod r) • S.genPoint := by rw [hk, zero_smul]
    exact S.smul_genPoint_injective h0
  · rintro rfl
    exact zero_smul (ZMod r) S.genPoint

/-- Soundness of transparent encryption checks (`main.tex:479,497`): if `(Enc_pk(M; k)).1 = 0`,
then necessarily `k = 0` and `(Enc_pk(M; k)).2 = M`. -/
theorem enc_snd_of_fst_eq_zero (S : EllipticSubgroup q r) {pk M : SubgroupPoint S} {k : ZMod r}
    (h : (enc S pk M k).1 = 0) : (enc S pk M k).2 = M := by
  have hk : k = 0 := (enc_fst_eq_zero_iff S pk M k).mp h
  rw [hk, enc_zero_rand]

end Papers.arxiv_2511_17842
