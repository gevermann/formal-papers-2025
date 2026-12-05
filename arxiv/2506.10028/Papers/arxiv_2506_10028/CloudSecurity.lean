module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Vasavi Venkata Lakshmi, Ziaul Haque
   Choudhury, "Secure Data Access in Cloud Environments Using Quantum Cryptography",
   arXiv:2506.10028, https://arxiv.org/abs/2506.10028. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Papers.arxiv_2506_10028.BB84Protocol
public import Papers.arxiv_2506_10028.OneTimePad
import CslibFrontier.Probability.Uniform
import Mathlib.Data.ZMod.Basic

/-!
# End-to-End BB84 + OTP Cloud Data Access Protocol (`arXiv:2506.10028` §3.5–3.11)

This module composes the BB84 quantum key distribution layer (`BB84Protocol.lean`) with the
bitwise XOR one-time pad encryption layer (`OneTimePad.lean`) to formalize the end-to-end secure
cloud data access architecture of Sections 3.5–3.11 of S. Vasavi Venkata Lakshmi and Ziaul Haque
Choudhury, *Secure Data Access in Cloud Environments Using Quantum Cryptography*
(`arXiv:2506.10028`).

## Main definitions

* `Papers.arxiv_2506_10028.matchedEmb`: canonical order-preserving embedding `Fin l ↪ Fin N`
  selecting the first `l` matched-basis photon indices.
* `Papers.arxiv_2506_10028.siftedKeyBitVec`: extracts an `l`-bit `BitVec l` encryption key from
  an `N`-bit BB84 transcript with at least `l` matched bases via `Cslib.BitString.equivBitVec`.
* `Papers.arxiv_2506_10028.cloudQKDOTP`: the composed cloud encryption scheme whose key
  generator is the pushforward of Alice's uniform raw BB84 bits through `siftedKeyBitVec` and whose
  encryption/decryption is bitwise XOR.

## Main results

* `Papers.arxiv_2506_10028.siftedKeyBitVec_distribution_uniform`: restricting Alice's uniform
  `N`-bit raw string to any `l` matched BB84 positions yields the exact uniform key distribution
  `uniformOfFintype (BitVec l)`.
* `Papers.arxiv_2506_10028.cloudQKDOTP_eq_cloudOTP` and
  `Papers.arxiv_2506_10028.cloudQKDOTP_perfectlySecret`: the composed BB84 + OTP cloud protocol
  achieves exact Shannon perfect secrecy.
* `Papers.arxiv_2506_10028.cloudQKDOTP_noiseless_roundtrip`: on a noiseless channel, Alice and
  Bob derive identical `l`-bit keys and decrypt every cloud message identically.
* `Papers.arxiv_2506_10028.cloudQKDOTP_table2_end_to_end_witness`: concrete non-degenerate
  joint witness on the 8-photon Table 2 transcript and 4-bit cloud plaintext `1101`.
-/

public section

namespace Papers.arxiv_2506_10028

open Cslib.Crypto.Protocols.PerfectSecrecy Cslib.Probability.PMF

private def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun
    | false => 0
    | true => 1
  invFun
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => true
  left_inv b := by cases b <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-! ### Sifted key extraction into `BitVec l` and uniformity (§3.8–3.11) -/

/-- Canonical order-preserving embedding selecting the first `l` matched-basis photon indices from
an `N`-photon BB84 run with `l ≤ (matchedIndices bA bB).card`. -/
def matchedEmb {N l : ℕ} (bA bB : Fin N → BB84Basis)
    (h : l ≤ (matchedIndices bA bB).card) : Fin l ↪ Fin N :=
  (Fin.castLEEmb h).trans ((matchedIndices bA bB).orderEmbOfFin rfl).toEmbedding

/-- Every index chosen by `matchedEmb` belongs to `matchedIndices bA bB`. -/
theorem matchedEmb_mem {N l : ℕ} (bA bB : Fin N → BB84Basis)
    (h : l ≤ (matchedIndices bA bB).card) (j : Fin l) :
    matchedEmb bA bB h j ∈ matchedIndices bA bB :=
  (matchedIndices bA bB).orderEmbOfFin_mem rfl (Fin.castLE h j)

/-- Alice and Bob use identical bases at every index selected by `matchedEmb`. -/
theorem matchedEmb_basis_eq {N l : ℕ} (bA bB : Fin N → BB84Basis)
    (h : l ≤ (matchedIndices bA bB).card) (j : Fin l) :
    bA (matchedEmb bA bB h j) = bB (matchedEmb bA bB h j) :=
  mem_matchedIndices.mp (matchedEmb_mem bA bB h j)

/-- Extract an `l`-bit `BitVec l` final key from an `N`-bit BB84 transcript at the first `l`
matched-basis indices (`arXiv:2506.10028` §3.9–3.10), using `Cslib.BitString.equivBitVec`. -/
def siftedKeyBitVec {N l : ℕ} (bA bB : Fin N → BB84Basis) (bits : Fin N → Bool)
    (h : l ≤ (matchedIndices bA bB).card) : BitVec l :=
  Cslib.BitString.equivBitVec fun j : Fin l => bits (matchedEmb bA bB h j)

/-- Noiseless key agreement for extracted `BitVec l` keys: if Bob's outcomes match Alice's bits on
all matched-basis indices, both parties extract the exact same `l`-bit key. -/
theorem siftedKeyBitVec_eq_of_eq_on_matched {N l : ℕ} {bA bB : Fin N → BB84Basis}
    {x y : Fin N → Bool} (h : l ≤ (matchedIndices bA bB).card)
    (hxy : ∀ i ∈ matchedIndices bA bB, y i = x i) :
    siftedKeyBitVec bA bB y h = siftedKeyBitVec bA bB x h := by
  simp only [siftedKeyBitVec]
  congr 1
  funext j
  exact hxy _ (matchedEmb_mem bA bB h j)

/-- Key uniformity theorem (`arXiv:2506.10028` §3.4 item 1, §3.9–3.10): when Alice chooses `N`
uniformly random raw bits, extracting `l` sifted bits at any fixed matched-basis positions
produces the exact uniform key distribution `uniformOfFintype (BitVec l)`. -/
theorem siftedKeyBitVec_distribution_uniform {N l : ℕ} (bA bB : Fin N → BB84Basis)
    (h : l ≤ (matchedIndices bA bB).card) :
    (uniformOfFintype (Fin N → Bool)).map (fun X => siftedKeyBitVec bA bB X h) =
      uniformOfFintype (BitVec l) := by
  let eN : (Fin N → Bool) ≃ (Fin N → ZMod 2) := Equiv.piCongrRight fun _ => boolEquivZMod2
  let eL : (Fin l → ZMod 2) ≃ BitVec l :=
    (Equiv.piCongrRight fun _ => boolEquivZMod2.symm).trans Cslib.BitString.equivBitVec
  have hcomp : (fun X : Fin N → Bool => siftedKeyBitVec bA bB X h) =
      eL ∘ (fun f : Fin N → ZMod 2 => f ∘ matchedEmb bA bB h) ∘ eN := by
    funext X
    simp only [Function.comp_apply, eL, eN, Equiv.trans_apply, siftedKeyBitVec]
    congr 1
    funext j
    exact (boolEquivZMod2.left_inv _).symm
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp, uniformOfFintype_map_equiv eN]
  have hproj :
      (uniformOfFintype (Fin N → ZMod 2)).map
          (fun f : Fin N → ZMod 2 => f ∘ matchedEmb bA bB h) =
        uniformOfFintype (Fin l → ZMod 2) :=
    uniformOfFintype_map_comp (S := Fin l) (Q := Fin N) (R := ZMod 2)
      (matchedEmb bA bB h).injective
  rw [hproj, uniformOfFintype_map_equiv eL]

/-! ### Composed BB84 + OTP cloud encryption scheme (§3.5–3.11) -/

/-- The composed BB84 + XOR-OTP cloud encryption scheme (`arXiv:2506.10028` §3.5–3.11):
its key generator is the exact `l`-bit BB84 sifted key distribution induced by Alice's uniform
`N`-bit raw string at matched basis positions `(bA, bB)`, and encryption/decryption is bitwise XOR.
-/
noncomputable def cloudQKDOTP {N l : ℕ} (bA bB : Fin N → BB84Basis)
    (h : l ≤ (matchedIndices bA bB).card) :
    EncScheme (BitVec l) (BitVec l) (BitVec l) :=
  xorEncScheme ((uniformOfFintype (Fin N → Bool)).map (fun X => siftedKeyBitVec bA bB X h))

/-- The composed BB84 + OTP scheme equals `cloudOTP l` (its key generator is strictly uniform). -/
theorem cloudQKDOTP_eq_cloudOTP {N l : ℕ} (bA bB : Fin N → BB84Basis)
    (h : l ≤ (matchedIndices bA bB).card) :
    cloudQKDOTP bA bB h = cloudOTP l := by
  rw [cloudQKDOTP, siftedKeyBitVec_distribution_uniform, xorEncScheme_uniform_eq_cloudOTP]

/-- End-to-end unconditional security of the composed BB84 + OTP cloud access protocol
(`arXiv:2506.10028` Abstract, §3.2, §3.10–3.11, §4.4, §4.5 Table). -/
theorem cloudQKDOTP_perfectlySecret {N l : ℕ} (bA bB : Fin N → BB84Basis)
    (h : l ≤ (matchedIndices bA bB).card) :
    (cloudQKDOTP bA bB h).PerfectlySecret := by
  rw [cloudQKDOTP_eq_cloudOTP]
  exact cloudOTP_perfectlySecret l

/-- End-to-end noiseless round-trip correctness (`arXiv:2506.10028` §3.8–3.11): when Bob measures
without channel disturbance on matched bases, Bob's extracted key decrypts Alice's ciphertext back
to the original plaintext `m`. -/
theorem cloudQKDOTP_noiseless_roundtrip {N l : ℕ} {bA bB : Fin N → BB84Basis}
    {x y : Fin N → Bool} (h : l ≤ (matchedIndices bA bB).card)
    (hxy : ∀ i ∈ matchedIndices bA bB, y i = x i) (m : BitVec l) :
    (m ^^^ siftedKeyBitVec bA bB x h) ^^^ siftedKeyBitVec bA bB y h = m := by
  rw [siftedKeyBitVec_eq_of_eq_on_matched h hxy]
  exact cloudOTP_decrypt_encrypt m _

/-- Concrete non-degenerate end-to-end witness combining Table 2 (`N = 8`, `5` matched photons,
`l = 4` extracted key bits), the §3.10–3.11 encryption example, key-reuse insecurity, and the
Shor–Preskill `11%` QBER separation against full intercept–resend (`25%`). -/
theorem cloudQKDOTP_table2_end_to_end_witness :
    ∃ h : 4 ≤ (matchedIndices table2AliceBases table2BobBases).card,
      (cloudQKDOTP table2AliceBases table2BobBases h).PerfectlySecret ∧
      siftedKeyBitVec table2AliceBases table2BobBases table2AliceBits h =
        siftedKeyBitVec table2AliceBases table2BobBases table2BobBits h ∧
      ((0b1101#4 : BitVec 4) ^^^
          siftedKeyBitVec table2AliceBases table2BobBases table2AliceBits h) ^^^
        siftedKeyBitVec table2AliceBases table2BobBases table2BobBits h = 0b1101#4 ∧
      ¬ (twoTimePad 4).PerfectlySecret ∧
      shorPreskillKeyRate (1 / 4) < 0 ∧
      0 < shorPreskillKeyRate (11 / 100) := by
  have h : 4 ≤ (matchedIndices table2AliceBases table2BobBases).card := by
    rw [table2_matched_count]
    decide
  refine ⟨h, cloudQKDOTP_perfectlySecret _ _ h,
    (siftedKeyBitVec_eq_of_eq_on_matched h table2_bob_eq_alice_on_matched).symm,
    cloudQKDOTP_noiseless_roundtrip h table2_bob_eq_alice_on_matched 0b1101#4,
    not_perfectlySecret_twoTimePad (by decide),
    shorPreskillKeyRate_at_quarter_neg,
    shorPreskillKeyRate_at_eleven_percent_pos⟩

end Papers.arxiv_2506_10028
