module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangsu Lee, "Adaptive Chosen-Ciphertext
   Security of Distributed Broadcast Encryption", arXiv:2506.10338,
   https://arxiv.org/abs/2506.10338. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10338.DBE
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Data.Finset.Image

/-!
# Adaptive CCA-Secure Distributed Broadcast Encryption (`DBE_AD`) and Correctness

This module formalizes Section 4.2 (`sec:dbe-adcca-scheme`) and Theorem 4.2
(`thm:dbe-adcca-correct`) of Kwangsu Lee, *Adaptive Chosen-Ciphertext Security of Distributed
Broadcast Encryption* (`arXiv:2506.10338`):

- The modified Gentry–Waters transformation combining any semi-static CCA-secure DBE scheme
  `dbeSS` for `2L` users (with label space `VK`), any symmetric key encryption scheme `ske`, and
  any one-time signature scheme `ots` into an adaptive CCA-secure DBE scheme `dbeADScheme` for
  `L` users.
- Theorem 4.2 (`thm:dbe-adcca-correct`): `dbeADScheme` is correct whenever `dbeSS`, `ske.cipher`,
  and `ots` are correct.

## Main definitions

- `Papers.arxiv_2506_10338.slotIdx`, `maskBits`, `expandADKeys`: index pairing `i ↦ 2i - b`
  and public-key expansion from `L` users to `2L` semi-static user slots.
- `Papers.arxiv_2506_10338.ADUSK`, `ADUPK`, `ADCM`, `ADCH`: key and ciphertext-header types of
  `DBE_AD`.
- `Papers.arxiv_2506_10338.dbeADScheme`: the adaptive CCA-secure DBE construction of Section 4.2.

## Main results

- `Papers.arxiv_2506_10338.dbeAD_correct`: Theorem 4.2 (`thm:dbe-adcca-correct`).
-/

public section

namespace Papers.arxiv_2506_10338

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Index Pairing and Masking Helpers -/

/-- Map user `i : Fin L` (representing `i_math = i + 1 ∈ [L]`) and bit `b : Bool` to the
corresponding `DBE_SS` index in `Fin (2 * L)` representing `2 * i_math - b`:
- `b = false` (`0`) maps to `2 * i + 1` (1-based: `2 * i_math`),
- `b = true` (`1`) maps to `2 * i` (1-based: `2 * i_math - 1`). -/
@[expose] def slotIdx {L : ℕ} (i : Fin L) (b : Bool) : Fin (2 * L) :=
  ⟨2 * i.val + if b then 0 else 1, by have := i.isLt; cases b <;> dsimp <;> omega⟩

/-- Value of `slotIdx i false`. -/
@[simp] theorem slotIdx_val_false {L : ℕ} (i : Fin L) : (slotIdx i false).val = 2 * i.val + 1 :=
  rfl

/-- Value of `slotIdx i true`. -/
@[simp] theorem slotIdx_val_true {L : ℕ} (i : Fin L) : (slotIdx i true).val = 2 * i.val :=
  rfl

/-- General value of `slotIdx i b`. -/
theorem slotIdx_val {L : ℕ} (i : Fin L) (b : Bool) :
    (slotIdx i b).val = 2 * i.val + if b then 0 else 1 :=
  rfl

/-- Recover the user index from `slotIdx i b` via integer division by 2. -/
@[simp] theorem slotIdx_div_two {L : ℕ} (i : Fin L) (b : Bool) : (slotIdx i b).val / 2 = i.val := by
  cases b <;> dsimp [slotIdx] <;> omega

/-- Recover the slot parity from `slotIdx i b` modulo 2. -/
@[simp] theorem slotIdx_mod_two {L : ℕ} (i : Fin L) (b : Bool) :
    (slotIdx i b).val % 2 = if b then 0 else 1 := by
  cases b <;> dsimp [slotIdx] <;> omega

/-- `slotIdx` is injective in both the user index and the bit. -/
theorem slotIdx_injective {L : ℕ} {i j : Fin L} {b c : Bool}
    (h : slotIdx i b = slotIdx j c) : i = j ∧ b = c := by
  have hv := congrArg Fin.val h
  simp only [slotIdx] at hv
  cases b <;> cases c <;> simp only [↓reduceIte, Bool.false_eq_true] at hv
  · exact ⟨Fin.ext (by omega), rfl⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), rfl⟩

/-- Restrict a bit vector `z : Fin L → Bool` to a subset `S` by zeroing entries outside `S`. -/
@[expose] def maskBits {L : ℕ} (S : Finset (Fin L)) (z : Fin L → Bool) : Fin L → Bool :=
  fun j ↦ if j ∈ S then z j else false

/-- `maskBits` preserves entries in `S`. -/
@[simp] theorem maskBits_of_mem {L : ℕ} {S : Finset (Fin L)} (z : Fin L → Bool) {j : Fin L}
    (hj : j ∈ S) : maskBits S z j = z j := by
  simp [maskBits, hj]

/-- `maskBits` zeros entries outside `S`. -/
@[simp] theorem maskBits_of_not_mem {L : ℕ} {S : Finset (Fin L)} (z : Fin L → Bool) {j : Fin L}
    (hj : j ∉ S) : maskBits S z j = false := by
  simp [maskBits, hj]

/-- Pointwise evaluation of `maskBits`. -/
theorem maskBits_apply {L : ℕ} (S : Finset (Fin L)) (z : Fin L → Bool) (j : Fin L) :
    maskBits S z j = if j ∈ S then z j else false :=
  rfl

/-! ### Data Types for `DBE_AD` (Section 4.2) -/

/-- User private key `USK_i = (USK_{SS, 2i - u_i}, u_i)` of `DBE_AD`. -/
@[ext] structure ADUSK (USK_SS : Type) where
  /-- Surviving semi-static private key `USK_{SS, 2i - u_i}`. -/
  usk : USK_SS
  /-- Random bit `u_i ∈ {0, 1}` selecting which half of the pair was kept. -/
  bit : Bool

/-- User public key `UPK_i = (UPK_{SS, 2i}, UPK_{SS, 2i - 1})` of `DBE_AD`. -/
@[ext] structure ADUPK (UPK_SS : Type) where
  /-- Public key for slot `2i` (`b = false`). -/
  pk0 : UPK_SS
  /-- Public key for slot `2i - 1` (`b = true`). -/
  pk1 : UPK_SS

/-- Signed core ciphertext message `CM = (CH_{SS,0}, CH_{SS,1}, CT_0, CT_1, z)` of `DBE_AD`. -/
@[ext] structure ADCM (L : ℕ) (CH_SS CT_SKE : Type) where
  /-- Semi-static ciphertext header `CH_{SS, 0}` for subset `S_0`. -/
  ch0 : CH_SS
  /-- Semi-static ciphertext header `CH_{SS, 1}` for subset `S_1`. -/
  ch1 : CH_SS
  /-- Symmetric ciphertext `CT_0 = SKE.Encrypt(CK_{SS, 0}, CK)`. -/
  ct0 : CT_SKE
  /-- Symmetric ciphertext `CT_1 = SKE.Encrypt(CK_{SS, 1}, CK)`. -/
  ct1 : CT_SKE
  /-- Masked random selection bits `{z_j}_{j ∈ S}`. -/
  z : Fin L → Bool
deriving DecidableEq

/-- Full ciphertext header `CH = (CM, σ, VK)` of `DBE_AD`. -/
@[ext] structure ADCH (L : ℕ) (CH_SS CT_SKE Sig VK : Type) where
  /-- Signed ciphertext message `CM`. -/
  cm : ADCM L CH_SS CT_SKE
  /-- One-time signature `σ = OTS.Sign(SK, CM)`. -/
  sig : Sig
  /-- One-time verification key `VK`. -/
  vk : VK
deriving DecidableEq

/-- Select the `b`-th slot public key from an `ADUPK`. -/
@[expose] def ADUPK.getSlot {UPK_SS : Type} (pk : ADUPK UPK_SS) (b : Bool) : UPK_SS :=
  if b then pk.pk1 else pk.pk0

/-- Slot `false` of `ADUPK.getSlot` is `pk0`. -/
@[simp] theorem ADUPK.getSlot_false {UPK_SS : Type} (pk : ADUPK UPK_SS) :
    pk.getSlot false = pk.pk0 :=
  rfl

/-- Slot `true` of `ADUPK.getSlot` is `pk1`. -/
@[simp] theorem ADUPK.getSlot_true {UPK_SS : Type} (pk : ADUPK UPK_SS) :
    pk.getSlot true = pk.pk1 :=
  rfl

/-- Expand an `L`-user `ADUPK` table to a `2L`-user `UPK_SS` table matching `slotIdx`. -/
@[expose] def expandADKeys {L : ℕ} {UPK_SS : Type} (pks : Fin L → Option (ADUPK UPK_SS)) :
    Fin (2 * L) → Option UPK_SS :=
  fun k ↦ (pks ⟨k.val / 2, by omega⟩).map fun pk ↦ if k.val % 2 = 0 then pk.pk1 else pk.pk0

/-- Evaluating `expandADKeys` at `slotIdx i b` recovers `(pks i).map (·.getSlot b)`. -/
@[simp] theorem expandADKeys_slotIdx {L : ℕ} {UPK_SS : Type}
    (pks : Fin L → Option (ADUPK UPK_SS)) (i : Fin L) (b : Bool) :
    expandADKeys pks (slotIdx i b) = (pks i).map (fun pk ↦ pk.getSlot b) := by
  have hi := i.isLt
  cases b
  · simp only [expandADKeys, slotIdx, ADUPK.getSlot, Bool.false_eq_true, ↓reduceIte]
    have hdiv : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
    rw [hdiv]
    simp
  · simp only [expandADKeys, slotIdx, ADUPK.getSlot, ↓reduceIte, add_zero]
    have hdiv : (⟨(2 * i.val) / 2, by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
    have hmod : (2 * i.val) % 2 = 0 := by omega
    rw [hdiv]
    simp [hmod]

/-- Subset `S_0 = {2j - z_j | j ∈ S}` in `Fin (2 * L)`. -/
@[expose] def adSubset0 {L : ℕ} (S : Finset (Fin L)) (z : Fin L → Bool) : Finset (Fin (2 * L)) :=
  S.image fun j ↦ slotIdx j (z j)

/-- Membership characterization for `adSubset0`. -/
theorem mem_adSubset0_iff {L : ℕ} {S : Finset (Fin L)} {z : Fin L → Bool} {k : Fin (2 * L)} :
    k ∈ adSubset0 S z ↔ ∃ j ∈ S, slotIdx j (z j) = k :=
  Finset.mem_image

/-- Slot membership characterization for `adSubset0`. -/
theorem slotIdx_mem_adSubset0_iff {L : ℕ} {S : Finset (Fin L)} {z : Fin L → Bool}
    {i : Fin L} {b : Bool} :
    slotIdx i b ∈ adSubset0 S z ↔ i ∈ S ∧ z i = b := by
  rw [mem_adSubset0_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨rfl, hb⟩ := slotIdx_injective h
    exact ⟨hj, hb⟩
  · rintro ⟨hi, rfl⟩
    exact ⟨i, hi, rfl⟩

/-- Subset `S_1 = {2j - (1 - z_j) | j ∈ S}` in `Fin (2 * L)`. -/
@[expose] def adSubset1 {L : ℕ} (S : Finset (Fin L)) (z : Fin L → Bool) : Finset (Fin (2 * L)) :=
  S.image fun j ↦ slotIdx j (!(z j))

/-- Membership characterization for `adSubset1`. -/
theorem mem_adSubset1_iff {L : ℕ} {S : Finset (Fin L)} {z : Fin L → Bool} {k : Fin (2 * L)} :
    k ∈ adSubset1 S z ↔ ∃ j ∈ S, slotIdx j (!(z j)) = k :=
  Finset.mem_image

/-- Slot membership characterization for `adSubset1`. -/
theorem slotIdx_mem_adSubset1_iff {L : ℕ} {S : Finset (Fin L)} {z : Fin L → Bool}
    {i : Fin L} {b : Bool} :
    slotIdx i b ∈ adSubset1 S z ↔ i ∈ S ∧ (!(z i)) = b := by
  rw [mem_adSubset1_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨rfl, hb⟩ := slotIdx_injective h
    exact ⟨hj, hb⟩
  · rintro ⟨hi, rfl⟩
    exact ⟨i, hi, rfl⟩

/-- Image-level equality for `adSubset0` when two bit vectors agree on `S`. -/
theorem adSubset0_congr {L : ℕ} {S : Finset (Fin L)} {z₁ z₂ : Fin L → Bool}
    (h : ∀ j ∈ S, z₁ j = z₂ j) : adSubset0 S z₁ = adSubset0 S z₂ :=
  Finset.image_congr fun j hj ↦ by rw [h j hj]

/-- Image-level equality for `adSubset1` when two bit vectors agree on `S`. -/
theorem adSubset1_congr {L : ℕ} {S : Finset (Fin L)} {z₁ z₂ : Fin L → Bool}
    (h : ∀ j ∈ S, z₁ j = z₂ j) : adSubset1 S z₁ = adSubset1 S z₂ :=
  Finset.image_congr fun j hj ↦ by rw [h j hj]

/-! ### Construction of `DBE_AD` (Section 4.2) -/

section ADConstruction

variable {L : ℕ} {PP USK_SS UPK_SS CH_SS K_SS CK CT_SKE VK SK_OTS Sig AU : Type}
  [Fintype CK] [Nonempty CK]

/-- `DBE_AD.GenKey(i, PP)`: generate key pairs for slots `2i` and `2i - 1`, draw uniform `u_i`,
and keep only `USK_{SS, 2i - u_i}`. -/
@[expose] noncomputable def dbeADGenKey
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (i : Fin L) (pp : PP) : ProbComp (ADUSK USK_SS × ADUPK UPK_SS) := do
  let (sk0, pk0) ← dbeSS.genKey (slotIdx i false) pp
  let (sk1, pk1) ← dbeSS.genKey (slotIdx i true) pp
  let u ← $ᵗ Bool
  return (⟨if u then sk1 else sk0, u⟩, ⟨pk0, pk1⟩)

/-- Evaluation law for `dbeADGenKey`. -/
theorem eval_dbeADGenKey
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (i : Fin L) (pp : PP) :
    ProbComp.eval (dbeADGenKey dbeSS i pp) =
      (ProbComp.eval (dbeSS.genKey (slotIdx i false) pp)).bind fun ⟨sk0, pk0⟩ ↦
        (ProbComp.eval (dbeSS.genKey (slotIdx i true) pp)).bind fun ⟨sk1, pk1⟩ ↦
          (PMF.uniformOfFintype Bool).bind fun u ↦
            PMF.pure (⟨if u then sk1 else sk0, u⟩, ⟨pk0, pk1⟩) := by
  simp only [dbeADGenKey, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- `DBE_AD.IsValid(j, UPK_j, PP)`: verify both semi-static public keys `UPK_{SS, 2j}` and
`UPK_{SS, 2j - 1}`. -/
@[expose] def dbeADIsValid
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (j : Fin L) (upk : ADUPK UPK_SS) (pp : PP) : ProbComp Bool := do
  let b0 ← dbeSS.isValid (slotIdx j false) upk.pk0 pp
  let b1 ← dbeSS.isValid (slotIdx j true) upk.pk1 pp
  return b0 && b1

/-- `DBE_AD.Encaps(S, {(j, UPK_j)}_{j ∈ S}, PP, AU)` (Section 4.2). -/
@[expose] noncomputable def dbeADEncaps
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (S : Finset (Fin L)) (pks : Fin L → Option (ADUPK UPK_SS)) (pp : PP) (_au : AU) :
    ProbComp (ADCH L CH_SS CT_SKE Sig VK × CK) := do
  let (vk, sk) ← ots.keyGen
  let zRaw ← $ᵗ (Fin L → Bool)
  let z := maskBits S zRaw
  let s0 := adSubset0 S z
  let s1 := adSubset1 S z
  let ssPks := expandADKeys pks
  let (ch0, ckSS0) ← dbeSS.encaps s0 (restrictKeys s0 ssPks) pp vk
  let (ch1, ckSS1) ← dbeSS.encaps s1 (restrictKeys s1 ssPks) pp vk
  let ck ← $ᵗ CK
  let ct0 ← ske.cipher.encrypt ckSS0 ck
  let ct1 ← ske.cipher.encrypt ckSS1 ck
  let cm : ADCM L CH_SS CT_SKE := ⟨ch0, ch1, ct0, ct1, z⟩
  let sig ← ots.sign sk cm
  return (⟨cm, sig, vk⟩, ck)

/-- Evaluation law for `dbeADEncaps`. -/
theorem eval_dbeADEncaps
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (S : Finset (Fin L)) (pks : Fin L → Option (ADUPK UPK_SS)) (pp : PP) (au : AU) :
    ProbComp.eval (dbeADEncaps dbeSS ske ots S pks pp au) =
      (ProbComp.eval ots.keyGen).bind fun ⟨vk, sk⟩ ↦
        (PMF.uniformOfFintype (Fin L → Bool)).bind fun zRaw ↦
          let z := maskBits S zRaw
          let s0 := adSubset0 S z
          let s1 := adSubset1 S z
          let ssPks := expandADKeys pks
          (ProbComp.eval (dbeSS.encaps s0 (restrictKeys s0 ssPks) pp vk)).bind
            fun ⟨ch0, ckSS0⟩ ↦
              (ProbComp.eval (dbeSS.encaps s1 (restrictKeys s1 ssPks) pp vk)).bind
                fun ⟨ch1, ckSS1⟩ ↦
                  (PMF.uniformOfFintype CK).bind fun ck ↦
                    (ProbComp.eval (ske.cipher.encrypt ckSS0 ck)).bind fun ct0 ↦
                      (ProbComp.eval (ske.cipher.encrypt ckSS1 ck)).bind fun ct1 ↦
                        let cm : ADCM L CH_SS CT_SKE := ⟨ch0, ch1, ct0, ct1, z⟩
                        (ProbComp.eval (ots.sign sk cm)).bind fun sig ↦
                          PMF.pure (⟨cm, sig, vk⟩, ck) := by
  simp only [dbeADEncaps, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- `DBE_AD.Decaps(S, CH, i, USK_i, {(j, UPK_j)}_{j ∈ S}, PP, AU)` (Section 4.2). -/
@[expose] def dbeADDecaps
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (S : Finset (Fin L)) (ch : ADCH L CH_SS CT_SKE Sig VK) (i : Fin L) (usk : ADUSK USK_SS)
    (pks : Fin L → Option (ADUPK UPK_SS)) (pp : PP) (_au : AU) : ProbComp (Option CK) := do
  if i ∉ S then
    return none
  else if !ots.verify ch.vk ch.cm ch.sig then
    return none
  else
    let ssPks := expandADKeys pks
    if ch.cm.z i = usk.bit then
      let s0 := adSubset0 S ch.cm.z
      let ckOpt ← dbeSS.decaps s0 ch.cm.ch0 (slotIdx i usk.bit) usk.usk
        (restrictKeys s0 ssPks) pp ch.vk
      return ckOpt.bind (fun ckSS ↦ ske.cipher.decrypt ckSS ch.cm.ct0)
    else
      let s1 := adSubset1 S ch.cm.z
      let ckOpt ← dbeSS.decaps s1 ch.cm.ch1 (slotIdx i usk.bit) usk.usk
        (restrictKeys s1 ssPks) pp ch.vk
      return ckOpt.bind (fun ckSS ↦ ske.cipher.decrypt ckSS ch.cm.ct1)

omit [Fintype CK] [Nonempty CK] in
/-- `dbeADDecaps` returns `pure none` whenever signature verification fails. -/
@[simp] theorem dbeADDecaps_of_verify_false
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (S : Finset (Fin L)) (ch : ADCH L CH_SS CT_SKE Sig VK) (i : Fin L) (usk : ADUSK USK_SS)
    (pks : Fin L → Option (ADUPK UPK_SS)) (pp : PP) (au : AU)
    (hvf : ots.verify ch.vk ch.cm ch.sig = false) :
    dbeADDecaps dbeSS ske ots S ch i usk pks pp au = pure none := by
  by_cases hi : i ∈ S <;> simp [dbeADDecaps, hi, hvf]

omit [Fintype CK] [Nonempty CK] in
/-- `dbeADDecaps` on a valid signature and recipient `i ∈ S`. -/
theorem dbeADDecaps_of_mem_of_verify_true
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (S : Finset (Fin L)) (ch : ADCH L CH_SS CT_SKE Sig VK) (i : Fin L) (usk : ADUSK USK_SS)
    (pks : Fin L → Option (ADUPK UPK_SS)) (pp : PP) (au : AU)
    (hi : i ∈ S) (hvt : ots.verify ch.vk ch.cm ch.sig = true) :
    dbeADDecaps dbeSS ske ots S ch i usk pks pp au =
      let ssPks := expandADKeys pks
      if ch.cm.z i = usk.bit then
        let s0 := adSubset0 S ch.cm.z
        do
          let ckOpt ← dbeSS.decaps s0 ch.cm.ch0 (slotIdx i usk.bit) usk.usk
            (restrictKeys s0 ssPks) pp ch.vk
          return ckOpt.bind (fun ckSS ↦ ske.cipher.decrypt ckSS ch.cm.ct0)
      else
        let s1 := adSubset1 S ch.cm.z
        do
          let ckOpt ← dbeSS.decaps s1 ch.cm.ch1 (slotIdx i usk.bit) usk.usk
            (restrictKeys s1 ssPks) pp ch.vk
          return ckOpt.bind (fun ckSS ↦ ske.cipher.decrypt ckSS ch.cm.ct1) := by
  simp [dbeADDecaps, hi, hvt]

/-- The adaptive CCA-secure DBE scheme `DBE_AD` of Section 4.2 packaged as a `DBEScheme`. -/
@[expose, simps] noncomputable def dbeADScheme
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig) :
    DBEScheme L PP (ADUSK USK_SS) (ADUPK UPK_SS) (ADCH L CH_SS CT_SKE Sig VK) CK AU where
  setup := dbeSS.setup
  genKey := dbeADGenKey dbeSS
  isValid := dbeADIsValid dbeSS
  encaps := dbeADEncaps dbeSS ske ots
  decaps := dbeADDecaps dbeSS ske ots

/-! ### Theorem 4.2 (`thm:dbe-adcca-correct`): Correctness of `DBE_AD` -/

/-- A `DBE_AD` public key passes `IsAlwaysValid` iff both underlying `DBE_SS` public keys pass
`IsAlwaysValid`. -/
theorem dbeAD_isAlwaysValid_iff
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (j : Fin L) (upk : ADUPK UPK_SS) (pp : PP) :
    (dbeADScheme (AU := AU) dbeSS ske ots).IsAlwaysValid j upk pp ↔
      dbeSS.IsAlwaysValid (slotIdx j false) upk.pk0 pp ∧
      dbeSS.IsAlwaysValid (slotIdx j true) upk.pk1 pp := by
  simp only [DBEScheme.isAlwaysValid_iff, dbeADScheme, dbeADIsValid, ProbComp.eval_bind,
    ProbComp.eval_pure]
  constructor
  · intro h
    have htrue :
        ((ProbComp.eval (dbeSS.isValid (slotIdx j false) upk.pk0 pp)).bind fun b0 ↦
          (ProbComp.eval (dbeSS.isValid (slotIdx j true) upk.pk1 pp)).bind fun b1 ↦
            PMF.pure (b0 && b1)) false = 0 := by
      rw [h]; simp
    have h0 : (ProbComp.eval (dbeSS.isValid (slotIdx j false) upk.pk0 pp)) false = 0 := by
      by_contra hne
      have hmem : false ∈ (ProbComp.eval (dbeSS.isValid (slotIdx j false) upk.pk0 pp)).support :=
        (PMF.mem_support_iff _ _).mpr hne
      obtain ⟨b1, hb1⟩ :=
        (ProbComp.eval (dbeSS.isValid (slotIdx j true) upk.pk1 pp)).support_nonempty
      have hf : false ∈ ((ProbComp.eval (dbeSS.isValid (slotIdx j false) upk.pk0 pp)).bind fun b0 ↦
          (ProbComp.eval (dbeSS.isValid (slotIdx j true) upk.pk1 pp)).bind fun b1 ↦
            PMF.pure (b0 && b1)).support := by
        rw [PMF.mem_support_bind_iff]
        refine ⟨false, hmem, ?_⟩
        rw [PMF.mem_support_bind_iff]
        exact ⟨b1, hb1, by simp⟩
      exact (PMF.mem_support_iff _ _).mp hf htrue
    have hp0 : ProbComp.eval (dbeSS.isValid (slotIdx j false) upk.pk0 pp) = PMF.pure true := by
      ext b
      cases b
      · simpa using h0
      · have hsum := Probability.PMF.apply_true_add_apply_false
          (ProbComp.eval (dbeSS.isValid (slotIdx j false) upk.pk0 pp))
        rw [h0, add_zero] at hsum
        simpa using hsum
    have hp1 : ProbComp.eval (dbeSS.isValid (slotIdx j true) upk.pk1 pp) = PMF.pure true := by
      rw [hp0, PMF.pure_bind] at h
      simpa only [Bool.true_and, PMF.bind_pure] using h
    exact ⟨hp0, hp1⟩
  · rintro ⟨h0, h1⟩
    rw [h0, PMF.pure_bind, h1, PMF.pure_bind]
    rfl

/-- Theorem 4.2 (`thm:dbe-adcca-correct`): `DBE_AD` is correct whenever the underlying `DBE_SS`,
symmetric cipher `ske.cipher`, and one-time signature `ots` are correct. -/
theorem dbeAD_correct
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (hSS : dbeSS.Correct) (hSKE : ske.cipher.Correct) (hOTS : ots.Correct) :
    (dbeADScheme (AU := AU) dbeSS ske ots).Correct where
  honest_valid := by
    intro pp hpp i kp hkp
    simp only [dbeADScheme, dbeADGenKey, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkp
    obtain ⟨⟨sk0, pk0⟩, h0, ⟨sk1, pk1⟩, h1, u, -, rfl⟩ := hkp
    exact (dbeAD_isAlwaysValid_iff (AU := AU) dbeSS ske ots i ⟨pk0, pk1⟩ pp).mpr
      ⟨hSS.honest_valid pp hpp (slotIdx i false) (sk0, pk0) h0,
       hSS.honest_valid pp hpp (slotIdx i true) (sk1, pk1) h1⟩
  decaps_eq := by
    intro pp hpp i kp hkp S hi pks hpki hvalid au enc henc res hres
    simp only [dbeADScheme, dbeADGenKey, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkp
    obtain ⟨⟨sk0, pk0⟩, h0, ⟨sk1, pk1⟩, h1, u, -, rfl⟩ := hkp
    simp only [dbeADScheme, dbeADEncaps, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at henc
    obtain ⟨⟨vk, skOTS⟩, hOTSKey, zRaw, -, ⟨ch0, ckSS0⟩, hEnc0, ⟨ch1, ckSS1⟩, hEnc1,
      ck, -, ct0, hCT0, ct1, hCT1, sig, hSig, rfl⟩ := henc
    set z := maskBits S zRaw
    set cm : ADCM L CH_SS CT_SKE := ⟨ch0, ch1, ct0, ct1, z⟩
    have hVer : ots.verify vk cm sig = true := hOTS (vk, skOTS) hOTSKey cm sig hSig
    have hssKeysEq :
        ∀ (T : Finset (Fin (2 * L))),
          (∀ k ∈ T, ∃ j ∈ S, ∃ b : Bool, k = slotIdx j b) →
          restrictKeys T (expandADKeys (restrictKeys S pks)) =
            restrictKeys T (expandADKeys pks) := by
      intro T hT
      funext k
      by_cases hk : k ∈ T
      · obtain ⟨j, hjS, b, rfl⟩ := hT k hk
        simp [hk, hjS]
      · simp [hk]
    have hvalidSlot :
        ∀ j ∈ S, ∀ b : Bool, ∃ upk,
          expandADKeys pks (slotIdx j b) = some upk ∧
          dbeSS.IsAlwaysValid (slotIdx j b) upk pp := by
      intro j hjS b
      obtain ⟨adpk, hadpk, hadval⟩ := hvalid j hjS
      have ⟨hv0, hv1⟩ := (dbeAD_isAlwaysValid_iff (AU := AU) dbeSS ske ots j adpk pp).mp hadval
      refine ⟨adpk.getSlot b, by simp [hadpk], ?_⟩
      cases b <;> simpa [ADUPK.getSlot]
    simp only [dbeADScheme, dbeADDecaps, hi, not_true_eq_false, ↓reduceIte, hVer,
      Bool.not_true, Bool.false_eq_true] at hres
    by_cases hzu : cm.z i = u
    · -- Branch `z i = u`: decapsulate slot `0` (`adSubset0 S z`).
      simp only [hzu, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hres
      obtain ⟨ckOpt, hDec0, rfl⟩ := hres
      have hmem0 : slotIdx i u ∈ adSubset0 S z := by
        rw [← hzu]; exact Finset.mem_image_of_mem _ hi
      have hkp_u : ((if u then sk1 else sk0), (ADUPK.mk pk0 pk1).getSlot u) ∈
          (ProbComp.eval (dbeSS.genKey (slotIdx i u) pp)).support := by
        cases u <;> simpa [ADUPK.getSlot]
      have hT0 : ∀ k ∈ adSubset0 S z, ∃ j ∈ S, ∃ b : Bool, k = slotIdx j b := by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        exact ⟨j, hj, z j, rfl⟩
      rw [hssKeysEq (adSubset0 S z) hT0] at hEnc0 hDec0
      have hckOpt : ckOpt = some ckSS0 := by
        refine hSS.decaps_eq pp hpp (slotIdx i u) _ hkp_u (adSubset0 S z) hmem0
          (expandADKeys pks) (by simp [hpki]) ?_ vk (ch0, ckSS0) hEnc0 ckOpt hDec0
        intro k hk
        obtain ⟨j, hjS, b, rfl⟩ := hT0 k hk
        exact hvalidSlot j hjS b
      rw [hckOpt, Option.bind_some]
      exact hSKE ckSS0 ck ct0 hCT0
    · -- Branch `z i ≠ u`: `!(z i) = u`, decapsulate slot `1` (`adSubset1 S z`).
      simp only [hzu, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hres
      obtain ⟨ckOpt, hDec1, rfl⟩ := hres
      have hzu' : (!z i) = u := by cases h1 : z i <;> cases h2 : u <;> simp_all [cm]
      have hmem1 : slotIdx i u ∈ adSubset1 S z := by
        rw [← hzu']; exact Finset.mem_image_of_mem _ hi
      have hkp_u : ((if u then sk1 else sk0), (ADUPK.mk pk0 pk1).getSlot u) ∈
          (ProbComp.eval (dbeSS.genKey (slotIdx i u) pp)).support := by
        cases u <;> simpa [ADUPK.getSlot]
      have hT1 : ∀ k ∈ adSubset1 S z, ∃ j ∈ S, ∃ b : Bool, k = slotIdx j b := by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        exact ⟨j, hj, !(z j), rfl⟩
      rw [hssKeysEq (adSubset1 S z) hT1] at hEnc1 hDec1
      have hckOpt : ckOpt = some ckSS1 := by
        refine hSS.decaps_eq pp hpp (slotIdx i u) _ hkp_u (adSubset1 S z) hmem1
          (expandADKeys pks) (by simp [hpki]) ?_ vk (ch1, ckSS1) hEnc1 ckOpt hDec1
        intro k hk
        obtain ⟨j, hjS, b, rfl⟩ := hT1 k hk
        exact hvalidSlot j hjS b
      rw [hckOpt, Option.bind_some]
      exact hSKE ckSS1 ck ct1 hCT1

end ADConstruction

end Papers.arxiv_2506_10338
