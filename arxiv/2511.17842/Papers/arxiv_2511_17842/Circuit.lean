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

public import Papers.arxiv_2511_17842.Notes

/-!
# Hault Transfer Zero-Knowledge Circuit

Formalizes Section 3.5 ("Transfer Circuit", `main.tex:395-465`) of Xavier Salleras, *Homomorphic
Encryption-based Vaults for Anonymous Balances on VM-enabled Blockchains* (`arXiv:2511.17842`),
including its reuse by Minting (`main.tex:467-485`) and Force Transfers (`main.tex:487-498`).

## Main definitions

* `Papers.arxiv_2511_17842.PublicInputs`: the public inputs `PI` of the transfer circuit
  (`main.tex:413-420`, including `v_enc_D^new` and `V_enc_D^new` from `main.tex:386,462`).
* `Papers.arxiv_2511_17842.EncryptionRandomness`, `Papers.arxiv_2511_17842.PrivateInputs`:
  the private witness inputs of the transfer circuit (`main.tex:421-428`).
* `Papers.arxiv_2511_17842.TransferCircuitSatisfies`: exact 1:1 conjunction of all four constraint
  groups of Section 3.5 (`main.tex:433-465`).
* `Papers.arxiv_2511_17842.honestTransferPublicInputs`,
  `Papers.arxiv_2511_17842.honestTransferPrivateInputs`: honest prover witness and public input
  generation for Protocol 1 (`main.tex:329-374`).

## Main results

* `Papers.arxiv_2511_17842.no_modular_underflow` and
  `Papers.arxiv_2511_17842.modular_underflow_counterexample`: exact sharp threshold
  `2 ^ (b + 1) - 1 ≤ r` guaranteeing that finite-field subtraction `v_new = v_old - w (mod r)`
  with `b`-bit range checks precludes modular underflow.
* `Papers.arxiv_2511_17842.TransferCircuitSatisfies.senderNewNote_isConsistent`,
  `recipientNote_isConsistent`, `senderAuditNewNote_isConsistent`,
  `recipientAuditNote_isConsistent`: circuit soundness for all four output notes.
* `Papers.arxiv_2511_17842.TransferCircuitSatisfies.mint_transparent_amount_eq` and
  `force_transfer_sweeps_all`: soundness of transparent `r = 0` checks for minting and force
  transfers (`main.tex:479,497`).
* `Papers.arxiv_2511_17842.honestTransfer_satisfies`: completeness of the transfer circuit.
* `Papers.arxiv_2511_17842.TransferCircuitSatisfies.malleate_WEncB_unsat` and companions:
  ciphertext binding / non-malleability of the transfer circuit relation (`main.tex:534-535`).
-/

public section

namespace Papers.arxiv_2511_17842

variable {q r : ℕ} [Fact q.Prime] [Fact r.Prime]

/-- Public inputs `PI` of the Hault transfer circuit (`main.tex:413-420`, together with the
blue-highlighted auditor new-balance ciphertexts `v_enc_D^new, V_enc_D^new` from
`main.tex:386,462`). -/
@[ext]
structure PublicInputs (S : EllipticSubgroup q r) where
  /-- Sender Hault public key `pk_A`. -/
  pkA : SubgroupPoint S
  /-- Recipient Hault public key `pk_B`. -/
  pkB : SubgroupPoint S
  /-- Auditor Hault public key `pk_D`. -/
  pkD : SubgroupPoint S
  /-- Recoverable encryption `v_enc_A^new` of the sender's updated balance. -/
  vEncANew : Ciphertext S
  /-- Homomorphic encryption `V_enc_A^new` of the sender's updated balance. -/
  VEncANew : Ciphertext S
  /-- Recoverable encryption `w_enc_B` of the transfer amount for the recipient. -/
  wEncB : Ciphertext S
  /-- Homomorphic encryption `W_enc_B` of the transfer amount for the recipient. -/
  WEncB : Ciphertext S
  /-- Recoverable encryption `v_enc_D^new` of the sender's updated balance for the auditor. -/
  vEncDNew : Ciphertext S
  /-- Homomorphic encryption `V_enc_D^new` of the sender's updated balance for the auditor. -/
  VEncDNew : Ciphertext S
  /-- Recoverable encryption `w_enc_D` of the transfer amount for the auditor. -/
  wEncD : Ciphertext S
  /-- Homomorphic encryption `W_enc_D` of the transfer amount for the auditor. -/
  WEncD : Ciphertext S
  /-- Aggregated homomorphic encryption `V_enc_A^old` of the sender's old balance. -/
  VEncAOld : Ciphertext S

namespace PublicInputs

/-- The new note `(v_enc_A^new, V_enc_A^new)` appended to sender `A`'s state (`main.tex:384`). -/
def senderNewNote {S : EllipticSubgroup q r} (pi : PublicInputs S) : Note S :=
  ⟨pi.vEncANew, pi.VEncANew⟩

/-- The new auditable note `(v_enc_D^new, V_enc_D^new)` for sender `A` (`main.tex:386`). -/
def senderAuditNewNote {S : EllipticSubgroup q r} (pi : PublicInputs S) : Note S :=
  ⟨pi.vEncDNew, pi.VEncDNew⟩

/-- The new note `(w_enc_B, W_enc_B)` appended to recipient `B`'s state (`main.tex:388`). -/
def recipientNote {S : EllipticSubgroup q r} (pi : PublicInputs S) : Note S :=
  ⟨pi.wEncB, pi.WEncB⟩

/-- The new auditable note `(w_enc_D, W_enc_D)` appended to recipient `B`'s auditable state
(`main.tex:390`). -/
def recipientAuditNote {S : EllipticSubgroup q r} (pi : PublicInputs S) : Note S :=
  ⟨pi.wEncD, pi.WEncD⟩

@[simp] theorem senderNewNote_vEnc {S : EllipticSubgroup q r} (pi : PublicInputs S) :
    pi.senderNewNote.vEnc = pi.vEncANew := by rfl

@[simp] theorem senderNewNote_VEnc {S : EllipticSubgroup q r} (pi : PublicInputs S) :
    pi.senderNewNote.VEnc = pi.VEncANew := by rfl

@[simp] theorem senderAuditNewNote_vEnc {S : EllipticSubgroup q r} (pi : PublicInputs S) :
    pi.senderAuditNewNote.vEnc = pi.vEncDNew := by rfl

@[simp] theorem senderAuditNewNote_VEnc {S : EllipticSubgroup q r} (pi : PublicInputs S) :
    pi.senderAuditNewNote.VEnc = pi.VEncDNew := by rfl

@[simp] theorem recipientNote_vEnc {S : EllipticSubgroup q r} (pi : PublicInputs S) :
    pi.recipientNote.vEnc = pi.wEncB := by rfl

@[simp] theorem recipientNote_VEnc {S : EllipticSubgroup q r} (pi : PublicInputs S) :
    pi.recipientNote.VEnc = pi.WEncB := by rfl

@[simp] theorem recipientAuditNote_vEnc {S : EllipticSubgroup q r} (pi : PublicInputs S) :
    pi.recipientAuditNote.vEnc = pi.wEncD := by rfl

@[simp] theorem recipientAuditNote_VEnc {S : EllipticSubgroup q r} (pi : PublicInputs S) :
    pi.recipientAuditNote.VEnc = pi.WEncD := by rfl

end PublicInputs

/-- The eight EC-ElGamal encryption randomness scalars provided as private inputs to the transfer
circuit (`main.tex:428`). -/
@[ext]
structure EncryptionRandomness (r : ℕ) where
  /-- Randomness for `w_enc_B`. -/
  rWEncB : ZMod r
  /-- Randomness for `W_enc_B`. -/
  rWHomB : ZMod r
  /-- Randomness for `W_enc_A` subtracted from `V_enc_A^old`. -/
  rWHomA : ZMod r
  /-- Randomness for `v_enc_A^new`. -/
  rVEncANew : ZMod r
  /-- Randomness for `v_enc_D^new`. -/
  rVEncDNew : ZMod r
  /-- Randomness for `V_enc_D^new`. -/
  rVHomDNew : ZMod r
  /-- Randomness for `w_enc_D`. -/
  rWEncD : ZMod r
  /-- Randomness for `W_enc_D`. -/
  rWHomD : ZMod r

/-- Private witness inputs of the Hault transfer circuit (`main.tex:421-428`). -/
@[ext]
structure PrivateInputs (S : EllipticSubgroup q r) where
  /-- Secret key `sk_A` of the sender. -/
  skA : ZMod r
  /-- Subgroup point `w_rec` whose last `b` bits of `y` encode the transferred amount `w`. -/
  wRec : SubgroupPoint S
  /-- Subgroup point `v_rec^new` whose last `b` bits of `y` encode the sender's new balance
  (`main.tex:425,454`). -/
  vRecNew : SubgroupPoint S
  /-- The sender's old plaintext balance `v^old`. -/
  vOld : ℕ
  /-- Encryption randomness scalars (`main.tex:428`). -/
  rand : EncryptionRandomness r

/-- Exact 1:1 constraint relation of the Hault Transfer Circuit (`main.tex:433-465`). -/
structure TransferCircuitSatisfies (S : EllipticSubgroup q r) (b : ℕ)
    (pi : PublicInputs S) (wit : PrivateInputs S) : Prop where
  /-- Creating a new note: `CheckPoint(w_rec) = 1` (`main.tex:437`). -/
  wRec_valid : checkPoint S.curve r (pointToOption wit.wRec.val) = true
  /-- Creating a new note: `w_enc_B = Enc_{pk_B}(w_rec)` (`main.tex:440`). -/
  wEncB_eq : pi.wEncB = enc S pi.pkB wit.wRec wit.rand.rWEncB
  /-- Creating a new note: `W_enc_B = Enc_{pk_B}(MapHomomorphic(w))` (`main.tex:439-440`). -/
  WEncB_eq : pi.WEncB =
    enc S pi.pkB (mapHomomorphic S (lsb b wit.wRec.val : ZMod r)) wit.rand.rWHomB
  /-- Aggregating old notes: `v^old ∈ [0, 2^b)` (`main.tex:445`). -/
  vOld_lt : wit.vOld < 2 ^ b
  /-- Aggregating old notes: `pk_A = sk_A • G` (`main.tex:446`). -/
  pkA_eq : pi.pkA = publicKey S wit.skA
  /-- Aggregating old notes: `MapHomomorphic(v^old) = Dec_{sk_A}(V_enc_A^old)` (`main.tex:447`). -/
  dec_VEncAOld : mapHomomorphic S (wit.vOld : ZMod r) = dec S wit.skA pi.VEncAOld
  /-- Computing new balance: `CheckPoint(v_rec^new) = 1` (`main.tex:453`). -/
  vRecNew_valid : checkPoint S.curve r (pointToOption wit.vRecNew.val) = true
  /-- Computing new balance: `v^new = v^old - w` in `F_r` with `v^new = LSB_b(v_rec^new)`
  (`main.tex:452,454`). -/
  vNew_mod :
    (lsb b wit.vRecNew.val : ZMod r) = (wit.vOld : ZMod r) - (lsb b wit.wRec.val : ZMod r)
  /-- Computing new balance: `V_enc_A^new = V_enc_A^old - Enc_{pk_A}(w_hom)`
  (`main.tex:455-456`). -/
  VEncANew_eq : pi.VEncANew =
    pi.VEncAOld - enc S pi.pkA (mapHomomorphic S (lsb b wit.wRec.val : ZMod r)) wit.rand.rWHomA
  /-- Computing new balance: `v_enc_A^new = Enc_{pk_A}(v_rec^new)` (`main.tex:457`). -/
  vEncANew_eq : pi.vEncANew = enc S pi.pkA wit.vRecNew wit.rand.rVEncANew
  /-- Encrypting for the auditor: `v_enc_D^new = Enc_{pk_D}(v_rec^new)` (`main.tex:462`). -/
  vEncDNew_eq : pi.vEncDNew = enc S pi.pkD wit.vRecNew wit.rand.rVEncDNew
  /-- Encrypting for the auditor: `V_enc_D^new = Enc_{pk_D}(MapHomomorphic(v^new))`
  (`main.tex:462`). -/
  VEncDNew_eq : pi.VEncDNew =
    enc S pi.pkD (mapHomomorphic S (lsb b wit.vRecNew.val : ZMod r)) wit.rand.rVHomDNew
  /-- Encrypting for the auditor: `w_enc_D = Enc_{pk_D}(w_rec)` (`main.tex:463`). -/
  wEncD_eq : pi.wEncD = enc S pi.pkD wit.wRec wit.rand.rWEncD
  /-- Encrypting for the auditor: `W_enc_D = Enc_{pk_D}(MapHomomorphic(w))` (`main.tex:463`). -/
  WEncD_eq : pi.WEncD =
    enc S pi.pkD (mapHomomorphic S (lsb b wit.wRec.val : ZMod r)) wit.rand.rWHomD

/-! ### Modular No-Underflow Threshold (`2 ^ (b + 1) - 1 ≤ r`) -/

section ModularRange

/-- **Sharp no-underflow theorem**: when `2 ^ (b + 1) - 1 ≤ r`, finite-field subtraction
`vNew ≡ vOld - w (mod r)` among `b`-bit values `vOld, w, vNew < 2^b` forces exact integer
subtraction `w ≤ vOld` and `vNew + w = vOld` (precluding modular underflow). -/
theorem no_modular_underflow {r b vOld w vNew : ℕ} (hr : 2 ^ (b + 1) - 1 ≤ r)
    (hvOld : vOld < 2 ^ b) (hw : w < 2 ^ b) (hvNew : vNew < 2 ^ b)
    (hmod : (vNew : ZMod r) = (vOld : ZMod r) - (w : ZMod r)) :
    w ≤ vOld ∧ vNew + w = vOld := by
  have hsum_mod : ((vNew + w : ℕ) : ZMod r) = (vOld : ZMod r) := by
    push_cast
    rw [hmod, sub_add_cancel]
  have hpow : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hsum_lt : vNew + w < r := by
    have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ, mul_two]
    omega
  have hvOld_lt : vOld < r := by
    have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ, mul_two]
    omega
  have hval := congrArg ZMod.val hsum_mod
  rw [ZMod.val_natCast_of_lt hsum_lt, ZMod.val_natCast_of_lt hvOld_lt] at hval
  exact ⟨by omega, hval⟩

/-- **Sharpness counterexample**: whenever `2 ^ b ≤ r < 2 ^ (b + 1) - 1`, there exist `b`-bit
values `vOld = 0 < w` and `vNew < 2^b` satisfying `(vNew : ZMod r) = vOld - w`, demonstrating that
the condition `2 ^ (b + 1) - 1 ≤ r` is strictly necessary to prevent modular underflow. -/
theorem modular_underflow_counterexample {r b : ℕ} (hr1 : 2 ^ b ≤ r)
    (hr2 : r < 2 ^ (b + 1) - 1) :
    ∃ vOld w vNew : ℕ,
      vOld < 2 ^ b ∧ w < 2 ^ b ∧ vNew < 2 ^ b ∧ vOld < w ∧
      (vNew : ZMod r) = (vOld : ZMod r) - (w : ZMod r) := by
  have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ, mul_two]
  have hpow : 2 ≤ 2 ^ b := by omega
  refine ⟨0, 2 ^ b - 1, r - (2 ^ b - 1), by omega, by omega, by omega, by omega, ?_⟩
  have hadd : r - (2 ^ b - 1) + (2 ^ b - 1) = r := by omega
  have hcast : ((r - (2 ^ b - 1) + (2 ^ b - 1) : ℕ) : ZMod r) = (0 : ZMod r) := by
    rw [hadd, ZMod.natCast_self]
  push_cast at hcast
  rw [Nat.cast_zero]
  exact eq_sub_of_add_eq hcast

end ModularRange

/-! ### Soundness Consequences of `TransferCircuitSatisfies` -/

namespace TransferCircuitSatisfies

variable {S : EllipticSubgroup q r} {b : ℕ} {pi : PublicInputs S} {wit : PrivateInputs S}

/-- The transferred amount `w = LSB_b(w_rec)` encoded by a transfer witness. -/
def transferAmount (wit : PrivateInputs S) (b : ℕ) : ℕ :=
  lsb b wit.wRec.val

/-- The sender's new balance `v^new = LSB_b(v_rec^new)` encoded by a transfer witness. -/
def newBalance (wit : PrivateInputs S) (b : ℕ) : ℕ :=
  lsb b wit.vRecNew.val

/-- Semantic characterization of `transferAmount`. -/
theorem transferAmount_eq (wit : PrivateInputs S) (b : ℕ) :
    transferAmount wit b = lsb b wit.wRec.val := by rfl

/-- Semantic characterization of `newBalance`. -/
theorem newBalance_eq (wit : PrivateInputs S) (b : ℕ) :
    newBalance wit b = lsb b wit.vRecNew.val := by rfl

/-- The witness point `w_rec` is non-identity. -/
theorem wRec_ne_zero (h : TransferCircuitSatisfies S b pi wit) : wit.wRec ≠ 0 := by
  have hc := (checkPoint_pointToOption_eq_true_iff S.curve r wit.wRec.val).mp h.wRec_valid
  intro h0
  exact hc.1 (congrArg SubgroupPoint.val h0)

/-- The witness point `v_rec^new` is non-identity. -/
theorem vRecNew_ne_zero (h : TransferCircuitSatisfies S b pi wit) : wit.vRecNew ≠ 0 := by
  have hc := (checkPoint_pointToOption_eq_true_iff S.curve r wit.vRecNew.val).mp h.vRecNew_valid
  intro h0
  exact hc.1 (congrArg SubgroupPoint.val h0)

/-- The transferred amount `w` fits in `b` bits. -/
theorem transferAmount_lt (wit : PrivateInputs S) (b : ℕ) :
    transferAmount wit b < 2 ^ b :=
  lsb_lt b wit.wRec.val

/-- The new balance `v^new` fits in `b` bits. -/
theorem newBalance_lt (wit : PrivateInputs S) (b : ℕ) :
    newBalance wit b < 2 ^ b :=
  lsb_lt b wit.vRecNew.val

/-- Under `2 ^ (b + 1) - 1 ≤ r`, the circuit enforces exact integer balance conservation
`w ≤ v^old` and `v^new + w = v^old`. -/
theorem balance_eq (h : TransferCircuitSatisfies S b pi wit) (hr : 2 ^ (b + 1) - 1 ≤ r) :
    transferAmount wit b ≤ wit.vOld ∧ newBalance wit b + transferAmount wit b = wit.vOld :=
  no_modular_underflow hr h.vOld_lt (transferAmount_lt wit b) (newBalance_lt wit b) h.vNew_mod

/-- Secret key binding (`main.tex:520`): if `pi.pkA = publicKey S skTrue`, then `wit.skA = skTrue`
uniquely. -/
theorem skA_eq_of_publicKey (h : TransferCircuitSatisfies S b pi wit) {skTrue : ZMod r}
    (hpk : pi.pkA = publicKey S skTrue) : wit.skA = skTrue := by
  apply publicKey_injective S
  rw [← h.pkA_eq, hpk]

/-- Decryption of the sender's new homomorphic balance `V_enc_A^new` equals
`MapHomomorphic(v^new)`. -/
theorem dec_VEncANew_eq (h : TransferCircuitSatisfies S b pi wit) :
    dec S wit.skA pi.VEncANew = mapHomomorphic S (newBalance wit b : ZMod r) := by
  rw [h.VEncANew_eq, h.pkA_eq, dec_enc_sub, ← h.dec_VEncAOld, ← map_sub, ← h.vNew_mod]
  rfl

/-- Sender's new note `(v_enc_A^new, V_enc_A^new)` is consistent with `v^new` under `wit.skA`. -/
theorem senderNewNote_isConsistent (h : TransferCircuitSatisfies S b pi wit) :
    pi.senderNewNote.IsConsistent S b wit.skA (newBalance wit b) where
  val_lt := newBalance_lt wit b
  vEnc_ne_zero := by
    rw [PublicInputs.senderNewNote_vEnc, h.vEncANew_eq, h.pkA_eq, dec_enc]
    exact h.vRecNew_ne_zero
  lsb_vEnc := by
    rw [PublicInputs.senderNewNote_vEnc, h.vEncANew_eq, h.pkA_eq, dec_enc]
    rfl
  dec_VEnc := h.dec_VEncANew_eq

/-- Recipient's new note `(w_enc_B, W_enc_B)` is consistent with `w` under `skB` whenever
`pi.pkB = publicKey S skB`. -/
theorem recipientNote_isConsistent (h : TransferCircuitSatisfies S b pi wit) {skB : ZMod r}
    (hpkB : pi.pkB = publicKey S skB) :
    pi.recipientNote.IsConsistent S b skB (transferAmount wit b) where
  val_lt := transferAmount_lt wit b
  vEnc_ne_zero := by
    rw [PublicInputs.recipientNote_vEnc, h.wEncB_eq, hpkB, dec_enc]
    exact h.wRec_ne_zero
  lsb_vEnc := by
    rw [PublicInputs.recipientNote_vEnc, h.wEncB_eq, hpkB, dec_enc]
    rfl
  dec_VEnc := by
    rw [PublicInputs.recipientNote_VEnc, h.WEncB_eq, hpkB, dec_enc]
    rfl

/-- Sender's new auditable note `(v_enc_D^new, V_enc_D^new)` is consistent with `v^new` under `skD`
whenever `pi.pkD = publicKey S skD`. -/
theorem senderAuditNewNote_isConsistent (h : TransferCircuitSatisfies S b pi wit) {skD : ZMod r}
    (hpkD : pi.pkD = publicKey S skD) :
    pi.senderAuditNewNote.IsConsistent S b skD (newBalance wit b) where
  val_lt := newBalance_lt wit b
  vEnc_ne_zero := by
    rw [PublicInputs.senderAuditNewNote_vEnc, h.vEncDNew_eq, hpkD, dec_enc]
    exact h.vRecNew_ne_zero
  lsb_vEnc := by
    rw [PublicInputs.senderAuditNewNote_vEnc, h.vEncDNew_eq, hpkD, dec_enc]
    rfl
  dec_VEnc := by
    rw [PublicInputs.senderAuditNewNote_VEnc, h.VEncDNew_eq, hpkD, dec_enc]
    rfl

/-- Recipient's new auditable note `(w_enc_D, W_enc_D)` is consistent with `w` under `skD`
whenever `pi.pkD = publicKey S skD`. -/
theorem recipientAuditNote_isConsistent (h : TransferCircuitSatisfies S b pi wit) {skD : ZMod r}
    (hpkD : pi.pkD = publicKey S skD) :
    pi.recipientAuditNote.IsConsistent S b skD (transferAmount wit b) where
  val_lt := transferAmount_lt wit b
  vEnc_ne_zero := by
    rw [PublicInputs.recipientAuditNote_vEnc, h.wEncD_eq, hpkD, dec_enc]
    exact h.wRec_ne_zero
  lsb_vEnc := by
    rw [PublicInputs.recipientAuditNote_vEnc, h.wEncD_eq, hpkD, dec_enc]
    rfl
  dec_VEnc := by
    rw [PublicInputs.recipientAuditNote_VEnc, h.WEncD_eq, hpkD, dec_enc]
    rfl

/-- **Minting / Deposit / Withdrawal transparent-encryption soundness (`main.tex:479,483`)**:
when the contract verifies `pi.wEncB.1 = 0`, the publicly extracted amount `LSB_b(pi.wEncB.2)`
equals the exact witness transfer amount `w` encrypted in `WEncB`, `wEncD`, and `WEncD`. -/
theorem mint_transparent_amount_eq (h : TransferCircuitSatisfies S b pi wit)
    (htransp : pi.wEncB.1 = 0) :
    lsb b pi.wEncB.2.val = transferAmount wit b := by
  have h1 : (enc S pi.pkB wit.wRec wit.rand.rWEncB).1 = 0 := by
    rw [← h.wEncB_eq]
    exact htransp
  have h2 : pi.wEncB.2 = wit.wRec := by
    rw [h.wEncB_eq]
    exact enc_snd_of_fst_eq_zero S h1
  rw [h2]
  rfl

/-- **Force-transfer zero-remainder soundness (`main.tex:497`)**: when the contract verifies
`pi.vEncDNew.1 = 0` and `LSB_b(pi.vEncDNew.2) = 0`, under `2 ^ (b + 1) - 1 ≤ r` the transferred
amount `w` equals the target's entire old balance `v^old` (and `v^new = 0`). -/
theorem force_transfer_sweeps_all (h : TransferCircuitSatisfies S b pi wit)
    (hr : 2 ^ (b + 1) - 1 ≤ r)
    (hzeroC1 : pi.vEncDNew.1 = 0) (hzeroLSB : lsb b pi.vEncDNew.2.val = 0) :
    newBalance wit b = 0 ∧ transferAmount wit b = wit.vOld := by
  have h1 : (enc S pi.pkD wit.vRecNew wit.rand.rVEncDNew).1 = 0 := by
    rw [← h.vEncDNew_eq]
    exact hzeroC1
  have h2 : pi.vEncDNew.2 = wit.vRecNew := by
    rw [h.vEncDNew_eq]
    exact enc_snd_of_fst_eq_zero S h1
  have hnew0 : newBalance wit b = 0 := by
    change lsb b wit.vRecNew.val = 0
    rw [← h2]
    exact hzeroLSB
  have hbal := h.balance_eq hr
  exact ⟨hnew0, by omega⟩

/-! ### Ciphertext Binding / Circuit Non-Malleability (`main.tex:534-535`) -/

/-- Malleating `WEncB` by adding a nonzero homomorphic encryption `Enc_{pk_B}(Δ • G; k')`
(`Δ ≠ 0`) while leaving the other ciphertexts fixed destroys satisfiability of the transfer
circuit (since `w_enc_B` remains bound to `w`). -/
theorem malleate_WEncB_unsat (h : TransferCircuitSatisfies S b pi wit)
    {skB Δ k' : ZMod r} (hpkB : pi.pkB = publicKey S skB) (hΔ : Δ ≠ 0) :
    ¬ ∃ wit' : PrivateInputs S,
      TransferCircuitSatisfies S b
        { pi with WEncB := pi.WEncB + enc S pi.pkB (mapHomomorphic S Δ) k' } wit' := by
  rintro ⟨wit', h'⟩
  have hwB : dec S skB pi.wEncB = wit.wRec := by
    rw [h.wEncB_eq, hpkB, dec_enc]
  have hwB' : dec S skB pi.wEncB = wit'.wRec := by
    rw [h'.wEncB_eq, hpkB, dec_enc]
  have hwRec_eq : wit'.wRec = wit.wRec := hwB'.symm.trans hwB
  have hdec1 : dec S skB (pi.WEncB + enc S pi.pkB (mapHomomorphic S Δ) k') =
      mapHomomorphic S (lsb b wit.wRec.val : ZMod r) + mapHomomorphic S Δ := by
    rw [map_add, h.WEncB_eq, hpkB, dec_enc, dec_enc]
  have hdec2 : dec S skB (pi.WEncB + enc S pi.pkB (mapHomomorphic S Δ) k') =
      mapHomomorphic S (lsb b wit.wRec.val : ZMod r) := by
    have hW := h'.WEncB_eq
    dsimp only at hW
    rw [hW, hpkB, dec_enc, hwRec_eq]
  have hzero : mapHomomorphic S Δ = 0 :=
    add_left_cancel (a := mapHomomorphic S (lsb b wit.wRec.val : ZMod r))
      (by rw [add_zero]; exact hdec1.symm.trans hdec2)
  exact hΔ (mapHomomorphic_injective S (by rw [hzero, map_zero]))

/-- Malleating `VEncANew` by adding a nonzero homomorphic encryption `Enc_{pk_A}(Δ • G; k')`
(`Δ ≠ 0`) while keeping the other ciphertexts fixed destroys satisfiability of the transfer
circuit (since `v_enc_A^new` remains bound to `v^new`). -/
theorem malleate_VEncANew_unsat (h : TransferCircuitSatisfies S b pi wit)
    {Δ k' : ZMod r} (hΔ : Δ ≠ 0) :
    ¬ ∃ wit' : PrivateInputs S,
      TransferCircuitSatisfies S b
        { pi with VEncANew := pi.VEncANew + enc S pi.pkA (mapHomomorphic S Δ) k' } wit' := by
  rintro ⟨wit', h'⟩
  have hsk : wit'.skA = wit.skA := h'.skA_eq_of_publicKey h.pkA_eq
  have hvA : dec S wit.skA pi.vEncANew = wit.vRecNew := by
    rw [h.vEncANew_eq, h.pkA_eq, dec_enc]
  have hvA' : dec S wit.skA pi.vEncANew = wit'.vRecNew := by
    rw [h'.vEncANew_eq, h'.pkA_eq, hsk, dec_enc]
  have hvRec_eq : wit'.vRecNew = wit.vRecNew := hvA'.symm.trans hvA
  have hdec1 : dec S wit.skA (pi.VEncANew + enc S pi.pkA (mapHomomorphic S Δ) k') =
      mapHomomorphic S (lsb b wit.vRecNew.val : ZMod r) + mapHomomorphic S Δ := by
    rw [map_add, h.dec_VEncANew_eq, h.pkA_eq, dec_enc]
    rfl
  have hdec2 : dec S wit.skA (pi.VEncANew + enc S pi.pkA (mapHomomorphic S Δ) k') =
      mapHomomorphic S (lsb b wit.vRecNew.val : ZMod r) := by
    have hd := h'.dec_VEncANew_eq
    rw [hsk, newBalance, hvRec_eq] at hd
    exact hd
  have hzero : mapHomomorphic S Δ = 0 :=
    add_left_cancel (a := mapHomomorphic S (lsb b wit.vRecNew.val : ZMod r))
      (by rw [add_zero]; exact hdec1.symm.trans hdec2)
  exact hΔ (mapHomomorphic_injective S (by rw [hzero, map_zero]))

/-- Malleating `WEncD` by adding a nonzero homomorphic encryption `Enc_{pk_D}(Δ • G; k')`
(`Δ ≠ 0`) while leaving the other ciphertexts fixed destroys satisfiability of the transfer
circuit. -/
theorem malleate_WEncD_unsat (h : TransferCircuitSatisfies S b pi wit)
    {skD Δ k' : ZMod r} (hpkD : pi.pkD = publicKey S skD) (hΔ : Δ ≠ 0) :
    ¬ ∃ wit' : PrivateInputs S,
      TransferCircuitSatisfies S b
        { pi with WEncD := pi.WEncD + enc S pi.pkD (mapHomomorphic S Δ) k' } wit' := by
  rintro ⟨wit', h'⟩
  have hwD : dec S skD pi.wEncD = wit.wRec := by
    rw [h.wEncD_eq, hpkD, dec_enc]
  have hwD' : dec S skD pi.wEncD = wit'.wRec := by
    rw [h'.wEncD_eq, hpkD, dec_enc]
  have hwRec_eq : wit'.wRec = wit.wRec := hwD'.symm.trans hwD
  have hdec1 : dec S skD (pi.WEncD + enc S pi.pkD (mapHomomorphic S Δ) k') =
      mapHomomorphic S (lsb b wit.wRec.val : ZMod r) + mapHomomorphic S Δ := by
    rw [map_add, h.WEncD_eq, hpkD, dec_enc, dec_enc]
  have hdec2 : dec S skD (pi.WEncD + enc S pi.pkD (mapHomomorphic S Δ) k') =
      mapHomomorphic S (lsb b wit.wRec.val : ZMod r) := by
    have hW := h'.WEncD_eq
    dsimp only at hW
    rw [hW, hpkD, dec_enc, hwRec_eq]
  have hzero : mapHomomorphic S Δ = 0 :=
    add_left_cancel (a := mapHomomorphic S (lsb b wit.wRec.val : ZMod r))
      (by rw [add_zero]; exact hdec1.symm.trans hdec2)
  exact hΔ (mapHomomorphic_injective S (by rw [hzero, map_zero]))

end TransferCircuitSatisfies

/-! ### Honest Prover Construction & Completeness (`main.tex:338-374,471-474,491-497`) -/

section HonestProver

/-- Construct the honest private witness for Protocol 1 (`main.tex:338-374`). -/
def honestTransferPrivateInputs {b : ℕ} {S : EllipticSubgroup q r}
    (rm : RecoverableMap S b) (skA : ZMod r) (vOld w : ℕ)
    (hvOld : vOld < 2 ^ b) (hw : w ≤ vOld) (rand : EncryptionRandomness r) :
    PrivateInputs S where
  skA := skA
  wRec := rm.apply w (lt_of_le_of_lt hw hvOld)
  vRecNew := rm.apply (vOld - w) (lt_of_le_of_lt (Nat.sub_le vOld w) hvOld)
  vOld := vOld
  rand := rand

@[simp] theorem honestTransferPrivateInputs_wRec {b : ℕ} {S : EllipticSubgroup q r}
    (rm : RecoverableMap S b) (skA : ZMod r) (vOld w : ℕ)
    (hvOld : vOld < 2 ^ b) (hw : w ≤ vOld) (rand : EncryptionRandomness r) :
    (honestTransferPrivateInputs rm skA vOld w hvOld hw rand).wRec =
      rm.apply w (lt_of_le_of_lt hw hvOld) := by rfl

@[simp] theorem honestTransferPrivateInputs_skA {b : ℕ} {S : EllipticSubgroup q r}
    (rm : RecoverableMap S b) (skA : ZMod r) (vOld w : ℕ)
    (hvOld : vOld < 2 ^ b) (hw : w ≤ vOld) (rand : EncryptionRandomness r) :
    (honestTransferPrivateInputs rm skA vOld w hvOld hw rand).skA = skA := by rfl

@[simp] theorem honestTransferPrivateInputs_vRecNew {b : ℕ} {S : EllipticSubgroup q r}
    (rm : RecoverableMap S b) (skA : ZMod r) (vOld w : ℕ)
    (hvOld : vOld < 2 ^ b) (hw : w ≤ vOld) (rand : EncryptionRandomness r) :
    (honestTransferPrivateInputs rm skA vOld w hvOld hw rand).vRecNew =
      rm.apply (vOld - w) (lt_of_le_of_lt (Nat.sub_le vOld w) hvOld) := by rfl

@[simp] theorem honestTransferPrivateInputs_rand {b : ℕ} {S : EllipticSubgroup q r}
    (rm : RecoverableMap S b) (skA : ZMod r) (vOld w : ℕ)
    (hvOld : vOld < 2 ^ b) (hw : w ≤ vOld) (rand : EncryptionRandomness r) :
    (honestTransferPrivateInputs rm skA vOld w hvOld hw rand).rand = rand := by rfl

/-- Construct the honest public inputs `PI` for Protocol 1 (`main.tex:338-374`). -/
def honestTransferPublicInputs {b : ℕ} {S : EllipticSubgroup q r}
    (rm : RecoverableMap S b) (skA : ZMod r) (pkB pkD : SubgroupPoint S)
    (VEncAOld : Ciphertext S) (vOld w : ℕ)
    (hvOld : vOld < 2 ^ b) (hw : w ≤ vOld) (rand : EncryptionRandomness r) :
    PublicInputs S :=
  let pkA := publicKey S skA
  let wRec := rm.apply w (lt_of_le_of_lt hw hvOld)
  let vRecNew := rm.apply (vOld - w) (lt_of_le_of_lt (Nat.sub_le vOld w) hvOld)
  let wHom := mapHomomorphic S (w : ZMod r)
  let vNewHom := mapHomomorphic S ((vOld - w : ℕ) : ZMod r)
  { pkA := pkA
    pkB := pkB
    pkD := pkD
    vEncANew := enc S pkA vRecNew rand.rVEncANew
    VEncANew := VEncAOld - enc S pkA wHom rand.rWHomA
    wEncB := enc S pkB wRec rand.rWEncB
    WEncB := enc S pkB wHom rand.rWHomB
    vEncDNew := enc S pkD vRecNew rand.rVEncDNew
    VEncDNew := enc S pkD vNewHom rand.rVHomDNew
    wEncD := enc S pkD wRec rand.rWEncD
    WEncD := enc S pkD wHom rand.rWHomD
    VEncAOld := VEncAOld }

@[simp] theorem honestTransferPublicInputs_pkA {b : ℕ} {S : EllipticSubgroup q r}
    (rm : RecoverableMap S b) (skA : ZMod r) (pkB pkD : SubgroupPoint S)
    (VEncAOld : Ciphertext S) (vOld w : ℕ)
    (hvOld : vOld < 2 ^ b) (hw : w ≤ vOld) (rand : EncryptionRandomness r) :
    (honestTransferPublicInputs rm skA pkB pkD VEncAOld vOld w hvOld hw rand).pkA =
      publicKey S skA := by rfl

@[simp] theorem honestTransferPublicInputs_pkB {b : ℕ} {S : EllipticSubgroup q r}
    (rm : RecoverableMap S b) (skA : ZMod r) (pkB pkD : SubgroupPoint S)
    (VEncAOld : Ciphertext S) (vOld w : ℕ)
    (hvOld : vOld < 2 ^ b) (hw : w ≤ vOld) (rand : EncryptionRandomness r) :
    (honestTransferPublicInputs rm skA pkB pkD VEncAOld vOld w hvOld hw rand).pkB = pkB := by rfl

@[simp] theorem honestTransferPublicInputs_pkD {b : ℕ} {S : EllipticSubgroup q r}
    (rm : RecoverableMap S b) (skA : ZMod r) (pkB pkD : SubgroupPoint S)
    (VEncAOld : Ciphertext S) (vOld w : ℕ)
    (hvOld : vOld < 2 ^ b) (hw : w ≤ vOld) (rand : EncryptionRandomness r) :
    (honestTransferPublicInputs rm skA pkB pkD VEncAOld vOld w hvOld hw rand).pkD = pkD := by rfl

@[simp] theorem honestTransferPublicInputs_VEncAOld {b : ℕ} {S : EllipticSubgroup q r}
    (rm : RecoverableMap S b) (skA : ZMod r) (pkB pkD : SubgroupPoint S)
    (VEncAOld : Ciphertext S) (vOld w : ℕ)
    (hvOld : vOld < 2 ^ b) (hw : w ≤ vOld) (rand : EncryptionRandomness r) :
    (honestTransferPublicInputs rm skA pkB pkD VEncAOld vOld w hvOld hw rand).VEncAOld =
      VEncAOld := by rfl

@[simp] theorem honestTransferPublicInputs_wEncB {b : ℕ} {S : EllipticSubgroup q r}
    (rm : RecoverableMap S b) (skA : ZMod r) (pkB pkD : SubgroupPoint S)
    (VEncAOld : Ciphertext S) (vOld w : ℕ)
    (hvOld : vOld < 2 ^ b) (hw : w ≤ vOld) (rand : EncryptionRandomness r) :
    (honestTransferPublicInputs rm skA pkB pkD VEncAOld vOld w hvOld hw rand).wEncB =
      enc S pkB (rm.apply w (lt_of_le_of_lt hw hvOld)) rand.rWEncB := by rfl

@[simp] theorem honestTransferPublicInputs_vEncDNew {b : ℕ} {S : EllipticSubgroup q r}
    (rm : RecoverableMap S b) (skA : ZMod r) (pkB pkD : SubgroupPoint S)
    (VEncAOld : Ciphertext S) (vOld w : ℕ)
    (hvOld : vOld < 2 ^ b) (hw : w ≤ vOld) (rand : EncryptionRandomness r) :
    (honestTransferPublicInputs rm skA pkB pkD VEncAOld vOld w hvOld hw rand).vEncDNew =
      enc S pkD (rm.apply (vOld - w) (lt_of_le_of_lt (Nat.sub_le vOld w) hvOld))
        rand.rVEncDNew := by rfl

/-- **Transfer circuit completeness**: an honest sender with consistent old encrypted balance
`Dec_{sk_A}(V_enc_A^old) = MapHomomorphic(v^old)` and `w ≤ v^old < 2^b` satisfies every constraint
of the transfer circuit (`main.tex:338-374,513-514`). -/
theorem honestTransfer_satisfies {b : ℕ} {S : EllipticSubgroup q r}
    (rm : RecoverableMap S b) (skA : ZMod r) (pkB pkD : SubgroupPoint S)
    (VEncAOld : Ciphertext S) (vOld w : ℕ)
    (hvOld : vOld < 2 ^ b) (hw : w ≤ vOld)
    (hdec : dec S skA VEncAOld = mapHomomorphic S (vOld : ZMod r))
    (rand : EncryptionRandomness r) :
    TransferCircuitSatisfies S b
      (honestTransferPublicInputs rm skA pkB pkD VEncAOld vOld w hvOld hw rand)
      (honestTransferPrivateInputs rm skA vOld w hvOld hw rand) where
  wRec_valid := rm.checkPoint_eq_true w (lt_of_le_of_lt hw hvOld)
  wEncB_eq := rfl
  WEncB_eq := by
    simp only [honestTransferPublicInputs, honestTransferPrivateInputs, RecoverableMap.lsb_apply]
  vOld_lt := hvOld
  pkA_eq := rfl
  dec_VEncAOld := hdec.symm
  vRecNew_valid := rm.checkPoint_eq_true (vOld - w) (lt_of_le_of_lt (Nat.sub_le vOld w) hvOld)
  vNew_mod := by
    simp only [honestTransferPrivateInputs, RecoverableMap.lsb_apply]
    rw [Nat.cast_sub hw]
  VEncANew_eq := by
    simp only [honestTransferPublicInputs, honestTransferPrivateInputs, RecoverableMap.lsb_apply]
  vEncANew_eq := rfl
  vEncDNew_eq := rfl
  VEncDNew_eq := by
    simp only [honestTransferPublicInputs, honestTransferPrivateInputs, RecoverableMap.lsb_apply]
  wEncD_eq := rfl
  WEncD_eq := by
    simp only [honestTransferPublicInputs, honestTransferPrivateInputs, RecoverableMap.lsb_apply]

/-- **Minting / Deposit transparent encryption completeness (`main.tex:471-484`)**: setting
`rWEncB = 0` in the honest prover yields `pi.wEncB.1 = 0` and `LSB_b(pi.wEncB.2) = w`. -/
theorem honestMint_transparent_checks {b : ℕ} {S : EllipticSubgroup q r}
    (rm : RecoverableMap S b) (skOwner : ZMod r) (pkB pkD : SubgroupPoint S)
    (w : ℕ) (hw : w < 2 ^ b) (kOld : ZMod r) (rand : EncryptionRandomness r)
    (hr0 : rand.rWEncB = 0) :
    let VOld := enc S (publicKey S skOwner) (mapHomomorphic S (w : ZMod r)) kOld
    let pi := honestTransferPublicInputs rm skOwner pkB pkD VOld w w hw le_rfl rand
    let wit := honestTransferPrivateInputs rm skOwner w w hw le_rfl rand
    TransferCircuitSatisfies S b pi wit ∧ pi.wEncB.1 = 0 ∧ lsb b pi.wEncB.2.val = w := by
  intro VOld pi wit
  refine ⟨honestTransfer_satisfies rm skOwner pkB pkD VOld w w hw le_rfl
    (dec_enc S skOwner kOld (mapHomomorphic S (w : ZMod r))) rand, ?_, ?_⟩
  · simp only [pi, honestTransferPublicInputs, hr0, enc_zero_rand]
  · simp only [pi, honestTransferPublicInputs, hr0, enc_zero_rand, RecoverableMap.lsb_apply]

/-- **Force-transfer transparent zero-remainder completeness (`main.tex:491-498`)**: setting
`w = vOld` and `rVEncDNew = 0` yields `pi.vEncDNew.1 = 0` and `LSB_b(pi.vEncDNew.2) = 0`. -/
theorem honestForceTransfer_transparent_checks {b : ℕ} {S : EllipticSubgroup q r}
    (rm : RecoverableMap S b) (skD : ZMod r) (pkB : SubgroupPoint S)
    (VEncDOld : Ciphertext S) (vOld : ℕ) (hvOld : vOld < 2 ^ b)
    (hdec : dec S skD VEncDOld = mapHomomorphic S (vOld : ZMod r))
    (rand : EncryptionRandomness r) (hr0 : rand.rVEncDNew = 0) :
    let pi := honestTransferPublicInputs rm skD pkB (publicKey S skD) VEncDOld vOld vOld
      hvOld le_rfl rand
    let wit := honestTransferPrivateInputs rm skD vOld vOld hvOld le_rfl rand
    TransferCircuitSatisfies S b pi wit ∧ pi.vEncDNew.1 = 0 ∧ lsb b pi.vEncDNew.2.val = 0 := by
  intro pi wit
  refine ⟨honestTransfer_satisfies rm skD pkB (publicKey S skD) VEncDOld vOld vOld hvOld le_rfl
    hdec rand, ?_, ?_⟩
  · simp only [pi, honestTransferPublicInputs, hr0, enc_zero_rand]
  · simp only [pi, honestTransferPublicInputs, hr0, enc_zero_rand, RecoverableMap.lsb_apply,
      Nat.sub_self]

end HonestProver

end Papers.arxiv_2511_17842
