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

public import Papers.arxiv_2511_17842.Protocol
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Hault Protocol Extensions and Multi-Step Trace Invariants

Formalizes Section 3.6 (Minting New Notes, `main.tex:467-485`), Section 3.7 (Force Transfers,
`main.tex:487-498`), Section 5 (Deposits and Withdrawals, `main.tex:538-547`), and the unified
multi-step operational semantics of Xavier Salleras, *Homomorphic Encryption-based Vaults for
Anonymous Balances on VM-enabled Blockchains* (`arXiv:2511.17842`).

## Main definitions

* Guards and deterministic transitions for `mint`, `forceTransfer`, `deposit`, and `withdraw`.
* `Papers.arxiv_2511_17842.VaultAction`, `VaultStep`, `VaultTrace`: multi-step operational
  semantics across all seven Hault smart-contract methods.

## Main results

* `Papers.arxiv_2511_17842.mint_preserves_valid`, `mint_completeness`: soundness and
  completeness of transparent minting.
* `Papers.arxiv_2511_17842.forceTransfer_preserves_valid`, `forceTransfer_completeness`:
  auditor full-sweep force transfer soundness and completeness.
* `Papers.arxiv_2511_17842.deposit_preserves_valid`, `deposit_completeness`,
  `withdraw_preserves_valid`, `withdraw_completeness`: native-asset deposit/withdrawal soundness,
  completeness, and collateral backing conservation.
* `Papers.arxiv_2511_17842.trace_preserves_valid`, `trace_supply_conservation`,
  `trace_native_backed`: inductive invariance across arbitrary finite protocol traces.
-/

public section

namespace Papers.arxiv_2511_17842

variable {q r : ℕ} [Fact q.Prime] [Fact r.Prime]
variable {S : EllipticSubgroup q r} {Addr : Type*} [DecidableEq Addr]

omit [DecidableEq Addr] in
private lemma valid_of_same_allowlist {b : ℕ} {keys : Addr → ZMod r} {skD : ZMod r}
    {st st' : VaultState S Addr} (hval : st.Valid b keys skD)
    (haudPK : st'.auditorPK = st.auditorPK) (hreg : st'.registered = st.registered)
    (hall : st'.allowlist = st.allowlist)
    (hunreg : ∀ u, u ∉ st'.registered → st'.notes u = [] ∧ st'.auditNotes u = [])
    (hnotes : ∀ u, AllNotesValid S b (keys u) (st'.notes u))
    (haudit : ∀ u, AllNotesValid S b skD (st'.auditNotes u))
    (hauditEq : ∀ u, st'.auditBalance b skD u = st'.userBalance b keys u)
    (hsupEq : st'.totalUserBalance b keys = st'.totalSupply)
    (hsupLt : st'.totalSupply < r) :
    st'.Valid b keys skD where
  auditorPK_eq := haudPK.trans hval.auditorPK_eq
  mem_registered_iff := fun u ↦ by rw [hreg, hall]; exact hval.mem_registered_iff u
  allowlist_key_eq := fun u e he ↦ by rw [hall] at he; exact hval.allowlist_key_eq u e he
  unregistered_empty := hunreg
  notes_valid := hnotes
  auditNotes_valid := haudit
  audit_eq_user := hauditEq
  supply_eq := hsupEq
  supply_lt := hsupLt

/-! ### Section 3.6: Minting New Notes (`main.tex:467-485`) -/

/-- On-chain verification guard for minting new notes (`main.tex:474-480`). -/
structure MintGuard {Proof : Type*} (V : ZKVerifier S Proof)
    (st : VaultState S Addr) (caller recipient : Addr)
    (pi : PublicInputs S) (pf : Proof) : Prop where
  /-- Caller must be the contract owner (`main.tex:476`). -/
  caller_owner : caller = st.owner
  /-- Contract owner's Hault address matches `pi.pkA` (`main.tex:476`). -/
  owner_key : st.HasKey st.owner pi.pkA
  /-- Recipient is allowlisted and enabled with Hault address `pi.pkB` (`main.tex:477`). -/
  recipient_allowed : st.IsAllowed recipient pi.pkB
  /-- Auditor public key matches contract auditor (`main.tex:478`). -/
  auditor_eq : pi.pkD = st.auditorPK
  /-- Transparent encryption check: `pi.wEncB.1 = 0` (`main.tex:479`). -/
  transparent : pi.wEncB.1 = 0
  /-- Zero-knowledge proof `pf` verifies for `pi` (`main.tex:480`). -/
  proof_valid : V.verify pi pf

/-- Deterministic state update for minting (`main.tex:481-483`). -/
def mintNext (b : ℕ) (st : VaultState S Addr) (recipient : Addr)
    (pi : PublicInputs S) : VaultState S Addr :=
  { st with
    notes := Function.update st.notes recipient (st.notes recipient ++ [pi.recipientNote])
    auditNotes :=
      Function.update st.auditNotes recipient (st.auditNotes recipient ++ [pi.recipientAuditNote])
    totalSupply := st.totalSupply + lsb b pi.wEncB.2.val }

/-- **Minting Soundness & Supply Accounting (`main.tex:467-485`)**: under ZK soundness and the
supply cap `st.totalSupply + w < r`, any accepted mint appends a valid note of the exact publicly
revealed amount `w = LSB_b(pi.wEncB.2)` to recipient's state and auditable state, increasing
`totalSupply` by `w`. -/
theorem mint_preserves_valid {Proof : Type*} {V : ZKVerifier S Proof} {b : ℕ}
    {keys : Addr → ZMod r} {skD : ZMod r} {st : VaultState S Addr}
    (hsound : V.IsSound b) (hval : st.Valid b keys skD)
    {caller recipient : Addr} {pi : PublicInputs S} {pf : Proof}
    (hguard : MintGuard V st caller recipient pi pf)
    (hcap : st.totalSupply + lsb b pi.wEncB.2.val < r) :
    let st' := mintNext b st recipient pi
    let w := lsb b pi.wEncB.2.val
    st'.Valid b keys skD ∧
    st'.totalSupply = st.totalSupply + w ∧
    st'.userBalance b keys recipient = st.userBalance b keys recipient + w ∧
    (∀ u, u ≠ recipient → st'.userBalance b keys u = st.userBalance b keys u) := by
  intro st' w
  rcases hsound.extract hguard.proof_valid with ⟨wit, hwit⟩
  rcases hval.registered_and_key_of_hasKey hguard.recipient_allowed.hasKey with ⟨hregB, hpkB⟩
  have hpkD : pi.pkD = publicKey S skD := hguard.auditor_eq.trans hval.auditorPK_eq
  have hw_eq : w = TransferCircuitSatisfies.transferAmount wit b :=
    hwit.mint_transparent_amount_eq hguard.transparent
  have hnoteB : pi.recipientNote.IsConsistent S b (keys recipient) w := by
    rw [hw_eq]; exact hwit.recipientNote_isConsistent hpkB
  have hauditB : pi.recipientAuditNote.IsConsistent S b skD w := by
    rw [hw_eq]; exact hwit.recipientAuditNote_isConsistent hpkD
  have hbalB : st'.userBalance b keys recipient = st.userBalance b keys recipient + w := by
    rw [VaultState.userBalance_eq, VaultState.userBalance_eq]
    simp only [st', mintNext, Function.update_self, aggregatePlaintext_append,
      aggregatePlaintext_singleton, hnoteB.plaintextValue_eq]
  have hbalOther : ∀ u, u ≠ recipient → st'.userBalance b keys u = st.userBalance b keys u := by
    intro u hu
    rw [VaultState.userBalance_eq, VaultState.userBalance_eq]
    simp only [st', mintNext, Function.update_of_ne hu]
  have hvalid' : st'.Valid b keys skD :=
    valid_of_same_allowlist hval rfl rfl rfl
      (fun u hnot ↦ by
        have hu : u ≠ recipient := fun h ↦ hnot (h ▸ hregB)
        simp only [st', mintNext, Function.update_of_ne hu]
        exact hval.unregistered_empty u hnot)
      (fun u ↦ by
        by_cases hu : u = recipient
        · rw [hu]
          simp only [st', mintNext, Function.update_self, allNotesValid_append_iff,
            allNotesValid_singleton_iff]
          exact ⟨hval.notes_valid recipient, hnoteB.isValid⟩
        · simp only [st', mintNext, Function.update_of_ne hu]
          exact hval.notes_valid u)
      (fun u ↦ by
        by_cases hu : u = recipient
        · rw [hu]
          simp only [st', mintNext, Function.update_self, allNotesValid_append_iff,
            allNotesValid_singleton_iff]
          exact ⟨hval.auditNotes_valid recipient, hauditB.isValid⟩
        · simp only [st', mintNext, Function.update_of_ne hu]
          exact hval.auditNotes_valid u)
      (fun u ↦ by
        by_cases hu : u = recipient
        · rw [hu, hbalB, VaultState.auditBalance_eq]
          simp only [st', mintNext, Function.update_self, aggregatePlaintext_append,
            aggregatePlaintext_singleton, hauditB.plaintextValue_eq]
          rw [← VaultState.auditBalance_eq]
          exact congrArg (· + w) (hval.audit_eq_user recipient)
        · rw [hbalOther u hu, VaultState.auditBalance_eq]
          simp only [st', mintNext, Function.update_of_ne hu]
          rw [← VaultState.auditBalance_eq]
          exact hval.audit_eq_user u)
      (by
        rw [VaultState.totalUserBalance_eq]
        change ∑ u ∈ st.registered, st'.userBalance b keys u = st.totalSupply + w
        rw [← Finset.add_sum_erase _ _ hregB, hbalB]
        have hrest : ∑ u ∈ st.registered.erase recipient, st'.userBalance b keys u =
            ∑ u ∈ st.registered.erase recipient, st.userBalance b keys u := by
          apply Finset.sum_congr rfl
          intro u hu
          exact hbalOther u (Finset.mem_erase.mp hu).1
        rw [hrest, ← hval.supply_eq, VaultState.totalUserBalance_eq,
          ← Finset.add_sum_erase _ _ hregB]
        omega)
      hcap
  exact ⟨hvalid', rfl, hbalB, hbalOther⟩

omit [DecidableEq Addr] in
/-- **Minting Completeness (`main.tex:469-484`)**: an honest contract owner minting `w < 2^b`
with `rWEncB = 0` passes `MintGuard` and reveals the exact minted amount `w`. -/
theorem mint_completeness {Proof : Type*} {V : ZKVerifier S Proof}
    {prove : PublicInputs S → PrivateInputs S → Proof} {b : ℕ}
    {keys : Addr → ZMod r} {st : VaultState S Addr}
    (hcomp : V.IsComplete b prove) (rm : RecoverableMap S b)
    {recipient : Addr} {pkB : SubgroupPoint S}
    (howner : st.HasKey st.owner (publicKey S (keys st.owner)))
    (hB : st.IsAllowed recipient pkB)
    {w : ℕ} (hw : w < 2 ^ b) (kOld : ZMod r) (rand : EncryptionRandomness r)
    (hr0 : rand.rWEncB = 0) :
    let VOld := enc S (publicKey S (keys st.owner)) (mapHomomorphic S (w : ZMod r)) kOld
    let pi := honestTransferPublicInputs rm (keys st.owner) pkB st.auditorPK VOld w w hw le_rfl
      rand
    let wit := honestTransferPrivateInputs rm (keys st.owner) w w hw le_rfl rand
    MintGuard V st st.owner recipient pi (prove pi wit) ∧ lsb b pi.wEncB.2.val = w := by
  intro VOld pi wit
  have hmint := honestMint_transparent_checks rm (keys st.owner) pkB st.auditorPK w hw kOld rand hr0
  exact ⟨{ caller_owner := rfl
           owner_key := by simpa only [pi, honestTransferPublicInputs_pkA] using howner
           recipient_allowed := by simpa only [pi, honestTransferPublicInputs_pkB] using hB
           auditor_eq := honestTransferPublicInputs_pkD ..
           transparent := hmint.2.1
           proof_valid := hcomp.verify_prove hmint.1 }, hmint.2.2⟩

/-! ### Section 3.7: Force Transfers (`main.tex:487-498`) -/

/-- On-chain verification guard for an auditor force transfer (`main.tex:491-498`). -/
structure ForceTransferGuard {Proof : Type*} (V : ZKVerifier S Proof) (b : ℕ)
    (st : VaultState S Addr) (caller target recipient : Addr)
    (pi : PublicInputs S) (pf : Proof) : Prop where
  /-- Caller must be the designated auditor (`main.tex:489,492`). -/
  caller_auditor : caller = st.auditor
  /-- Target user is registered in the vault. -/
  target_registered : target ∈ st.registered
  /-- Circuit sender public key is the auditor's key `pk_D` (`main.tex:492`). -/
  sender_auditorPK : pi.pkA = st.auditorPK
  /-- Circuit auditor public key matches `pk_D`. -/
  auditor_eq : pi.pkD = st.auditorPK
  /-- Recipient is allowlisted and enabled with Hault address `pi.pkB`. -/
  recipient_allowed : st.IsAllowed recipient pi.pkB
  /-- `pi.VEncAOld` equals the homomorphic sum of target's auditable notes (`main.tex:493`). -/
  old_audit_balance_eq : pi.VEncAOld = aggregateHomomorphic S (st.auditNotes target)
  /-- Transparent zero-remainder check `v_enc_D^new.C_1 = 0` (`main.tex:497`). -/
  zero_rem_C1 : pi.vEncDNew.1 = 0
  /-- Transparent zero-remainder check `LSB_b(v_enc_D^new.C_2) = 0` (`main.tex:497`). -/
  zero_rem_lsb : lsb b pi.vEncDNew.2.val = 0
  /-- Zero-knowledge proof `pf` verifies for `pi`. -/
  proof_valid : V.verify pi pf

/-- Deterministic state update for force transfers (`main.tex:494`): clear all notes and auditable
notes of `target`, then append the transferred note to `recipient`'s state and auditable state. -/
def forceTransferNext (st : VaultState S Addr) (target recipient : Addr)
    (pi : PublicInputs S) : VaultState S Addr :=
  let notes₁ := Function.update st.notes target []
  let notes₂ := Function.update notes₁ recipient (notes₁ recipient ++ [pi.recipientNote])
  let audit₁ := Function.update st.auditNotes target []
  let audit₂ := Function.update audit₁ recipient (audit₁ recipient ++ [pi.recipientAuditNote])
  { st with notes := notes₂, auditNotes := audit₂ }

@[simp] theorem forceTransferNext_hasKey (st : VaultState S Addr) (target recipient u : Addr)
    (pi : PublicInputs S) (pk : SubgroupPoint S) :
    (forceTransferNext st target recipient pi).HasKey u pk ↔ st.HasKey u pk := by
  rw [VaultState.hasKey_iff, VaultState.hasKey_iff]
  rfl

@[simp] theorem forceTransferNext_owner (st : VaultState S Addr) (target recipient : Addr)
    (pi : PublicInputs S) :
    (forceTransferNext st target recipient pi).owner = st.owner := by rfl

@[simp] theorem forceTransferNext_auditor (st : VaultState S Addr) (target recipient : Addr)
    (pi : PublicInputs S) :
    (forceTransferNext st target recipient pi).auditor = st.auditor := by rfl

@[simp] theorem forceTransferNext_totalSupply (st : VaultState S Addr) (target recipient : Addr)
    (pi : PublicInputs S) :
    (forceTransferNext st target recipient pi).totalSupply = st.totalSupply := by rfl

@[simp] theorem forceTransferNext_lockedNative (st : VaultState S Addr) (target recipient : Addr)
    (pi : PublicInputs S) :
    (forceTransferNext st target recipient pi).lockedNative = st.lockedNative := by rfl

/-- **Force Transfer Soundness, Full Sweep & Supply Conservation (`main.tex:487-498`)**: under ZK
soundness and `2 ^ (b + 1) - 1 ≤ r`, any accepted force transfer moves `target`'s entire balance
to `recipient`, preserves `VaultState.Valid` and `VaultState.NativeBacked`, and keeps total supply
and auditor balances synchronized. -/
theorem forceTransfer_preserves_valid {Proof : Type*} {V : ZKVerifier S Proof} {b : ℕ}
    {keys : Addr → ZMod r} {skD : ZMod r} {st : VaultState S Addr}
    (hsound : V.IsSound b) (hr : 2 ^ (b + 1) - 1 ≤ r) (hval : st.Valid b keys skD)
    {caller target recipient : Addr} {pi : PublicInputs S} {pf : Proof}
    (hguard : ForceTransferGuard V b st caller target recipient pi pf) :
    let st' := forceTransferNext st target recipient pi
    st'.Valid b keys skD ∧
    (st.NativeBacked → st'.NativeBacked) ∧
    (target ≠ recipient →
      st'.userBalance b keys target = 0 ∧
      st'.userBalance b keys recipient =
        st.userBalance b keys recipient + st.userBalance b keys target) ∧
    (target = recipient →
      st'.userBalance b keys target = st.userBalance b keys target) ∧
    (∀ u, u ≠ target → u ≠ recipient → st'.userBalance b keys u = st.userBalance b keys u) := by
  intro st'
  rcases hsound.extract hguard.proof_valid with ⟨wit, hwit⟩
  rcases hval.registered_and_key_of_hasKey hguard.recipient_allowed.hasKey with ⟨hregB, hpkB⟩
  have hpkD : pi.pkD = publicKey S skD := hguard.auditor_eq.trans hval.auditorPK_eq
  have hpkA : pi.pkA = publicKey S skD := hguard.sender_auditorPK.trans hval.auditorPK_eq
  have hskA : wit.skA = skD := hwit.skA_eq_of_publicKey hpkA
  have hpow : 2 ^ b ≤ r := by
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ, mul_two]
    omega
  have hvOld_eq : wit.vOld = st.userBalance b keys target := by
    have hdec1 : mapHomomorphic S (wit.vOld : ZMod r) =
        mapHomomorphic S (st.userBalance b keys target : ZMod r) := by
      rw [hwit.dec_VEncAOld, hskA, hguard.old_audit_balance_eq,
        hval.dec_aggregateAuditHomomorphic target]
    exact (mapHomomorphic_natCast_eq_iff S (lt_of_lt_of_le hwit.vOld_lt hpow)
      (hval.userBalance_lt_order hguard.target_registered)).mp hdec1
  have hsweep := hwit.force_transfer_sweeps_all hr hguard.zero_rem_C1 hguard.zero_rem_lsb
  set w := TransferCircuitSatisfies.transferAmount wit b
  have hw_eq : w = st.userBalance b keys target := hsweep.2.trans hvOld_eq
  have hnoteB : pi.recipientNote.IsConsistent S b (keys recipient) w :=
    hwit.recipientNote_isConsistent hpkB
  have hauditB : pi.recipientAuditNote.IsConsistent S b skD w :=
    hwit.recipientAuditNote_isConsistent hpkD
  have hbal_other : ∀ u, u ≠ target → u ≠ recipient →
      st'.userBalance b keys u = st.userBalance b keys u := by
    intro u hua hub
    rw [VaultState.userBalance_eq, VaultState.userBalance_eq]
    simp only [st', forceTransferNext, Function.update_of_ne hub, Function.update_of_ne hua]
  have hbal_diff : target ≠ recipient →
      st'.userBalance b keys target = 0 ∧
      st'.userBalance b keys recipient = st.userBalance b keys recipient + w := by
    intro hne
    constructor
    · rw [VaultState.userBalance_eq]
      simp only [st', forceTransferNext, Function.update_of_ne hne, Function.update_self,
        aggregatePlaintext_nil]
    · rw [VaultState.userBalance_eq, VaultState.userBalance_eq]
      simp only [st', forceTransferNext, Function.update_self, Function.update_of_ne (Ne.symm hne),
        aggregatePlaintext_append, aggregatePlaintext_singleton, hnoteB.plaintextValue_eq]
  have hbal_same : target = recipient → st'.userBalance b keys target = 0 + w := by
    intro heq
    rw [VaultState.userBalance_eq]
    simp only [st', forceTransferNext, heq, Function.update_self, aggregatePlaintext_append,
      aggregatePlaintext_nil, aggregatePlaintext_singleton, hnoteB.plaintextValue_eq]
  have haudit_eq : ∀ u, st'.auditBalance b skD u = st'.userBalance b keys u := by
    intro u
    by_cases hub : u = recipient
    · by_cases hua : u = target
      · have htr : target = recipient := hua.symm.trans hub
        rw [hua, hbal_same htr, VaultState.auditBalance_eq]
        simp only [st', forceTransferNext, htr, Function.update_self, aggregatePlaintext_append,
          aggregatePlaintext_nil, aggregatePlaintext_singleton, hauditB.plaintextValue_eq]
      · have htr : target ≠ recipient := fun h ↦ hua (hub.trans h.symm)
        rw [hub, (hbal_diff htr).2, VaultState.auditBalance_eq]
        simp only [st', forceTransferNext, Function.update_self,
          Function.update_of_ne (Ne.symm htr), aggregatePlaintext_append,
          aggregatePlaintext_singleton, hauditB.plaintextValue_eq]
        rw [← VaultState.auditBalance_eq]
        exact congrArg (· + w) (hval.audit_eq_user recipient)
    · by_cases hua : u = target
      · have htr : target ≠ recipient := fun h ↦ hub (hua.trans h)
        rw [hua, (hbal_diff htr).1, VaultState.auditBalance_eq]
        simp only [st', forceTransferNext, Function.update_of_ne htr, Function.update_self,
          aggregatePlaintext_nil]
      · rw [hbal_other u hua hub, VaultState.auditBalance_eq]
        simp only [st', forceTransferNext, Function.update_of_ne hub, Function.update_of_ne hua]
        rw [← VaultState.auditBalance_eq]
        exact hval.audit_eq_user u
  have hvalid' : st'.Valid b keys skD :=
    valid_of_same_allowlist hval rfl rfl rfl
      (fun u hnot ↦ by
        have hua : u ≠ target := fun h ↦ hnot (h ▸ hguard.target_registered)
        have hub : u ≠ recipient := fun h ↦ hnot (h ▸ hregB)
        simp only [st', forceTransferNext, Function.update_of_ne hub, Function.update_of_ne hua]
        exact hval.unregistered_empty u hnot)
      (fun u ↦ by
        by_cases hub : u = recipient
        · rw [hub]
          simp only [st', forceTransferNext, Function.update_self, allNotesValid_append_iff,
            allNotesValid_singleton_iff]
          refine ⟨?_, hnoteB.isValid⟩
          by_cases htr : recipient = target
          · rw [htr, Function.update_self]
            exact allNotesValid_nil S b _
          · rw [Function.update_of_ne htr]
            exact hval.notes_valid recipient
        · simp only [st', forceTransferNext, Function.update_of_ne hub]
          by_cases hua : u = target
          · rw [hua, Function.update_self]
            exact allNotesValid_nil S b _
          · rw [Function.update_of_ne hua]
            exact hval.notes_valid u)
      (fun u ↦ by
        by_cases hub : u = recipient
        · rw [hub]
          simp only [st', forceTransferNext, Function.update_self, allNotesValid_append_iff,
            allNotesValid_singleton_iff]
          refine ⟨?_, hauditB.isValid⟩
          by_cases htr : recipient = target
          · rw [htr, Function.update_self]
            exact allNotesValid_nil S b _
          · rw [Function.update_of_ne htr]
            exact hval.auditNotes_valid recipient
        · simp only [st', forceTransferNext, Function.update_of_ne hub]
          by_cases hua : u = target
          · rw [hua, Function.update_self]
            exact allNotesValid_nil S b _
          · rw [Function.update_of_ne hua]
            exact hval.auditNotes_valid u)
      haudit_eq
      (by
        rw [VaultState.totalUserBalance_eq]
        change ∑ u ∈ st.registered, st'.userBalance b keys u = st.totalSupply
        rw [← hval.supply_eq, VaultState.totalUserBalance_eq]
        exact sum_transfer_update hguard.target_registered hregB (by omega) hbal_other hbal_diff
          hbal_same)
      hval.supply_lt
  refine ⟨hvalid', ?_, ?_, ?_, hbal_other⟩
  · intro hb
    rw [VaultState.nativeBacked_iff] at hb ⊢
    exact hb
  · intro hne
    rcases hbal_diff hne with ⟨hT, hB⟩
    exact ⟨hT, by rw [hB, hw_eq]⟩
  · intro heq
    rw [hbal_same heq, zero_add, hw_eq]

omit [DecidableEq Addr] in
/-- **Force Transfer Completeness (`main.tex:489-498`)**: an honest auditor with `skD` and
`rVEncDNew = 0` sweeps any registered user's balance (`< 2^b`) to an allowlisted recipient. -/
theorem forceTransfer_completeness {Proof : Type*} {V : ZKVerifier S Proof}
    {prove : PublicInputs S → PrivateInputs S → Proof} {b : ℕ}
    {keys : Addr → ZMod r} {skD : ZMod r} {st : VaultState S Addr}
    (hcomp : V.IsComplete b prove) (hval : st.Valid b keys skD)
    (rm : RecoverableMap S b) {target recipient : Addr} {pkB : SubgroupPoint S}
    (htarget : target ∈ st.registered) (hB : st.IsAllowed recipient pkB)
    (hvOld : st.userBalance b keys target < 2 ^ b) (rand : EncryptionRandomness r)
    (hr0 : rand.rVEncDNew = 0) :
    let VOld := aggregateHomomorphic S (st.auditNotes target)
    let v := st.userBalance b keys target
    let pi := honestTransferPublicInputs rm skD pkB (publicKey S skD) VOld v v hvOld le_rfl rand
    let wit := honestTransferPrivateInputs rm skD v v hvOld le_rfl rand
    ForceTransferGuard V b st st.auditor target recipient pi (prove pi wit) := by
  intro VOld v pi wit
  have hf := honestForceTransfer_transparent_checks rm skD pkB VOld v hvOld
    (hval.dec_aggregateAuditHomomorphic target) rand hr0
  exact
    { caller_auditor := rfl
      target_registered := htarget
      sender_auditorPK := by
        rw [honestTransferPublicInputs_pkA]
        exact hval.auditorPK_eq.symm
      auditor_eq := by
        rw [honestTransferPublicInputs_pkD]
        exact hval.auditorPK_eq.symm
      recipient_allowed := by simpa only [pi, honestTransferPublicInputs_pkB] using hB
      old_audit_balance_eq := honestTransferPublicInputs_VEncAOld ..
      zero_rem_C1 := hf.2.1
      zero_rem_lsb := hf.2.2
      proof_valid := hcomp.verify_prove hf.1 }

/-! ### Section 5: Deposits and Withdrawals (`main.tex:538-547`) -/

/-- On-chain guard for depositing native assets (`main.tex:542-543`): identical to `MintGuard`
plus payment matching `LSB_b(pi.wEncB.2)`. -/
def DepositGuard {Proof : Type*} (V : ZKVerifier S Proof) (b : ℕ)
    (st : VaultState S Addr) (caller recipient : Addr) (msgValue : ℕ)
    (pi : PublicInputs S) (pf : Proof) : Prop :=
  MintGuard V st caller recipient pi pf ∧ msgValue = lsb b pi.wEncB.2.val

omit [DecidableEq Addr] in
/-- Characterization of `DepositGuard`. -/
theorem depositGuard_iff {Proof : Type*} {V : ZKVerifier S Proof} {b : ℕ}
    {st : VaultState S Addr} {caller recipient : Addr} {msgValue : ℕ}
    {pi : PublicInputs S} {pf : Proof} :
    DepositGuard V b st caller recipient msgValue pi pf ↔
      MintGuard V st caller recipient pi pf ∧ msgValue = lsb b pi.wEncB.2.val := by rfl

omit [DecidableEq Addr] in
/-- Extract the underlying `MintGuard` from a `DepositGuard`. -/
theorem DepositGuard.mintGuard {Proof : Type*} {V : ZKVerifier S Proof} {b : ℕ}
    {st : VaultState S Addr} {caller recipient : Addr} {msgValue : ℕ}
    {pi : PublicInputs S} {pf : Proof}
    (h : DepositGuard V b st caller recipient msgValue pi pf) :
    MintGuard V st caller recipient pi pf := h.1

omit [DecidableEq Addr] in
/-- Extract the payment equality from a `DepositGuard`. -/
theorem DepositGuard.msgValue_eq {Proof : Type*} {V : ZKVerifier S Proof} {b : ℕ}
    {st : VaultState S Addr} {caller recipient : Addr} {msgValue : ℕ}
    {pi : PublicInputs S} {pf : Proof}
    (h : DepositGuard V b st caller recipient msgValue pi pf) :
    msgValue = lsb b pi.wEncB.2.val := h.2

/-- Deterministic state update for depositing native assets (`main.tex:542-543`). -/
def depositNext (b : ℕ) (st : VaultState S Addr) (recipient : Addr) (msgValue : ℕ)
    (pi : PublicInputs S) : VaultState S Addr :=
  { mintNext b st recipient pi with lockedNative := st.lockedNative + msgValue }

@[simp] theorem depositNext_isAllowed (b : ℕ) (st : VaultState S Addr) (recipient u : Addr)
    (msgValue : ℕ) (pi : PublicInputs S) (pk : SubgroupPoint S) :
    (depositNext b st recipient msgValue pi).IsAllowed u pk ↔ st.IsAllowed u pk := by
  rw [VaultState.isAllowed_iff, VaultState.isAllowed_iff]
  rfl

@[simp] theorem depositNext_hasKey (b : ℕ) (st : VaultState S Addr) (recipient u : Addr)
    (msgValue : ℕ) (pi : PublicInputs S) (pk : SubgroupPoint S) :
    (depositNext b st recipient msgValue pi).HasKey u pk ↔ st.HasKey u pk := by
  rw [VaultState.hasKey_iff, VaultState.hasKey_iff]
  rfl

@[simp] theorem depositNext_owner (b : ℕ) (st : VaultState S Addr) (recipient : Addr)
    (msgValue : ℕ) (pi : PublicInputs S) :
    (depositNext b st recipient msgValue pi).owner = st.owner := by rfl

@[simp] theorem depositNext_auditor (b : ℕ) (st : VaultState S Addr) (recipient : Addr)
    (msgValue : ℕ) (pi : PublicInputs S) :
    (depositNext b st recipient msgValue pi).auditor = st.auditor := by rfl

@[simp] theorem depositNext_userBalance (b : ℕ) (st : VaultState S Addr) (recipient u : Addr)
    (msgValue : ℕ) (pi : PublicInputs S) (keys : Addr → ZMod r) :
    (depositNext b st recipient msgValue pi).userBalance b keys u =
      (mintNext b st recipient pi).userBalance b keys u := by
  rw [VaultState.userBalance_eq, VaultState.userBalance_eq]
  rfl

/-- **Deposit Soundness & Backing Conservation (`main.tex:542-543`)**: preserves `Valid` and
`NativeBacked`, increasing both `totalSupply` and `lockedNative` by `msgValue`. -/
theorem deposit_preserves_valid {Proof : Type*} {V : ZKVerifier S Proof} {b : ℕ}
    {keys : Addr → ZMod r} {skD : ZMod r} {st : VaultState S Addr}
    (hsound : V.IsSound b) (hval : st.Valid b keys skD)
    {caller recipient : Addr} {msgValue : ℕ} {pi : PublicInputs S} {pf : Proof}
    (hguard : DepositGuard V b st caller recipient msgValue pi pf)
    (hcap : st.totalSupply + msgValue < r) :
    let st' := depositNext b st recipient msgValue pi
    st'.Valid b keys skD ∧
    (st.NativeBacked → st'.NativeBacked) ∧
    st'.totalSupply = st.totalSupply + msgValue ∧
    st'.lockedNative = st.lockedNative + msgValue := by
  intro st'
  have hcap' : st.totalSupply + lsb b pi.wEncB.2.val < r := hguard.2 ▸ hcap
  have hmint := mint_preserves_valid hsound hval hguard.1 hcap'
  have hvalid' : st'.Valid b keys skD :=
    { auditorPK_eq := hmint.1.auditorPK_eq
      mem_registered_iff := hmint.1.mem_registered_iff
      allowlist_key_eq := hmint.1.allowlist_key_eq
      unregistered_empty := hmint.1.unregistered_empty
      notes_valid := hmint.1.notes_valid
      auditNotes_valid := hmint.1.auditNotes_valid
      audit_eq_user := fun u ↦ by
        rw [VaultState.auditBalance_eq, VaultState.userBalance_eq]
        have h := hmint.1.audit_eq_user u
        rw [VaultState.auditBalance_eq, VaultState.userBalance_eq] at h
        exact h
      supply_eq := by
        rw [VaultState.totalUserBalance_eq]
        have h := hmint.1.supply_eq
        rw [VaultState.totalUserBalance_eq] at h
        change ∑ u ∈ (mintNext b st recipient pi).registered, st'.userBalance b keys u =
          (mintNext b st recipient pi).totalSupply
        simp only [st', depositNext_userBalance]
        exact h
      supply_lt := hmint.1.supply_lt }
  refine ⟨hvalid', ?_, ?_, rfl⟩
  · intro hback
    rw [VaultState.nativeBacked_iff] at hback ⊢
    change st.totalSupply + lsb b pi.wEncB.2.val = st.lockedNative + msgValue
    rw [hback, hguard.2]
  · change st.totalSupply + lsb b pi.wEncB.2.val = st.totalSupply + msgValue
    rw [hguard.2]

omit [DecidableEq Addr] in
/-- **Deposit Completeness (`main.tex:542-543`)**: honest deposit passes `DepositGuard`. -/
theorem deposit_completeness {Proof : Type*} {V : ZKVerifier S Proof}
    {prove : PublicInputs S → PrivateInputs S → Proof} {b : ℕ}
    {keys : Addr → ZMod r} {st : VaultState S Addr}
    (hcomp : V.IsComplete b prove) (rm : RecoverableMap S b)
    {recipient : Addr} {pkB : SubgroupPoint S}
    (howner : st.HasKey st.owner (publicKey S (keys st.owner)))
    (hB : st.IsAllowed recipient pkB)
    {w : ℕ} (hw : w < 2 ^ b) (kOld : ZMod r) (rand : EncryptionRandomness r)
    (hr0 : rand.rWEncB = 0) :
    let VOld := enc S (publicKey S (keys st.owner)) (mapHomomorphic S (w : ZMod r)) kOld
    let pi := honestTransferPublicInputs rm (keys st.owner) pkB st.auditorPK VOld w w hw le_rfl
      rand
    let wit := honestTransferPrivateInputs rm (keys st.owner) w w hw le_rfl rand
    DepositGuard V b st st.owner recipient w pi (prove pi wit) := by
  intro VOld pi wit
  have hm := mint_completeness hcomp rm howner hB hw kOld rand hr0
  exact ⟨hm.1, hm.2.symm⟩

/-- On-chain guard for withdrawing native assets (`main.tex:545-546`): owner verifies consistent
old balance, proves a transparent transfer of `w`, and contract holds sufficient collateral. -/
structure WithdrawGuard {Proof : Type*} (V : ZKVerifier S Proof) (b : ℕ)
    (st : VaultState S Addr) (caller : Addr) (pi : PublicInputs S) (pf : Proof) : Prop where
  /-- Caller is the contract owner (`main.tex:546`). -/
  caller_owner : caller = st.owner
  /-- Owner's Hault key matches `pi.pkA`. -/
  owner_key : st.HasKey st.owner pi.pkA
  /-- Auditor public key matches contract auditor. -/
  auditor_eq : pi.pkD = st.auditorPK
  /-- Owner's old encrypted balance matches on-chain notes (`main.tex:546`). -/
  old_balance_eq : pi.VEncAOld = aggregateHomomorphic S (st.notes st.owner)
  /-- Transparent encryption check `pi.wEncB.1 = 0`. -/
  transparent : pi.wEncB.1 = 0
  /-- Contract holds enough locked native funds to pay out the withdrawn amount. -/
  sufficient_locked : lsb b pi.wEncB.2.val ≤ st.lockedNative
  /-- Zero-knowledge proof `pf` verifies for `pi`. -/
  proof_valid : V.verify pi pf

/-- Deterministic state update for withdrawing native assets (`main.tex:545-546`). -/
def withdrawNext (b : ℕ) (st : VaultState S Addr) (pi : PublicInputs S) : VaultState S Addr :=
  { st with
    notes := Function.update st.notes st.owner [pi.senderNewNote]
    auditNotes := Function.update st.auditNotes st.owner [pi.senderAuditNewNote]
    totalSupply := st.totalSupply - lsb b pi.wEncB.2.val
    lockedNative := st.lockedNative - lsb b pi.wEncB.2.val }

theorem withdrawNext_notes_of_ne (b : ℕ) (st : VaultState S Addr) (pi : PublicInputs S)
    {u : Addr} (hne : u ≠ st.owner) :
    (withdrawNext b st pi).notes u = st.notes u := by
  simp only [withdrawNext, Function.update_of_ne hne]

/-- **Withdrawal Soundness & Backing Conservation (`main.tex:545-546`)**: under ZK soundness and
`2 ^ (b + 1) - 1 ≤ r`, any accepted withdrawal deducts the exact transparently revealed payout
`w = LSB_b(pi.wEncB.2)` from the owner's balance, `totalSupply`, and `lockedNative`, preserving
`Valid` and `NativeBacked`. -/
theorem withdraw_preserves_valid {Proof : Type*} {V : ZKVerifier S Proof} {b : ℕ}
    {keys : Addr → ZMod r} {skD : ZMod r} {st : VaultState S Addr}
    (hsound : V.IsSound b) (hr : 2 ^ (b + 1) - 1 ≤ r) (hval : st.Valid b keys skD)
    {caller : Addr} {pi : PublicInputs S} {pf : Proof}
    (hguard : WithdrawGuard V b st caller pi pf) :
    let st' := withdrawNext b st pi
    let w := lsb b pi.wEncB.2.val
    st'.Valid b keys skD ∧
    (st.NativeBacked → st'.NativeBacked) ∧
    w ≤ st.userBalance b keys st.owner ∧
    st'.userBalance b keys st.owner = st.userBalance b keys st.owner - w ∧
    st'.totalSupply = st.totalSupply - w ∧
    st'.lockedNative = st.lockedNative - w := by
  intro st' w
  rcases hsound.extract hguard.proof_valid with ⟨wit, hwit⟩
  rcases hval.registered_and_key_of_hasKey hguard.owner_key with ⟨hregO, hpkO⟩
  have hpkD : pi.pkD = publicKey S skD := hguard.auditor_eq.trans hval.auditorPK_eq
  have hskO : wit.skA = keys st.owner := hwit.skA_eq_of_publicKey hpkO
  have hpow : 2 ^ b ≤ r := by
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ, mul_two]
    omega
  have hvOld_eq : wit.vOld = st.userBalance b keys st.owner := by
    have hdec1 : mapHomomorphic S (wit.vOld : ZMod r) =
        mapHomomorphic S (st.userBalance b keys st.owner : ZMod r) := by
      rw [hwit.dec_VEncAOld, hskO, hguard.old_balance_eq, hval.dec_aggregateHomomorphic st.owner]
    exact (mapHomomorphic_natCast_eq_iff S (lt_of_lt_of_le hwit.vOld_lt hpow)
      (hval.userBalance_lt_order hregO)).mp hdec1
  have hw_eq : w = TransferCircuitSatisfies.transferAmount wit b :=
    hwit.mint_transparent_amount_eq hguard.transparent
  set vNew := TransferCircuitSatisfies.newBalance wit b
  have hbal := hwit.balance_eq hr
  have hw_le : w ≤ st.userBalance b keys st.owner := by
    rw [hw_eq, ← hvOld_eq]; exact hbal.1
  have hvNew_eq : vNew + w = st.userBalance b keys st.owner := by
    rw [hw_eq, ← hvOld_eq]; exact hbal.2
  have hnoteO : pi.senderNewNote.IsConsistent S b (keys st.owner) vNew := by
    rw [← hskO]; exact hwit.senderNewNote_isConsistent
  have hauditO : pi.senderAuditNewNote.IsConsistent S b skD vNew :=
    hwit.senderAuditNewNote_isConsistent hpkD
  have hbalO : st'.userBalance b keys st.owner = vNew := by
    rw [VaultState.userBalance_eq]
    simp only [st', withdrawNext, Function.update_self, aggregatePlaintext_singleton,
      hnoteO.plaintextValue_eq]
  have hbalOther : ∀ u, u ≠ st.owner → st'.userBalance b keys u = st.userBalance b keys u := by
    intro u hu
    rw [VaultState.userBalance_eq, VaultState.userBalance_eq]
    simp only [st', withdrawNext, Function.update_of_ne hu]
  have hvalid' : st'.Valid b keys skD :=
    valid_of_same_allowlist hval rfl rfl rfl
      (fun u hnot ↦ by
        have hu : u ≠ st.owner := fun h ↦ hnot (h ▸ hregO)
        simp only [st', withdrawNext, Function.update_of_ne hu]
        exact hval.unregistered_empty u hnot)
      (fun u ↦ by
        by_cases hu : u = st.owner
        · rw [hu]
          simp only [st', withdrawNext, Function.update_self, allNotesValid_singleton_iff]
          exact hnoteO.isValid
        · simp only [st', withdrawNext, Function.update_of_ne hu]
          exact hval.notes_valid u)
      (fun u ↦ by
        by_cases hu : u = st.owner
        · rw [hu]
          simp only [st', withdrawNext, Function.update_self, allNotesValid_singleton_iff]
          exact hauditO.isValid
        · simp only [st', withdrawNext, Function.update_of_ne hu]
          exact hval.auditNotes_valid u)
      (fun u ↦ by
        by_cases hu : u = st.owner
        · rw [hu, hbalO, VaultState.auditBalance_eq]
          simp only [st', withdrawNext, Function.update_self, aggregatePlaintext_singleton,
            hauditO.plaintextValue_eq]
        · rw [hbalOther u hu, VaultState.auditBalance_eq]
          simp only [st', withdrawNext, Function.update_of_ne hu]
          rw [← VaultState.auditBalance_eq]
          exact hval.audit_eq_user u)
      (by
        rw [VaultState.totalUserBalance_eq]
        change ∑ u ∈ st.registered, st'.userBalance b keys u = st.totalSupply - w
        rw [← Finset.add_sum_erase _ _ hregO, hbalO]
        have hrest : ∑ u ∈ st.registered.erase st.owner, st'.userBalance b keys u =
            ∑ u ∈ st.registered.erase st.owner, st.userBalance b keys u := by
          apply Finset.sum_congr rfl
          intro u hu
          exact hbalOther u (Finset.mem_erase.mp hu).1
        rw [hrest, ← hval.supply_eq, VaultState.totalUserBalance_eq,
          ← Finset.add_sum_erase _ _ hregO]
        omega)
      (lt_of_le_of_lt (Nat.sub_le st.totalSupply w) hval.supply_lt)
  refine ⟨hvalid', ?_, hw_le, ?_, rfl, rfl⟩
  · intro hback
    rw [VaultState.nativeBacked_iff] at hback ⊢
    change st.totalSupply - w = st.lockedNative - w
    rw [hback]
  · omega

omit [DecidableEq Addr] in
/-- **Withdrawal Completeness (`main.tex:545-546`)**: an honest owner with balance `vOld < 2^b`,
withdrawal amount `w ≤ vOld` (`w ≤ lockedNative`), and `rWEncB = 0` passes `WithdrawGuard`. -/
theorem withdraw_completeness {Proof : Type*} {V : ZKVerifier S Proof}
    {prove : PublicInputs S → PrivateInputs S → Proof} {b : ℕ}
    {keys : Addr → ZMod r} {skD : ZMod r} {st : VaultState S Addr}
    (hcomp : V.IsComplete b prove) (hval : st.Valid b keys skD)
    (rm : RecoverableMap S b) (pkB : SubgroupPoint S)
    (howner : st.HasKey st.owner (publicKey S (keys st.owner)))
    (hvOld : st.userBalance b keys st.owner < 2 ^ b)
    {w : ℕ} (hw : w ≤ st.userBalance b keys st.owner) (hlock : w ≤ st.lockedNative)
    (rand : EncryptionRandomness r) (hr0 : rand.rWEncB = 0) :
    let VOld := aggregateHomomorphic S (st.notes st.owner)
    let pi := honestTransferPublicInputs rm (keys st.owner) pkB st.auditorPK VOld
      (st.userBalance b keys st.owner) w hvOld hw rand
    let wit := honestTransferPrivateInputs rm (keys st.owner) (st.userBalance b keys st.owner) w
      hvOld hw rand
    WithdrawGuard V b st st.owner pi (prove pi wit) ∧ lsb b pi.wEncB.2.val = w := by
  intro VOld pi wit
  have htr1 : pi.wEncB.1 = 0 := by
    simp only [pi, honestTransferPublicInputs_wEncB, hr0, enc_zero_rand]
  have htr2 : lsb b pi.wEncB.2.val = w := by
    simp only [pi, honestTransferPublicInputs_wEncB, hr0, enc_zero_rand, RecoverableMap.lsb_apply]
  exact ⟨{ caller_owner := rfl
           owner_key := by simpa only [pi, honestTransferPublicInputs_pkA] using howner
           auditor_eq := honestTransferPublicInputs_pkD ..
           old_balance_eq := honestTransferPublicInputs_VEncAOld ..
           transparent := htr1
           sufficient_locked := htr2 ▸ hlock
           proof_valid := hcomp.verify_prove (honestTransfer_satisfies rm (keys st.owner) pkB
             st.auditorPK VOld (st.userBalance b keys st.owner) w hvOld hw
             (hval.dec_aggregateHomomorphic st.owner) rand) }, htr2⟩

/-! ### Multi-Step Operational Semantics & Trace Induction -/

/-- All seven smart-contract actions of the Hault protocol (`main.tex:267-498,538-547`). -/
inductive VaultAction (S : EllipticSubgroup q r) (Addr Proof : Type*) where
  /-- Owner adds a new user to the allowlist. -/
  | addUser (caller user : Addr) (pk : SubgroupPoint S)
  /-- Owner disables an existing allowlisted user. -/
  | removeUser (caller user : Addr)
  /-- Protocol 1 private transfer from `sender` to `recipient`. -/
  | transfer (sender recipient : Addr) (pi : PublicInputs S) (pf : Proof)
  /-- Owner mints a transparently encrypted note for `recipient`. -/
  | mint (caller recipient : Addr) (pi : PublicInputs S) (pf : Proof)
  /-- Auditor sweeps all funds from `target` to `recipient`. -/
  | forceTransfer (caller target recipient : Addr) (pi : PublicInputs S) (pf : Proof)
  /-- Owner deposits native assets and mints a matching transparent note. -/
  | deposit (caller recipient : Addr) (msgValue : ℕ) (pi : PublicInputs S) (pf : Proof)
  /-- Owner withdraws native assets from their balance. -/
  | withdraw (caller : Addr) (pi : PublicInputs S) (pf : Proof)

/-- Single-step state transition relation for a Hault contract (with supply-cap guard on
supply-increasing operations and genuine-key assumption on `addUser`). -/
inductive VaultStep {Proof : Type*} (V : ZKVerifier S Proof) (b : ℕ)
    (keys : Addr → ZMod r) :
    VaultState S Addr → VaultAction S Addr Proof → VaultState S Addr → Prop where
  | addUser {st caller user} (hg : AddUserGuard st caller user) :
      VaultStep V b keys st (.addUser caller user (publicKey S (keys user)))
        (addUserNext st user (publicKey S (keys user)))
  | removeUser {st caller user} (hg : RemoveUserGuard st caller user) :
      VaultStep V b keys st (.removeUser caller user) (removeUserNext st user)
  | transfer {st sender recipient pi pf} (hg : TransferGuard V st sender recipient pi pf) :
      VaultStep V b keys st (.transfer sender recipient pi pf)
        (transferNext st sender recipient pi)
  | mint {st caller recipient pi pf} (hg : MintGuard V st caller recipient pi pf)
      (hcap : st.totalSupply + lsb b pi.wEncB.2.val < r) :
      VaultStep V b keys st (.mint caller recipient pi pf) (mintNext b st recipient pi)
  | forceTransfer {st caller target recipient pi pf}
      (hg : ForceTransferGuard V b st caller target recipient pi pf) :
      VaultStep V b keys st (.forceTransfer caller target recipient pi pf)
        (forceTransferNext st target recipient pi)
  | deposit {st caller recipient msgValue pi pf}
      (hg : DepositGuard V b st caller recipient msgValue pi pf)
      (hcap : st.totalSupply + msgValue < r) :
      VaultStep V b keys st (.deposit caller recipient msgValue pi pf)
        (depositNext b st recipient msgValue pi)
  | withdraw {st caller pi pf} (hg : WithdrawGuard V b st caller pi pf) :
      VaultStep V b keys st (.withdraw caller pi pf) (withdrawNext b st pi)

/-- Multi-step execution trace relation for a Hault contract. -/
inductive VaultTrace {Proof : Type*} (V : ZKVerifier S Proof) (b : ℕ)
    (keys : Addr → ZMod r) :
    VaultState S Addr → List (VaultAction S Addr Proof) → VaultState S Addr → Prop where
  | nil (st : VaultState S Addr) : VaultTrace V b keys st [] st
  | cons {st₁ st₂ st₃ a acts} (hstep : VaultStep V b keys st₁ a st₂)
      (hrest : VaultTrace V b keys st₂ acts st₃) :
      VaultTrace V b keys st₁ (a :: acts) st₃

/-- Predicate identifying actions that do not unbacked-mint tokens (preserving `NativeBacked`). -/
def VaultAction.isBackedAction {Proof : Type*} : VaultAction S Addr Proof → Prop
  | .mint .. => False
  | _ => True

/-- Predicate identifying supply-preserving actions (`addUser`, `removeUser`, `transfer`,
`forceTransfer`). -/
def VaultAction.isSupplyPreserving {Proof : Type*} : VaultAction S Addr Proof → Prop
  | .addUser .. => True
  | .removeUser .. => True
  | .transfer .. => True
  | .forceTransfer .. => True
  | _ => False

/-- Single-step preservation of `VaultState.Valid`. -/
theorem step_preserves_valid {Proof : Type*} {V : ZKVerifier S Proof} {b : ℕ}
    {keys : Addr → ZMod r} {skD : ZMod r}
    (hsound : V.IsSound b) (hr : 2 ^ (b + 1) - 1 ≤ r)
    {st st' : VaultState S Addr} {act : VaultAction S Addr Proof}
    (hval : st.Valid b keys skD) (hstep : VaultStep V b keys st act st') :
    st'.Valid b keys skD := by
  cases hstep with
  | addUser hg => exact (addUser_preserves_valid hval hg).1
  | removeUser hg => exact (removeUser_preserves_valid hval hg).1
  | transfer hg => exact (transfer_preserves_valid hsound hr hval hg).1
  | mint hg hcap => exact (mint_preserves_valid hsound hval hg hcap).1
  | forceTransfer hg => exact (forceTransfer_preserves_valid hsound hr hval hg).1
  | deposit hg hcap => exact (deposit_preserves_valid hsound hval hg hcap).1
  | withdraw hg => exact (withdraw_preserves_valid hsound hr hval hg).1

/-- **Trace Invariance Theorem**: every finite sequence of Hault protocol operations preserves
`VaultState.Valid` (note consistency, auditor balance synchronization, and total supply
accounting). -/
theorem trace_preserves_valid {Proof : Type*} {V : ZKVerifier S Proof} {b : ℕ}
    {keys : Addr → ZMod r} {skD : ZMod r}
    (hsound : V.IsSound b) (hr : 2 ^ (b + 1) - 1 ≤ r)
    {st st' : VaultState S Addr} {acts : List (VaultAction S Addr Proof)}
    (hval : st.Valid b keys skD) (htrace : VaultTrace V b keys st acts st') :
    st'.Valid b keys skD := by
  induction htrace with
  | nil _ => exact hval
  | cons hstep _ ih => exact ih (step_preserves_valid hsound hr hval hstep)

/-- **Trace Supply Conservation (No-Inflation)**: any trace consisting solely of
`addUser`, `removeUser`, `transfer`, and `forceTransfer` strictly preserves `totalSupply` and
`totalUserBalance`. -/
theorem trace_supply_conservation {Proof : Type*} {V : ZKVerifier S Proof} {b : ℕ}
    {keys : Addr → ZMod r} {skD : ZMod r}
    (hsound : V.IsSound b) (hr : 2 ^ (b + 1) - 1 ≤ r)
    {st st' : VaultState S Addr} {acts : List (VaultAction S Addr Proof)}
    (hval : st.Valid b keys skD) (htrace : VaultTrace V b keys st acts st')
    (hpres : ∀ a ∈ acts, a.isSupplyPreserving) :
    st'.totalSupply = st.totalSupply ∧
      st'.totalUserBalance b keys = st.totalUserBalance b keys := by
  induction htrace with
  | nil _ => exact ⟨rfl, rfl⟩
  | @cons st₁ st₂ st₃ a acts hstep hrest ih =>
    have ha : a.isSupplyPreserving := hpres a List.mem_cons_self
    have hval₂ : st₂.Valid b keys skD := step_preserves_valid hsound hr hval hstep
    have hsup : st₂.totalSupply = st₁.totalSupply := by
      cases hstep with
      | addUser _ => exact addUserNext_totalSupply ..
      | removeUser _ => exact removeUserNext_totalSupply ..
      | transfer _ => exact transferNext_totalSupply ..
      | forceTransfer _ => rfl
      | mint _ _ => exact False.elim ha
      | deposit _ _ => exact False.elim ha
      | withdraw _ => exact False.elim ha
    have hih := ih hval₂ (fun x hx ↦ hpres x (List.mem_cons_of_mem a hx))
    have hval₃ : st₃.Valid b keys skD := trace_preserves_valid hsound hr hval₂ hrest
    exact ⟨hih.1.trans hsup, by rw [hval₃.supply_eq, hval.supply_eq, hih.1, hsup]⟩

/-- **Trace Native-Backing Conservation**: any trace without unbacked `mint` operations preserves
`VaultState.NativeBacked` (`totalSupply = lockedNative`). -/
theorem trace_native_backed {Proof : Type*} {V : ZKVerifier S Proof} {b : ℕ}
    {keys : Addr → ZMod r} {skD : ZMod r}
    (hsound : V.IsSound b) (hr : 2 ^ (b + 1) - 1 ≤ r)
    {st st' : VaultState S Addr} {acts : List (VaultAction S Addr Proof)}
    (hval : st.Valid b keys skD) (hback : st.NativeBacked)
    (htrace : VaultTrace V b keys st acts st')
    (hbacked : ∀ a ∈ acts, a.isBackedAction) :
    st'.NativeBacked := by
  induction htrace with
  | nil _ => exact hback
  | @cons st₁ st₂ st₃ a acts hstep _ ih =>
    have ha : a.isBackedAction := hbacked a List.mem_cons_self
    have hval₂ : st₂.Valid b keys skD := step_preserves_valid hsound hr hval hstep
    have hback₂ : st₂.NativeBacked := by
      cases hstep with
      | addUser hg => exact (addUser_preserves_valid hval hg).2 hback
      | removeUser hg => exact (removeUser_preserves_valid hval hg).2 hback
      | transfer hg => exact (transfer_preserves_valid hsound hr hval hg).2.1 hback
      | mint _ _ => exact False.elim ha
      | forceTransfer hg => exact (forceTransfer_preserves_valid hsound hr hval hg).2.1 hback
      | deposit hg hcap => exact (deposit_preserves_valid hsound hval hg hcap).2.1 hback
      | withdraw hg => exact (withdraw_preserves_valid hsound hr hval hg).2.1 hback
    exact ih hval₂ hback₂ (fun x hx ↦ hbacked x (List.mem_cons_of_mem a hx))

end Papers.arxiv_2511_17842
