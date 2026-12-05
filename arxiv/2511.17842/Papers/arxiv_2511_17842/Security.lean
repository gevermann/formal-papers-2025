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

public import CslibFrontier.Crypto.Computational.ElGamal.ProbComp
public import Papers.arxiv_2511_17842.Extensions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Security Properties of the Hault Protocol

Formalizes Section 4 ("Security Discussion", `main.tex:501-536`) of Xavier Salleras, *Homomorphic
Encryption-based Vaults for Anonymous Balances on VM-enabled Blockchains* (`arXiv:2511.17842`),
leveraging `CslibFrontier.Crypto.Computational.ElGamal` for computational IND-CPA confidentiality
and discrete-logarithm security under DDH.

## Main definitions

* `Papers.arxiv_2511_17842.haultHomomorphicEncode`: polynomial-time word-level encoding of
  `MapHomomorphic(v) = v • G` in a `Cslib.Crypto.PrimeOrderGroupFamily`.

## Main results

* **Completeness (`main.tex:513-514`)**: `security_completeness_transfer`.
* **Soundness (`main.tex:516-524`)**: `security_soundness_unallowed_rejected`,
  `security_soundness_authorization`, `security_soundness_no_inflation`.
* **Balance integrity (`main.tex:525-526`)**: `security_balance_integrity`.
* **Double-spending resistance (`main.tex:528-529`)**: `security_double_spend_replay_rejected`,
  `security_no_double_spend_cumulative`.
* **Zero-knowledge, IND-CPA confidentiality & readability (`main.tex:531-532`)**:
  `security_readability`, `security_homomorphic_indcpa_of_ddh`,
  `security_homomorphic_indcpaOn_of_ddh`, `security_recoverable_indcpa_of_ddh`,
  `security_dlog_of_ddh`.
* **Non-malleability (`main.tex:534-535`)**: `security_non_malleability_WEncB`,
  `security_non_malleability_VEncANew`, `security_non_malleability_WEncD`,
  `security_non_malleability_replay`.
-/

public section

namespace Papers.arxiv_2511_17842

/-! ### Protocol-Level Security Guarantees (`main.tex:513-535`) -/

section ProtocolSecurity

variable {q r : ℕ} [Fact q.Prime] [Fact r.Prime]
variable {S : EllipticSubgroup q r} {Addr Proof : Type*}

/-- **Completeness (`main.tex:513-514`)**: an honest allowlisted user running Protocol 1 with
valid state and `w ≤ userBalance sender < 2^b` always produces a transaction accepted by the
smart contract (`TransferGuard`). -/
theorem security_completeness_transfer {V : ZKVerifier S Proof}
    {prove : PublicInputs S → PrivateInputs S → Proof} {b : ℕ}
    {keys : Addr → ZMod r} {skD : ZMod r} {st : VaultState S Addr}
    (hcomp : V.IsComplete b prove) (hval : st.Valid b keys skD)
    (rm : RecoverableMap S b) {sender recipient : Addr} {pkB : SubgroupPoint S}
    (hA : st.IsAllowed sender (publicKey S (keys sender)))
    (hB : st.IsAllowed recipient pkB)
    (hvOld : st.userBalance b keys sender < 2 ^ b)
    {w : ℕ} (hw : w ≤ st.userBalance b keys sender) (rand : EncryptionRandomness r) :
    let VOld := aggregateHomomorphic S (st.notes sender)
    let pi := honestTransferPublicInputs rm (keys sender) pkB st.auditorPK VOld
      (st.userBalance b keys sender) w hvOld hw rand
    let wit := honestTransferPrivateInputs rm (keys sender) (st.userBalance b keys sender) w
      hvOld hw rand
    TransferGuard V st sender recipient pi (prove pi wit) :=
  transfer_completeness hcomp hval rm hA hB hvOld hw rand

/-- **Soundness — Allowlist Enforcement (`main.tex:507,519`)**: a caller who is not currently
enabled on the allowlist cannot pass `TransferGuard`. -/
theorem security_soundness_unallowed_rejected {V : ZKVerifier S Proof}
    {st : VaultState S Addr} {sender recipient : Addr}
    {pi : PublicInputs S} {pf : Proof}
    (hnot : ∀ pk, ¬ st.IsAllowed sender pk) :
    ¬ TransferGuard V st sender recipient pi pf := by
  intro hg
  exact hnot pi.pkA hg.sender_allowed

/-- **Soundness — Secret-Key Authorization (`main.tex:517-521`)**: any accepted transfer under a
sound ZK verifier guarantees that the witness contains the sender's unique discrete logarithm
`keys sender`. -/
theorem security_soundness_authorization {V : ZKVerifier S Proof} {b : ℕ}
    {keys : Addr → ZMod r} {skD : ZMod r} {st : VaultState S Addr}
    (hsound : V.IsSound b) (hval : st.Valid b keys skD)
    {sender recipient : Addr} {pi : PublicInputs S} {pf : Proof}
    (hguard : TransferGuard V st sender recipient pi pf) :
    ∃ wit : PrivateInputs S,
      TransferCircuitSatisfies S b pi wit ∧ wit.skA = keys sender := by
  rcases hsound.extract hguard.proof_valid with ⟨wit, hwit⟩
  have hpkA := (hval.registered_and_key_of_hasKey hguard.sender_allowed.hasKey).2
  exact ⟨wit, hwit, hwit.skA_eq_of_publicKey hpkA⟩

/-- **Soundness — No Inflation (`main.tex:523`)**: across any finite sequence of allowlist
updates, transfers, and force transfers, no money can be created out of thin air: total decrypted
user balances remain strictly invariant. -/
theorem security_soundness_no_inflation [DecidableEq Addr] {V : ZKVerifier S Proof} {b : ℕ}
    {keys : Addr → ZMod r} {skD : ZMod r}
    (hsound : V.IsSound b) (hr : 2 ^ (b + 1) - 1 ≤ r)
    {st st' : VaultState S Addr} {acts : List (VaultAction S Addr Proof)}
    (hval : st.Valid b keys skD) (htrace : VaultTrace V b keys st acts st')
    (hpres : ∀ a ∈ acts, a.isSupplyPreserving) :
    st'.totalUserBalance b keys = st.totalUserBalance b keys :=
  (trace_supply_conservation hsound hr hval htrace hpres).2

/-- **Balance Integrity (`main.tex:525-526`)**: under ZK soundness and `2 ^ (b + 1) - 1 ≤ r`, any
accepted transfer updates sender and recipient balances by an exact `w ∈ [0, 2^b)` with
`w ≤ userBalance sender`, keeping the updated sender balance in `[0, 2^b)` and keeping auditor
balances equal to user balances across all accounts. -/
theorem security_balance_integrity [DecidableEq Addr] {V : ZKVerifier S Proof} {b : ℕ}
    {keys : Addr → ZMod r} {skD : ZMod r} {st : VaultState S Addr}
    (hsound : V.IsSound b) (hr : 2 ^ (b + 1) - 1 ≤ r) (hval : st.Valid b keys skD)
    {sender recipient : Addr} {pi : PublicInputs S} {pf : Proof}
    (hguard : TransferGuard V st sender recipient pi pf) :
    let st' := transferNext st sender recipient pi
    (∀ u, st'.auditBalance b skD u = st'.userBalance b keys u) ∧
    ∃ w : ℕ, w < 2 ^ b ∧ w ≤ st.userBalance b keys sender ∧
      (sender ≠ recipient →
        st'.userBalance b keys sender = st.userBalance b keys sender - w ∧
        st'.userBalance b keys sender < 2 ^ b ∧
        st'.userBalance b keys recipient = st.userBalance b keys recipient + w) ∧
      (sender = recipient →
        st'.userBalance b keys sender = st.userBalance b keys sender) := by
  intro st'
  have htr := transfer_preserves_valid hsound hr hval hguard
  rcases htr.2.2 with ⟨w, hw_lt, hw_le, hdiff, hsame, _⟩
  refine ⟨htr.1.audit_eq_user, w, hw_lt, hw_le, ?_, hsame⟩
  intro hne
  rcases hdiff hne with ⟨hA, hB⟩
  refine ⟨hA, ?_, hB⟩
  rw [VaultState.userBalance_eq, transferNext_notes_sender_of_ne st pi hne,
    aggregatePlaintext_singleton]
  exact Note.plaintextValue_lt S b (keys sender) pi.senderNewNote

/-- **Double-Spending & Replay Resistance (`main.tex:528-529,534-535`)**: after a valid transfer
from `sender` to `recipient` (`sender ≠ recipient`) witnessed by `wit` with either positive amount
`w ≠ 0` or nonzero randomness `wit.rand.rWHomA ≠ 0`, replaying `(pi, pf)` against the post-transfer
state `st'` is strictly rejected by `TransferGuard`. -/
theorem security_double_spend_replay_rejected [DecidableEq Addr] {V : ZKVerifier S Proof} {b : ℕ}
    {st : VaultState S Addr} {sender recipient : Addr}
    {pi : PublicInputs S} {pf : Proof} {wit : PrivateInputs S}
    (hr : 2 ^ (b + 1) - 1 ≤ r) (hne : sender ≠ recipient)
    (hwit : TransferCircuitSatisfies S b pi wit)
    (hnt : TransferCircuitSatisfies.transferAmount wit b ≠ 0 ∨ wit.rand.rWHomA ≠ 0) :
    ¬ TransferGuard V (transferNext st sender recipient pi) sender recipient pi pf := by
  intro hreplay
  have hold : pi.VEncAOld = pi.VEncANew := by
    have h1 := hreplay.old_balance_eq
    rw [transferNext_notes_sender_of_ne st pi hne, aggregateHomomorphic_singleton,
      PublicInputs.senderNewNote_VEnc] at h1
    exact h1
  have hzero :
      enc S pi.pkA (mapHomomorphic S (lsb b wit.wRec.val : ZMod r)) wit.rand.rWHomA = 0 := by
    have hsub := hwit.VEncANew_eq
    rw [← hold] at hsub
    exact sub_eq_self.mp hsub.symm
  have hr0 : wit.rand.rWHomA = 0 :=
    (enc_fst_eq_zero_iff S pi.pkA _ wit.rand.rWHomA).mp (by rw [hzero]; rfl)
  have hw_hom0 : mapHomomorphic S (lsb b wit.wRec.val : ZMod r) = 0 := by
    have hsnd := congrArg Prod.snd hzero
    rw [hr0, enc_zero_rand] at hsnd
    exact hsnd
  have hpow : 2 ^ b ≤ r := by
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ, mul_two]
    omega
  have hw0 : TransferCircuitSatisfies.transferAmount wit b = 0 := by
    rw [TransferCircuitSatisfies.transferAmount_eq]
    have hwlt : lsb b wit.wRec.val < r := lt_of_lt_of_le (lsb_lt b wit.wRec.val) hpow
    have hrpos : 0 < r := (Fact.out : r.Prime).pos
    exact (mapHomomorphic_natCast_eq_iff S hwlt hrpos).mp (by
      rw [Nat.cast_zero, map_zero]
      exact hw_hom0)
  rcases hnt with h | h
  · exact h hw0
  · exact h hr0

/-- **Boundary sharpness for replay**: when a transfer moves `w = 0` with zero randomness
`rWHomA = 0`, the new homomorphic ciphertext `V_enc_A^new` equals `V_enc_A^old`. -/
theorem replay_VEncA_eq_of_zero_amount_zero_rand {b : ℕ}
    {pi : PublicInputs S} {wit : PrivateInputs S}
    (hwit : TransferCircuitSatisfies S b pi wit)
    (hw0 : TransferCircuitSatisfies.transferAmount wit b = 0)
    (hr0 : wit.rand.rWHomA = 0) :
    pi.VEncANew = pi.VEncAOld := by
  have hlsb : lsb b wit.wRec.val = 0 := by
    rw [← TransferCircuitSatisfies.transferAmount_eq]
    exact hw0
  rw [hwit.VEncANew_eq, hlsb, Nat.cast_zero, map_zero, hr0, enc_zero_zero, sub_zero]

/-- **Zero-amount / zero-randomness replay counterexample (`main.tex:535`)**: when an accepted
transfer (`sender ≠ recipient`) has both `w = 0` and `rWHomA = 0`, the identical `(pi, pf)`
satisfies `TransferGuard` again on the post-transfer state `transferNext st sender recipient pi`,
showing that the side condition `w ≠ 0 ∨ rWHomA ≠ 0` in `security_double_spend_replay_rejected` is
strictly necessary. -/
theorem replay_accepted_of_zero_amount_zero_rand [DecidableEq Addr] {V : ZKVerifier S Proof}
    {b : ℕ} {st : VaultState S Addr} {sender recipient : Addr}
    {pi : PublicInputs S} {pf : Proof} {wit : PrivateInputs S}
    (hne : sender ≠ recipient) (hguard : TransferGuard V st sender recipient pi pf)
    (hwit : TransferCircuitSatisfies S b pi wit)
    (hw0 : TransferCircuitSatisfies.transferAmount wit b = 0)
    (hr0 : wit.rand.rWHomA = 0) :
    TransferGuard V (transferNext st sender recipient pi) sender recipient pi pf where
  sender_allowed := (transferNext_isAllowed ..).mpr hguard.sender_allowed
  recipient_allowed := (transferNext_isAllowed ..).mpr hguard.recipient_allowed
  auditor_eq := by rw [transferNext_auditorPK]; exact hguard.auditor_eq
  old_balance_eq := by
    rw [transferNext_notes_sender_of_ne st pi hne, aggregateHomomorphic_singleton,
      PublicInputs.senderNewNote_VEnc, replay_VEncA_eq_of_zero_amount_zero_rand hwit hw0 hr0]
  proof_valid := hguard.proof_valid

/-- **Cumulative Double-Spending Bound (`main.tex:528-529`)**: across any finite sequence of
outgoing transfers from `sender` to other users (`recipient ≠ sender`), `sender`'s balance is
monotonically non-increasing and never exceeds their initial balance. -/
theorem security_no_double_spend_cumulative [DecidableEq Addr] {V : ZKVerifier S Proof} {b : ℕ}
    {keys : Addr → ZMod r} {skD : ZMod r}
    (hsound : V.IsSound b) (hr : 2 ^ (b + 1) - 1 ≤ r)
    (sender : Addr) :
    ∀ {st st' : VaultState S Addr} {acts : List (VaultAction S Addr Proof)},
      st.Valid b keys skD →
      VaultTrace V b keys st acts st' →
      (∀ a ∈ acts, ∃ recipient pi pf,
        a = VaultAction.transfer sender recipient pi pf ∧ sender ≠ recipient) →
      st'.userBalance b keys sender ≤ st.userBalance b keys sender := by
  intro st st' acts hval htrace hout
  induction htrace with
  | nil _ => exact le_rfl
  | @cons st₁ st₂ st₃ a rest hstep _ ih =>
    rcases hout a List.mem_cons_self with ⟨recipient, pi, pf, rfl, hne⟩
    cases hstep with
    | transfer hg =>
      have htr := transfer_preserves_valid hsound hr hval hg
      rcases htr.2.2 with ⟨w, _, hw_le, hdiff, _, _⟩
      have hbal₂ : (transferNext st₁ sender recipient pi).userBalance b keys sender =
          st₁.userBalance b keys sender - w := (hdiff hne).1
      have hrest := ih htr.1 (fun x hx ↦ hout x (List.mem_cons_of_mem _ hx))
      omega

/-- **Readability (`main.tex:531-532`)**: in any state reachable from a valid state, every user
recovers their exact plaintext balance consistent with `Dec_{keys u}(∑ note_i.V_enc)`, and the
auditor recovers the identical plaintext balance using `skD`. -/
theorem security_readability [DecidableEq Addr] {V : ZKVerifier S Proof} {b : ℕ}
    {keys : Addr → ZMod r} {skD : ZMod r}
    (hsound : V.IsSound b) (hr : 2 ^ (b + 1) - 1 ≤ r)
    {st st' : VaultState S Addr} {acts : List (VaultAction S Addr Proof)}
    (hval : st.Valid b keys skD) (htrace : VaultTrace V b keys st acts st') (u : Addr) :
    dec S (keys u) (aggregateHomomorphic S (st'.notes u)) =
      mapHomomorphic S (st'.userBalance b keys u : ZMod r) ∧
    dec S skD (aggregateHomomorphic S (st'.auditNotes u)) =
      mapHomomorphic S (st'.userBalance b keys u : ZMod r) ∧
    st'.auditBalance b skD u = st'.userBalance b keys u := by
  have hval' := trace_preserves_valid hsound hr hval htrace
  exact ⟨hval'.dec_aggregateHomomorphic u, hval'.dec_aggregateAuditHomomorphic u,
    hval'.audit_eq_user u⟩

/-- **Non-Malleability of `WEncB` (`main.tex:534-535`)**: under ZK soundness, shifting `pi.WEncB`
by any nonzero homomorphic delta `Enc_{pk_B}(Δ • G; k')` (`Δ ≠ 0`) produces public inputs that
no proof can cause the verifier to accept. -/
theorem security_non_malleability_WEncB {V : ZKVerifier S Proof} {b : ℕ}
    (hsound : V.IsSound b) {pi : PublicInputs S} {wit : PrivateInputs S}
    (hwit : TransferCircuitSatisfies S b pi wit)
    {skB Δ k' : ZMod r} (hpkB : pi.pkB = publicKey S skB) (hΔ : Δ ≠ 0) (pf' : Proof) :
    ¬ V.verify { pi with WEncB := pi.WEncB + enc S pi.pkB (mapHomomorphic S Δ) k' } pf' := by
  intro hacc
  exact hwit.malleate_WEncB_unsat hpkB hΔ (hsound.extract hacc)

/-- **Non-Malleability of `VEncANew` (`main.tex:534-535`)**: under ZK soundness, shifting
`pi.VEncANew` by any nonzero homomorphic delta `Enc_{pk_A}(Δ • G; k')` (`Δ ≠ 0`) produces public
inputs that no proof can cause the verifier to accept. -/
theorem security_non_malleability_VEncANew {V : ZKVerifier S Proof} {b : ℕ}
    (hsound : V.IsSound b) {pi : PublicInputs S} {wit : PrivateInputs S}
    (hwit : TransferCircuitSatisfies S b pi wit)
    {Δ k' : ZMod r} (hΔ : Δ ≠ 0) (pf' : Proof) :
    ¬ V.verify { pi with VEncANew := pi.VEncANew + enc S pi.pkA (mapHomomorphic S Δ) k' } pf' := by
  intro hacc
  exact hwit.malleate_VEncANew_unsat hΔ (hsound.extract hacc)

/-- **Non-Malleability of `WEncD` (`main.tex:534-535`)**: under ZK soundness, shifting `pi.WEncD`
by any nonzero homomorphic delta `Enc_{pk_D}(Δ • G; k')` (`Δ ≠ 0`) produces public inputs that
no proof can cause the verifier to accept. -/
theorem security_non_malleability_WEncD {V : ZKVerifier S Proof} {b : ℕ}
    (hsound : V.IsSound b) {pi : PublicInputs S} {wit : PrivateInputs S}
    (hwit : TransferCircuitSatisfies S b pi wit)
    {skD Δ k' : ZMod r} (hpkD : pi.pkD = publicKey S skD) (hΔ : Δ ≠ 0) (pf' : Proof) :
    ¬ V.verify { pi with WEncD := pi.WEncD + enc S pi.pkD (mapHomomorphic S Δ) k' } pf' := by
  intro hacc
  exact hwit.malleate_WEncD_unsat hpkD hΔ (hsound.extract hacc)

/-- **Non-Malleability — Replay Rejection (`main.tex:535`)**: an intercepted transfer proof
`(pi, pf)` with nonzero amount or nonzero `rWHomA` cannot be replayed on the post-transfer state
(`sender ≠ recipient`). -/
theorem security_non_malleability_replay [DecidableEq Addr] {V : ZKVerifier S Proof} {b : ℕ}
    {st : VaultState S Addr} {sender recipient : Addr}
    {pi : PublicInputs S} {pf : Proof} {wit : PrivateInputs S}
    (hr : 2 ^ (b + 1) - 1 ≤ r) (hne : sender ≠ recipient)
    (hwit : TransferCircuitSatisfies S b pi wit)
    (hnt : TransferCircuitSatisfies.transferAmount wit b ≠ 0 ∨ wit.rand.rWHomA ≠ 0) :
    ¬ TransferGuard V (transferNext st sender recipient pi) sender recipient pi pf :=
  security_double_spend_replay_rejected hr hne hwit hnt

end ProtocolSecurity

/-! ### Computational Confidentiality & DLOG (`CslibFrontier`, `main.tex:511,531-532`) -/

section ComputationalSecurity

open Cslib.Crypto Cslib.Crypto.Encryption Turing.MultiTapeTM
open scoped NNReal

/-- Word-level polynomial-time implementation of Hault's `MapHomomorphic(v) = v • G` in an
arbitrary `Cslib.Crypto.PrimeOrderGroupFamily`. -/
def haultHomomorphicEncode (F : PrimeOrderGroupFamily) (d : F.Desc) (v : ℕ) : List Bool :=
  F.smul (d, v, F.encode d (F.generator d))

/-- `haultHomomorphicEncode` outputs the exact group encoding of `v • G`. -/
theorem haultHomomorphicEncode_eq (F : PrimeOrderGroupFamily) (d : F.Desc) (v : ℕ) :
    haultHomomorphicEncode F d v = F.encode d ((v : ZMod (F.order d)) • F.generator d) := by
  exact F.smul_encode d v (F.generator d)

/-- `haultHomomorphicEncode` is computable in polynomial time. -/
theorem computableInPolyTime_haultHomomorphicEncode (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : F.Desc × ℕ ↦ haultHomomorphicEncode F p.1 p.2)
      (encPair F.encDesc encNat) encBits := by
  change ComputableInPolyTime
    (fun p : F.Desc × ℕ ↦ F.smul (p.1, p.2, F.encode p.1 (F.generator p.1)))
    (encPair F.encDesc encNat) encBits
  exact F.computableInPolyTime_smul_comp
    (ComputableInPolyTime.fst F.encDesc encNat)
    (ComputableInPolyTime.snd F.encDesc encNat)
    (F.computableInPolyTime_encode_generator (ComputableInPolyTime.fst F.encDesc encNat))

/-- Every natural number encodes to a valid group element under `haultHomomorphicEncode`. -/
theorem admitsGroupElements_haultHomomorphicEncode (F : PrimeOrderGroupFamily)
    (valid : ℕ → List Bool → ℕ → ℕ → Bool) :
    F.AdmitsGroupElements (haultHomomorphicEncode F) valid := by
  intro _ d _ m₀ m₁ _
  exact ⟨⟨(m₀ : ZMod (F.order d)) • F.generator d, haultHomomorphicEncode_eq F d m₀⟩,
    ⟨(m₁ : ZMod (F.order d)) • F.generator d, haultHomomorphicEncode_eq F d m₁⟩⟩

/-- **Computational IND-CPA Confidentiality of Hault Homomorphic Ciphertexts (`main.tex:511,532`)**:
for any prime-order group family `F` and group parameters `d` satisfying DDH, encrypting Hault
homomorphic values `MapHomomorphic(v)` via EC-ElGamal is IND-CPA secure on any polynomial-time
message admissibility predicate `valid` (such as `b`-bit balance bounds). -/
theorem security_homomorphic_indcpaOn_of_ddh {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {valid : ℕ → List Bool → ℕ → ℕ → Bool}
    (hDDH : F.DDH (fun n ↦ PMF.pure (d n)))
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ ↦ valid n pk m₀ m₁)
      (encChallengePairInput encNat) encBool) :
    INDCPAOn valid encNat (F.elGamalKeyGenProb d)
      (F.elGamalEncryptProb (haultHomomorphicEncode F) d) :=
  hDDH.indcpaOn_elGamalEncryptProb hvalid
    (admitsGroupElements_haultHomomorphicEncode F valid)
    (computableInPolyTime_haultHomomorphicEncode F)

/-- **Unrestricted Computational IND-CPA Confidentiality of Hault Homomorphic Ciphertexts**:
specializing `security_homomorphic_indcpaOn_of_ddh` to all natural-number balances. -/
theorem security_homomorphic_indcpa_of_ddh {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n ↦ PMF.pure (d n))) :
    INDCPAOf encNat (F.elGamalKeyGenProb d)
      (F.elGamalEncryptProb (haultHomomorphicEncode F) d) :=
  security_homomorphic_indcpaOn_of_ddh hDDH (ComputableInPolyTime.const true)

/-- **Computational IND-CPA Confidentiality of Hault Recoverable Ciphertexts (`main.tex:511,532`)**:
for any polynomial-time recoverable scalar-to-point encoder `encodeRec` mapping admissible `b`-bit
values into `F.Carrier d`, encrypting `encodeRec(v)` via EC-ElGamal is IND-CPA secure under DDH. -/
theorem security_recoverable_indcpa_of_ddh {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {valid : ℕ → List Bool → ℕ → ℕ → Bool}
    {encodeRec : F.Desc → ℕ → List Bool}
    (hDDH : F.DDH (fun n ↦ PMF.pure (d n)))
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ ↦ valid n pk m₀ m₁)
      (encChallengePairInput encNat) encBool)
    (hsound : F.AdmitsGroupElements encodeRec valid)
    (henc : ComputableInPolyTime (fun p : F.Desc × ℕ ↦ encodeRec p.1 p.2)
      (encPair F.encDesc encNat) encBits) :
    INDCPAOn valid encNat (F.elGamalKeyGenProb d) (F.elGamalEncryptProb encodeRec d) :=
  hDDH.indcpaOn_elGamalEncryptProb hvalid hsound henc

/-- **Discrete-Logarithm Security from DDH (`main.tex:511`)**: any prime-order group family with
super-polynomially large group orders satisfying DDH automatically satisfies the discrete-logarithm
assumption `F.DiscreteLog` (directly instantiating `CslibFrontier`). -/
theorem security_dlog_of_ddh {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n)
    (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n ↦ (1 / m n : ℝ≥0)) :
    F.DiscreteLog setup :=
  hDDH.discreteLog hm0 hm hinv

end ComputationalSecurity

end Papers.arxiv_2511_17842
