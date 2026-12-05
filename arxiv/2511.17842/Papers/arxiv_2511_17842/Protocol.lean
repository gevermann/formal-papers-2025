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

public import Papers.arxiv_2511_17842.Circuit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Hault Smart Contract Core Protocol (Allowlist and Protocol 1 Transfers)

Formalizes Sections 3.1–3.2 (Participants, Keys & Allowlist, `main.tex:267-296`) and Section 3.4
(Protocol 1: Hault transfer, `main.tex:325-393`) of Xavier Salleras, *Homomorphic Encryption-based
Vaults for Anonymous Balances on VM-enabled Blockchains* (`arXiv:2511.17842`). Protocol extensions
(minting, force transfers, deposits, withdrawals, and multi-step traces) live in
`Papers.arxiv_2511_17842.Extensions`.

## Main definitions

* `Papers.arxiv_2511_17842.ZKVerifier`, `ZKVerifier.IsSound`, `ZKVerifier.IsComplete`:
  abstract zero-knowledge verifier interface over the concrete `TransferCircuitSatisfies` relation.
* `Papers.arxiv_2511_17842.VaultState`, `VaultState.Valid`, `VaultState.NativeBacked`:
  on-chain contract state (owner, auditor, allowlist, user notes, auditable notes, total supply,
  and locked native backing) and global cryptographic invariants.
* Contract guards and deterministic transitions for `addUser`, `removeUser`, and `transfer`
  (Protocol 1).

## Main results

* `Papers.arxiv_2511_17842.initialState_valid`: initialization establishes `Valid` and
  `NativeBacked`.
* `Papers.arxiv_2511_17842.addUser_preserves_valid`, `removeUser_preserves_valid`:
  allowlist management preserves `Valid` and `NativeBacked`.
* `Papers.arxiv_2511_17842.transfer_preserves_valid`, `transfer_completeness`: soundness,
  exact balance transition, supply conservation, auditor synchronization, and completeness of
  Protocol 1.
-/

public section

namespace Papers.arxiv_2511_17842

variable {q r : ℕ} [Fact q.Prime] [Fact r.Prime]

/-! ### Zero-Knowledge Proof System Interface (`main.tex:511`) -/

/-- A zero-knowledge verifier over Hault `PublicInputs` and proof objects `Proof`, given by its
set of accepted `(public inputs, proof)` pairs. -/
structure ZKVerifier (S : EllipticSubgroup q r) (Proof : Type*) where
  /-- Set of `(PI, π)` pairs accepted by the on-chain verifier `Verify(PI, π)`. -/
  accepted : Set (PublicInputs S × Proof)

namespace ZKVerifier

/-- On-chain proof verification predicate `Verify(PI, π)`. -/
def verify {S : EllipticSubgroup q r} {Proof : Type*} (V : ZKVerifier S Proof)
    (pi : PublicInputs S) (pf : Proof) : Prop :=
  (pi, pf) ∈ V.accepted

/-- Characterization of `ZKVerifier.verify`. -/
theorem verify_iff {S : EllipticSubgroup q r} {Proof : Type*} (V : ZKVerifier S Proof)
    (pi : PublicInputs S) (pf : Proof) :
    V.verify pi pf ↔ (pi, pf) ∈ V.accepted := by rfl

/-- Soundness of a zero-knowledge verifier for bit-width `b` (`main.tex:511`): every accepted
`(PI, π)` admits a witness satisfying `TransferCircuitSatisfies S b`. -/
def IsSound {S : EllipticSubgroup q r} {Proof : Type*} (V : ZKVerifier S Proof) (b : ℕ) : Prop :=
  ∀ pi pf, V.verify pi pf → ∃ wit : PrivateInputs S, TransferCircuitSatisfies S b pi wit

/-- Extract a satisfying witness from an accepted proof under a sound verifier. -/
theorem IsSound.extract {S : EllipticSubgroup q r} {Proof : Type*} {V : ZKVerifier S Proof}
    {b : ℕ} (h : V.IsSound b) {pi : PublicInputs S} {pf : Proof} (hv : V.verify pi pf) :
    ∃ wit : PrivateInputs S, TransferCircuitSatisfies S b pi wit :=
  h pi pf hv

/-- Characterization of `ZKVerifier.IsSound`. -/
theorem isSound_iff {S : EllipticSubgroup q r} {Proof : Type*} (V : ZKVerifier S Proof) (b : ℕ) :
    V.IsSound b ↔
      ∀ pi pf, V.verify pi pf → ∃ wit : PrivateInputs S, TransferCircuitSatisfies S b pi wit := by
  rfl

/-- Completeness of a zero-knowledge prover/verifier pair for bit-width `b` (`main.tex:511`):
every valid `(PI, wit)` yields an accepted proof. -/
def IsComplete {S : EllipticSubgroup q r} {Proof : Type*} (V : ZKVerifier S Proof) (b : ℕ)
    (prove : PublicInputs S → PrivateInputs S → Proof) : Prop :=
  ∀ pi wit, TransferCircuitSatisfies S b pi wit → V.verify pi (prove pi wit)

/-- Apply `IsComplete` to verify a proof generated from a satisfying witness. -/
theorem IsComplete.verify_prove {S : EllipticSubgroup q r} {Proof : Type*}
    {V : ZKVerifier S Proof} {b : ℕ} {prove : PublicInputs S → PrivateInputs S → Proof}
    (h : V.IsComplete b prove) {pi : PublicInputs S} {wit : PrivateInputs S}
    (hsat : TransferCircuitSatisfies S b pi wit) :
    V.verify pi (prove pi wit) :=
  h pi wit hsat

/-- Characterization of `ZKVerifier.IsComplete`. -/
theorem isComplete_iff {S : EllipticSubgroup q r} {Proof : Type*} (V : ZKVerifier S Proof) (b : ℕ)
    (prove : PublicInputs S → PrivateInputs S → Proof) :
    V.IsComplete b prove ↔
      ∀ pi wit, TransferCircuitSatisfies S b pi wit → V.verify pi (prove pi wit) := by
  rfl

end ZKVerifier

/-! ### Contract State and Invariants (`main.tex:267-324,483,538-547`) -/

/-- An allowlist entry mapping a user's native address to their Hault public key and enabled flag
(`main.tex:292`). -/
@[ext]
structure AllowlistEntry (S : EllipticSubgroup q r) where
  /-- The user's Hault public key `pk ∈ 𝔾`. -/
  haultPK : SubgroupPoint S
  /-- Flag enabling the user to interact with the Hault. -/
  enabled : Bool

/-- Full on-chain state of a Hault smart contract (`main.tex:267-393,483,538-547`). -/
@[ext]
structure VaultState (S : EllipticSubgroup q r) (Addr : Type*) where
  /-- Native address of the contract owner / issuer (`main.tex:273`). -/
  owner : Addr
  /-- Native address of the designated auditor `D` (`main.tex:274`). -/
  auditor : Addr
  /-- Auditor's Hault public key `pk_D` (`main.tex:286`). -/
  auditorPK : SubgroupPoint S
  /-- Allowlist mapping native addresses to Hault public keys and enabled flags (`main.tex:292`). -/
  allowlist : Addr → Option (AllowlistEntry S)
  /-- Finite set of registered (ever-allowlisted) native addresses. -/
  registered : Finset Addr
  /-- Unspent notes owned by each user (`main.tex:333,383-388`). -/
  notes : Addr → List (Note S)
  /-- Unspent auditable notes encrypted for `pk_D` for each user (`main.tex:385-390`). -/
  auditNotes : Addr → List (Note S)
  /-- Publicly tracked total supply updated on mints, deposits, and withdrawals (`main.tex:483`). -/
  totalSupply : ℕ
  /-- Native asset balance locked in the contract for deposits and withdrawals (`main.tex:543`). -/
  lockedNative : ℕ

namespace VaultState

variable {S : EllipticSubgroup q r} {Addr : Type*}

/-- User `u` is currently enabled on the allowlist with Hault public key `pk`. -/
def IsAllowed (st : VaultState S Addr) (u : Addr) (pk : SubgroupPoint S) : Prop :=
  st.allowlist u = some ⟨pk, true⟩

/-- Characterization of `IsAllowed`. -/
theorem isAllowed_iff (st : VaultState S Addr) (u : Addr) (pk : SubgroupPoint S) :
    st.IsAllowed u pk ↔ st.allowlist u = some ⟨pk, true⟩ := by rfl

/-- User `u` is registered on the allowlist with Hault public key `pk` (enabled or disabled). -/
def HasKey (st : VaultState S Addr) (u : Addr) (pk : SubgroupPoint S) : Prop :=
  ∃ en : Bool, st.allowlist u = some ⟨pk, en⟩

/-- Characterization of `HasKey`. -/
theorem hasKey_iff (st : VaultState S Addr) (u : Addr) (pk : SubgroupPoint S) :
    st.HasKey u pk ↔ ∃ en : Bool, st.allowlist u = some ⟨pk, en⟩ := by rfl

/-- Plaintext balance of user `u` recovered using their secret key `keys u`. -/
def userBalance (st : VaultState S Addr) (b : ℕ) (keys : Addr → ZMod r) (u : Addr) : ℕ :=
  aggregatePlaintext S b (keys u) (st.notes u)

/-- Semantic characterization of `userBalance`. -/
theorem userBalance_eq (st : VaultState S Addr) (b : ℕ) (keys : Addr → ZMod r) (u : Addr) :
    st.userBalance b keys u = aggregatePlaintext S b (keys u) (st.notes u) := by rfl

/-- Plaintext auditable balance of user `u` recovered by the auditor using `skD`. -/
def auditBalance (st : VaultState S Addr) (b : ℕ) (skD : ZMod r) (u : Addr) : ℕ :=
  aggregatePlaintext S b skD (st.auditNotes u)

/-- Semantic characterization of `auditBalance`. -/
theorem auditBalance_eq (st : VaultState S Addr) (b : ℕ) (skD : ZMod r) (u : Addr) :
    st.auditBalance b skD u = aggregatePlaintext S b skD (st.auditNotes u) := by rfl

/-- Sum of all registered users' decrypted plaintext balances. -/
def totalUserBalance (st : VaultState S Addr) (b : ℕ) (keys : Addr → ZMod r) : ℕ :=
  ∑ u ∈ st.registered, st.userBalance b keys u

/-- Semantic characterization of `totalUserBalance`. -/
theorem totalUserBalance_eq (st : VaultState S Addr) (b : ℕ) (keys : Addr → ZMod r) :
    st.totalUserBalance b keys = ∑ u ∈ st.registered, st.userBalance b keys u := by rfl

/-- Native-asset backing invariant for deposits and withdrawals (`main.tex:538-547`):
total Hault supply equals locked native collateral. -/
def NativeBacked (st : VaultState S Addr) : Prop :=
  st.totalSupply = st.lockedNative

/-- Characterization of `NativeBacked`. -/
theorem nativeBacked_iff (st : VaultState S Addr) :
    st.NativeBacked ↔ st.totalSupply = st.lockedNative := by rfl

/-- Global cryptographic state invariant of a Hault contract with user secret keys `keys` and
auditor secret key `skD`. -/
structure Valid (b : ℕ) (keys : Addr → ZMod r) (skD : ZMod r)
    (st : VaultState S Addr) : Prop where
  /-- The auditor's public key matches `skD • G`. -/
  auditorPK_eq : st.auditorPK = publicKey S skD
  /-- `registered` tracks the exact domain of `allowlist`. -/
  mem_registered_iff : ∀ u, u ∈ st.registered ↔ (st.allowlist u).isSome = true
  /-- Every allowlisted user's public key matches `keys u • G`. -/
  allowlist_key_eq :
    ∀ u entry, st.allowlist u = some entry → entry.haultPK = publicKey S (keys u)
  /-- Unregistered addresses hold no notes and no auditable notes. -/
  unregistered_empty : ∀ u, u ∉ st.registered → st.notes u = [] ∧ st.auditNotes u = []
  /-- Every user's unspent notes are individually consistent under `keys u`. -/
  notes_valid : ∀ u, AllNotesValid S b (keys u) (st.notes u)
  /-- Every user's auditable notes are individually consistent under `skD`. -/
  auditNotes_valid : ∀ u, AllNotesValid S b skD (st.auditNotes u)
  /-- Auditor decrypted balance matches user decrypted balance for every user. -/
  audit_eq_user : ∀ u, st.auditBalance b skD u = st.userBalance b keys u
  /-- Sum of all registered users' balances equals `st.totalSupply`. -/
  supply_eq : st.totalUserBalance b keys = st.totalSupply
  /-- Total supply stays strictly below the subgroup prime order `r` (preventing mod-`r` wrap). -/
  supply_lt : st.totalSupply < r

/-- Every registered user's balance is at most `st.totalSupply` (and hence `< r`). -/
theorem Valid.userBalance_le_totalSupply {b : ℕ} {keys : Addr → ZMod r} {skD : ZMod r}
    {st : VaultState S Addr} (h : st.Valid b keys skD) {u : Addr} (hu : u ∈ st.registered) :
    st.userBalance b keys u ≤ st.totalSupply := by
  rw [← h.supply_eq]
  exact Finset.single_le_sum (f := fun x ↦ st.userBalance b keys x)
    (fun _ _ ↦ Nat.zero_le _) hu

/-- Every registered user's balance is strictly less than the subgroup prime order `r`. -/
theorem Valid.userBalance_lt_order {b : ℕ} {keys : Addr → ZMod r} {skD : ZMod r}
    {st : VaultState S Addr} (h : st.Valid b keys skD) {u : Addr} (hu : u ∈ st.registered) :
    st.userBalance b keys u < r :=
  lt_of_le_of_lt (h.userBalance_le_totalSupply hu) h.supply_lt

/-- If a user satisfies `HasKey`, they are registered and their key equals
`publicKey S (keys u)`. -/
theorem Valid.registered_and_key_of_hasKey {b : ℕ} {keys : Addr → ZMod r} {skD : ZMod r}
    {st : VaultState S Addr} (h : st.Valid b keys skD) {u : Addr} {pk : SubgroupPoint S}
    (hk : st.HasKey u pk) : u ∈ st.registered ∧ pk = publicKey S (keys u) := by
  rcases hk with ⟨en, hall⟩
  refine ⟨(h.mem_registered_iff u).mpr (by rw [hall]; rfl), ?_⟩
  exact h.allowlist_key_eq u ⟨pk, en⟩ hall

/-- If a user satisfies `IsAllowed`, they satisfy `HasKey`. -/
theorem IsAllowed.hasKey {st : VaultState S Addr} {u : Addr} {pk : SubgroupPoint S}
    (ha : st.IsAllowed u pk) : st.HasKey u pk :=
  ⟨true, ha⟩

/-- Decrypting a user's aggregated homomorphic balance yields `MapHomomorphic(userBalance)`. -/
theorem Valid.dec_aggregateHomomorphic {b : ℕ} {keys : Addr → ZMod r} {skD : ZMod r}
    {st : VaultState S Addr} (h : st.Valid b keys skD) (u : Addr) :
    dec S (keys u) (aggregateHomomorphic S (st.notes u)) =
      mapHomomorphic S (st.userBalance b keys u : ZMod r) :=
  aggregate_balance_consistency S b (keys u) (h.notes_valid u)

/-- Decrypting a user's aggregated auditable balance under `skD` yields
`MapHomomorphic(userBalance)`. -/
theorem Valid.dec_aggregateAuditHomomorphic {b : ℕ} {keys : Addr → ZMod r} {skD : ZMod r}
    {st : VaultState S Addr} (h : st.Valid b keys skD) (u : Addr) :
    dec S skD (aggregateHomomorphic S (st.auditNotes u)) =
      mapHomomorphic S (st.userBalance b keys u : ZMod r) := by
  rw [← h.audit_eq_user u]
  exact aggregate_balance_consistency S b skD (h.auditNotes_valid u)

end VaultState

/-! ### Initial State (`main.tex:267-295`) -/

section Transitions

variable {S : EllipticSubgroup q r} {Addr : Type*} [DecidableEq Addr]

/-- Initial empty Hault state with contract owner pre-registered on the allowlist. -/
def initialState (owner auditor : Addr) (ownerPK auditorPK : SubgroupPoint S) :
    VaultState S Addr where
  owner := owner
  auditor := auditor
  auditorPK := auditorPK
  allowlist u := if u = owner then some ⟨ownerPK, true⟩ else none
  registered := {owner}
  notes _ := []
  auditNotes _ := []
  totalSupply := 0
  lockedNative := 0

@[simp] theorem initialState_owner (owner auditor : Addr) (ownerPK auditorPK : SubgroupPoint S) :
    (initialState (S := S) owner auditor ownerPK auditorPK).owner = owner := by rfl

@[simp] theorem initialState_auditor (owner auditor : Addr) (ownerPK auditorPK : SubgroupPoint S) :
    (initialState (S := S) owner auditor ownerPK auditorPK).auditor = auditor := by rfl

@[simp] theorem initialState_totalSupply (owner auditor : Addr)
    (ownerPK auditorPK : SubgroupPoint S) :
    (initialState (S := S) owner auditor ownerPK auditorPK).totalSupply = 0 := by rfl

@[simp] theorem initialState_lockedNative (owner auditor : Addr)
    (ownerPK auditorPK : SubgroupPoint S) :
    (initialState (S := S) owner auditor ownerPK auditorPK).lockedNative = 0 := by rfl

@[simp] theorem initialState_notes (owner auditor : Addr) (ownerPK auditorPK : SubgroupPoint S)
    (u : Addr) : (initialState (S := S) owner auditor ownerPK auditorPK).notes u = [] := by rfl

theorem initialState_allowlist_self (owner auditor : Addr) (ownerPK auditorPK : SubgroupPoint S) :
    (initialState (S := S) owner auditor ownerPK auditorPK).allowlist owner =
      some ⟨ownerPK, true⟩ := by
  simp only [initialState, ↓reduceIte]

theorem initialState_allowlist_of_ne (owner auditor : Addr) (ownerPK auditorPK : SubgroupPoint S)
    {u : Addr} (hne : u ≠ owner) :
    (initialState (S := S) owner auditor ownerPK auditorPK).allowlist u = none := by
  simp only [initialState, hne, ↓reduceIte]

/-- The initial empty state satisfies `VaultState.Valid` and `VaultState.NativeBacked`. -/
theorem initialState_valid (b : ℕ) (keys : Addr → ZMod r) (skD : ZMod r)
    (owner auditor : Addr) :
    let st := initialState (S := S) owner auditor (publicKey S (keys owner)) (publicKey S skD)
    st.Valid b keys skD ∧ st.NativeBacked := by
  intro st
  refine ⟨?_, rfl⟩
  refine
    { auditorPK_eq := rfl
      mem_registered_iff := ?_
      allowlist_key_eq := ?_
      unregistered_empty := fun _ _ ↦ ⟨rfl, rfl⟩
      notes_valid := fun _ ↦ allNotesValid_nil S b _
      auditNotes_valid := fun _ ↦ allNotesValid_nil S b _
      audit_eq_user := fun _ ↦ by
        simp only [st, initialState, VaultState.auditBalance, VaultState.userBalance,
          aggregatePlaintext_nil]
      supply_eq := ?_
      supply_lt := (Fact.out : r.Prime).pos }
  · intro u
    change u ∈ ({owner} : Finset Addr) ↔
      (if u = owner then some (AllowlistEntry.mk (publicKey S (keys owner)) true)
       else none).isSome = true
    by_cases h : u = owner
    · simp only [h, Finset.mem_singleton, ↓reduceIte, Option.isSome_some]
    · simp only [h, Finset.mem_singleton, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
  · intro u entry hall
    change (if u = owner then some ⟨publicKey S (keys owner), true⟩ else none) = some entry at hall
    by_cases h : u = owner
    · simp only [h, ↓reduceIte, Option.some.injEq] at hall
      rw [← hall, h]
    · simp only [h, ↓reduceIte, reduceCtorEq] at hall
  · change ∑ u ∈ ({owner} : Finset Addr), aggregatePlaintext S b (keys u) [] = 0
    simp only [Finset.sum_singleton, aggregatePlaintext_nil]

/-! ### Helper for Two-Step Balance Transfer Sums -/

omit [DecidableEq Addr] in
/-- Finite-sum conservation lemma for a two-step balance transfer from `a` to `b`. -/
theorem sum_transfer_update {s : Finset Addr} {f f' : Addr → ℕ} {a b : Addr}
    {vNew w : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hcons : vNew + w = f a)
    (hother : ∀ u, u ≠ a → u ≠ b → f' u = f u)
    (hdiff : a ≠ b → f' a = vNew ∧ f' b = f b + w)
    (hsame : a = b → f' a = vNew + w) :
    ∑ u ∈ s, f' u = ∑ u ∈ s, f u := by
  classical
  by_cases hab : a = b
  · apply Finset.sum_congr rfl
    intro u _
    by_cases hua : u = a
    · rw [hua, hsame hab, hcons]
    · exact hother u hua (hab ▸ hua)
  · rcases hdiff hab with ⟨hfa, hfb⟩
    have hsplit1 : ∑ u ∈ s, f' u = f' a + f' b + ∑ u ∈ (s.erase a).erase b, f' u := by
      have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
      rw [← Finset.add_sum_erase s f' ha, ← Finset.add_sum_erase (s.erase a) f' hb', add_assoc]
    have hsplit2 : ∑ u ∈ s, f u = f a + f b + ∑ u ∈ (s.erase a).erase b, f u := by
      have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
      rw [← Finset.add_sum_erase s f ha, ← Finset.add_sum_erase (s.erase a) f hb', add_assoc]
    have hrest : ∑ u ∈ (s.erase a).erase b, f' u = ∑ u ∈ (s.erase a).erase b, f u := by
      apply Finset.sum_congr rfl
      intro u hu
      have hub : u ≠ b := (Finset.mem_erase.mp hu).1
      have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      exact hother u hua hub
    rw [hsplit1, hsplit2, hrest, hfa, hfb]
    omega

/-! ### Allowlist Management (`main.tex:273,288-295`) -/

/-- Guard for adding a user to the allowlist (`main.tex:288-293`): caller must be the contract
owner and `user` must not already be in the allowlist. -/
def AddUserGuard (st : VaultState S Addr) (caller user : Addr) : Prop :=
  caller = st.owner ∧ st.allowlist user = none

omit [DecidableEq Addr] in
/-- Characterization of `AddUserGuard`. -/
theorem addUserGuard_iff (st : VaultState S Addr) (caller user : Addr) :
    AddUserGuard st caller user ↔ caller = st.owner ∧ st.allowlist user = none := by rfl

/-- State update for adding `user` with Hault public key `pk` to the allowlist (`main.tex:292`). -/
def addUserNext (st : VaultState S Addr) (user : Addr) (pk : SubgroupPoint S) :
    VaultState S Addr :=
  { st with
    allowlist := Function.update st.allowlist user (some ⟨pk, true⟩)
    registered := insert user st.registered }

@[simp] theorem addUserNext_owner (st : VaultState S Addr) (user : Addr) (pk : SubgroupPoint S) :
    (addUserNext st user pk).owner = st.owner := by rfl

@[simp] theorem addUserNext_auditor (st : VaultState S Addr) (user : Addr) (pk : SubgroupPoint S) :
    (addUserNext st user pk).auditor = st.auditor := by rfl

@[simp] theorem addUserNext_lockedNative (st : VaultState S Addr) (user : Addr)
    (pk : SubgroupPoint S) : (addUserNext st user pk).lockedNative = st.lockedNative := by rfl

@[simp] theorem addUserNext_totalSupply (st : VaultState S Addr) (user : Addr)
    (pk : SubgroupPoint S) : (addUserNext st user pk).totalSupply = st.totalSupply := by rfl

@[simp] theorem addUserNext_notes (st : VaultState S Addr) (user : Addr) (pk : SubgroupPoint S)
    (u : Addr) : (addUserNext st user pk).notes u = st.notes u := by rfl

theorem addUserNext_isAllowed_self (st : VaultState S Addr) (user : Addr) (pk : SubgroupPoint S) :
    (addUserNext st user pk).IsAllowed user pk := by
  simp only [addUserNext, VaultState.IsAllowed, Function.update_self]

theorem addUserNext_isAllowed_of_ne (st : VaultState S Addr) {user u : Addr}
    (pk pk' : SubgroupPoint S) (hne : u ≠ user) (h : st.IsAllowed u pk') :
    (addUserNext st user pk).IsAllowed u pk' := by
  simpa only [addUserNext, VaultState.IsAllowed, Function.update_of_ne hne] using h

/-- Adding a user with their genuine public key preserves `VaultState.Valid` and
`VaultState.NativeBacked`. -/
theorem addUser_preserves_valid {b : ℕ} {keys : Addr → ZMod r} {skD : ZMod r}
    {st : VaultState S Addr} (hval : st.Valid b keys skD)
    {caller user : Addr} (hguard : AddUserGuard st caller user) :
    let st' := addUserNext st user (publicKey S (keys user))
    st'.Valid b keys skD ∧ (st.NativeBacked → st'.NativeBacked) := by
  intro st'
  have hnotreg : user ∉ st.registered := by
    intro hmem
    have hsome := (hval.mem_registered_iff user).mp hmem
    rw [hguard.2] at hsome
    cases hsome
  have hempty := hval.unregistered_empty user hnotreg
  refine ⟨?_, fun hb ↦ hb⟩
  refine
    { auditorPK_eq := hval.auditorPK_eq
      mem_registered_iff := ?_
      allowlist_key_eq := ?_
      unregistered_empty := ?_
      notes_valid := hval.notes_valid
      auditNotes_valid := hval.auditNotes_valid
      audit_eq_user := hval.audit_eq_user
      supply_eq := ?_
      supply_lt := hval.supply_lt }
  · intro u
    change u ∈ insert user st.registered ↔
      (Function.update st.allowlist user (some ⟨publicKey S (keys user), true⟩) u).isSome = true
    by_cases hu : u = user
    · simp only [hu, Finset.mem_insert_self, Function.update_self, Option.isSome_some]
    · simp only [Finset.mem_insert, hu, false_or, Function.update_of_ne hu]
      exact hval.mem_registered_iff u
  · intro u entry hall
    change Function.update st.allowlist user (some ⟨publicKey S (keys user), true⟩) u =
      some entry at hall
    by_cases hu : u = user
    · simp only [hu, Function.update_self, Option.some.injEq] at hall
      rw [← hall, hu]
    · simp only [Function.update_of_ne hu] at hall
      exact hval.allowlist_key_eq u entry hall
  · intro u hnot
    have hnot' : u ∉ st.registered := fun hm ↦ hnot (Finset.mem_insert_of_mem hm)
    exact hval.unregistered_empty u hnot'
  · change ∑ u ∈ insert user st.registered, st.userBalance b keys u = st.totalSupply
    rw [Finset.sum_insert hnotreg]
    have h0 : st.userBalance b keys user = 0 := by
      unfold VaultState.userBalance
      rw [hempty.1, aggregatePlaintext_nil]
    rw [h0, zero_add, ← hval.supply_eq]
    rfl

/-- Guard for disabling/removing a user from the allowlist (`main.tex:273`). -/
def RemoveUserGuard (st : VaultState S Addr) (caller user : Addr) : Prop :=
  caller = st.owner ∧ ∃ entry, st.allowlist user = some entry

omit [DecidableEq Addr] in
/-- Characterization of `RemoveUserGuard`. -/
theorem removeUserGuard_iff (st : VaultState S Addr) (caller user : Addr) :
    RemoveUserGuard st caller user ↔
      caller = st.owner ∧ ∃ entry, st.allowlist user = some entry := by rfl

/-- State update disabling `user` on the allowlist while preserving their balance record. -/
def removeUserNext (st : VaultState S Addr) (user : Addr) : VaultState S Addr :=
  { st with
    allowlist := Function.update st.allowlist user
      ((st.allowlist user).map fun e ↦ ⟨e.haultPK, false⟩) }

@[simp] theorem removeUserNext_totalSupply (st : VaultState S Addr) (user : Addr) :
    (removeUserNext st user).totalSupply = st.totalSupply := by rfl

/-- Removing/disabling a user preserves `VaultState.Valid` and `VaultState.NativeBacked`. -/
theorem removeUser_preserves_valid {b : ℕ} {keys : Addr → ZMod r} {skD : ZMod r}
    {st : VaultState S Addr} (hval : st.Valid b keys skD)
    {caller user : Addr} (hguard : RemoveUserGuard st caller user) :
    let st' := removeUserNext st user
    st'.Valid b keys skD ∧ (st.NativeBacked → st'.NativeBacked) := by
  intro st'
  rcases hguard.2 with ⟨entry, hentry⟩
  refine ⟨?_, fun hb ↦ hb⟩
  refine
    { auditorPK_eq := hval.auditorPK_eq
      mem_registered_iff := ?_
      allowlist_key_eq := ?_
      unregistered_empty := hval.unregistered_empty
      notes_valid := hval.notes_valid
      auditNotes_valid := hval.auditNotes_valid
      audit_eq_user := hval.audit_eq_user
      supply_eq := hval.supply_eq
      supply_lt := hval.supply_lt }
  · intro u
    change u ∈ st.registered ↔
      (Function.update st.allowlist user
        ((st.allowlist user).map fun e ↦ ⟨e.haultPK, false⟩) u).isSome = true
    by_cases hu : u = user
    · rw [hu, Function.update_self, hentry, Option.map_some, Option.isSome_some]
      simp only [iff_true]
      exact (hval.mem_registered_iff user).mpr (by rw [hentry]; rfl)
    · rw [Function.update_of_ne hu]
      exact hval.mem_registered_iff u
  · intro u e' hall
    change Function.update st.allowlist user
      ((st.allowlist user).map fun e ↦ ⟨e.haultPK, false⟩) u = some e' at hall
    by_cases hu : u = user
    · rw [hu, Function.update_self, hentry, Option.map_some, Option.some.injEq] at hall
      rw [← hall, hu]
      exact hval.allowlist_key_eq user entry hentry
    · rw [Function.update_of_ne hu] at hall
      exact hval.allowlist_key_eq u e' hall

/-! ### Protocol 1: Hault Transfers (`main.tex:325-393`) -/

/-- On-chain verification guard of Protocol 1 Step 5 (`main.tex:375-382`). -/
structure TransferGuard {Proof : Type*} (V : ZKVerifier S Proof)
    (st : VaultState S Addr) (sender recipient : Addr)
    (pi : PublicInputs S) (pf : Proof) : Prop where
  /-- Sender is allowlisted and enabled with Hault public key `pi.pkA` (`main.tex:378`). -/
  sender_allowed : st.IsAllowed sender pi.pkA
  /-- Recipient is allowlisted and enabled with Hault public key `pi.pkB` (`main.tex:378`). -/
  recipient_allowed : st.IsAllowed recipient pi.pkB
  /-- Auditor public key matches contract auditor (`main.tex:379`). -/
  auditor_eq : pi.pkD = st.auditorPK
  /-- `pi.VEncAOld` equals the homomorphic sum of sender's unspent notes (`main.tex:381`). -/
  old_balance_eq : pi.VEncAOld = aggregateHomomorphic S (st.notes sender)
  /-- Zero-knowledge proof `pf` verifies for public inputs `pi` (`main.tex:382`). -/
  proof_valid : V.verify pi pf

/-- Deterministic state update of Protocol 1 Step 5 (`main.tex:383-390`): replace sender's notes
and auditable notes with the new balance note, then append the transferred note to recipient's
state and auditable state. -/
def transferNext (st : VaultState S Addr) (sender recipient : Addr)
    (pi : PublicInputs S) : VaultState S Addr :=
  let notes₁ := Function.update st.notes sender [pi.senderNewNote]
  let notes₂ := Function.update notes₁ recipient (notes₁ recipient ++ [pi.recipientNote])
  let audit₁ := Function.update st.auditNotes sender [pi.senderAuditNewNote]
  let audit₂ := Function.update audit₁ recipient (audit₁ recipient ++ [pi.recipientAuditNote])
  { st with notes := notes₂, auditNotes := audit₂ }

/-- After a transfer with `sender ≠ recipient`, `sender`'s note list is `[pi.senderNewNote]`. -/
theorem transferNext_notes_sender_of_ne (st : VaultState S Addr) {sender recipient : Addr}
    (pi : PublicInputs S) (hne : sender ≠ recipient) :
    (transferNext st sender recipient pi).notes sender = [pi.senderNewNote] := by
  simp only [transferNext, Function.update_of_ne hne, Function.update_self]

/-- After a transfer with `sender ≠ recipient`, `recipient`'s notes append `pi.recipientNote`. -/
theorem transferNext_notes_recipient_of_ne (st : VaultState S Addr) {sender recipient : Addr}
    (pi : PublicInputs S) (hne : sender ≠ recipient) :
    (transferNext st sender recipient pi).notes recipient =
      st.notes recipient ++ [pi.recipientNote] := by
  simp only [transferNext, Function.update_self, Function.update_of_ne (Ne.symm hne)]

@[simp] theorem transferNext_isAllowed (st : VaultState S Addr) (sender recipient u : Addr)
    (pi : PublicInputs S) (pk : SubgroupPoint S) :
    (transferNext st sender recipient pi).IsAllowed u pk ↔ st.IsAllowed u pk := by rfl

@[simp] theorem transferNext_totalSupply (st : VaultState S Addr) (sender recipient : Addr)
    (pi : PublicInputs S) :
    (transferNext st sender recipient pi).totalSupply = st.totalSupply := by rfl

@[simp] theorem transferNext_lockedNative (st : VaultState S Addr) (sender recipient : Addr)
    (pi : PublicInputs S) :
    (transferNext st sender recipient pi).lockedNative = st.lockedNative := by rfl

@[simp] theorem transferNext_hasKey (st : VaultState S Addr) (sender recipient u : Addr)
    (pi : PublicInputs S) (pk : SubgroupPoint S) :
    (transferNext st sender recipient pi).HasKey u pk ↔ st.HasKey u pk := by rfl

@[simp] theorem transferNext_owner (st : VaultState S Addr) (sender recipient : Addr)
    (pi : PublicInputs S) :
    (transferNext st sender recipient pi).owner = st.owner := by rfl

@[simp] theorem transferNext_auditor (st : VaultState S Addr) (sender recipient : Addr)
    (pi : PublicInputs S) :
    (transferNext st sender recipient pi).auditor = st.auditor := by rfl

@[simp] theorem transferNext_auditorPK (st : VaultState S Addr) (sender recipient : Addr)
    (pi : PublicInputs S) :
    (transferNext st sender recipient pi).auditorPK = st.auditorPK := by rfl

/-- **Protocol 1 Soundness, Balance Integrity, Auditor Consistency & Supply Conservation
(`main.tex:329-393,516-526`)**: under ZK soundness and `2 ^ (b + 1) - 1 ≤ r`, any accepted
transfer preserves `VaultState.Valid`, preserves `VaultState.NativeBacked`, and updates user
balances by an exact amount `w ≤ userBalance sender` (`w < 2^b`). -/
theorem transfer_preserves_valid {Proof : Type*} {V : ZKVerifier S Proof} {b : ℕ}
    {keys : Addr → ZMod r} {skD : ZMod r} {st : VaultState S Addr}
    (hsound : V.IsSound b) (hr : 2 ^ (b + 1) - 1 ≤ r) (hval : st.Valid b keys skD)
    {sender recipient : Addr} {pi : PublicInputs S} {pf : Proof}
    (hguard : TransferGuard V st sender recipient pi pf) :
    let st' := transferNext st sender recipient pi
    st'.Valid b keys skD ∧
    (st.NativeBacked → st'.NativeBacked) ∧
    ∃ w : ℕ, w < 2 ^ b ∧ w ≤ st.userBalance b keys sender ∧
      (sender ≠ recipient →
        st'.userBalance b keys sender = st.userBalance b keys sender - w ∧
        st'.userBalance b keys recipient = st.userBalance b keys recipient + w) ∧
      (sender = recipient →
        st'.userBalance b keys sender = st.userBalance b keys sender) ∧
      (∀ u, u ≠ sender → u ≠ recipient → st'.userBalance b keys u = st.userBalance b keys u) := by
  intro st'
  rcases hsound pi pf hguard.proof_valid with ⟨wit, hwit⟩
  rcases hval.registered_and_key_of_hasKey hguard.sender_allowed.hasKey with ⟨hregA, hpkA⟩
  rcases hval.registered_and_key_of_hasKey hguard.recipient_allowed.hasKey with ⟨hregB, hpkB⟩
  have hpkD : pi.pkD = publicKey S skD := hguard.auditor_eq.trans hval.auditorPK_eq
  -- Step 1: secret key binding and exact identification of `vOld`
  have hskA : wit.skA = keys sender := hwit.skA_eq_of_publicKey hpkA
  have hpow : 2 ^ b ≤ r := by
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ, mul_two]
    omega
  have hvOld_eq : wit.vOld = st.userBalance b keys sender := by
    have hdec1 : mapHomomorphic S (wit.vOld : ZMod r) =
        mapHomomorphic S (st.userBalance b keys sender : ZMod r) := by
      rw [hwit.dec_VEncAOld, hskA, hguard.old_balance_eq, hval.dec_aggregateHomomorphic sender]
    exact (mapHomomorphic_natCast_eq_iff S (lt_of_lt_of_le hwit.vOld_lt hpow)
      (hval.userBalance_lt_order hregA)).mp hdec1
  -- Step 2: no-underflow balance equation
  set w := TransferCircuitSatisfies.transferAmount wit b
  set vNew := TransferCircuitSatisfies.newBalance wit b
  have hbal := hwit.balance_eq hr
  have hw_lt : w < 2 ^ b := TransferCircuitSatisfies.transferAmount_lt wit b
  have hw_le : w ≤ st.userBalance b keys sender := hvOld_eq ▸ hbal.1
  have hvNew_eq : vNew + w = st.userBalance b keys sender := hvOld_eq ▸ hbal.2
  -- Step 3: note consistency for all 4 output notes
  have hnoteA : pi.senderNewNote.IsConsistent S b (keys sender) vNew := by
    rw [← hskA]; exact hwit.senderNewNote_isConsistent
  have hnoteB : pi.recipientNote.IsConsistent S b (keys recipient) w :=
    hwit.recipientNote_isConsistent hpkB
  have hauditA : pi.senderAuditNewNote.IsConsistent S b skD vNew :=
    hwit.senderAuditNewNote_isConsistent hpkD
  have hauditB : pi.recipientAuditNote.IsConsistent S b skD w :=
    hwit.recipientAuditNote_isConsistent hpkD
  -- Step 4: pointwise balance formulas for user and auditor notes
  have hbal_other : ∀ u, u ≠ sender → u ≠ recipient →
      st'.userBalance b keys u = st.userBalance b keys u := by
    intro u hua hub
    simp only [st', transferNext, VaultState.userBalance, Function.update_of_ne hub,
      Function.update_of_ne hua]
  have hbal_diff : sender ≠ recipient →
      st'.userBalance b keys sender = vNew ∧
      st'.userBalance b keys recipient = st.userBalance b keys recipient + w := by
    intro hne
    constructor
    · simp only [st', transferNext, VaultState.userBalance, Function.update_of_ne hne,
        Function.update_self, aggregatePlaintext_singleton, hnoteA.plaintextValue_eq]
    · simp only [st', transferNext, VaultState.userBalance, Function.update_self,
        Function.update_of_ne hne.symm, aggregatePlaintext_append, aggregatePlaintext_singleton,
        hnoteB.plaintextValue_eq]
  have hbal_same : sender = recipient → st'.userBalance b keys sender = vNew + w := by
    intro heq
    simp only [st', transferNext, VaultState.userBalance, heq, Function.update_self,
      aggregatePlaintext_append, aggregatePlaintext_singleton, hnoteB.plaintextValue_eq]
    have hA' : pi.senderNewNote.plaintextValue S b (keys recipient) = vNew := by
      rw [← heq]; exact hnoteA.plaintextValue_eq
    rw [hA']
  have haudit_eq : ∀ u, st'.auditBalance b skD u = st'.userBalance b keys u := by
    intro u
    by_cases hub : u = recipient
    · by_cases hua : u = sender
      · have hsr : sender = recipient := hua.symm.trans hub
        rw [hua, hbal_same hsr]
        simp only [st', transferNext, VaultState.auditBalance, hsr, Function.update_self,
          aggregatePlaintext_append, aggregatePlaintext_singleton, hauditA.plaintextValue_eq,
          hauditB.plaintextValue_eq]
      · have hsr : sender ≠ recipient := fun h ↦ hua (hub.trans h.symm)
        rw [hub, (hbal_diff hsr).2]
        simp only [st', transferNext, VaultState.auditBalance, Function.update_self,
          Function.update_of_ne hsr.symm, aggregatePlaintext_append, aggregatePlaintext_singleton,
          hauditB.plaintextValue_eq]
        exact congrArg (· + w) (hval.audit_eq_user recipient)
    · by_cases hua : u = sender
      · have hsr : sender ≠ recipient := fun h ↦ hub (hua.trans h)
        rw [hua, (hbal_diff hsr).1]
        simp only [st', transferNext, VaultState.auditBalance, Function.update_of_ne hsr,
          Function.update_self, aggregatePlaintext_singleton, hauditA.plaintextValue_eq]
      · rw [hbal_other u hua hub]
        simp only [st', transferNext, VaultState.auditBalance, Function.update_of_ne hub,
          Function.update_of_ne hua]
        exact hval.audit_eq_user u
  -- Step 5: assemble Valid invariant and conclusion
  have hvalid' : st'.Valid b keys skD :=
    { auditorPK_eq := hval.auditorPK_eq
      mem_registered_iff := hval.mem_registered_iff
      allowlist_key_eq := hval.allowlist_key_eq
      unregistered_empty := by
        intro u hnot
        have hua : u ≠ sender := fun h ↦ hnot (h ▸ hregA)
        have hub : u ≠ recipient := fun h ↦ hnot (h ▸ hregB)
        simp only [st', transferNext, Function.update_of_ne hub, Function.update_of_ne hua]
        exact hval.unregistered_empty u hnot
      notes_valid := by
        intro u
        by_cases hub : u = recipient
        · rw [hub]
          simp only [st', transferNext, Function.update_self, allNotesValid_append_iff,
            allNotesValid_singleton_iff]
          refine ⟨?_, hnoteB.isValid⟩
          by_cases hsr : recipient = sender
          · rw [hsr, Function.update_self, allNotesValid_singleton_iff]
            exact hnoteA.isValid
          · rw [Function.update_of_ne hsr]
            exact hval.notes_valid recipient
        · simp only [st', transferNext, Function.update_of_ne hub]
          by_cases hua : u = sender
          · rw [hua, Function.update_self, allNotesValid_singleton_iff]
            exact hnoteA.isValid
          · rw [Function.update_of_ne hua]
            exact hval.notes_valid u
      auditNotes_valid := by
        intro u
        by_cases hub : u = recipient
        · rw [hub]
          simp only [st', transferNext, Function.update_self, allNotesValid_append_iff,
            allNotesValid_singleton_iff]
          refine ⟨?_, hauditB.isValid⟩
          by_cases hsr : recipient = sender
          · rw [hsr, Function.update_self, allNotesValid_singleton_iff]
            exact hauditA.isValid
          · rw [Function.update_of_ne hsr]
            exact hval.auditNotes_valid recipient
        · simp only [st', transferNext, Function.update_of_ne hub]
          by_cases hua : u = sender
          · rw [hua, Function.update_self, allNotesValid_singleton_iff]
            exact hauditA.isValid
          · rw [Function.update_of_ne hua]
            exact hval.auditNotes_valid u
      audit_eq_user := haudit_eq
      supply_eq := by
        change ∑ u ∈ st.registered, st'.userBalance b keys u = st.totalSupply
        rw [← hval.supply_eq]
        exact sum_transfer_update hregA hregB hvNew_eq hbal_other hbal_diff hbal_same
      supply_lt := hval.supply_lt }
  refine ⟨hvalid', fun hb ↦ hb, w, hw_lt, hw_le, ?_, ?_, hbal_other⟩
  · intro hne
    rcases hbal_diff hne with ⟨hA, hB⟩
    exact ⟨by omega, hB⟩
  · intro heq
    rw [hbal_same heq, hvNew_eq]

omit [DecidableEq Addr] in
/-- **Protocol 1 Completeness (`main.tex:329-393,513-514`)**: an honest allowlisted sender with
valid state, balance `vOld < 2^b`, and transfer amount `w ≤ vOld` produces a public-input / proof
pair passing `TransferGuard`. -/
theorem transfer_completeness {Proof : Type*} {V : ZKVerifier S Proof}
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
    TransferGuard V st sender recipient pi (prove pi wit) := by
  intro VOld pi wit
  exact
    { sender_allowed := by simpa only [pi, honestTransferPublicInputs_pkA] using hA
      recipient_allowed := by simpa only [pi, honestTransferPublicInputs_pkB] using hB
      auditor_eq := honestTransferPublicInputs_pkD ..
      old_balance_eq := honestTransferPublicInputs_VEncAOld ..
      proof_valid := hcomp pi wit (honestTransfer_satisfies rm (keys sender) pkB st.auditorPK
        VOld (st.userBalance b keys sender) w hvOld hw (hval.dec_aggregateHomomorphic sender)
        rand) }

end Transitions

end Papers.arxiv_2511_17842
