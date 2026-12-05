module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikas Srivastava, Debasish Roy, Sihem
   Mesnager, Nibedita Kundu, Sumit Kumar Debnath, Sourav Mukhopadhyay, "A Post-Quantum Secure
   End-to-End Verifiable E-Voting Protocol Based on Multivariate Polynomials", arXiv:2512.17613,
   https://arxiv.org/abs/2512.17613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Commitment.Scheme
public import CslibFrontier.Languages.Probabilistic.Vector
public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2512_17613.MQPrimitives
import CslibFrontier.Probability.PMF.Bind

/-!
# The `E2E-PQ-EVot` Protocol, End-to-End Verifiability, and Complexity Counts

This module formalizes the complete five-phase post-quantum end-to-end verifiable e-voting protocol
`E2E-PQ-EVot` from Section 2.1 (`main.tex:121-132`), Section 3 (`main.tex:182-277`), and Section 5
(`main.tex:333-370`) of Srivastava et al. (`arXiv:2512.17613`):

* **Preparation Phase** (`main.tex:223-224`): key generation for `Reg-Center` (`RC`),
  `Poll-Officer` (`PO`), `Vot-Center` (`VC`), and `Count-Center` (`CC`), plus system parameter `P`.
* **Registration Phase** (`main.tex:225-232`): pseudonym generation `v_p = P(ID || a)`, eligibility
  and duplicate-registration check by `RC`, ticket issuance `(v_p, s_p)`, and publication of
  certified pseudonyms.
* **Voting Phase** (`main.tex:242-251`): encrypted ticket check with replay database at `PO`,
  1-out-of-`L` oblivious signature `Σ = (σ_j, c, r)` via `Commit` + `MQS`, encrypted ballot
  `B_j^u` (under `CC`) and `EV_u` (under `VC`), and receipt issuance.
* **Verification Phase** (`main.tex:261-266`): decryption and ticket verification by `VC`, bulletin
  board publication of `B_j^u`, and voter recorded-as-cast check.
* **Tally Phase** (`main.tex:268-275`): ballot decryption under `sk_{E_CC}`, oblivious-signature
  verification, tally computation, public key release, and tallied-as-recorded public verification.
* **Performance Analysis** (`main.tex:333-370`, Tables 1 and 2): exact per-phase operation-count
  and storage-size formulas.

## Main definitions

* `Papers.arxiv_2512_17613.Ticket`: certified voter ticket `(v_p, s_p)`.
* `Papers.arxiv_2512_17613.ObliviousSig`: 1-out-of-`L` oblivious signature `Σ = (σ_j, c, r)`.
* `Papers.arxiv_2512_17613.POMessage`: domain-separated messages signed by `PO`.
* `Papers.arxiv_2512_17613.PQEVot`: generic `E2E-PQ-EVot` protocol parameterization over
  `Cslib.Crypto.PKE`, `Cslib.Crypto.Signature.Scheme`, `Cslib.Crypto.Commitment.Scheme`, and
  `MQSystem`.
* `Papers.arxiv_2512_17613.PQEVot.preparationPhase`, `registerVoter`, `obliviousSign`,
  `vcVerifyAndPublish`, `decryptAndVerifyBallot`, `computeTally`, `publicVerifyTally`.

## Main results

* `Papers.arxiv_2512_17613.PQEVot.registration_correct`: honest registration produces a valid
  ticket and publishes its pseudonym.
* `Papers.arxiv_2512_17613.PQEVot.castAsIntended_correct`: honest ballots decrypt and verify to
  the voter's intended candidate.
* `Papers.arxiv_2512_17613.PQEVot.recordedAsCast_correct`: honest `VC` verification records the
  ballot on the bulletin board.
* `Papers.arxiv_2512_17613.PQEVot.talliedAsRecorded_correct`: public tally recomputation matches
  the exact multiset of honest cast votes and accepts the honest tally.
* `Papers.arxiv_2512_17613.PQEVot.publicVerifyTally_eq_true_iff`: deterministic detection of any
  deviating tally.
* Exact cost theorems matching Section 5 (`preparation_cost`, `registration_cost`, `voting_cost`,
  `verification_cost`, `tally_cost`).
-/

public section

namespace Papers.arxiv_2512_17613

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Core Protocol Data Types -/

/-- A registration ticket `Ticket(V_u) = (v_p, s_p)` issued by `Reg-Center` (`main.tex:231`). -/
@[ext]
structure Ticket (F : Type) (mP : ℕ) (Sig : Type) where
  /-- Voter pseudonym `v_p = P(ID || a) ∈ F^{mP}`. -/
  pseudonym : Fin mP → F
  /-- `Reg-Center` signature `s_p` on `v_p`. -/
  signature : Sig
  deriving DecidableEq

/-- A 1-out-of-`L` oblivious signature `Σ = (σ_j, c, r)` on a candidate (`main.tex:248`). -/
@[ext]
structure ObliviousSig (Sig Comm Open : Type) where
  /-- `Poll-Officer` signature `σ_j` on `CAN_j || c`. -/
  sig : Sig
  /-- Commitment `c` to the chosen candidate `CAN_j`. -/
  comm : Comm
  /-- Commitment opening `r` for `(CAN_j, c)`. -/
  opening : Open
  deriving DecidableEq

/-- Domain-separated messages signed by `Poll-Officer` using its single signing key `sk_{S_PO}`:
either a candidate-commitment pair `CAN_i || c` during oblivious signing (`main.tex:246`), or a
cast encrypted ballot `EV_u` when issuing a voter receipt (`main.tex:249`). -/
inductive POMessage (Candidate Comm EVCT : Type)
  | ballot (cand : Candidate) (comm : Comm)
  | receipt (castBallot : EVCT)
  deriving DecidableEq

/-- Generic parameterization of the `E2E-PQ-EVot` protocol (`main.tex:218-277`) built directly on
canonical `Cslib.Crypto` primitives (`PKE`, `Signature.Scheme`, `Commitment.Scheme`) and
`MQSystem`. -/
structure PQEVot (F : Type) [Field F] [DecidableEq F] (nId nRand mP : ℕ)
    (Candidate TimeStamp PK_E SK_E PK_S SK_S CommitKey Comm Open Sig ETCT BallotCT EVCT : Type)
    where
  /-- System parameter sampler producing a random MQ system `P : F^{nId + nRand} → F^{mP}`
  (`main.tex:224`). -/
  sampleMQ : ProbComp (MQSystem F (nId + nRand) mP)
  /-- `Reg-Center` multivariate encryption scheme (`main.tex:223`). -/
  pkeRC : PKE PK_E SK_E (Fin nId → F) ETCT
  /-- `Poll-Officer` multivariate encryption scheme for `ET_u = Enc(Ticket || tm_u)`
  (`main.tex:244`). -/
  pkePO : PKE PK_E SK_E (Ticket F mP Sig × TimeStamp) ETCT
  /-- `Count-Center` multivariate encryption scheme for `B_j^u = Enc(Σ || CAN_j)`
  (`main.tex:249`). -/
  pkeCC : PKE PK_E SK_E (ObliviousSig Sig Comm Open × Candidate) BallotCT
  /-- `Vot-Center` multivariate encryption scheme for `EV_u = Enc(Ticket || B_j^u)`
  (`main.tex:249`). -/
  pkeVC : PKE PK_E SK_E (Ticket F mP Sig × BallotCT) EVCT
  /-- `Reg-Center` multivariate signature scheme for signing pseudonyms `v_p` (`main.tex:230`). -/
  sigRC : Signature.Scheme PK_S SK_S (Fin mP → F) Sig
  /-- `Poll-Officer` multivariate signature scheme for oblivious signatures and receipts
  (`main.tex:246, 249`). -/
  sigPO : Signature.Scheme PK_S SK_S (POMessage Candidate Comm EVCT) Sig
  /-- `Count-Center` multivariate signature scheme (`main.tex:224`). -/
  sigCC : Signature.Scheme PK_S SK_S BallotCT Sig
  /-- `Vot-Center` multivariate signature scheme for `PO` submission receipts (`main.tex:250`). -/
  sigVC : Signature.Scheme PK_S SK_S EVCT Sig
  /-- Statistically binding, computationally hiding commitment scheme (`main.tex:171-180`). -/
  commitScheme : Commitment.Scheme CommitKey Candidate Comm Open

namespace PQEVot

/-- System public parameters `pp` published after the Preparation Phase (`main.tex:224`). -/
@[ext]
structure PublicParams (F : Type) [Field F] (nId nRand mP : ℕ)
    (PK_E PK_S CommitKey : Type) where
  /-- `Reg-Center` signature public key `pk_{S_RC}`. -/
  pkSigRC : PK_S
  /-- `Poll-Officer` signature public key `pk_{S_PO}`. -/
  pkSigPO : PK_S
  /-- `Count-Center` signature public key `pk_{S_CC}`. -/
  pkSigCC : PK_S
  /-- `Vot-Center` signature public key `pk_{S_VC}`. -/
  pkSigVC : PK_S
  /-- `Reg-Center` encryption public key `pk_{E_RC}`. -/
  pkEncRC : PK_E
  /-- `Poll-Officer` encryption public key `pk_{E_PO}`. -/
  pkEncPO : PK_E
  /-- `Count-Center` encryption public key `pk_{E_CC}`. -/
  pkEncCC : PK_E
  /-- `Vot-Center` encryption public key `pk_{E_VC}`. -/
  pkEncVC : PK_E
  /-- Public multivariate quadratic system `P : F^{nId + nRand} → F^{mP}`. -/
  mqMap : MQSystem F (nId + nRand) mP
  /-- Public parameter of the commitment scheme. -/
  commitKey : CommitKey

/-- Private authority keys generated during the Preparation Phase (`main.tex:223-224`). -/
@[ext]
structure SecretKeys (SK_E SK_S : Type) where
  /-- `Reg-Center` signing key `sk_{S_RC}`. -/
  skSigRC : SK_S
  /-- `Poll-Officer` signing key `sk_{S_PO}`. -/
  skSigPO : SK_S
  /-- `Count-Center` signing key `sk_{S_CC}`. -/
  skSigCC : SK_S
  /-- `Vot-Center` signing key `sk_{S_VC}`. -/
  skSigVC : SK_S
  /-- `Reg-Center` decryption key `sk_{E_RC}`. -/
  skEncRC : SK_E
  /-- `Poll-Officer` decryption key `sk_{E_PO}`. -/
  skEncPO : SK_E
  /-- `Count-Center` decryption key `sk_{E_CC}`. -/
  skEncCC : SK_E
  /-- `Vot-Center` decryption key `sk_{E_VC}`. -/
  skEncVC : SK_E

variable {F : Type} [Field F] [DecidableEq F] {nId nRand mP : ℕ}
variable {Candidate TimeStamp PK_E SK_E PK_S SK_S CommitKey Comm Open Sig ETCT BallotCT EVCT : Type}

/-- Correctness of all underlying cryptographic primitives of `PQEVot`. -/
structure Correct
    (E : PQEVot F nId nRand mP Candidate TimeStamp PK_E SK_E PK_S SK_S CommitKey Comm Open Sig
      ETCT BallotCT EVCT) : Prop where
  /-- `Poll-Officer` encryption is correct. -/
  pkePO : E.pkePO.Correct
  /-- `Count-Center` encryption is correct. -/
  pkeCC : E.pkeCC.Correct
  /-- `Vot-Center` encryption is correct. -/
  pkeVC : E.pkeVC.Correct
  /-- `Reg-Center` signatures are correct. -/
  sigRC : E.sigRC.Correct
  /-- `Poll-Officer` signatures are correct. -/
  sigPO : E.sigPO.Correct
  /-- `Vot-Center` signatures are correct. -/
  sigVC : E.sigVC.Correct
  /-- Commitment scheme is correct. -/
  commit : E.commitScheme.Correct

variable (E : PQEVot F nId nRand mP Candidate TimeStamp PK_E SK_E PK_S SK_S CommitKey Comm Open Sig
  ETCT BallotCT EVCT)

/-! ### Phase 1: Preparation Phase (`main.tex:223-224`) -/

/-- Execute the Preparation Phase (`main.tex:223-224`): generate encryption and signature key pairs
for `RC`, `PO`, `CC`, and `VC`, sample the system MQ map `P`, and draw the commitment parameter. -/
def preparationPhase : ProbComp (PublicParams F nId nRand mP PK_E PK_S CommitKey ×
    SecretKeys SK_E SK_S) := do
  let (pkEncRC, skEncRC) ← E.pkeRC.keyGen
  let (pkEncPO, skEncPO) ← E.pkePO.keyGen
  let (pkEncCC, skEncCC) ← E.pkeCC.keyGen
  let (pkEncVC, skEncVC) ← E.pkeVC.keyGen
  let (pkSigRC, skSigRC) ← E.sigRC.keyGen
  let (pkSigPO, skSigPO) ← E.sigPO.keyGen
  let (pkSigCC, skSigCC) ← E.sigCC.keyGen
  let (pkSigVC, skSigVC) ← E.sigVC.keyGen
  let mqMap ← E.sampleMQ
  let ck ← E.commitScheme.keyGen
  return (⟨pkSigRC, pkSigPO, pkSigCC, pkSigVC, pkEncRC, pkEncPO, pkEncCC, pkEncVC, mqMap, ck⟩,
    ⟨skSigRC, skSigPO, skSigCC, skSigVC, skEncRC, skEncPO, skEncCC, skEncVC⟩)

/-! ### Phase 2: Registration Phase (`main.tex:225-232`) -/

/-- Compute a voter pseudonym `v_p = P(ID || a)` (`main.tex:227`). -/
@[expose] def computePseudonym (P : MQSystem F (nId + nRand) mP) (id : Fin nId → F)
    (a : Fin nRand → F) : Fin mP → F :=
  P.eval (Fin.append id a)

omit [DecidableEq F] in
/-- Pseudonym computation evaluates `P` on the concatenated identity-randomness vector
`Fin.append id a`. -/
theorem computePseudonym_eq_eval_append (P : MQSystem F (nId + nRand) mP) (id : Fin nId → F)
    (a : Fin nRand → F) :
    computePseudonym P id a = P.eval (Fin.append id a) := by
  simp [computePseudonym]

/-- State maintained by `Reg-Center` (`main.tex:187, 231`): registered voter identities and
published certified pseudonyms. -/
@[ext]
structure RegCenterState (F : Type) (nId mP : ℕ) where
  /-- Identities that have already been issued a voting ticket. -/
  registeredIds : List (Fin nId → F)
  /-- All pseudonyms that have obtained certifications (published by `RC`). -/
  certifiedPseudonyms : List (Fin mP → F)

/-- Verify a registration ticket `Ticket(V_u) = (v_p, s_p)` under `pk_{S_RC}`. -/
def ticketValid (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey)
    (t : Ticket F mP Sig) : Bool :=
  E.sigRC.verify pp.pkSigRC t.pseudonym t.signature

/-- Characterization of `ticketValid` in terms of `E.sigRC.verify`. -/
theorem ticketValid_eq (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey)
    (t : Ticket F mP Sig) :
    E.ticketValid pp t = E.sigRC.verify pp.pkSigRC t.pseudonym t.signature := by
  simp [ticketValid]

/-- Execute the Registration Phase for voter `(id, a)` (`main.tex:225-232`). Returns `none` if
the voter is ineligible or already registered; otherwise signs `v_p = P(ID || a)` and records
both `id` and `v_p`. -/
def registerVoter (eligible : (Fin nId → F) → Bool)
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skSigRC : SK_S)
    (st : RegCenterState F nId mP) (id : Fin nId → F) (a : Fin nRand → F) :
    ProbComp (Option (Ticket F mP Sig × RegCenterState F nId mP)) :=
  if eligible id && decide (id ∉ st.registeredIds) then do
    let vp := computePseudonym pp.mqMap id a
    let sp ← E.sigRC.sign skSigRC vp
    let st' : RegCenterState F nId mP :=
      ⟨id :: st.registeredIds, vp :: st.certifiedPseudonyms⟩
    return some (⟨vp, sp⟩, st')
  else
    return none

/-! ### Phase 3: Voting Phase (`main.tex:242-251`) -/

/-- Verify an oblivious signature `Σ = (σ, c, r)` on candidate `cand` (`main.tex:248, 271`):
`Open(cand, c, r) = 1` and `MQS.Ver(cand || c, σ, pk_{S_PO}) = 1`. -/
def verifyObliviousSig (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey)
    (cand : Candidate) (osig : ObliviousSig Sig Comm Open) : Bool :=
  E.commitScheme.verify pp.commitKey cand osig.comm osig.opening &&
    E.sigPO.verify pp.pkSigPO (.ballot cand osig.comm) osig.sig

/-- An oblivious signature verifies when both the commitment opening and `PO` signature verify. -/
theorem verifyObliviousSig_eq_true_of_verify
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (cand : Candidate)
    (osig : ObliviousSig Sig Comm Open)
    (hCommit : E.commitScheme.verify pp.commitKey cand osig.comm osig.opening = true)
    (hSig : E.sigPO.verify pp.pkSigPO (.ballot cand osig.comm) osig.sig = true) :
    E.verifyObliviousSig pp cand osig = true := by
  simp only [verifyObliviousSig, hCommit, hSig, Bool.and_self]

/-- `Poll-Officer` signs `CAN_i || c` for every `i : Fin L` (`main.tex:246-247`). -/
def poSignAllCandidates (skSigPO : SK_S) {L : ℕ} (cands : Fin L → Candidate) (c : Comm) :
    ProbComp (Fin L → Sig) :=
  OracleComp.pi fun i => E.sigPO.sign skSigPO (.ballot (cands i) c)

/-- Voter checks all `L` signatures returned by `PO` (`main.tex:248`). -/
def voterVerifyAllSigs (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey)
    {L : ℕ} (cands : Fin L → Candidate) (c : Comm) (sigs : Fin L → Sig) : Bool :=
  decide (∀ i : Fin L, E.sigPO.verify pp.pkSigPO (.ballot (cands i) c) (sigs i) = true)

/-- Execute the 1-out-of-`L` oblivious signature sub-protocol between voter `V_u` (choosing index
`j : Fin L`) and `Poll-Officer` (`main.tex:246-248`). -/
def obliviousSign (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skSigPO : SK_S)
    {L : ℕ} (cands : Fin L → Candidate) (j : Fin L) :
    ProbComp (Option (ObliviousSig Sig Comm Open)) := do
  let (c, r) ← E.commitScheme.commit pp.commitKey (cands j)
  let sigs ← E.poSignAllCandidates skSigPO cands c
  if E.voterVerifyAllSigs pp cands c sigs then
    return some ⟨sigs j, c, r⟩
  else
    return none

/-- Single replay-checked ticket acceptance step used by `PO` (`main.tex:245`) and `VC`
(`main.tex:264`): accepts a ticket iff it passes `isValid` and is not yet stored in `db`. -/
def acceptTicketStep [DecidableEq Sig]
    (isValid : Ticket F mP Sig → Bool) (db : List (Ticket F mP Sig)) (t : Ticket F mP Sig) :
    Bool × List (Ticket F mP Sig) :=
  if isValid t && decide (t ∉ db) then
    (true, t :: db)
  else
    (false, db)

omit [Field F] in
/-- Branch characterization of `acceptTicketStep`. -/
theorem acceptTicketStep_eq_ite [DecidableEq Sig]
    (isValid : Ticket F mP Sig → Bool) (db : List (Ticket F mP Sig)) (t : Ticket F mP Sig) :
    acceptTicketStep isValid db t =
      if isValid t && decide (t ∉ db) then (true, t :: db) else (false, db) := by
  simp [acceptTicketStep]

/-- Output produced when an honest voter casts a ballot for `cands j` (`main.tex:244-250`):
the encrypted ballot `B_j^u`, the outer ciphertext `EV_u`, the oblivious signature `Σ`, and `PO`'s
signed receipt `σ_{EV_u, PO}`. -/
structure CastBallotOutput (Sig Comm Open BallotCT EVCT : Type) where
  /-- Oblivious signature `Σ = (σ_j, c, r)` on `CAN_j`. -/
  obliviousSig : ObliviousSig Sig Comm Open
  /-- Encrypted ballot `B_j^u = Enc(Σ || CAN_j, pk_{E_CC})`. -/
  ballotCT : BallotCT
  /-- Encrypted cast vote `EV_u = Enc(Ticket || B_j^u, pk_{E_VC})`. -/
  castVoteCT : EVCT
  /-- Receipt `σ_{EV_u, PO}` signed by `Poll-Officer`. -/
  poReceipt : Sig

/-- Honest voting-phase ballot formation after ticket acceptance (`main.tex:246-250`). -/
def castBallot (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skSigPO : SK_S)
    (ticket : Ticket F mP Sig) {L : ℕ} (cands : Fin L → Candidate) (j : Fin L) :
    ProbComp (Option (CastBallotOutput Sig Comm Open BallotCT EVCT)) := do
  match ← E.obliviousSign pp skSigPO cands j with
  | none => return none
  | some osig =>
    let ballotCT ← E.pkeCC.encrypt pp.pkEncCC (osig, cands j)
    let castVoteCT ← E.pkeVC.encrypt pp.pkEncVC (ticket, ballotCT)
    let receipt ← E.sigPO.sign skSigPO (.receipt castVoteCT)
    return some ⟨osig, ballotCT, castVoteCT, receipt⟩

/-! ### Phase 4: Verification Phase (`main.tex:261-266`) -/

/-- State maintained by `Vot-Center` (`main.tex:264`): database of accepted `(Ticket, B_j^u)` pairs
and the public Bulletin Board of published encrypted ballots. -/
@[ext]
structure VotCenterState (F : Type) (mP : ℕ) (Sig BallotCT : Type) where
  /-- Recorded `(Ticket, B_j^u)` database at `VC`. -/
  database : List (Ticket F mP Sig × BallotCT)
  /-- Public Bulletin Board listing published encrypted ballots `B_j^u`. -/
  bulletinBoard : List BallotCT

/-- `Vot-Center` verifies one submitted encrypted ballot `EV_u` (`main.tex:264`): decrypts `EV_u`
to `(ticket, B)`, checks ticket signature validity and non-reuse, stores `(ticket, B)` in its
database, and publishes `B` on the Bulletin Board. -/
def vcVerifyAndPublish [DecidableEq Sig]
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skEncVC : SK_E)
    (st : VotCenterState F mP Sig BallotCT) (ev : EVCT) :
    Option (BallotCT × VotCenterState F mP Sig BallotCT) :=
  match E.pkeVC.decrypt skEncVC ev with
  | none => none
  | some (ticket, ballotCT) =>
    if E.ticketValid pp ticket && decide (ticket ∉ st.database.map Prod.fst) then
      some (ballotCT, ⟨(ticket, ballotCT) :: st.database, ballotCT :: st.bulletinBoard⟩)
    else
      none

/-- Characterization of a successful `vcVerifyAndPublish` step. -/
theorem vcVerifyAndPublish_eq_some_iff [DecidableEq Sig]
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skEncVC : SK_E)
    (st : VotCenterState F mP Sig BallotCT) (ev : EVCT)
    (b : BallotCT) (st' : VotCenterState F mP Sig BallotCT) :
    E.vcVerifyAndPublish pp skEncVC st ev = some (b, st') ↔
      ∃ ticket,
        E.pkeVC.decrypt skEncVC ev = some (ticket, b) ∧
        E.ticketValid pp ticket = true ∧
        ticket ∉ st.database.map Prod.fst ∧
        st' = ⟨(ticket, b) :: st.database, b :: st.bulletinBoard⟩ := by
  unfold vcVerifyAndPublish
  cases hDec : E.pkeVC.decrypt skEncVC ev with
  | none => simp
  | some tb =>
    rcases tb with ⟨ticket, ballotCT⟩
    by_cases hcond : E.ticketValid pp ticket && decide (ticket ∉ st.database.map Prod.fst)
    · simp only [hcond, ite_true, Option.some.injEq, Prod.mk.injEq]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨ticket, ⟨rfl, rfl⟩, hcond.1, hcond.2, rfl⟩
      · rintro ⟨t', ⟨rfl, rfl⟩, -, -, rfl⟩
        exact ⟨rfl, rfl⟩
    · simp only [hcond, Bool.false_eq_true, ite_false, reduceCtorEq, false_iff, not_exists,
        not_and]
      intro t' ht' hv hfresh
      have hp := Option.some.inj ht'
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact False.elim (hcond (by simp [hv, hfresh]))

/-- Voter's recorded-as-cast verification (`main.tex:128, 265`): check whether `B_j^u` appears on
the public Bulletin Board. -/
def voterCheckRecorded [DecidableEq BallotCT] (bulletinBoard : List BallotCT)
    (ballotCT : BallotCT) : Bool :=
  decide (ballotCT ∈ bulletinBoard)

/-- `voterCheckRecorded` accepts iff the ballot appears on the Bulletin Board. -/
theorem voterCheckRecorded_eq_true_iff [DecidableEq BallotCT] (bulletinBoard : List BallotCT)
    (ballotCT : BallotCT) :
    voterCheckRecorded bulletinBoard ballotCT = true ↔ ballotCT ∈ bulletinBoard := by
  simp only [voterCheckRecorded, decide_eq_true_eq]

/-- `voterCheckRecorded` rejects iff the ballot is absent from the Bulletin Board. -/
theorem voterCheckRecorded_eq_false_iff [DecidableEq BallotCT] (bulletinBoard : List BallotCT)
    (ballotCT : BallotCT) :
    voterCheckRecorded bulletinBoard ballotCT = false ↔ ballotCT ∉ bulletinBoard := by
  simp only [voterCheckRecorded, decide_eq_false_iff_not]

/-! ### Phase 5: Tally Phase (`main.tex:268-275`) -/

/-- Decrypt one ballot `B` from the Bulletin Board using `sk_{E_CC}` and verify its oblivious
signature `Σ` for the decrypted candidate (`main.tex:271`). -/
def decryptAndVerifyBallot (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey)
    (skEncCC : SK_E) (ballotCT : BallotCT) : Option Candidate :=
  match E.pkeCC.decrypt skEncCC ballotCT with
  | none => none
  | some (osig, cand) =>
    if E.verifyObliviousSig pp cand osig then some cand else none

/-- Compute the tally for candidate `cand` across a Bulletin Board `BB` (`main.tex:271-272`). -/
def computeTally [DecidableEq Candidate]
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skEncCC : SK_E)
    (bulletinBoard : List BallotCT) (cand : Candidate) : ℕ :=
  (bulletinBoard.filterMap (E.decryptAndVerifyBallot pp skEncCC)).count cand

/-- Empty Bulletin Board yields tally `0` for every candidate. -/
@[simp]
theorem computeTally_nil [DecidableEq Candidate]
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skEncCC : SK_E) (cand : Candidate) :
    E.computeTally pp skEncCC [] cand = 0 := by
  simp [computeTally]

/-- Prepending a ballot that decrypts and verifies to `cand₀` increments `cand₀`'s tally by `1`
and leaves every other candidate unchanged. -/
theorem computeTally_cons_some [DecidableEq Candidate]
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skEncCC : SK_E)
    (bulletinBoard : List BallotCT) (ballotCT : BallotCT) (cand₀ cand : Candidate)
    (hDec : E.decryptAndVerifyBallot pp skEncCC ballotCT = some cand₀) :
    E.computeTally pp skEncCC (ballotCT :: bulletinBoard) cand =
      E.computeTally pp skEncCC bulletinBoard cand + if cand₀ = cand then 1 else 0 := by
  simp only [computeTally, List.filterMap_cons, hDec]
  by_cases h : cand₀ = cand
  · subst h; simp
  · simp [h]

/-- Prepending an invalid ballot (`decryptAndVerifyBallot = none`) does not alter any tally. -/
theorem computeTally_cons_none [DecidableEq Candidate]
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skEncCC : SK_E)
    (bulletinBoard : List BallotCT) (ballotCT : BallotCT) (cand : Candidate)
    (hBad : E.decryptAndVerifyBallot pp skEncCC ballotCT = none) :
    E.computeTally pp skEncCC (ballotCT :: bulletinBoard) cand =
      E.computeTally pp skEncCC bulletinBoard cand := by
  simp only [computeTally, List.filterMap_cons, hBad]

/-- Characterization of `decryptAndVerifyBallot` returning `some cand`. -/
theorem decryptAndVerifyBallot_eq_some_of_decrypt
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skEncCC : SK_E) (ballotCT : BallotCT)
    (osig : ObliviousSig Sig Comm Open) (cand : Candidate)
    (hDec : E.pkeCC.decrypt skEncCC ballotCT = some (osig, cand))
    (hVer : E.verifyObliviousSig pp cand osig = true) :
    E.decryptAndVerifyBallot pp skEncCC ballotCT = some cand := by
  simp only [decryptAndVerifyBallot, hDec, hVer, ite_true]

/-- Characterization of `decryptAndVerifyBallot` returning `none`: either decryption fails or the
oblivious signature fails verification. -/
theorem decryptAndVerifyBallot_eq_none_of_invalid
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skEncCC : SK_E) (ballotCT : BallotCT)
    (h : ∀ osig cand, E.pkeCC.decrypt skEncCC ballotCT = some (osig, cand) →
      E.verifyObliviousSig pp cand osig = false) :
    E.decryptAndVerifyBallot pp skEncCC ballotCT = none := by
  unfold decryptAndVerifyBallot
  cases hDec : E.pkeCC.decrypt skEncCC ballotCT with
  | none => rfl
  | some p =>
    rcases p with ⟨osig, cand⟩
    simp only [h osig cand hDec, Bool.false_eq_true, ite_false]

/-- Public tallied-as-recorded verification after `CC` publishes `sk_{E_CC}` (`main.tex:129, 273`):
anyone can decrypt all ballots on `BB`, verify oblivious signatures, and check whether the
announced tally matches the exact recomputed tally for every candidate. -/
def publicVerifyTally [Fintype Candidate] [DecidableEq Candidate]
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skEncCC : SK_E)
    (bulletinBoard : List BallotCT) (announced : Candidate → ℕ) : Bool :=
  decide (∀ cand, announced cand = E.computeTally pp skEncCC bulletinBoard cand)

/-- Public tally verification succeeds iff the announced tally agrees with `computeTally` on every
candidate. -/
theorem publicVerifyTally_eq_true_iff [Fintype Candidate] [DecidableEq Candidate]
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skEncCC : SK_E)
    (bulletinBoard : List BallotCT) (announced : Candidate → ℕ) :
    E.publicVerifyTally pp skEncCC bulletinBoard announced = true ↔
      ∀ cand, announced cand = E.computeTally pp skEncCC bulletinBoard cand := by
  simp only [publicVerifyTally, decide_eq_true_eq]

/-! ### Correctness and End-to-End Verifiability Theorems (`main.tex:121-132, 222-277`) -/

/-- Preparation phase conditioned on a supplied MQ system `mqMap`, used in MQ-inversion
reductions (Theorems 3 and 5). -/
def preparationWithMQ (mqMap : MQSystem F (nId + nRand) mP) :
    ProbComp (PublicParams F nId nRand mP PK_E PK_S CommitKey × SecretKeys SK_E SK_S) := do
  let (pkEncRC, skEncRC) ← E.pkeRC.keyGen
  let (pkEncPO, skEncPO) ← E.pkePO.keyGen
  let (pkEncCC, skEncCC) ← E.pkeCC.keyGen
  let (pkEncVC, skEncVC) ← E.pkeVC.keyGen
  let (pkSigRC, skSigRC) ← E.sigRC.keyGen
  let (pkSigPO, skSigPO) ← E.sigPO.keyGen
  let (pkSigCC, skSigCC) ← E.sigCC.keyGen
  let (pkSigVC, skSigVC) ← E.sigVC.keyGen
  let ck ← E.commitScheme.keyGen
  return (⟨pkSigRC, pkSigPO, pkSigCC, pkSigVC, pkEncRC, pkEncPO, pkEncCC, pkEncVC, mqMap, ck⟩,
    ⟨skSigRC, skSigPO, skSigCC, skSigVC, skEncRC, skEncPO, skEncCC, skEncVC⟩)

/-- Sampling `preparationPhase` has the same distribution as sampling `mqMap ← sampleMQ` first
and then running `preparationWithMQ mqMap`. -/
theorem eval_preparationPhase_eq_sampleMQ_bind :
    ProbComp.eval E.preparationPhase =
      (ProbComp.eval E.sampleMQ).bind fun mqMap =>
        ProbComp.eval (E.preparationWithMQ mqMap) := by
  simp only [preparationPhase, preparationWithMQ, ProbComp.eval_bind, ProbComp.eval_pure]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, k4, 2, k5, 2, k6, 2, k7]; rw [PMF.bind_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, k4, 2, k5, 2, k6]; rw [PMF.bind_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, k4, 2, k5]; rw [PMF.bind_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, k4]; rw [PMF.bind_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3]; rw [PMF.bind_comm]
  conv_lhs => enter [2, k1, 2, k2]; rw [PMF.bind_comm]
  conv_lhs => enter [2, k1]; rw [PMF.bind_comm]
  rw [PMF.bind_comm]

/-- Support lemma: `preparationWithMQ mqMap` always preserves `pp.mqMap = mqMap`. -/
theorem mqMap_eq_of_mem_support_preparationWithMQ {mqMap : MQSystem F (nId + nRand) mP}
    {pp : PublicParams F nId nRand mP PK_E PK_S CommitKey} {sk : SecretKeys SK_E SK_S}
    (h : (pp, sk) ∈ (ProbComp.eval (E.preparationWithMQ mqMap)).support) :
    pp.mqMap = mqMap := by
  simp only [preparationWithMQ, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at h
  rcases h with ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, hpp, -⟩
  subst hpp
  rfl

/-- Ticket-independent marginal of `castBallot` observed by `Count-Center`: runs `obliviousSign`
and encrypts `(Σ, CAN_j)` under `pk_{E_CC}`. -/
def ccCastMarginal (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey)
    (skSigPO : SK_S) {L : ℕ} (cands : Fin L → Candidate) (j : Fin L) :
    ProbComp (Option (BallotCT × ObliviousSig Sig Comm Open × Candidate)) := do
  match ← E.obliviousSign pp skSigPO cands j with
  | none => return none
  | some osig =>
    let ballotCT ← E.pkeCC.encrypt pp.pkEncCC (osig, cands j)
    return some (ballotCT, osig, cands j)

/-- Marginalizing `castBallot` down to `(ballotCT, obliviousSig)` does not depend on the voter
ticket `(v_p, s_p)` because `castVoteCT` and `poReceipt` are discarded. -/
theorem eval_castBallot_map_cc (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey)
    (skSigPO : SK_S) (ticket : Ticket F mP Sig) {L : ℕ} (cands : Fin L → Candidate) (j : Fin L) :
    ProbComp.eval
        ((fun optOut : Option (CastBallotOutput Sig Comm Open BallotCT EVCT) =>
          optOut.map fun o => (o.ballotCT, o.obliviousSig, cands j)) <$>
          E.castBallot pp skSigPO ticket cands j) =
      ProbComp.eval (E.ccCastMarginal pp skSigPO cands j) := by
  simp only [castBallot, ccCastMarginal, ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
  congr 1; funext optOsig
  cases optOsig with
  | none => simp
  | some osig =>
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Option.map_some]
    congr 1; funext ballotCT
    simp_rw [PMF.bind_const]

/-- Support characterization for `preparationPhase`: every generated key pair and commitment key
lies in the support of its underlying primitive's key generator. -/
theorem mem_support_preparationPhase
    {pp : PublicParams F nId nRand mP PK_E PK_S CommitKey} {sk : SecretKeys SK_E SK_S}
    (h : (pp, sk) ∈ (ProbComp.eval E.preparationPhase).support) :
    (pp.pkEncPO, sk.skEncPO) ∈ (ProbComp.eval E.pkePO.keyGen).support ∧
    (pp.pkEncCC, sk.skEncCC) ∈ (ProbComp.eval E.pkeCC.keyGen).support ∧
    (pp.pkEncVC, sk.skEncVC) ∈ (ProbComp.eval E.pkeVC.keyGen).support ∧
    (pp.pkSigRC, sk.skSigRC) ∈ (ProbComp.eval E.sigRC.keyGen).support ∧
    (pp.pkSigPO, sk.skSigPO) ∈ (ProbComp.eval E.sigPO.keyGen).support ∧
    (pp.pkSigVC, sk.skSigVC) ∈ (ProbComp.eval E.sigVC.keyGen).support ∧
    pp.commitKey ∈ (ProbComp.eval E.commitScheme.keyGen).support := by
  simp only [preparationPhase, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at h
  rcases h with ⟨kERC, -, kEPO, hEPO, kECC, hECC, kEVC, hEVC, kSRC, hSRC, kSPO, hSPO, kSCC, -,
    kSVC, hSVC, mq, -, ck, hck, hpp, hsk⟩
  subst hpp; subst hsk
  exact ⟨hEPO, hECC, hEVC, hSRC, hSPO, hSVC, hck⟩

/-- **Registration correctness**: for any supported preparation output and any eligible unregistered
voter `(id, a)`, `registerVoter` succeeds with a valid ticket `(v_p, s_p)` and publishes `v_p` in
`certifiedPseudonyms`. -/
theorem registration_correct (hCorr : E.Correct)
    {pp : PublicParams F nId nRand mP PK_E PK_S CommitKey} {sk : SecretKeys SK_E SK_S}
    (hPrep : (pp, sk) ∈ (ProbComp.eval E.preparationPhase).support)
    (eligible : (Fin nId → F) → Bool) (st : RegCenterState F nId mP)
    (id : Fin nId → F) (a : Fin nRand → F)
    (hElig : eligible id = true) (hFresh : id ∉ st.registeredIds)
    {res : Option (Ticket F mP Sig × RegCenterState F nId mP)}
    (hRes : res ∈ (ProbComp.eval (E.registerVoter eligible pp sk.skSigRC st id a)).support) :
    ∃ ticket st',
      res = some (ticket, st') ∧
      ticket.pseudonym = computePseudonym pp.mqMap id a ∧
      E.ticketValid pp ticket = true ∧
      ticket.pseudonym ∈ st'.certifiedPseudonyms := by
  have hSRC := (E.mem_support_preparationPhase hPrep).2.2.2.1
  simp only [registerVoter, hElig, hFresh, not_false_eq_true, decide_true, Bool.and_self,
    ite_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hRes
  obtain ⟨sp, hsp, rfl⟩ := hRes
  refine ⟨⟨computePseudonym pp.mqMap id a, sp⟩, _, rfl, rfl, ?_, List.mem_cons_self⟩
  exact hCorr.sigRC (pp.pkSigRC, sk.skSigRC) hSRC _ sp hsp

/-- **Oblivious-signature correctness**: under `PQEVot.Correct`, every outcome of `obliviousSign`
succeeds (`some Σ`) and verifies under `verifyObliviousSig`. -/
theorem obliviousSign_correct (hCorr : E.Correct)
    {pp : PublicParams F nId nRand mP PK_E PK_S CommitKey} {sk : SecretKeys SK_E SK_S}
    (hPrep : (pp, sk) ∈ (ProbComp.eval E.preparationPhase).support)
    {L : ℕ} (cands : Fin L → Candidate) (j : Fin L)
    {res : Option (ObliviousSig Sig Comm Open)}
    (hRes : res ∈ (ProbComp.eval (E.obliviousSign pp sk.skSigPO cands j)).support) :
    ∃ osig, res = some osig ∧ E.verifyObliviousSig pp (cands j) osig = true := by
  have hSPO := (E.mem_support_preparationPhase hPrep).2.2.2.2.1
  have hCK := (E.mem_support_preparationPhase hPrep).2.2.2.2.2.2
  simp only [obliviousSign, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hRes
  obtain ⟨⟨c, r⟩, hcr, sigs, hsigs, hout⟩ := hRes
  have hall : ∀ i : Fin L, E.sigPO.verify pp.pkSigPO (.ballot (cands i) c) (sigs i) = true := by
    intro i
    have hi : sigs i ∈ (ProbComp.eval (E.sigPO.sign sk.skSigPO (.ballot (cands i) c))).support :=
      (ProbComp.mem_support_pi_iff _ sigs).mp hsigs i
    exact hCorr.sigPO (pp.pkSigPO, sk.skSigPO) hSPO (.ballot (cands i) c) (sigs i) hi
  have hvAll : E.voterVerifyAllSigs pp cands c sigs = true := by
    simp only [voterVerifyAllSigs, decide_eq_true_eq]
    exact hall
  simp only [hvAll, ite_true, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
  subst hout
  refine ⟨⟨sigs j, c, r⟩, rfl, ?_⟩
  simp only [verifyObliviousSig, Bool.and_eq_true]
  exact ⟨hCorr.commit pp.commitKey hCK (cands j) c r hcr, hall j⟩

/-- **Cast-as-intended correctness** (`main.tex:126`): every ballot output by `castBallot`
decrypts under `sk_{E_CC}` to the voter's chosen candidate `cands j`, passes oblivious-signature
verification, decrypts under `sk_{E_VC}` to `(ticket, ballotCT)`, and carries a valid `PO`
receipt. -/
theorem castAsIntended_correct (hCorr : E.Correct)
    {pp : PublicParams F nId nRand mP PK_E PK_S CommitKey} {sk : SecretKeys SK_E SK_S}
    (hPrep : (pp, sk) ∈ (ProbComp.eval E.preparationPhase).support)
    (ticket : Ticket F mP Sig) {L : ℕ} (cands : Fin L → Candidate) (j : Fin L)
    {res : Option (CastBallotOutput Sig Comm Open BallotCT EVCT)}
    (hRes : res ∈ (ProbComp.eval (E.castBallot pp sk.skSigPO ticket cands j)).support) :
    ∃ out,
      res = some out ∧
      E.decryptAndVerifyBallot pp sk.skEncCC out.ballotCT = some (cands j) ∧
      E.pkeVC.decrypt sk.skEncVC out.castVoteCT = some (ticket, out.ballotCT) ∧
      E.sigPO.verify pp.pkSigPO (.receipt out.castVoteCT) out.poReceipt = true := by
  have hKeys := E.mem_support_preparationPhase hPrep
  have hECC := hKeys.2.1
  have hEVC := hKeys.2.2.1
  have hSPO := hKeys.2.2.2.2.1
  simp only [castBallot, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hRes
  obtain ⟨optOsig, hoptOsig, hrest⟩ := hRes
  obtain ⟨osig, rfl, hosigValid⟩ := E.obliviousSign_correct hCorr hPrep cands j hoptOsig
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hrest
  obtain ⟨ballotCT, hBallot, castVoteCT, hEV, receipt, hReceipt, rfl⟩ := hrest
  refine ⟨⟨osig, ballotCT, castVoteCT, receipt⟩, rfl, ?_, ?_, ?_⟩
  · have hDec := hCorr.pkeCC (pp.pkEncCC, sk.skEncCC) hECC (osig, cands j) ballotCT hBallot
    simp only [decryptAndVerifyBallot, hDec, hosigValid, ite_true]
  · exact hCorr.pkeVC (pp.pkEncVC, sk.skEncVC) hEVC (ticket, ballotCT) castVoteCT hEV
  · exact hCorr.sigPO (pp.pkSigPO, sk.skSigPO) hSPO (.receipt castVoteCT) receipt hReceipt

/-- **Recorded-as-cast correctness** (`main.tex:128, 264-265`): when `VC` verifies an honestly cast
ballot `EV_u` carrying a valid unused ticket, `vcVerifyAndPublish` records `ballotCT` on the
Bulletin Board so that `voterCheckRecorded` returns `true`. -/
theorem recordedAsCast_correct [DecidableEq Sig] [DecidableEq BallotCT]
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skEncVC : SK_E)
    (st : VotCenterState F mP Sig BallotCT) (ticket : Ticket F mP Sig)
    (ballotCT : BallotCT) (ev : EVCT)
    (hDec : E.pkeVC.decrypt skEncVC ev = some (ticket, ballotCT))
    (hValid : E.ticketValid pp ticket = true)
    (hFresh : ticket ∉ st.database.map Prod.fst) :
    ∃ st',
      E.vcVerifyAndPublish pp skEncVC st ev = some (ballotCT, st') ∧
      voterCheckRecorded st'.bulletinBoard ballotCT = true := by
  refine ⟨⟨(ticket, ballotCT) :: st.database, ballotCT :: st.bulletinBoard⟩, ?_, ?_⟩
  · simp only [vcVerifyAndPublish, hDec, hValid, hFresh, not_false_eq_true, decide_true,
      Bool.and_self, ite_true]
  · simp only [voterCheckRecorded, List.mem_cons, true_or, decide_true]

/-- **Tallied-as-recorded correctness** (`main.tex:129, 270-274`): if a Bulletin Board `BB`
consists of honestly formed ballots decrypting and verifying to the candidate list `votes`, then
`computeTally` equals `votes.count` for every candidate and `publicVerifyTally` accepts the honest
tally. -/
theorem talliedAsRecorded_correct [Fintype Candidate] [DecidableEq Candidate]
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skEncCC : SK_E)
    (bulletinBoard : List BallotCT) (votes : List Candidate)
    (hMatch : List.Forall₂
      (fun b c => E.decryptAndVerifyBallot pp skEncCC b = some c) bulletinBoard votes) :
    (∀ cand, E.computeTally pp skEncCC bulletinBoard cand = votes.count cand) ∧
      E.publicVerifyTally pp skEncCC bulletinBoard (fun cand => votes.count cand) = true := by
  have hFilter : bulletinBoard.filterMap (E.decryptAndVerifyBallot pp skEncCC) = votes := by
    induction hMatch with
    | nil => rfl
    | cons hhead _ ih => simp only [List.filterMap_cons, hhead, ih]
  have hCount : ∀ cand, E.computeTally pp skEncCC bulletinBoard cand = votes.count cand := by
    intro cand
    simp only [computeTally, hFilter]
  refine ⟨hCount, ?_⟩
  rw [E.publicVerifyTally_eq_true_iff]
  intro cand
  exact (hCount cand).symm

end PQEVot

/-! ### Section 5 Performance and Storage Overhead Analysis (`main.tex:333-370`, Tables 1–2) -/

/-- Run-time weights for the primitive operations of `E2E-PQ-EVot` (`main.tex:337`). -/
@[ext]
structure OpWeights where
  /-- Cost `T_{kg-sig}` of one `MQS.Kg` invocation. -/
  tKgSig : ℕ
  /-- Cost `T_{kg-enc}` of one `MQE.Kg` invocation. -/
  tKgEnc : ℕ
  /-- Cost `T_{eval}` of evaluating the multivariate polynomial system `P`. -/
  tEval : ℕ
  /-- Cost `T_{enc}` of one `MQE.Enc` invocation. -/
  tEnc : ℕ
  /-- Cost `T_{dec}` of one `MQE.Dec` invocation. -/
  tDec : ℕ
  /-- Cost `T_{sig}` of one `MQS.Sign` invocation. -/
  tSig : ℕ
  /-- Cost `T_{ver}` of one `MQS.Ver` invocation. -/
  tVer : ℕ

/-- Per-phase primitive operation counts derived directly from the protocol description
(`main.tex:223-275, 337`). -/
@[ext]
structure PhaseOpCounts where
  /-- Number of `MQS.Kg` calls. -/
  kgSig : ℕ := 0
  /-- Number of `MQE.Kg` calls. -/
  kgEnc : ℕ := 0
  /-- Number of MQ system evaluations. -/
  evalMQ : ℕ := 0
  /-- Number of `MQE.Enc` calls. -/
  enc : ℕ := 0
  /-- Number of `MQE.Dec` calls. -/
  dec : ℕ := 0
  /-- Number of `MQS.Sign` calls. -/
  sig : ℕ := 0
  /-- Number of `MQS.Ver` calls. -/
  ver : ℕ := 0

/-- Evaluate total computational cost of a phase under weights `w`. -/
@[expose] def PhaseOpCounts.totalCost (c : PhaseOpCounts) (w : OpWeights) : ℕ :=
  c.kgSig * w.tKgSig + c.kgEnc * w.tKgEnc + c.evalMQ * w.tEval +
    c.enc * w.tEnc + c.dec * w.tDec + c.sig * w.tSig + c.ver * w.tVer

/-- Operation counts of the Preparation Phase (`main.tex:223-224, 337, 347`). -/
def preparationOps : PhaseOpCounts := { kgSig := 4, kgEnc := 4 }

/-- Operation counts of the Registration Phase per voter (`main.tex:227-230, 337, 348`). -/
def registrationOps : PhaseOpCounts := { evalMQ := 1, sig := 1 }

/-- Operation counts of the Voting Phase per voter for `L` candidates
(`main.tex:244-250, 337, 349`). -/
def votingOps (L : ℕ) : PhaseOpCounts := { enc := 3, dec := 1, sig := L + 1, ver := L + 1 }

/-- Operation counts of the Verification Phase per ballot (`main.tex:264, 337`): one `MQE.Dec` and
one `MQS.Ver` (noting that Table 1 at `main.tex:350` prints `T_{dec} + T_{sig}` as a typographical
slip contradicting `main.tex:337`). -/
def verificationOps : PhaseOpCounts := { dec := 1, ver := 1 }

/-- Operation counts of the Tally Phase per ballot (`main.tex:271, 337, 351`). -/
def tallyOps : PhaseOpCounts := { dec := 1, ver := 1 }

/-- Preparation Phase runtime equals `4 * T_{kg-sig} + 4 * T_{kg-enc}` (Table 1, `main.tex:347`). -/
theorem preparation_cost (w : OpWeights) :
    preparationOps.totalCost w = 4 * w.tKgSig + 4 * w.tKgEnc := by
  simp [PhaseOpCounts.totalCost, preparationOps]

/-- Registration Phase runtime equals `T_{eval} + T_{sig}` (Table 1, `main.tex:348`). -/
theorem registration_cost (w : OpWeights) :
    registrationOps.totalCost w = w.tEval + w.tSig := by
  simp [PhaseOpCounts.totalCost, registrationOps]

/-- Voting Phase runtime equals `3 * T_{enc} + (L + 1) * T_{sig} + (L + 1) * T_{ver} + T_{dec}`
(Table 1, `main.tex:349`). -/
theorem voting_cost (L : ℕ) (w : OpWeights) :
    (votingOps L).totalCost w =
      3 * w.tEnc + (L + 1) * w.tSig + (L + 1) * w.tVer + w.tDec := by
  simp only [PhaseOpCounts.totalCost, votingOps]
  omega

/-- Verification Phase runtime per `main.tex:264, 337` equals `T_{dec} + T_{ver}` (whereas Table 1
at `main.tex:350` prints `T_{dec} + T_{sig}`). -/
theorem verification_cost (w : OpWeights) :
    verificationOps.totalCost w = w.tDec + w.tVer := by
  simp [PhaseOpCounts.totalCost, verificationOps]

/-- Tally Phase runtime equals `T_{dec} + T_{ver}` (Table 1, `main.tex:351`). -/
theorem tally_cost (w : OpWeights) :
    tallyOps.totalCost w = w.tDec + w.tVer := by
  simp [PhaseOpCounts.totalCost, tallyOps]

/-- Component bit-length weights for Table 2 (`main.tex:339, 358-370`). -/
@[ext]
structure StorageWeights where
  /-- Signature size `|S|`. -/
  sigSize : ℕ
  /-- Ciphertext size `|E|`. -/
  encSize : ℕ
  /-- Encryption secret key size `|SK-E|`. -/
  skEncSize : ℕ
  /-- Encryption public key size `|PK-E|`. -/
  pkEncSize : ℕ
  /-- Signature secret key size `|SK-S|`. -/
  skSigSize : ℕ
  /-- Signature public key size `|PK-S|`. -/
  pkSigSize : ℕ
  /-- Commitment size `|Commit|`. -/
  commitSize : ℕ
  /-- Size `|P|` of the public MQ system `P`. -/
  mqMapSize : ℕ

/-- Total key material across all four authorities `RC`, `PO`, `CC`, `VC` matches Table 2's
expression `4|SK-E| + 4|PK-E| + 4|SK-S| + 4|PK-S|` (`main.tex:365`), whereas the public parameter
`pp` defined in `main.tex:224` contains only the public keys and `P`. -/
def totalAuthorityKeyStorage (w : StorageWeights) : ℕ :=
  4 * w.skEncSize + 4 * w.pkEncSize + 4 * w.skSigSize + 4 * w.pkSigSize

/-- Size of the public parameter `pp` as defined in `main.tex:224`. -/
def publicParamStorage (w : StorageWeights) : ℕ :=
  4 * w.pkEncSize + 4 * w.pkSigSize + w.mqMapSize

/-- Size of the vote `(σ_j, c)` (`|S| + |Commit|`, Table 2, `main.tex:366`). -/
def voteStorage (w : StorageWeights) : ℕ :=
  w.sigSize + w.commitSize

/-- Exact discrepancy between Table 2's `pp` size expression (`main.tex:365`) and the actual
public-parameter size (`main.tex:224`) when secret keys are nonzero and `mqMapSize = 0`. -/
theorem totalAuthorityKeyStorage_gt_publicParamStorage (w : StorageWeights)
    (hSecret : w.mqMapSize < 4 * w.skEncSize + 4 * w.skSigSize) :
    publicParamStorage w < totalAuthorityKeyStorage w := by
  simp only [publicParamStorage, totalAuthorityKeyStorage]
  omega

end Papers.arxiv_2512_17613
