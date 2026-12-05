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

public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import Papers.arxiv_2512_17613.Protocol
import CslibFrontier.Probability.PMF.Bind

/-!
# Theorem 5: Security Against Collusion Attacks (`main.tex:325-331`)

This module formalizes **Theorem 5** (`main.tex:325-331`) of Srivastava et al.
(`arXiv:2512.17613`), analyzing collusion among `Poll-Officer` (`PO`), `Count-Center` (`CC`), and
`Vot-Center` (`VC`) while `Reg-Center` (`RC`) remains honest:

1. **Voter-identity privacy under full `(PO, CC, VC)` collusion**
   (`theorem_5_collusion_mq_inversion_reduction`, `theorem_5_collusion_mq_inversion_negligible`):
   even when `PO`, `CC`, and `VC` pool all six of their secret keys together with the full
   ticket and voting-phase transcript, recovering a preimage `(id', a')` of `v_p = P(id || a)`
   reduces identically to `mqInversionExperiment`.
2. **Ticket-backed unforgeability under `(PO, CC, VC)` collusion**
   (`theorem_5_collusion_ticket_unforgeability`, `theorem_5_collusion_ticket_negligible`):
   even with all six secret keys of `(PO, CC, VC)`, forging an `RC`-signed ticket `(v_p*, s_p*)`
   for any uncertified pseudonym or non-participating voter reduces identically to
   `E.sigRC.eufCmaExperiment`.
3. **Full-turnout fake-ballot detection**
   (`theorem_5_collusion_full_turnout_ballot_stuffing_detected`): when all certified voters cast
   distinct ballots and verify recorded-as-cast, any injected fake ballot forces
   `certifiedPseudonyms.length < bulletinBoard.length`, deterministically exposing collusion.
4. **Abstention-gap counterexample (Formalization Note for `main.tex:329`)**
   (`theorem_5_collusion_abstention_stuffing_counterexample`): under the literal un-ticketed
   Bulletin Board publication (`main.tex:264`) and Tally verification (`main.tex:270-274`) rules,
   whenever at least one certified voter abstains (`bulletinBoard.length < certified.length`),
   colluding `(PO, VC, CC)` holding `sk_{S_PO}` can fabricate a valid ballot `bFake` for any
   candidate and prepend it to `bulletinBoard` so that every honest voter's recorded-as-cast check,
   the certified-pseudonym count bound, and `publicVerifyTally` all pass while strictly changing
   the tally. Together with Parts 2 and 3, this sharply characterizes the exact additional
   requirement (full turnout or ticket-backed public auditing) needed for Theorem 5's fake-ballot
   claim.

## Main definitions

* `Papers.arxiv_2512_17613.PQEVot.CollusionView`, `collusionIdentityRecoveryExperiment`,
  `collusionToMQInverter`
* `Papers.arxiv_2512_17613.PQEVot.CollusionTicketSetup`, `collusionTicketAttackExperiment`,
  `collusionToRCSigForger`

## Main results

* `Papers.arxiv_2512_17613.PQEVot.theorem_5_collusion_mq_inversion_reduction`
* `Papers.arxiv_2512_17613.PQEVot.theorem_5_collusion_mq_inversion_negligible`
* `Papers.arxiv_2512_17613.PQEVot.theorem_5_collusion_ticket_unforgeability`
* `Papers.arxiv_2512_17613.PQEVot.theorem_5_collusion_full_turnout_ballot_stuffing_detected`
* `Papers.arxiv_2512_17613.PQEVot.theorem_5_collusion_abstention_stuffing_counterexample`
-/

public section

namespace Papers.arxiv_2512_17613

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

namespace PQEVot

/-! ### Collusion Views and Setup Structures -/

/-- Pooled view of colluding `PO`, `CC`, and `VC` (`main.tex:329`): public parameters `pp`, all
six secret keys of `PO`, `CC`, and `VC`, the voter's ticket `(v_p, s_p)`, and the entire
voting-phase output `(Σ, B_j^u, EV_u, σ_{EV_u, PO})`. -/
structure CollusionView (F : Type) [Field F] (nId nRand mP : ℕ)
    (PK_E SK_E PK_S SK_S CommitKey Comm Open Sig BallotCT EVCT : Type) where
  /-- System public parameters `pp`. -/
  publicParams : PublicParams F nId nRand mP PK_E PK_S CommitKey
  /-- `PO` decryption key `sk_{E_PO}`. -/
  skEncPO : SK_E
  /-- `PO` signing key `sk_{S_PO}`. -/
  skSigPO : SK_S
  /-- `CC` decryption key `sk_{E_CC}`. -/
  skEncCC : SK_E
  /-- `CC` signing key `sk_{S_CC}`. -/
  skSigCC : SK_S
  /-- `VC` decryption key `sk_{E_VC}`. -/
  skEncVC : SK_E
  /-- `VC` signing key `sk_{S_VC}`. -/
  skSigVC : SK_S
  /-- Voter ticket `Ticket(V_u) = (v_p, s_p)`. -/
  ticket : Ticket F mP Sig
  /-- Full cast ballot transcript if voting succeeded. -/
  castOutput : Option (CastBallotOutput Sig Comm Open BallotCT EVCT)

/-- Collusion setup containing `pp` and all six secret keys of `PO`, `CC`, and `VC` (everything
except `RC`'s secret keys). -/
structure CollusionTicketSetup (F : Type) [Field F] (nId nRand mP : ℕ)
    (PK_E SK_E PK_S SK_S CommitKey : Type) where
  /-- Public parameters `pp`. -/
  publicParams : PublicParams F nId nRand mP PK_E PK_S CommitKey
  /-- `PO` decryption key `sk_{E_PO}`. -/
  skEncPO : SK_E
  /-- `PO` signing key `sk_{S_PO}`. -/
  skSigPO : SK_S
  /-- `CC` decryption key `sk_{E_CC}`. -/
  skEncCC : SK_E
  /-- `CC` signing key `sk_{S_CC}`. -/
  skSigCC : SK_S
  /-- `VC` decryption key `sk_{E_VC}`. -/
  skEncVC : SK_E
  /-- `VC` signing key `sk_{S_VC}`. -/
  skSigVC : SK_S

variable {F : Type} [Field F] [DecidableEq F] {nId nRand mP : ℕ}
variable {Candidate TimeStamp PK_E SK_E PK_S SK_S CommitKey Comm Open Sig ETCT BallotCT EVCT : Type}
variable (E : PQEVot F nId nRand mP Candidate TimeStamp PK_E SK_E PK_S SK_S CommitKey Comm Open Sig
  ETCT BallotCT EVCT)

/-! ### Part 5a: Voter-Identity Privacy Against Full `(PO, CC, VC)` Collusion -/

/-- Identity-recovery experiment against colluding `(PO, CC, VC)` (`main.tex:329`): run honest
preparation, sample voter `(id, a)`, sign `v_p = P(id || a)` under `RC`, run honest `castBallot`,
give the entire pooled `CollusionView` to `A`, and accept iff `A` recovers a valid preimage
`(id', a')` with `P(id' || a') = v_p`. -/
def collusionIdentityRecoveryExperiment
    (sampleId : ProbComp (Fin nId → F)) (sampleRand : ProbComp (Fin nRand → F))
    {L : ℕ} (cands : Fin L → Candidate) (j : Fin L)
    (A : CollusionView F nId nRand mP PK_E SK_E PK_S SK_S CommitKey Comm Open Sig BallotCT EVCT →
      ProbComp ((Fin nId → F) × (Fin nRand → F))) : Experiment := do
  let (pp, sk) ← E.preparationPhase
  let id ← sampleId
  let a ← sampleRand
  let vp := computePseudonym pp.mqMap id a
  let sp ← E.sigRC.sign sk.skSigRC vp
  let ticket : Ticket F mP Sig := ⟨vp, sp⟩
  let optOut ← E.castBallot pp sk.skSigPO ticket cands j
  let view :
      CollusionView F nId nRand mP PK_E SK_E PK_S SK_S CommitKey Comm Open Sig BallotCT EVCT :=
    ⟨pp, sk.skEncPO, sk.skSigPO, sk.skEncCC, sk.skSigCC, sk.skEncVC, sk.skSigVC, ticket, optOut⟩
  let (id', a') ← A view
  return decide (computePseudonym pp.mqMap id' a' = vp)

/-- Explicit MQ inverter constructed from a colluding `(PO, CC, VC)` adversary `A`: given
`(P, v_p)`, generate all authority keys, sign `v_p` with `sk_{S_RC}`, run `castBallot` with
`(v_p, s_p)`, invoke `A` on the full pooled `CollusionView`, and output `Fin.append id' a'`. -/
def collusionToMQInverter {L : ℕ} (cands : Fin L → Candidate) (j : Fin L)
    (A : CollusionView F nId nRand mP PK_E SK_E PK_S SK_S CommitKey Comm Open Sig BallotCT EVCT →
      ProbComp ((Fin nId → F) × (Fin nRand → F)))
    (mqMap : MQSystem F (nId + nRand) mP) (vp : Fin mP → F) :
    ProbComp (Fin (nId + nRand) → F) := do
  let (pp, sk) ← E.preparationWithMQ mqMap
  let sp ← E.sigRC.sign sk.skSigRC vp
  let ticket : Ticket F mP Sig := ⟨vp, sp⟩
  let optOut ← E.castBallot pp sk.skSigPO ticket cands j
  let view :
      CollusionView F nId nRand mP PK_E SK_E PK_S SK_S CommitKey Comm Open Sig BallotCT EVCT :=
    ⟨pp, sk.skEncPO, sk.skSigPO, sk.skEncCC, sk.skSigCC, sk.skEncVC, sk.skSigVC, ticket, optOut⟩
  let (id', a') ← A view
  return Fin.append id' a'

/-- **Theorem 5 (`main.tex:325-331`), Part 1 — Voter-identity privacy under `(PO, CC, VC)`
collusion**: even with all six secret keys of `PO`, `CC`, and `VC` and the full ballot transcript,
recovering a preimage `(id', a')` of `v_p = P(id || a)` has the exact same success probability as
`collusionToMQInverter` in `mqInversionExperiment`. -/
theorem theorem_5_collusion_mq_inversion_reduction
    (sampleId : ProbComp (Fin nId → F)) (sampleRand : ProbComp (Fin nRand → F))
    {L : ℕ} (cands : Fin L → Candidate) (j : Fin L)
    (A : CollusionView F nId nRand mP PK_E SK_E PK_S SK_S CommitKey Comm Open Sig BallotCT EVCT →
      ProbComp ((Fin nId → F) × (Fin nRand → F))) :
    Experiment.succProbability
        (E.collusionIdentityRecoveryExperiment sampleId sampleRand cands j A) =
      Experiment.succProbability
        (mqInversionExperiment E.sampleMQ
          (do let id ← sampleId; let a ← sampleRand; return Fin.append id a)
          (E.collusionToMQInverter cands j A)) := by
  have hEval :
      ProbComp.eval (E.collusionIdentityRecoveryExperiment sampleId sampleRand cands j A) =
        ProbComp.eval
          (mqInversionExperiment E.sampleMQ
            (do let id ← sampleId; let a ← sampleRand; return Fin.append id a)
            (E.collusionToMQInverter cands j A)) := by
    rw [eval_mqInversionExperiment]
    simp only [collusionIdentityRecoveryExperiment, collusionToMQInverter, ProbComp.eval_bind,
      E.eval_preparationPhase_eq_sampleMQ_bind, PMF.bind_bind, ProbComp.eval_pure, PMF.pure_bind,
      PMF.map_bind, PMF.pure_map]
    congr 1; funext mqMap
    rw [PMF.bind_comm]
    congr 1; funext id
    rw [PMF.bind_comm]
    congr 1; funext a
    refine PMF.bind_congr_on_support _ _ _ fun ⟨pp, sk⟩ hps => ?_
    have hmq := E.mqMap_eq_of_mem_support_preparationWithMQ hps
    simp only [computePseudonym_eq_eval_append, hmq]
    congr 1; funext sp
    congr 1; funext optOut
    congr 1; funext ⟨id', a'⟩
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, MQSystem.isSolution_shiftTarget_iff]
  simp only [Experiment.succProbability, hEval]

/-- Asymptotic MQ-hardness corollary of **Theorem 5, Part 1**: if MQ inversion against
`collusionToMQInverter` is `Negligible`, then colluding `(PO, CC, VC)` recover a voter preimage
with `Negligible` probability. -/
theorem theorem_5_collusion_mq_inversion_negligible
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    {nId nRand mP : ℕ → ℕ}
    {Candidate TimeStamp PK_E SK_E PK_S SK_S CommitKey Comm Open Sig ETCT BallotCT EVCT :
      ℕ → Type}
    (E : ∀ κ, PQEVot (F κ) (nId κ) (nRand κ) (mP κ) (Candidate κ) (TimeStamp κ) (PK_E κ) (SK_E κ)
      (PK_S κ) (SK_S κ) (CommitKey κ) (Comm κ) (Open κ) (Sig κ) (ETCT κ) (BallotCT κ) (EVCT κ))
    (sampleId : ∀ κ, ProbComp (Fin (nId κ) → F κ))
    (sampleRand : ∀ κ, ProbComp (Fin (nRand κ) → F κ))
    {L : ℕ → ℕ} (cands : ∀ κ, Fin (L κ) → Candidate κ) (j : ∀ κ, Fin (L κ))
    (A : ∀ κ, CollusionView (F κ) (nId κ) (nRand κ) (mP κ) (PK_E κ) (SK_E κ) (PK_S κ) (SK_S κ)
      (CommitKey κ) (Comm κ) (Open κ) (Sig κ) (BallotCT κ) (EVCT κ) →
      ProbComp ((Fin (nId κ) → F κ) × (Fin (nRand κ) → F κ)))
    (hMQ :
      Negligible fun κ =>
        Experiment.succProbability
          (mqInversionExperiment (E κ).sampleMQ
            (do let id ← sampleId κ; let a ← sampleRand κ; return Fin.append id a)
            ((E κ).collusionToMQInverter (cands κ) (j κ) (A κ)))) :
    Negligible fun κ =>
      Experiment.succProbability
        ((E κ).collusionIdentityRecoveryExperiment (sampleId κ) (sampleRand κ) (cands κ) (j κ)
          (A κ)) := by
  have heq :
      (fun κ =>
        Experiment.succProbability
          ((E κ).collusionIdentityRecoveryExperiment (sampleId κ) (sampleRand κ) (cands κ) (j κ)
            (A κ))) =
      fun κ =>
        Experiment.succProbability
          (mqInversionExperiment (E κ).sampleMQ
            (do let id ← sampleId κ; let a ← sampleRand κ; return Fin.append id a)
            ((E κ).collusionToMQInverter (cands κ) (j κ) (A κ))) := by
    funext κ
    exact (E κ).theorem_5_collusion_mq_inversion_reduction
      (sampleId κ) (sampleRand κ) (cands κ) (j κ) (A κ)
  rw [heq]
  exact hMQ

/-! ### Part 5b: Unforgeability of `RC`-Signed Tickets Under `(PO, CC, VC)` Collusion -/

/-- Generate the collusion setup conditioned on `RC`'s signature public key `pkSigRC`. -/
def sampleCollusionTicketSetup (pkSigRC : PK_S) :
    ProbComp (CollusionTicketSetup F nId nRand mP PK_E SK_E PK_S SK_S CommitKey) := do
  let (pkEncRC, _) ← E.pkeRC.keyGen
  let (pkEncPO, skEncPO) ← E.pkePO.keyGen
  let (pkEncCC, skEncCC) ← E.pkeCC.keyGen
  let (pkEncVC, skEncVC) ← E.pkeVC.keyGen
  let (pkSigPO, skSigPO) ← E.sigPO.keyGen
  let (pkSigCC, skSigCC) ← E.sigCC.keyGen
  let (pkSigVC, skSigVC) ← E.sigVC.keyGen
  let mqMap ← E.sampleMQ
  let ck ← E.commitScheme.keyGen
  return ⟨⟨pkSigRC, pkSigPO, pkSigCC, pkSigVC, pkEncRC, pkEncPO, pkEncCC, pkEncVC, mqMap, ck⟩,
    skEncPO, skSigPO, skEncCC, skSigCC, skEncVC, skSigVC⟩

/-- Ticket-forgery experiment against colluding `(PO, CC, VC)`: given all six of their own secret
keys and oracle access to `RC`'s ticket-signing oracle (modeling tickets revealed by participating
voters), the coalition wins iff it produces a valid ticket `(v_p*, s_p*)` for a pseudonym `v_p*`
never revealed by `RC`. -/
def collusionTicketAttackExperiment
    (A : CollusionTicketSetup F nId nRand mP PK_E SK_E PK_S SK_S CommitKey →
      ProbOracleComp (fun _ : Fin mP → F => Sig) (Ticket F mP Sig)) : Experiment := do
  let (pkSigRC, skSigRC) ← E.sigRC.keyGen
  let setup ← E.sampleCollusionTicketSetup pkSigRC
  let (ticket, log) ← (A setup).runLog (E.sigRC.sign skSigRC)
  return E.ticketValid setup.publicParams ticket && decide (ticket.pseudonym ∉ log.map Prod.fst)

/-- Explicit EUF-CMA forger against `E.sigRC` built from a colluding `(PO, CC, VC)` ticket
forger `A`. -/
def collusionToRCSigForger
    (A : CollusionTicketSetup F nId nRand mP PK_E SK_E PK_S SK_S CommitKey →
      ProbOracleComp (fun _ : Fin mP → F => Sig) (Ticket F mP Sig)) :
    Signature.Forger PK_S (Fin mP → F) Sig := fun pkSigRC => do
  let setup ← ProbOracleComp.sample (E.sampleCollusionTicketSetup pkSigRC)
  let ticket ← A setup
  return (ticket.pseudonym, ticket.signature)

private theorem pkSigRC_eq_of_mem_support_sampleCollusionTicketSetup {pkSigRC : PK_S}
    {setup : CollusionTicketSetup F nId nRand mP PK_E SK_E PK_S SK_S CommitKey}
    (h : setup ∈ (ProbComp.eval (E.sampleCollusionTicketSetup pkSigRC)).support) :
    setup.publicParams.pkSigRC = pkSigRC := by
  simp only [sampleCollusionTicketSetup, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  rcases h with ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩
  rfl

private theorem runLogWith_ofSign {SK M Sig α : Type} [Inhabited Sig]
    (sign : SK → M → ProbComp Sig) (sk : SK) (A : ProbOracleComp (fun _ : M => Sig) α) :
    A.runLogWith (Signer.ofSign sign sk) = A.runLog (sign sk) := rfl

/-- **Theorem 5 (`main.tex:325-331`), Part 2 — Ticket-backed fake-ballot resistance under
`(PO, CC, VC)` collusion**: forging a valid `RC`-signed ticket for an unregistered identity or
abstaining voter reduces identically to `E.sigRC.eufCmaExperiment`. -/
theorem theorem_5_collusion_ticket_unforgeability [Inhabited Sig]
    (A : CollusionTicketSetup F nId nRand mP PK_E SK_E PK_S SK_S CommitKey →
      ProbOracleComp (fun _ : Fin mP → F => Sig) (Ticket F mP Sig)) :
    Experiment.succProbability (E.collusionTicketAttackExperiment A) =
      Experiment.succProbability (E.sigRC.eufCmaExperiment (E.collusionToRCSigForger A)) := by
  have hEval :
      ProbComp.eval (E.collusionTicketAttackExperiment A) =
        ProbComp.eval (E.sigRC.eufCmaExperiment (E.collusionToRCSigForger A)) := by
    simp only [collusionTicketAttackExperiment, Signature.Scheme.eufCmaExperiment,
      collusionToRCSigForger, forgeExperiment, runLogWith_ofSign,
      ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    congr 1; funext ⟨pkSigRC, skSigRC⟩
    refine PMF.bind_congr_on_support _ _ _ fun setup hsetup => ?_
    have hpk := E.pkSigRC_eq_of_mem_support_sampleCollusionTicketSetup hsetup
    congr 1; funext ⟨ticket, log⟩
    simp only [ticketValid_eq, freshMessage, hpk]
  simp only [Experiment.succProbability, hEval]

/-- Asymptotic corollary of **Theorem 5, Part 2**: if `E.sigRC` is EUF-CMA secure against
`collusionToRCSigForger`, then colluding `(PO, CC, VC)` forge an `RC` ticket with `Negligible`
probability. -/
theorem theorem_5_collusion_ticket_negligible
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    {nId nRand mP : ℕ → ℕ}
    {Candidate TimeStamp PK_E SK_E PK_S SK_S CommitKey Comm Open Sig ETCT BallotCT EVCT :
      ℕ → Type}
    [∀ κ, Inhabited (Sig κ)]
    (E : ∀ κ, PQEVot (F κ) (nId κ) (nRand κ) (mP κ) (Candidate κ) (TimeStamp κ) (PK_E κ) (SK_E κ)
      (PK_S κ) (SK_S κ) (CommitKey κ) (Comm κ) (Open κ) (Sig κ) (ETCT κ) (BallotCT κ) (EVCT κ))
    (A : ∀ κ, CollusionTicketSetup (F κ) (nId κ) (nRand κ) (mP κ) (PK_E κ) (SK_E κ) (PK_S κ)
      (SK_S κ) (CommitKey κ) →
      ProbOracleComp (fun _ : Fin (mP κ) → F κ => Sig κ) (Ticket (F κ) (mP κ) (Sig κ)))
    (hEUF :
      Negligible fun κ =>
        Experiment.succProbability
          ((E κ).sigRC.eufCmaExperiment ((E κ).collusionToRCSigForger (A κ)))) :
    Negligible fun κ =>
      Experiment.succProbability ((E κ).collusionTicketAttackExperiment (A κ)) := by
  have heq :
      (fun κ => Experiment.succProbability ((E κ).collusionTicketAttackExperiment (A κ))) =
      fun κ =>
        Experiment.succProbability
          ((E κ).sigRC.eufCmaExperiment ((E κ).collusionToRCSigForger (A κ))) := by
    funext κ
    exact (E κ).theorem_5_collusion_ticket_unforgeability (A κ)
  rw [heq]
  exact hEUF

/-! ### Part 5c & 5d: Full-Turnout Detection vs. Abstention-Gap Counterexample (`main.tex:329`) -/

omit [Field F] [DecidableEq F] in
/-- **Theorem 5 (`main.tex:325-331`), Part 3 — Full-turnout fake-ballot detection**: if all
certified voters cast pairwise distinct ballots (`honestBallots.Nodup` and
`honestBallots.length = certifiedPseudonyms.length`) and every voter's recorded-as-cast check
succeeds (`∀ b ∈ honestBallots, voterCheckRecorded bulletinBoard b = true`), then any Bulletin
Board containing a fake ballot `bFake ∉ honestBallots` strictly exceeds `RC`'s published
certified pseudonym count (`certifiedPseudonyms.length < bulletinBoard.length`), exposing the
collusion. -/
theorem theorem_5_collusion_full_turnout_ballot_stuffing_detected [DecidableEq BallotCT]
    (certifiedPseudonyms : List (Fin mP → F))
    (honestBallots bulletinBoard : List BallotCT)
    (bFake : BallotCT)
    (hNodup : honestBallots.Nodup)
    (hFullTurnout : honestBallots.length = certifiedPseudonyms.length)
    (hRecorded : ∀ b ∈ honestBallots, voterCheckRecorded bulletinBoard b = true)
    (hInjected : bFake ∈ bulletinBoard)
    (hFakeFresh : bFake ∉ honestBallots) :
    certifiedPseudonyms.length < bulletinBoard.length := by
  have hSub : ∀ b ∈ bFake :: honestBallots, b ∈ bulletinBoard := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hInjected
    · exact (voterCheckRecorded_eq_true_iff bulletinBoard b).mp (hRecorded b hb')
  have hNdPlus : (bFake :: honestBallots).Nodup := List.nodup_cons.mpr ⟨hFakeFresh, hNodup⟩
  have hCard : (bFake :: honestBallots).toFinset.card ≤ bulletinBoard.toFinset.card :=
    Finset.card_le_card fun b hb => List.mem_toFinset.mpr (hSub b (List.mem_toFinset.mp hb))
  rw [List.toFinset_card_of_nodup hNdPlus, List.length_cons, hFullTurnout] at hCard
  have hLe : bulletinBoard.toFinset.card ≤ bulletinBoard.length := List.toFinset_card_le _
  omega

/-- **Theorem 5 (`main.tex:329`) Formalization Note — Abstention-gap ballot-stuffing
counterexample**: under the literal Bulletin Board rule (`main.tex:264`, publishing only `B_j^u`
without `RC`-signed tickets) and Tally verification rule (`main.tex:270-274`, checking only
`sk_{E_CC}` decryption and `PO`'s oblivious signature), whenever at least one certified voter
abstains (`bulletinBoard.length < certifiedPseudonyms.length`), a colluding `(PO, VC, CC)`
coalition holding `sk_{S_PO}` can fabricate a valid ballot `bFake` for any chosen candidate
`candFake` and publish `bulletinBoard' := bFake :: bulletinBoard` such that:

1. every honest voter's recorded-as-cast check still passes;
2. `bulletinBoard'.length ≤ certifiedPseudonyms.length` (the published certified pseudonym count
   is NOT exceeded);
3. `bFake` decrypts and passes `verifyObliviousSig` to `candFake`;
4. `publicVerifyTally` accepts the tampered tally; and
5. `candFake`'s final tally increases by `1` (while all other candidates are unchanged). -/
theorem theorem_5_collusion_abstention_stuffing_counterexample
    [Fintype Candidate] [DecidableEq Candidate] [DecidableEq BallotCT]
    (hCorr : E.Correct)
    {pp : PublicParams F nId nRand mP PK_E PK_S CommitKey} {sk : SecretKeys SK_E SK_S}
    (hPrep : (pp, sk) ∈ (ProbComp.eval E.preparationPhase).support)
    (certifiedPseudonyms : List (Fin mP → F))
    (bulletinBoard : List BallotCT)
    (hAbstention : bulletinBoard.length < certifiedPseudonyms.length)
    (candFake : Candidate) :
    ∃ (bFake : BallotCT),
      let bulletinBoard' := bFake :: bulletinBoard
      (∀ b ∈ bulletinBoard, voterCheckRecorded bulletinBoard' b = true) ∧
      bulletinBoard'.length ≤ certifiedPseudonyms.length ∧
      E.decryptAndVerifyBallot pp sk.skEncCC bFake = some candFake ∧
      E.publicVerifyTally pp sk.skEncCC bulletinBoard'
        (E.computeTally pp sk.skEncCC bulletinBoard') = true ∧
      E.computeTally pp sk.skEncCC bulletinBoard' candFake =
        E.computeTally pp sk.skEncCC bulletinBoard candFake + 1 := by
  have hKeys := E.mem_support_preparationPhase hPrep
  have hECC := hKeys.2.1
  have hSPO := hKeys.2.2.2.2.1
  have hCK := hKeys.2.2.2.2.2.2
  obtain ⟨⟨c, r⟩, hcr⟩ :=
    (ProbComp.eval (E.commitScheme.commit pp.commitKey candFake)).support_nonempty
  obtain ⟨σ, hσ⟩ := (ProbComp.eval (E.sigPO.sign sk.skSigPO (.ballot candFake c))).support_nonempty
  let osigFake : ObliviousSig Sig Comm Open := ⟨σ, c, r⟩
  obtain ⟨bFake, hbFake⟩ :=
    (ProbComp.eval (E.pkeCC.encrypt pp.pkEncCC (osigFake, candFake))).support_nonempty
  have hValid : E.verifyObliviousSig pp candFake osigFake = true := by
    have hCommit := hCorr.commit pp.commitKey hCK candFake c r hcr
    have hSig := hCorr.sigPO (pp.pkSigPO, sk.skSigPO) hSPO (.ballot candFake c) σ hσ
    exact E.verifyObliviousSig_eq_true_of_verify pp candFake osigFake hCommit hSig
  have hDec : E.decryptAndVerifyBallot pp sk.skEncCC bFake = some candFake := by
    have hPke := hCorr.pkeCC (pp.pkEncCC, sk.skEncCC) hECC (osigFake, candFake) bFake hbFake
    exact E.decryptAndVerifyBallot_eq_some_of_decrypt pp sk.skEncCC bFake osigFake candFake
      hPke hValid
  refine ⟨bFake, ?_, ?_, hDec, ?_, ?_⟩
  · intro b hb
    exact (voterCheckRecorded_eq_true_iff (bFake :: bulletinBoard) b).mpr
      (List.mem_cons_of_mem _ hb)
  · simp only [List.length_cons]
    omega
  · exact (E.publicVerifyTally_eq_true_iff pp sk.skEncCC (bFake :: bulletinBoard) _).mpr
      fun _ => rfl
  · simpa only [ite_true] using
      E.computeTally_cons_some pp sk.skEncCC bulletinBoard bFake candFake candFake hDec

end PQEVot

end Papers.arxiv_2512_17613
