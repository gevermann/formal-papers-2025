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
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import Papers.arxiv_2512_17613.Protocol
import CslibFrontier.Probability.PMF.Bind

/-!
# Theorems 2 and 3: Security Against Malicious Count-Center and Vot-Center

This module formalizes **Theorem 2** (`main.tex:301-306`) and **Theorem 3** (`main.tex:309-314`)
of Srivastava et al. (`arXiv:2512.17613`):

* **Theorem 2 (Malicious `Count-Center`, `main.tex:301-306`)**:
  1. *Voter-identity privacy* (`theorem_2_cc_identity_privacy`): for any two voters `(id₀, a₀)` and
     `(id₁, a₁)` voting for the same candidate `CAN_j`, `CC`'s view `(pp, sk_{E_CC}, sk_{S_CC},
     B_j^u, Σ, CAN_j)` has identical distribution, giving every (even unbounded) distinguisher
     advantage `0`.
  2. *Public detection of malicious tallying* (`theorem_2_cc_malicious_tally_detected`): once `CC`
     publishes `sk_{E_CC}`, any announced tally differing from `computeTally` is deterministically
     rejected by `publicVerifyTally`.
  3. *Ballot inclusion accountability* (`theorem_2_cc_honest_ballot_counted`): every recorded valid
     ballot strictly increments its candidate's count in `computeTally`.

* **Theorem 3 (Malicious `Vot-Center`, `main.tex:309-314`)**:
  1. *Pseudonym unlinkability / MQ-inversion reduction* (`theorem_3_vc_mq_inversion_reduction`,
     `theorem_3_vc_mq_inversion_negligible`): recovering a preimage `(id', a')` of `v_p =
     P(id || a)` from `VC`'s full view `(pp, sk_{E_VC}, sk_{S_VC}, Ticket, B_j^u, EV_u)` has the
     exact same success probability as an explicit MQ inverter `vcToMQInverter` in
     `mqInversionExperiment`.
  2. *Ballot confidentiality via `MQE` IND-CPA and IND-CCA2*
     (`theorem_3_vc_ballot_confidentiality_cpa`, `theorem_3_vc_ballot_confidentiality_cca`,
     `theorem_3_vc_ballot_confidentiality_negligible`): distinguishing which candidate a voter cast
     from `VC`'s pre-tally view (even with `sk_{E_VC}` and an adaptive decryption oracle to `CC` on
     all ciphertexts other than the challenge ballot `B*`) reduces identically to the IND-CPA and
     IND-CCA2 experiments of `E.pkeCC`.
  3. *Deterministic omission detection* (`theorem_3_vc_omission_detection`): if `VC` omits a voter's
     ballot `B_j^u` from the Bulletin Board, `voterCheckRecorded` deterministically returns `false`.

## Main definitions

* `Papers.arxiv_2512_17613.PQEVot.CCView`, `ccBallotView`: `Count-Center`'s protocol view.
* `Papers.arxiv_2512_17613.PQEVot.VCIdentityView`, `vcIdentityRecoveryExperiment`,
  `vcToMQInverter`: malicious `VC` pseudonym-inversion game and exact MQ reduction.
* `Papers.arxiv_2512_17613.pkeCCAExperiment`: typed single-challenge IND-CCA2 experiment for
  `Cslib.Crypto.PKE`.
* `Papers.arxiv_2512_17613.PQEVot.MaliciousVCBallotCCAAdversary`, `vcBallotCCAExperiment`,
  `vcBallotCPAExperiment`, `vcToPKECCAAdversary`, `vcToPKECPAAdversary`: malicious `VC`
  ballot-privacy games and reductions.

## Main results

* `Papers.arxiv_2512_17613.PQEVot.theorem_2_cc_identity_privacy`
* `Papers.arxiv_2512_17613.PQEVot.theorem_2_cc_malicious_tally_detected`
* `Papers.arxiv_2512_17613.PQEVot.theorem_2_cc_honest_ballot_counted`
* `Papers.arxiv_2512_17613.PQEVot.theorem_3_vc_mq_inversion_reduction`
* `Papers.arxiv_2512_17613.PQEVot.theorem_3_vc_ballot_confidentiality_cpa`
* `Papers.arxiv_2512_17613.PQEVot.theorem_3_vc_ballot_confidentiality_cca`
* `Papers.arxiv_2512_17613.PQEVot.theorem_3_vc_omission_detection`
-/

public section

namespace Papers.arxiv_2512_17613

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Typed Single-Challenge IND-CCA2 Experiment on `Cslib.Crypto.PKE` -/

/-- A two-stage adaptive chosen-ciphertext (1CCA) adversary against a typed `PKE PK SK M C`:
both stages have oracle access to `decrypt : C → Option M`, with Phase 2 rejecting the challenge
ciphertext `ct` (`none`). -/
structure PKECCAAdversary (PK M C σ : Type) where
  /-- Phase 1: given `pk` and decryption oracle, output challenge pair `(m₀, m₁)` and state `σ`. -/
  choose : PK → ProbOracleComp (fun _ : C => Option M) (MessagePair M × σ)
  /-- Phase 2: given saved state `σ`, challenge `ct`, and challenge-rejecting decryption oracle,
  output guess bit. -/
  guess : σ → C → ProbOracleComp (fun _ : C => Option M) Bool

/-- Single-challenge IND-CCA2 experiment for a typed `PKE PK SK M C` (matching Boneh–Shoup
Definition 12.2 and `Cslib.Crypto.Encryption.cca2GameOn`): Phase 1 answers all decryption queries
with `E.decrypt sk`, and Phase 2 answers `none` on the challenge ciphertext `ct`. -/
def pkeCCAExperiment {PK SK M C σ : Type} [DecidableEq C] (E : PKE PK SK M C)
    (valid : PK → M → M → Bool) (A : PKECCAAdversary PK M C σ) (b : Bool) : Experiment := do
  let (pk, sk) ← E.keyGen
  let (pair, st) ← (A.choose pk).run fun c => pure (E.decrypt sk c)
  if valid pk pair.msg₀ pair.msg₁ then
    let ct ← E.encrypt pk (pair.select b)
    (A.guess st ct).run fun c => pure (if c = ct then none else E.decrypt sk c)
  else
    return false

namespace PQEVot

/-! ### Views and Adversary Structures for Theorems 2 and 3 -/

/-- The complete view available to `Count-Center` during the Tally Phase for one cast ballot:
public parameters, `CC`'s own secret keys, and the encrypted and decrypted ballot
`(B_j^u, Σ, CAN_j)`. -/
structure CCView (F : Type) [Field F] (nId nRand mP : ℕ)
    (Candidate PK_E SK_E PK_S SK_S CommitKey Comm Open Sig BallotCT : Type) where
  /-- System public parameters `pp`. -/
  publicParams : PublicParams F nId nRand mP PK_E PK_S CommitKey
  /-- `CC`'s decryption key `sk_{E_CC}`. -/
  skEncCC : SK_E
  /-- `CC`'s signing key `sk_{S_CC}`. -/
  skSigCC : SK_S
  /-- Encrypted ballot and decrypted `(Σ, CAN_j)` if voting succeeded. -/
  ballotData : Option (BallotCT × ObliviousSig Sig Comm Open × Candidate)

/-- The view available to `Vot-Center` after receiving and decrypting `EV_u` (`main.tex:313`):
all public parameters, `VC`'s secret keys, the voter's ticket `(v_p, s_p)`, and the cast ballot
ciphertexts `(B_j^u, EV_u)`. -/
structure VCIdentityView (F : Type) [Field F] (nId nRand mP : ℕ)
    (PK_E SK_E PK_S SK_S CommitKey Sig BallotCT EVCT : Type) where
  /-- System public parameters `pp`. -/
  publicParams : PublicParams F nId nRand mP PK_E PK_S CommitKey
  /-- `VC`'s decryption key `sk_{E_VC}`. -/
  skEncVC : SK_E
  /-- `VC`'s signing key `sk_{S_VC}`. -/
  skSigVC : SK_S
  /-- Voter ticket `Ticket(V_u) = (v_p, s_p)`. -/
  ticket : Ticket F mP Sig
  /-- Encrypted ballot `B_j^u` and outer ciphertext `EV_u` if voting succeeded. -/
  castData : Option (BallotCT × EVCT)

/-- Public + `VC`-private setup input handed to a malicious `VC` ballot-privacy adversary before
the challenge ballot is cast (`main.tex:313`). -/
structure VCBallotSetup (F : Type) [Field F] (nId nRand mP : ℕ)
    (PK_E SK_E PK_S SK_S CommitKey Sig : Type) where
  /-- System public parameters `pp` (including `pk_{E_CC}`). -/
  publicParams : PublicParams F nId nRand mP PK_E PK_S CommitKey
  /-- `VC`'s decryption key `sk_{E_VC}`. -/
  skEncVC : SK_E
  /-- `VC`'s signing key `sk_{S_VC}`. -/
  skSigVC : SK_S
  /-- The voter's certified ticket `(v_p, s_p)`. -/
  ticket : Ticket F mP Sig

/-- A malicious `VC` adversary trying to learn which of two candidates `(cand₀, cand₁)` a voter
voted for from `(B*, EV*)` in the pre-tally phase (`main.tex:313`), with optional adaptive
decryption-oracle access to `CC` on all non-challenge ciphertexts (IND-CCA2). -/
structure MaliciousVCBallotCCAAdversary (F : Type) [Field F] (nId nRand mP : ℕ)
    (Candidate PK_E SK_E PK_S SK_S CommitKey Comm Open Sig BallotCT EVCT σ : Type) where
  /-- Phase 1: given `VC`'s setup (including `sk_{E_VC}`, `sk_{S_VC}`, `ticket`) and `CC`
  decryption oracle, choose two challenge candidates and saved state `σ`. -/
  choose :
    VCBallotSetup F nId nRand mP PK_E SK_E PK_S SK_S CommitKey Sig →
    ProbOracleComp (fun _ : BallotCT => Option (ObliviousSig Sig Comm Open × Candidate))
      (MessagePair Candidate × σ)
  /-- Phase 2: given saved state `σ`, challenge ballot `(B*, EV*)`, and challenge-rejecting `CC`
  decryption oracle, output a guess bit. -/
  guess : σ → BallotCT → EVCT →
    ProbOracleComp (fun _ : BallotCT => Option (ObliviousSig Sig Comm Open × Candidate)) Bool

variable {F : Type} [Field F] [DecidableEq F] {nId nRand mP : ℕ}
variable {Candidate TimeStamp PK_E SK_E PK_S SK_S CommitKey Comm Open Sig ETCT BallotCT EVCT : Type}
variable (E : PQEVot F nId nRand mP Candidate TimeStamp PK_E SK_E PK_S SK_S CommitKey Comm Open Sig
  ETCT BallotCT EVCT)

/-! ### Theorem 2: Security Against a Malicious `Count-Center` (`main.tex:301-306`) -/

/-- Execute preparation, registration of voter `(id, a)`, and honest ballot casting for `cands j`,
returning `Count-Center`'s full view (`main.tex:305`). -/
def ccBallotView {L : ℕ} (cands : Fin L → Candidate) (j : Fin L)
    (id : Fin nId → F) (a : Fin nRand → F) :
    ProbComp (CCView F nId nRand mP Candidate PK_E SK_E PK_S SK_S CommitKey Comm Open Sig
      BallotCT) := do
  let (pp, sk) ← E.preparationPhase
  let vp := computePseudonym pp.mqMap id a
  let sp ← E.sigRC.sign sk.skSigRC vp
  let optOut ← E.castBallot pp sk.skSigPO ⟨vp, sp⟩ cands j
  return ⟨pp, sk.skEncCC, sk.skSigCC,
    optOut.map fun o => (o.ballotCT, o.obliviousSig, cands j)⟩

/-- `CC`'s ballot view has the exact same distribution for any two voters `(id₀, a₀)` and
`(id₁, a₁)` casting for the same candidate `cands j`. -/
theorem eval_ccBallotView_eq {L : ℕ} (cands : Fin L → Candidate) (j : Fin L)
    (id₀ id₁ : Fin nId → F) (a₀ a₁ : Fin nRand → F) :
    ProbComp.eval (E.ccBallotView cands j id₀ a₀) =
      ProbComp.eval (E.ccBallotView cands j id₁ a₁) := by
  have hSimp (id : Fin nId → F) (a : Fin nRand → F) :
      ProbComp.eval (E.ccBallotView cands j id a) =
        (ProbComp.eval E.preparationPhase).bind fun ps =>
          (ProbComp.eval (E.ccCastMarginal ps.1 ps.2.skSigPO cands j)).map fun bd =>
            (⟨ps.1, ps.2.skEncCC, ps.2.skSigCC, bd⟩ :
              CCView F nId nRand mP Candidate PK_E SK_E PK_S SK_S CommitKey Comm Open Sig
                BallotCT) := by
    simp only [ccBallotView, ProbComp.eval_bind, ProbComp.eval_pure]
    congr 1; funext ⟨pp, sk⟩
    have hinner : ∀ sp : Sig,
        (E.castBallot pp sk.skSigPO ⟨computePseudonym pp.mqMap id a, sp⟩ cands j).eval.bind
          (fun optOut =>
            PMF.pure (⟨pp, sk.skEncCC, sk.skSigCC,
              optOut.map fun o => (o.ballotCT, o.obliviousSig, cands j)⟩ :
                CCView F nId nRand mP Candidate PK_E SK_E PK_S SK_S CommitKey Comm Open Sig
                  BallotCT)) =
        (ProbComp.eval (E.ccCastMarginal pp sk.skSigPO cands j)).map fun bd =>
          (⟨pp, sk.skEncCC, sk.skSigCC, bd⟩ :
            CCView F nId nRand mP Candidate PK_E SK_E PK_S SK_S CommitKey Comm Open Sig
              BallotCT) := by
      intro sp
      have hmap := E.eval_castBallot_map_cc pp sk.skSigPO
        ⟨computePseudonym pp.mqMap id a, sp⟩ cands j
      rw [ProbComp.eval_map] at hmap
      rw [← hmap, PMF.map_comp]
      rfl
    simp only [hinner]
    rw [PMF.bind_const]
  rw [hSimp id₀ a₀, hSimp id₁ a₁]

/-- **Theorem 2 (`main.tex:301-306`), Part 1 — Voter-identity privacy against malicious `CC`**:
for any two voters `(id₀, a₀)` and `(id₁, a₁)` voting for the same candidate, every (even
computationally unbounded) distinguisher `D` observing `CC`'s full view has advantage `0`. -/
theorem theorem_2_cc_identity_privacy {L : ℕ} (cands : Fin L → Candidate) (j : Fin L)
    (id₀ id₁ : Fin nId → F) (a₀ a₁ : Fin nRand → F)
    (D : CCView F nId nRand mP Candidate PK_E SK_E PK_S SK_S CommitKey Comm Open Sig BallotCT →
      Experiment) :
    distAdvantage (E.ccBallotView cands j id₀ a₀) (E.ccBallotView cands j id₁ a₁) D = 0 :=
  distAdvantage_eq_zero_of_eval_eq (E.eval_ccBallotView_eq cands j id₀ id₁ a₀ a₁) D

/-- **Theorem 2 (`main.tex:301-306`), Part 2 — Deterministic detection of malicious tallying**:
once `CC` publishes `sk_{E_CC}`, any announced tally that disagrees with `computeTally` on at least
one candidate is deterministically rejected by `publicVerifyTally`. -/
theorem theorem_2_cc_malicious_tally_detected [Fintype Candidate] [DecidableEq Candidate]
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skEncCC : SK_E)
    (bulletinBoard : List BallotCT) (announced : Candidate → ℕ)
    (hBad : ∃ cand, announced cand ≠ E.computeTally pp skEncCC bulletinBoard cand) :
    E.publicVerifyTally pp skEncCC bulletinBoard announced = false := by
  rw [Bool.eq_false_iff]
  intro hTrue
  rw [E.publicVerifyTally_eq_true_iff] at hTrue
  obtain ⟨cand, hne⟩ := hBad
  exact hne (hTrue cand)

/-- **Theorem 2 (`main.tex:301-306`), Part 3 — Valid recorded ballot contributes exactly 1**:
every valid ballot `B` on the Bulletin Board increments its candidate's count in `computeTally`
by `1` and leaves all other candidates unchanged, preventing silent ballot omission by `CC`. -/
theorem theorem_2_cc_honest_ballot_counted [DecidableEq Candidate]
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skEncCC : SK_E)
    (bulletinBoard : List BallotCT) (ballotCT : BallotCT) (cand : Candidate)
    (hDec : E.decryptAndVerifyBallot pp skEncCC ballotCT = some cand) :
    E.computeTally pp skEncCC (ballotCT :: bulletinBoard) cand =
      E.computeTally pp skEncCC bulletinBoard cand + 1 ∧
    ∀ other, other ≠ cand →
      E.computeTally pp skEncCC (ballotCT :: bulletinBoard) other =
        E.computeTally pp skEncCC bulletinBoard other := by
  constructor
  · simpa only [ite_true] using
      E.computeTally_cons_some pp skEncCC bulletinBoard ballotCT cand cand hDec
  · intro other hne
    have h := E.computeTally_cons_some pp skEncCC bulletinBoard ballotCT cand other hDec
    simp only [Ne.symm hne, ite_false, add_zero] at h
    exact h

/-! ### Theorem 3: Security Against a Malicious `Vot-Center` (`main.tex:309-314`) -/

/-- Malicious `VC` pseudonym-inversion experiment (`main.tex:313`): draw parameters and a voter
`(id, a)`, produce `Ticket(V_u) = (v_p, s_p)` and cast ballot `(B_j^u, EV_u)`, hand `VC`'s view
to adversary `A`, and accept iff `A` outputs `(id', a')` with `P(id' || a') = v_p`. -/
def vcIdentityRecoveryExperiment
    (sampleId : ProbComp (Fin nId → F)) (sampleRand : ProbComp (Fin nRand → F))
    {L : ℕ} (cands : Fin L → Candidate) (j : Fin L)
    (A : VCIdentityView F nId nRand mP PK_E SK_E PK_S SK_S CommitKey Sig BallotCT EVCT →
      ProbComp ((Fin nId → F) × (Fin nRand → F))) : Experiment := do
  let (pp, sk) ← E.preparationPhase
  let id ← sampleId
  let a ← sampleRand
  let vp := computePseudonym pp.mqMap id a
  let sp ← E.sigRC.sign sk.skSigRC vp
  let ticket : Ticket F mP Sig := ⟨vp, sp⟩
  let optOut ← E.castBallot pp sk.skSigPO ticket cands j
  let view : VCIdentityView F nId nRand mP PK_E SK_E PK_S SK_S CommitKey Sig BallotCT EVCT :=
    ⟨pp, sk.skEncVC, sk.skSigVC, ticket, optOut.map fun o => (o.ballotCT, o.castVoteCT)⟩
  let (id', a') ← A view
  return decide (computePseudonym pp.mqMap id' a' = vp)

/-- Explicit MQ inverter constructed from a malicious `VC` adversary `A` (`main.tex:313`): given
`(P, v_p)`, simulate all authority keys, sign `v_p` with `sk_{S_RC}`, cast a ballot with ticket
`(v_p, s_p)`, run `A`, and output `Fin.append id' a'`. -/
def vcToMQInverter {L : ℕ} (cands : Fin L → Candidate) (j : Fin L)
    (A : VCIdentityView F nId nRand mP PK_E SK_E PK_S SK_S CommitKey Sig BallotCT EVCT →
      ProbComp ((Fin nId → F) × (Fin nRand → F)))
    (mqMap : MQSystem F (nId + nRand) mP) (vp : Fin mP → F) :
    ProbComp (Fin (nId + nRand) → F) := do
  let (pp, sk) ← E.preparationWithMQ mqMap
  let sp ← E.sigRC.sign sk.skSigRC vp
  let ticket : Ticket F mP Sig := ⟨vp, sp⟩
  let optOut ← E.castBallot pp sk.skSigPO ticket cands j
  let view : VCIdentityView F nId nRand mP PK_E SK_E PK_S SK_S CommitKey Sig BallotCT EVCT :=
    ⟨pp, sk.skEncVC, sk.skSigVC, ticket, optOut.map fun o => (o.ballotCT, o.castVoteCT)⟩
  let (id', a') ← A view
  return Fin.append id' a'

/-- **Theorem 3 (`main.tex:309-314`), Part 1 — Exact MQ-inversion reduction for malicious `VC`**:
recovering a preimage `(id', a')` of `v_p = P(id || a)` from `VC`'s view has the exact same
output distribution and success probability as `vcToMQInverter` in `mqInversionExperiment`. -/
theorem theorem_3_vc_mq_inversion_reduction
    (sampleId : ProbComp (Fin nId → F)) (sampleRand : ProbComp (Fin nRand → F))
    {L : ℕ} (cands : Fin L → Candidate) (j : Fin L)
    (A : VCIdentityView F nId nRand mP PK_E SK_E PK_S SK_S CommitKey Sig BallotCT EVCT →
      ProbComp ((Fin nId → F) × (Fin nRand → F))) :
    Experiment.succProbability (E.vcIdentityRecoveryExperiment sampleId sampleRand cands j A) =
      Experiment.succProbability
        (mqInversionExperiment E.sampleMQ
          (do let id ← sampleId; let a ← sampleRand; return Fin.append id a)
          (E.vcToMQInverter cands j A)) := by
  have hEval :
      ProbComp.eval (E.vcIdentityRecoveryExperiment sampleId sampleRand cands j A) =
        ProbComp.eval
          (mqInversionExperiment E.sampleMQ
            (do let id ← sampleId; let a ← sampleRand; return Fin.append id a)
            (E.vcToMQInverter cands j A)) := by
    rw [eval_mqInversionExperiment]
    simp only [vcIdentityRecoveryExperiment, vcToMQInverter, ProbComp.eval_bind,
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

/-! #### Ballot Confidentiality Against Malicious `VC` via `MQE` IND-CPA and IND-CCA2 -/

/-- Helper: preparation phase conditioned on a supplied `CC` encryption public key `pkEncCC`
(leaving `skEncCC` outside the reduction's knowledge). -/
def preparationWithoutCCEnc (pkEncCC : PK_E) :
    ProbComp (PublicParams F nId nRand mP PK_E PK_S CommitKey ×
      (SK_S × SK_S × SK_S × SK_S × SK_E × SK_E × SK_E)) := do
  let (pkEncRC, skEncRC) ← E.pkeRC.keyGen
  let (pkEncPO, skEncPO) ← E.pkePO.keyGen
  let (pkEncVC, skEncVC) ← E.pkeVC.keyGen
  let (pkSigRC, skSigRC) ← E.sigRC.keyGen
  let (pkSigPO, skSigPO) ← E.sigPO.keyGen
  let (pkSigCC, skSigCC) ← E.sigCC.keyGen
  let (pkSigVC, skSigVC) ← E.sigVC.keyGen
  let mqMap ← E.sampleMQ
  let ck ← E.commitScheme.keyGen
  return (⟨pkSigRC, pkSigPO, pkSigCC, pkSigVC, pkEncRC, pkEncPO, pkEncCC, pkEncVC, mqMap, ck⟩,
    (skSigRC, skSigPO, skSigCC, skSigVC, skEncRC, skEncPO, skEncVC))

/-- Honest single-candidate ballot plaintext `(Σ, cand)` sampled for candidate `cand`: commit to
`cand` and sign `cand || c` under `sk_{S_PO}`. -/
def honestBallotPlaintext (ck : CommitKey) (skSigPO : SK_S) (cand : Candidate) :
    ProbComp (ObliviousSig Sig Comm Open × Candidate) := do
  let (c, r) ← E.commitScheme.commit ck cand
  let sig ← E.sigPO.sign skSigPO (.ballot cand c)
  return (⟨sig, c, r⟩, cand)

/-- Pre-tally IND-CCA2 ballot-confidentiality experiment against malicious `VC` (`main.tex:313`):
generate keys and a voter ticket, let `VC` choose `(cand₀, cand₁)` with `CC` decryption oracle,
honestly form the ballot plaintext `(Σ_b, cand_b)`, encrypt `B* = Enc(Σ_b || cand_b, pk_{E_CC})`
and `EV* = Enc(ticket || B*, pk_{E_VC})`, and let `VC` guess `b` with challenge-rejecting `CC`
decryption oracle. -/
def vcBallotCCAExperiment [DecidableEq BallotCT]
    (id : Fin nId → F) (a : Fin nRand → F) {σ : Type}
    (A : MaliciousVCBallotCCAAdversary F nId nRand mP Candidate PK_E SK_E PK_S SK_S CommitKey
      Comm Open Sig BallotCT EVCT σ) (b : Bool) : Experiment := do
  let (pkEncCC, skEncCC) ← E.pkeCC.keyGen
  let (pp, (skSigRC, skSigPO, _, skSigVC, _, _, skEncVC)) ← E.preparationWithoutCCEnc pkEncCC
  let vp := computePseudonym pp.mqMap id a
  let sp ← E.sigRC.sign skSigRC vp
  let ticket : Ticket F mP Sig := ⟨vp, sp⟩
  let setup : VCBallotSetup F nId nRand mP PK_E SK_E PK_S SK_S CommitKey Sig :=
    ⟨pp, skEncVC, skSigVC, ticket⟩
  let (cands, st) ← (A.choose setup).run fun c => pure (E.pkeCC.decrypt skEncCC c)
  let plain ← E.honestBallotPlaintext pp.commitKey skSigPO (cands.select b)
  let ballotCT ← E.pkeCC.encrypt pkEncCC plain
  let castVoteCT ← E.pkeVC.encrypt pp.pkEncVC (ticket, ballotCT)
  (A.guess st ballotCT castVoteCT).run fun c =>
    pure (if c = ballotCT then none else E.pkeCC.decrypt skEncCC c)

/-- Explicit IND-CCA2 reduction from malicious `VC` (`MaliciousVCBallotCCAAdversary`) to
`E.pkeCC` (`main.tex:313`): generate all keys except `sk_{E_CC}`, run `VC` Phase 1 forwarding
decryption queries to `CC`'s decryption oracle, form BOTH honest ballot plaintexts `plain₀` and
`plain₁`, submit `(plain₀, plain₁)` as the `pkeCC` challenge, wrap the challenge `B*` inside
`EV* = Enc(ticket || B*, pk_{E_VC})`, and run `VC` Phase 2 forwarding non-challenge decryption
queries. -/
def vcToPKECCAAdversary (id : Fin nId → F) (a : Fin nRand → F) {σ : Type}
    (A : MaliciousVCBallotCCAAdversary F nId nRand mP Candidate PK_E SK_E PK_S SK_S CommitKey
      Comm Open Sig BallotCT EVCT σ) :
    PKECCAAdversary PK_E (ObliviousSig Sig Comm Open × Candidate) BallotCT
      (σ × PK_E × Ticket F mP Sig) where
  choose pkEncCC := do
    let (pp, (skSigRC, skSigPO, _, skSigVC, _, _, skEncVC)) ←
      ProbOracleComp.sample (E.preparationWithoutCCEnc pkEncCC)
    let vp := computePseudonym pp.mqMap id a
    let sp ← ProbOracleComp.sample (E.sigRC.sign skSigRC vp)
    let ticket : Ticket F mP Sig := ⟨vp, sp⟩
    let setup : VCBallotSetup F nId nRand mP PK_E SK_E PK_S SK_S CommitKey Sig :=
      ⟨pp, skEncVC, skSigVC, ticket⟩
    let (cands, st) ← A.choose setup
    let plain₀ ← ProbOracleComp.sample (E.honestBallotPlaintext pp.commitKey skSigPO cands.msg₀)
    let plain₁ ← ProbOracleComp.sample (E.honestBallotPlaintext pp.commitKey skSigPO cands.msg₁)
    return (⟨plain₀, plain₁⟩, (st, pp.pkEncVC, ticket))
  guess state ballotCT := do
    let castVoteCT ← ProbOracleComp.sample (E.pkeVC.encrypt state.2.1 (state.2.2, ballotCT))
    A.guess state.1 ballotCT castVoteCT

/-- **Theorem 3 (`main.tex:309-314`), Part 2 — Exact IND-CCA2 ballot-confidentiality reduction
against malicious `VC`**: the distinguishing advantage of `VC` between two candidate choices
(with `sk_{E_VC}` and adaptive `CC` decryption-oracle access) equals the IND-CCA2 advantage of
`vcToPKECCAAdversary` against `E.pkeCC` identically. -/
theorem theorem_3_vc_ballot_confidentiality_cca [DecidableEq BallotCT]
    (id : Fin nId → F) (a : Fin nRand → F) {σ : Type}
    (A : MaliciousVCBallotCCAAdversary F nId nRand mP Candidate PK_E SK_E PK_S SK_S CommitKey
      Comm Open Sig BallotCT EVCT σ) :
    Experiment.advantage (E.vcBallotCCAExperiment id a A false)
        (E.vcBallotCCAExperiment id a A true) =
      Experiment.advantage
        (pkeCCAExperiment E.pkeCC (fun _ _ _ => true) (E.vcToPKECCAAdversary id a A) false)
        (pkeCCAExperiment E.pkeCC (fun _ _ _ => true) (E.vcToPKECCAAdversary id a A) true) := by
  have hWorld (b : Bool) :
      ProbComp.eval
          (pkeCCAExperiment E.pkeCC (fun _ _ _ => true) (E.vcToPKECCAAdversary id a A) b) =
        ProbComp.eval (E.vcBallotCCAExperiment id a A b) := by
    simp only [pkeCCAExperiment, vcBallotCCAExperiment, vcToPKECCAAdversary,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure, ite_true,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    congr 1; funext ⟨pkEncCC, skEncCC⟩
    congr 1; funext ⟨pp, skRest⟩
    congr 1; funext sp
    congr 1; funext ⟨cands, st⟩
    cases b with
    | false =>
      simp only [MessagePair.select_false]
      congr 1; funext plain₀
      exact PMF.bind_const _ _
    | true =>
      simp only [MessagePair.select_true]
      exact PMF.bind_const _ _
  simp only [Experiment.advantage, hWorld false, hWorld true]

/-- Non-oracle (IND-CPA) specialization of **Theorem 3, Part 2**: a passive malicious `VC`
distinguishing two candidate votes reduces directly to `Cslib.Crypto.PKE.cpaExperiment` of
`E.pkeCC`. -/
def vcBallotCPAExperiment (id : Fin nId → F) (a : Fin nRand → F) {σ : Type}
    (A : TwoStage (VCBallotSetup F nId nRand mP PK_E SK_E PK_S SK_S CommitKey Sig)
      (MessagePair Candidate) (BallotCT × EVCT) Bool σ) (b : Bool) : Experiment := do
  let (pkEncCC, _) ← E.pkeCC.keyGen
  let (pp, (skSigRC, skSigPO, _, skSigVC, _, _, skEncVC)) ← E.preparationWithoutCCEnc pkEncCC
  let vp := computePseudonym pp.mqMap id a
  let sp ← E.sigRC.sign skSigRC vp
  let ticket : Ticket F mP Sig := ⟨vp, sp⟩
  let (cands, st) ← A.choose ⟨pp, skEncVC, skSigVC, ticket⟩
  let plain ← E.honestBallotPlaintext pp.commitKey skSigPO (cands.select b)
  let ballotCT ← E.pkeCC.encrypt pkEncCC plain
  let castVoteCT ← E.pkeVC.encrypt pp.pkEncVC (ticket, ballotCT)
  A.guess st (ballotCT, castVoteCT)

/-- Explicit `Cslib.Crypto.TwoStage` CPA adversary against `E.pkeCC` built from a malicious `VC`
distinguisher. -/
def vcToPKECPAAdversary (id : Fin nId → F) (a : Fin nRand → F) {σ : Type}
    (A : TwoStage (VCBallotSetup F nId nRand mP PK_E SK_E PK_S SK_S CommitKey Sig)
      (MessagePair Candidate) (BallotCT × EVCT) Bool σ) :
    TwoStage PK_E (MessagePair (ObliviousSig Sig Comm Open × Candidate)) BallotCT Bool
      (σ × PK_E × Ticket F mP Sig) where
  choose pkEncCC := do
    let (pp, (skSigRC, skSigPO, _, skSigVC, _, _, skEncVC)) ← E.preparationWithoutCCEnc pkEncCC
    let vp := computePseudonym pp.mqMap id a
    let sp ← E.sigRC.sign skSigRC vp
    let ticket : Ticket F mP Sig := ⟨vp, sp⟩
    let (cands, st) ← A.choose ⟨pp, skEncVC, skSigVC, ticket⟩
    let plain₀ ← E.honestBallotPlaintext pp.commitKey skSigPO cands.msg₀
    let plain₁ ← E.honestBallotPlaintext pp.commitKey skSigPO cands.msg₁
    return (⟨plain₀, plain₁⟩, (st, pp.pkEncVC, ticket))
  guess state ballotCT := do
    let castVoteCT ← E.pkeVC.encrypt state.2.1 (state.2.2, ballotCT)
    A.guess state.1 (ballotCT, castVoteCT)

/-- **Theorem 3 (`main.tex:309-314`), Part 2 (IND-CPA form)**: the ballot-distinguishing
advantage of a malicious `VC` equals the `Cslib.Crypto.PKE.cpaExperiment` advantage of
`vcToPKECPAAdversary` against `E.pkeCC` identically. -/
theorem theorem_3_vc_ballot_confidentiality_cpa (id : Fin nId → F) (a : Fin nRand → F) {σ : Type}
    (A : TwoStage (VCBallotSetup F nId nRand mP PK_E SK_E PK_S SK_S CommitKey Sig)
      (MessagePair Candidate) (BallotCT × EVCT) Bool σ) :
    Experiment.advantage (E.vcBallotCPAExperiment id a A false)
        (E.vcBallotCPAExperiment id a A true) =
      Experiment.advantage
        (E.pkeCC.cpaExperiment (fun _ _ _ => true) (E.vcToPKECPAAdversary id a A) false)
        (E.pkeCC.cpaExperiment (fun _ _ _ => true) (E.vcToPKECPAAdversary id a A) true) := by
  have hWorld (b : Bool) :
      ProbComp.eval
          (E.pkeCC.cpaExperiment (fun _ _ _ => true) (E.vcToPKECPAAdversary id a A) b) =
        ProbComp.eval (E.vcBallotCPAExperiment id a A b) := by
    simp only [PKE.cpaExperiment, vcBallotCPAExperiment, vcToPKECPAAdversary, eval_lrExperiment,
      ite_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    congr 1; funext ⟨pkEncCC, skEncCC⟩
    congr 1; funext ⟨pp, skRest⟩
    congr 1; funext sp
    congr 1; funext ⟨cands, st⟩
    cases b with
    | false =>
      simp only [MessagePair.select_false]
      congr 1; funext plain₀
      exact PMF.bind_const _ _
    | true =>
      simp only [MessagePair.select_true]
      exact PMF.bind_const _ _
  simp only [Experiment.advantage, hWorld false, hWorld true]

/-- **Theorem 3 (`main.tex:309-314`), Part 3 — Deterministic detection of ballot omission by `VC`**:
whenever a malicious `VC` omits a voter's cast ballot `B_j^u` from the public Bulletin Board,
`voterCheckRecorded` returns `false`, and the voter's receipt `poReceipt` certifies the cast
vote ciphertext `EV_u` against `pk_{S_PO}`. -/
theorem theorem_3_vc_omission_detection [DecidableEq BallotCT]
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey)
    (bulletinBoard : List BallotCT) (ballotCT : BallotCT) (castVoteCT : EVCT) (poReceipt : Sig)
    (hOmitted : ballotCT ∉ bulletinBoard)
    (hReceipt : E.sigPO.verify pp.pkSigPO (.receipt castVoteCT) poReceipt = true) :
    voterCheckRecorded bulletinBoard ballotCT = false ∧
      E.sigPO.verify pp.pkSigPO (.receipt castVoteCT) poReceipt = true := by
  exact ⟨(voterCheckRecorded_eq_false_iff bulletinBoard ballotCT).mpr hOmitted, hReceipt⟩

/-- Asymptotic MQ-hardness corollary of **Theorem 3, Part 1**: if `vcToMQInverter` has negligible
MQ-inversion probability, then malicious `VC` has negligible probability of recovering a preimage
`(id', a')` of `v_p`. -/
theorem theorem_3_vc_mq_inversion_negligible
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    {nId nRand mP : ℕ → ℕ}
    {Candidate TimeStamp PK_E SK_E PK_S SK_S CommitKey Comm Open Sig ETCT BallotCT EVCT :
      ℕ → Type}
    (E : ∀ κ, PQEVot (F κ) (nId κ) (nRand κ) (mP κ) (Candidate κ) (TimeStamp κ) (PK_E κ) (SK_E κ)
      (PK_S κ) (SK_S κ) (CommitKey κ) (Comm κ) (Open κ) (Sig κ) (ETCT κ) (BallotCT κ) (EVCT κ))
    (sampleId : ∀ κ, ProbComp (Fin (nId κ) → F κ))
    (sampleRand : ∀ κ, ProbComp (Fin (nRand κ) → F κ))
    {L : ℕ → ℕ} (cands : ∀ κ, Fin (L κ) → Candidate κ) (j : ∀ κ, Fin (L κ))
    (A : ∀ κ, VCIdentityView (F κ) (nId κ) (nRand κ) (mP κ) (PK_E κ) (SK_E κ) (PK_S κ) (SK_S κ)
      (CommitKey κ) (Sig κ) (BallotCT κ) (EVCT κ) →
      ProbComp ((Fin (nId κ) → F κ) × (Fin (nRand κ) → F κ)))
    (hMQ :
      Negligible fun κ =>
        Experiment.succProbability
          (mqInversionExperiment (E κ).sampleMQ
            (do let id ← sampleId κ; let a ← sampleRand κ; return Fin.append id a)
            ((E κ).vcToMQInverter (cands κ) (j κ) (A κ)))) :
    Negligible fun κ =>
      Experiment.succProbability
        ((E κ).vcIdentityRecoveryExperiment (sampleId κ) (sampleRand κ) (cands κ) (j κ) (A κ)) := by
  have heq :
      (fun κ =>
        Experiment.succProbability
          ((E κ).vcIdentityRecoveryExperiment (sampleId κ) (sampleRand κ) (cands κ) (j κ) (A κ))) =
      fun κ =>
        Experiment.succProbability
          (mqInversionExperiment (E κ).sampleMQ
            (do let id ← sampleId κ; let a ← sampleRand κ; return Fin.append id a)
            ((E κ).vcToMQInverter (cands κ) (j κ) (A κ))) := by
    funext κ
    exact (E κ).theorem_3_vc_mq_inversion_reduction
      (sampleId κ) (sampleRand κ) (cands κ) (j κ) (A κ)
  rw [heq]
  exact hMQ

/-- Asymptotic IND-CCA2 corollary of **Theorem 3, Part 2**: if `E.pkeCC` is IND-CCA2 secure
against `vcToPKECCAAdversary`, then malicious `VC`'s ballot-distinguishing advantage is
`Negligible`. -/
theorem theorem_3_vc_ballot_confidentiality_negligible
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    {nId nRand mP : ℕ → ℕ}
    {Candidate TimeStamp PK_E SK_E PK_S SK_S CommitKey Comm Open Sig ETCT BallotCT EVCT σ :
      ℕ → Type}
    [∀ κ, DecidableEq (BallotCT κ)]
    (E : ∀ κ, PQEVot (F κ) (nId κ) (nRand κ) (mP κ) (Candidate κ) (TimeStamp κ) (PK_E κ) (SK_E κ)
      (PK_S κ) (SK_S κ) (CommitKey κ) (Comm κ) (Open κ) (Sig κ) (ETCT κ) (BallotCT κ) (EVCT κ))
    (id : ∀ κ, Fin (nId κ) → F κ) (a : ∀ κ, Fin (nRand κ) → F κ)
    (A : ∀ κ, MaliciousVCBallotCCAAdversary (F κ) (nId κ) (nRand κ) (mP κ) (Candidate κ)
      (PK_E κ) (SK_E κ) (PK_S κ) (SK_S κ) (CommitKey κ) (Comm κ) (Open κ) (Sig κ) (BallotCT κ)
      (EVCT κ) (σ κ))
    (hCCA :
      Negligible fun κ =>
        Experiment.advantage
          (pkeCCAExperiment (E κ).pkeCC (fun _ _ _ => true)
            ((E κ).vcToPKECCAAdversary (id κ) (a κ) (A κ)) false)
          (pkeCCAExperiment (E κ).pkeCC (fun _ _ _ => true)
            ((E κ).vcToPKECCAAdversary (id κ) (a κ) (A κ)) true)) :
    Negligible fun κ =>
      Experiment.advantage
        ((E κ).vcBallotCCAExperiment (id κ) (a κ) (A κ) false)
        ((E κ).vcBallotCCAExperiment (id κ) (a κ) (A κ) true) := by
  have heq :
      (fun κ =>
        Experiment.advantage
          ((E κ).vcBallotCCAExperiment (id κ) (a κ) (A κ) false)
          ((E κ).vcBallotCCAExperiment (id κ) (a κ) (A κ) true)) =
      fun κ =>
        Experiment.advantage
          (pkeCCAExperiment (E κ).pkeCC (fun _ _ _ => true)
            ((E κ).vcToPKECCAAdversary (id κ) (a κ) (A κ)) false)
          (pkeCCAExperiment (E κ).pkeCC (fun _ _ _ => true)
            ((E κ).vcToPKECCAAdversary (id κ) (a κ) (A κ)) true) := by
    funext κ
    exact (E κ).theorem_3_vc_ballot_confidentiality_cca (id κ) (a κ) (A κ)
  rw [heq]
  exact hCCA

end PQEVot

end Papers.arxiv_2512_17613
