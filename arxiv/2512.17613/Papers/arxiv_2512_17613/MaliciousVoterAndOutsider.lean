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
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
public import Papers.arxiv_2512_17613.Protocol
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind

/-!
# Theorem 4: Security Against a Malicious Outside User or Inside Voter (`main.tex:317-323`)

This module formalizes **Theorem 4** (`main.tex:317-323`) of Srivastava et al.
(`arXiv:2512.17613`), proving all four security claims stated in its proof:

1. **Eligibility via EUF-CMA unforgeability of `Reg-Center`'s tickets**
   (`theorem_4_eligibility_ticket_unforgeability`, `theorem_4_eligibility_ticket_negligible`):
   producing a valid ticket `(v_p*, s_p*)` for a pseudonym `v_p*` never certified by `RC` reduces
   identically to `E.sigRC.eufCmaExperiment`.
2. **Non-reusability (replay prevention)** (`theorem_4_ticket_non_reusability`,
   `theorem_4_vc_no_double_ballot`): `PO`'s and `VC`'s ticket databases (`main.tex:245, 264`)
   accept each ticket at most once across any sequence of submissions.
3. **Public rejection of invalid ballots in the Tally Phase**
   (`theorem_4_invalid_ballot_rejected`): any ballot failing decryption or oblivious-signature
   verification contributes `0` to every candidate's tally.
4. **Unforgeability and `Q`-query one-more unforgeability of `Poll-Officer`'s oblivious
   signatures** (`theorem_4_fresh_oblivious_forgery_reduction`,
   `theorem_4_one_more_oblivious_forgery_bound`,
   `theorem_4_one_more_oblivious_forgery_negligible`):
   * Forging a valid oblivious signature `Σ* = (σ*, c*, r*)` on a fresh candidate-commitment pair
     reduces to `E.sigPO.eufCmaExperiment`.
   * More generally, a malicious inside voter making at most `Q` oblivious signing queries to `PO`
     and outputting `Q + 1` valid oblivious signatures on pairwise distinct `(cand, c)` pairs must
     either forge a fresh `MQS` signature under `pk_{S_PO}` or produce a commitment binding
     collision (`Commitment.BindingCollision`), giving the exact additive bound
     `Pr[one-more] ≤ Pr[EUF-CMA(sigPO)] + Pr[Binding(commitScheme)]`.

## Main definitions

* `Papers.arxiv_2512_17613.PQEVot.outsiderTicketAttackExperiment`, `outsiderToRCSigForger`
* `Papers.arxiv_2512_17613.PQEVot.processTicketAttempts`, `vcProcessSubmissions`
* `Papers.arxiv_2512_17613.obliviousSignOracle`, `freshObliviousForgeryExperiment`,
  `oneMoreObliviousForgeryExperiment`, `oneMoreToMQSForger`, `oneMoreToBindingAdversary`

## Main results

* `Papers.arxiv_2512_17613.PQEVot.theorem_4_eligibility_ticket_unforgeability`
* `Papers.arxiv_2512_17613.PQEVot.theorem_4_ticket_non_reusability`
* `Papers.arxiv_2512_17613.PQEVot.theorem_4_vc_no_double_ballot`
* `Papers.arxiv_2512_17613.PQEVot.theorem_4_invalid_ballot_rejected`
* `Papers.arxiv_2512_17613.theorem_4_fresh_oblivious_forgery_reduction`
* `Papers.arxiv_2512_17613.theorem_4_one_more_oblivious_forgery_bound`
* `Papers.arxiv_2512_17613.theorem_4_one_more_oblivious_forgery_negligible`
-/

public section

namespace Papers.arxiv_2512_17613

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Part 4a, 4b, 4c: Eligibility, Non-Reusability, and Invalid-Ballot Rejection -/

namespace PQEVot

variable {F : Type} [Field F] [DecidableEq F] {nId nRand mP : ℕ}
variable {Candidate TimeStamp PK_E SK_E PK_S SK_S CommitKey Comm Open Sig ETCT BallotCT EVCT : Type}
variable (E : PQEVot F nId nRand mP Candidate TimeStamp PK_E SK_E PK_S SK_S CommitKey Comm Open Sig
  ETCT BallotCT EVCT)

/-- Preparation of all public parameters other than `RC`'s signature public key `pkSigRC`. -/
def preparationWithRCSigPK (pkSigRC : PK_S) :
    ProbComp (PublicParams F nId nRand mP PK_E PK_S CommitKey) := do
  let (pkEncRC, _) ← E.pkeRC.keyGen
  let (pkEncPO, _) ← E.pkePO.keyGen
  let (pkEncCC, _) ← E.pkeCC.keyGen
  let (pkEncVC, _) ← E.pkeVC.keyGen
  let (pkSigPO, _) ← E.sigPO.keyGen
  let (pkSigCC, _) ← E.sigCC.keyGen
  let (pkSigVC, _) ← E.sigVC.keyGen
  let mqMap ← E.sampleMQ
  let ck ← E.commitScheme.keyGen
  return ⟨pkSigRC, pkSigPO, pkSigCC, pkSigVC, pkEncRC, pkEncPO, pkEncCC, pkEncVC, mqMap, ck⟩

/-- Eligibility attack experiment (`main.tex:322`): an outside adversary receives the public
parameters `pp`, may query `RC`'s ticket-signing oracle on pseudonyms, and wins iff it produces
a valid ticket `(v_p*, s_p*)` whose pseudonym `v_p*` was never signed by `RC`. -/
def outsiderTicketAttackExperiment
    (A : PublicParams F nId nRand mP PK_E PK_S CommitKey →
      ProbOracleComp (fun _ : Fin mP → F => Sig) (Ticket F mP Sig)) : Experiment := do
  let (pkSigRC, skSigRC) ← E.sigRC.keyGen
  let pp ← E.preparationWithRCSigPK pkSigRC
  let (ticket, log) ← (A pp).runLog (E.sigRC.sign skSigRC)
  return E.ticketValid pp ticket && decide (ticket.pseudonym ∉ log.map Prod.fst)

/-- Explicit EUF-CMA forger against `E.sigRC` built from an outside eligibility adversary `A`. -/
def outsiderToRCSigForger
    (A : PublicParams F nId nRand mP PK_E PK_S CommitKey →
      ProbOracleComp (fun _ : Fin mP → F => Sig) (Ticket F mP Sig)) :
    Signature.Forger PK_S (Fin mP → F) Sig := fun pkSigRC => do
  let pp ← ProbOracleComp.sample (E.preparationWithRCSigPK pkSigRC)
  let ticket ← A pp
  return (ticket.pseudonym, ticket.signature)

/-- Support lemma: `preparationWithRCSigPK pkSigRC` preserves `pp.pkSigRC = pkSigRC`. -/
theorem pkSigRC_eq_of_mem_support_preparationWithRCSigPK {pkSigRC : PK_S}
    {pp : PublicParams F nId nRand mP PK_E PK_S CommitKey}
    (h : pp ∈ (ProbComp.eval (E.preparationWithRCSigPK pkSigRC)).support) :
    pp.pkSigRC = pkSigRC := by
  simp only [preparationWithRCSigPK, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  rcases h with ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩
  rfl

private theorem runLogWith_ofSign {SK M Sig α : Type} [Inhabited Sig]
    (sign : SK → M → ProbComp Sig) (sk : SK) (A : ProbOracleComp (fun _ : M => Sig) α) :
    A.runLogWith (Signer.ofSign sign sk) = A.runLog (sign sk) := rfl

/-- **Theorem 4 (`main.tex:317-323`), Part 1 — Eligibility via `RC` ticket unforgeability**:
an outside adversary's probability of forging a valid ticket for an uncertified pseudonym equals
the `eufCmaExperiment` success probability of `outsiderToRCSigForger` against `E.sigRC`. -/
theorem theorem_4_eligibility_ticket_unforgeability [Inhabited Sig]
    (A : PublicParams F nId nRand mP PK_E PK_S CommitKey →
      ProbOracleComp (fun _ : Fin mP → F => Sig) (Ticket F mP Sig)) :
    Experiment.succProbability (E.outsiderTicketAttackExperiment A) =
      Experiment.succProbability (E.sigRC.eufCmaExperiment (E.outsiderToRCSigForger A)) := by
  have hEval :
      ProbComp.eval (E.outsiderTicketAttackExperiment A) =
        ProbComp.eval (E.sigRC.eufCmaExperiment (E.outsiderToRCSigForger A)) := by
    simp only [outsiderTicketAttackExperiment, Signature.Scheme.eufCmaExperiment,
      outsiderToRCSigForger, forgeExperiment, runLogWith_ofSign,
      ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    congr 1; funext ⟨pkSigRC, skSigRC⟩
    refine PMF.bind_congr_on_support _ _ _ fun pp hpp => ?_
    have hpk := E.pkSigRC_eq_of_mem_support_preparationWithRCSigPK hpp
    congr 1; funext ⟨ticket, log⟩
    simp only [ticketValid_eq, freshMessage, hpk]
  simp only [Experiment.succProbability, hEval]

/-- Asymptotic eligibility corollary of **Theorem 4, Part 1**: if `E.sigRC` is EUF-CMA secure
against `outsiderToRCSigForger`, then forging an eligible ticket has `Negligible` probability. -/
theorem theorem_4_eligibility_ticket_negligible
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    {nId nRand mP : ℕ → ℕ}
    {Candidate TimeStamp PK_E SK_E PK_S SK_S CommitKey Comm Open Sig ETCT BallotCT EVCT :
      ℕ → Type}
    [∀ κ, Inhabited (Sig κ)]
    (E : ∀ κ, PQEVot (F κ) (nId κ) (nRand κ) (mP κ) (Candidate κ) (TimeStamp κ) (PK_E κ) (SK_E κ)
      (PK_S κ) (SK_S κ) (CommitKey κ) (Comm κ) (Open κ) (Sig κ) (ETCT κ) (BallotCT κ) (EVCT κ))
    (A : ∀ κ, PublicParams (F κ) (nId κ) (nRand κ) (mP κ) (PK_E κ) (PK_S κ) (CommitKey κ) →
      ProbOracleComp (fun _ : Fin (mP κ) → F κ => Sig κ) (Ticket (F κ) (mP κ) (Sig κ)))
    (hEUF :
      Negligible fun κ =>
        Experiment.succProbability
          ((E κ).sigRC.eufCmaExperiment ((E κ).outsiderToRCSigForger (A κ)))) :
    Negligible fun κ =>
      Experiment.succProbability ((E κ).outsiderTicketAttackExperiment (A κ)) := by
  have heq :
      (fun κ => Experiment.succProbability ((E κ).outsiderTicketAttackExperiment (A κ))) =
      fun κ =>
        Experiment.succProbability
          ((E κ).sigRC.eufCmaExperiment ((E κ).outsiderToRCSigForger (A κ))) := by
    funext κ
    exact (E κ).theorem_4_eligibility_ticket_unforgeability (A κ)
  rw [heq]
  exact hEUF

/-- Process a sequence of ticket-submission attempts through `acceptTicketStep`, returning the
list of accepted tickets and the final replay database (`main.tex:245`). -/
def processTicketAttempts [DecidableEq Sig] (isValid : Ticket F mP Sig → Bool)
    (db : List (Ticket F mP Sig)) :
    List (Ticket F mP Sig) → List (Ticket F mP Sig) × List (Ticket F mP Sig)
  | [] => ([], db)
  | t :: ts =>
    let (ok, db') := acceptTicketStep isValid db t
    let (acc, dbFinal) := processTicketAttempts isValid db' ts
    if ok then (t :: acc, dbFinal) else (acc, dbFinal)

omit [Field F] in
private theorem processTicketAttempts_nodup_and_disjoint [DecidableEq Sig]
    (isValid : Ticket F mP Sig → Bool) :
    ∀ (attempts db : List (Ticket F mP Sig)),
      (processTicketAttempts isValid db attempts).1.Nodup ∧
      ∀ t ∈ (processTicketAttempts isValid db attempts).1, t ∉ db
  | [], db => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | t :: ts, db => by
    unfold processTicketAttempts
    rw [acceptTicketStep_eq_ite]
    by_cases h : isValid t && decide (t ∉ db)
    · simp only [h, ite_true]
      have hnot : t ∉ db := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.2
      have ih := processTicketAttempts_nodup_and_disjoint isValid ts (t :: db)
      refine ⟨List.nodup_cons.mpr ⟨fun hmem => ih.2 t hmem List.mem_cons_self, ih.1⟩, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hnot
      · exact fun hdb => ih.2 u hu' (List.mem_cons_of_mem t hdb)
    · simp only [h, Bool.false_eq_true, ite_false]
      exact processTicketAttempts_nodup_and_disjoint isValid ts db

omit [Field F] in
/-- **Theorem 4 (`main.tex:317-323`), Part 2 — Ticket non-reusability (no double voting)**:
starting from an empty database, `PO`'s replay check (`main.tex:245`) accepts each ticket at most
once across any sequence of attempts, and deterministically rejects any ticket already stored in
`db`. -/
theorem theorem_4_ticket_non_reusability [DecidableEq Sig]
    (isValid : Ticket F mP Sig → Bool) (attempts : List (Ticket F mP Sig)) :
    (processTicketAttempts isValid [] attempts).1.Nodup ∧
    (∀ t, (processTicketAttempts isValid [] attempts).1.count t ≤ 1) ∧
    (∀ db t, t ∈ db → acceptTicketStep isValid db t = (false, db)) := by
  have hnd := (processTicketAttempts_nodup_and_disjoint isValid attempts []).1
  refine ⟨hnd, fun t => List.nodup_iff_count_le_one.mp hnd t, fun db t ht => ?_⟩
  rw [acceptTicketStep_eq_ite]
  simp only [ht, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]

/-- Sequential `Vot-Center` processing of a list of cast encrypted ballots `EV_u`
(`main.tex:264`). -/
def vcProcessSubmissions [DecidableEq Sig]
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skEncVC : SK_E)
    (st : VotCenterState F mP Sig BallotCT) :
    List EVCT → VotCenterState F mP Sig BallotCT
  | [] => st
  | ev :: evs =>
    match E.vcVerifyAndPublish pp skEncVC st ev with
    | none => vcProcessSubmissions pp skEncVC st evs
    | some (_, st') => vcProcessSubmissions pp skEncVC st' evs

/-- **Theorem 4, Part 2 (`VC`-side non-reusability)**: starting from an empty database, `VC`'s
sequential verification (`main.tex:264`) preserves uniqueness of recorded tickets (`Nodup`), so no
ticket can be accepted into `VC`'s database twice. -/
theorem theorem_4_vc_no_double_ballot [DecidableEq Sig]
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skEncVC : SK_E)
    (submissions : List EVCT) :
    ((E.vcProcessSubmissions pp skEncVC ⟨[], []⟩ submissions).database.map Prod.fst).Nodup := by
  suffices h : ∀ (evs : List EVCT) (st : VotCenterState F mP Sig BallotCT),
      (st.database.map Prod.fst).Nodup →
      ((E.vcProcessSubmissions pp skEncVC st evs).database.map Prod.fst).Nodup from
    h submissions ⟨[], []⟩ List.nodup_nil
  intro evs
  induction evs with
  | nil => intro st hnd; exact hnd
  | cons ev evs ih =>
    intro st hnd
    unfold vcProcessSubmissions
    cases hStep : E.vcVerifyAndPublish pp skEncVC st ev with
    | none => exact ih st hnd
    | some res =>
      rcases res with ⟨b, st'⟩
      refine ih st' ?_
      obtain ⟨ticket, -, -, hfresh, rfl⟩ :=
        (E.vcVerifyAndPublish_eq_some_iff pp skEncVC st ev b st').mp hStep
      exact List.nodup_cons.mpr ⟨hfresh, hnd⟩

/-- **Theorem 4 (`main.tex:317-323`), Part 3 — Rejection of invalid ballots in Tally Phase**:
any ballot `B` whose decryption fails or whose oblivious signature fails verification is rejected
by `decryptAndVerifyBallot` and contributes `0` to every candidate's tally. -/
theorem theorem_4_invalid_ballot_rejected [DecidableEq Candidate]
    (pp : PublicParams F nId nRand mP PK_E PK_S CommitKey) (skEncCC : SK_E)
    (bulletinBoard : List BallotCT) (ballotCT : BallotCT)
    (hInvalid : ∀ osig cand, E.pkeCC.decrypt skEncCC ballotCT = some (osig, cand) →
      E.verifyObliviousSig pp cand osig = false) :
    E.decryptAndVerifyBallot pp skEncCC ballotCT = none ∧
    ∀ cand, E.computeTally pp skEncCC (ballotCT :: bulletinBoard) cand =
      E.computeTally pp skEncCC bulletinBoard cand := by
  have hNone := E.decryptAndVerifyBallot_eq_none_of_invalid pp skEncCC ballotCT hInvalid
  exact ⟨hNone, fun cand => E.computeTally_cons_none pp skEncCC bulletinBoard ballotCT cand hNone⟩

end PQEVot

/-! ### Part 4d: Oblivious Signature Unforgeability & One-More Unforgeability (`main.tex:322`) -/

section ObliviousUnforgeability

variable {CommitKey PK_S SK_S Candidate Comm Open Sig EVCT : Type}

/-- Simulated `PO` oblivious-signing handler forwarding one commitment query `c : Comm` to `L`
queries `.ballot (cands i) c` on `sigPO`'s signing oracle (`main.tex:246`). -/
def obliviousSignOracle {L : ℕ} (cands : Fin L → Candidate) (c : Comm) :
    ProbOracleComp (fun _ : POMessage Candidate Comm EVCT => Sig) (Fin L → Sig) :=
  OracleComp.pi fun i => ProbOracleComp.query (.ballot (cands i) c)

/-- Honest `PO` oblivious-signing response for commitment `c` over `L` candidates. -/
def poObliviousSignResponse (sigPO : Signature.Scheme PK_S SK_S (POMessage Candidate Comm EVCT) Sig)
    (skSigPO : SK_S) {L : ℕ} (cands : Fin L → Candidate) (c : Comm) : ProbComp (Fin L → Sig) :=
  OracleComp.pi fun i => sigPO.sign skSigPO (.ballot (cands i) c)

/-- Every oblivious signing query `c` logs `L` signature queries `(.ballot (cands i) c, sigs i)`. -/
private theorem runState_pi_query_log {Q R : Type} (O : Q → ProbComp R) :
    ∀ {L : ℕ} (q : Fin L → Q) (log : List (Q × R)),
      (ProbOracleComp.runState
        (OracleComp.pi fun i => ProbOracleComp.query (spec := fun _ : Q => R) (q i))
        (fun x seen => (fun r => (r, seen ++ [(x, r)])) <$> O x)).run log =
        (fun sigs => (sigs, log ++ List.ofFn fun i => (q i, sigs i))) <$>
          OracleComp.pi fun i => O (q i)
  | 0, q, log => by
    simp only [OracleComp.pi_zero, ProbOracleComp.runState_pure, StateT.run_pure, List.ofFn_zero,
      List.append_nil, map_pure]
  | L + 1, q, log => by
    simp only [OracleComp.pi_succ, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      ProbOracleComp.runState_map, StateT.run_bind, StateT.run_map, map_bind]
    simp only [StateT.run, bind_map_left]
    apply bind_congr
    intro first
    have hrec := runState_pi_query_log O (fun i => q i.succ) (log ++ [(q 0, first)])
    simp only [StateT.run] at hrec
    rw [hrec]
    simp only [Functor.map_map, List.append_assoc, List.singleton_append]
    congr 1; funext rest
    simp [List.ofFn_succ]

/-- Expand a log of oblivious commitment queries into the exact list of `POMessage`s signed by
`sigPO`. -/
def expandObliviousLog {L : ℕ} (cands : Fin L → Candidate) (oblLog : List (Comm × (Fin L → Sig))) :
    List (POMessage Candidate Comm EVCT × Sig) :=
  oblLog.flatMap fun entry => List.ofFn fun i => (.ballot (cands i) entry.1, entry.2 i)

/-- Exact simulation identity: substituting `obliviousSignOracle cands` into any oracle adversary
`A` and running against `sigPO`'s logged signing oracle has the EXACT same joint distribution on
`(result, expandedSigLog)` as running `A` against `poObliviousSignResponse` and expanding the
oblivious query log. -/
private theorem runState_simulate_obliviousSign
    (sigPO : Signature.Scheme PK_S SK_S (POMessage Candidate Comm EVCT) Sig)
    (skSigPO : SK_S) {L : ℕ} (cands : Fin L → Candidate) {α : Type}
    (A : ProbOracleComp (fun _ : Comm => Fin L → Sig) α)
    (oblLog : List (Comm × (Fin L → Sig))) :
    ((ProbOracleComp.simulate (obliviousSignOracle (EVCT := EVCT) cands) A).runState
      (fun q seen => (fun r => (r, seen ++ [(q, r)])) <$> sigPO.sign skSigPO q)).run
        (expandObliviousLog cands oblLog) =
      (fun res => (res.1, expandObliviousLog cands res.2)) <$>
        (A.runState (fun c seen =>
          (fun sigs => (sigs, seen ++ [(c, sigs)])) <$>
            poObliviousSignResponse sigPO skSigPO cands c)).run oblLog := by
  induction A using ProbOracleComp.induction generalizing oblLog with
  | pure a => simp
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
      StateT.run_lift, bind_assoc, pure_bind, map_bind]
    exact bind_congr fun v => ih v oblLog
  | query_bind c cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind]
    simp only [obliviousSignOracle, poObliviousSignResponse]
    rw [runState_pi_query_log (sigPO.sign skSigPO) (fun i => POMessage.ballot (cands i) c)
      (expandObliviousLog cands oblLog)]
    simp only [StateT.run, bind_map_left, map_bind]
    apply bind_congr
    intro sigs
    have hlog :
        expandObliviousLog (EVCT := EVCT) cands oblLog ++
          List.ofFn (fun i => (POMessage.ballot (cands i) c, sigs i)) =
        expandObliviousLog (EVCT := EVCT) cands (oblLog ++ [(c, sigs)]) := by
      simp [expandObliviousLog, List.flatMap_append]
    rw [hlog]
    exact ih sigs (oblLog ++ [(c, sigs)])

/-- Exact `runLog` simulation theorem for `obliviousSignOracle`. -/
theorem runLog_simulate_obliviousSign
    (sigPO : Signature.Scheme PK_S SK_S (POMessage Candidate Comm EVCT) Sig)
    (skSigPO : SK_S) {L : ℕ} (cands : Fin L → Candidate) {α : Type}
    (A : ProbOracleComp (fun _ : Comm => Fin L → Sig) α) :
    (ProbOracleComp.simulate (obliviousSignOracle (EVCT := EVCT) cands) A).runLog
        (sigPO.sign skSigPO) =
      (fun res => (res.1, expandObliviousLog cands res.2)) <$>
        A.runLog (poObliviousSignResponse sigPO skSigPO cands) :=
  runState_simulate_obliviousSign sigPO skSigPO cands A []

/-- Membership in the messages of `expandObliviousLog cands oblLog`: a ballot message
`.ballot cand c` was signed iff `c` was queried in `oblLog` and `cand = cands i` for some `i`. -/
theorem mem_map_fst_expandObliviousLog_iff {L : ℕ} (cands : Fin L → Candidate)
    (oblLog : List (Comm × (Fin L → Sig))) (cand : Candidate) (c : Comm) :
    (POMessage.ballot cand c : POMessage Candidate Comm EVCT) ∈
        (expandObliviousLog (EVCT := EVCT) cands oblLog).map Prod.fst ↔
      c ∈ oblLog.map Prod.fst ∧ ∃ i : Fin L, cands i = cand := by
  simp only [expandObliviousLog, List.map_flatMap, List.mem_flatMap, List.mem_map,
    List.mem_ofFn, Prod.exists]
  constructor
  · rintro ⟨c', sigs, hmem, m, s, ⟨i, hi⟩, rfl⟩
    rcases Prod.mk.inj hi with ⟨hm, -⟩
    injection hm with hcand hc
    subst hcand; subst hc
    exact ⟨⟨c', sigs, hmem, rfl⟩, i, rfl⟩
  · rintro ⟨⟨c', sigs, hmem, rfl⟩, i, rfl⟩
    exact ⟨c', sigs, hmem, .ballot (cands i) c', sigs i, ⟨i, rfl⟩, rfl⟩

/-- Verification check for an oblivious signature `Σ = (σ, c, r)` on `cand` under `(ck, pk)`. -/
def obliviousSigValid (commitScheme : Commitment.Scheme CommitKey Candidate Comm Open)
    (sigPO : Signature.Scheme PK_S SK_S (POMessage Candidate Comm EVCT) Sig)
    (ck : CommitKey) (pk : PK_S) (cand : Candidate) (osig : ObliviousSig Sig Comm Open) : Bool :=
  commitScheme.verify ck cand osig.comm osig.opening &&
    sigPO.verify pk (.ballot cand osig.comm) osig.sig

/-- Fresh oblivious-signature forgery experiment (`main.tex:322`): given `(ck, pk)` and access to
`PO`'s oblivious signing oracle over `cands`, the adversary outputs `(cand*, Σ*)` and wins iff
`Σ*` verifies on `cand*` and `.ballot cand* Σ*.comm` was never signed by `PO`. -/
def freshObliviousForgeryExperiment [DecidableEq Candidate] [DecidableEq Comm] [DecidableEq EVCT]
    (commitScheme : Commitment.Scheme CommitKey Candidate Comm Open)
    (sigPO : Signature.Scheme PK_S SK_S (POMessage Candidate Comm EVCT) Sig)
    {L : ℕ} (cands : Fin L → Candidate)
    (A : CommitKey → PK_S →
      ProbOracleComp (fun _ : Comm => Fin L → Sig) (Candidate × ObliviousSig Sig Comm Open)) :
    Experiment := do
  let ck ← commitScheme.keyGen
  let (pk, sk) ← sigPO.keyGen
  let ((cand, osig), oblLog) ← (A ck pk).runLog (poObliviousSignResponse sigPO sk cands)
  return obliviousSigValid commitScheme sigPO ck pk cand osig &&
    decide ((POMessage.ballot cand osig.comm : POMessage Candidate Comm EVCT) ∉
      (expandObliviousLog cands oblLog).map Prod.fst)

/-- Explicit EUF-CMA forger against `sigPO` built from a fresh oblivious-signature forger `A`. -/
def freshObliviousToMQSForger (commitScheme : Commitment.Scheme CommitKey Candidate Comm Open)
    {L : ℕ} (cands : Fin L → Candidate)
    (A : CommitKey → PK_S →
      ProbOracleComp (fun _ : Comm => Fin L → Sig) (Candidate × ObliviousSig Sig Comm Open)) :
    Signature.Forger PK_S (POMessage Candidate Comm EVCT) Sig := fun pk => do
  let ck ← ProbOracleComp.sample commitScheme.keyGen
  let (cand, osig) ← ProbOracleComp.simulate (obliviousSignOracle (EVCT := EVCT) cands) (A ck pk)
  return (.ballot cand osig.comm, osig.sig)

/-- **Theorem 4 (`main.tex:317-323`), Part 4a — Direct unforgeability of `PO`'s oblivious
signature**: forging a valid oblivious signature on any fresh `(cand*, c*)` pair is bounded by
`sigPO.eufCmaExperiment` via `freshObliviousToMQSForger`. -/
theorem theorem_4_fresh_oblivious_forgery_reduction
    [DecidableEq Candidate] [DecidableEq Comm] [DecidableEq EVCT] [Inhabited Sig]
    (commitScheme : Commitment.Scheme CommitKey Candidate Comm Open)
    (sigPO : Signature.Scheme PK_S SK_S (POMessage Candidate Comm EVCT) Sig)
    {L : ℕ} (cands : Fin L → Candidate)
    (A : CommitKey → PK_S →
      ProbOracleComp (fun _ : Comm => Fin L → Sig) (Candidate × ObliviousSig Sig Comm Open)) :
    Experiment.succProbability
        (freshObliviousForgeryExperiment commitScheme sigPO cands A) ≤
      Experiment.succProbability
        (sigPO.eufCmaExperiment (freshObliviousToMQSForger commitScheme cands A)) := by
  apply Game.succProbability_mono
  simp only [freshObliviousForgeryExperiment, Signature.Scheme.eufCmaExperiment,
    freshObliviousToMQSForger, forgeExperiment, PQEVot.runLogWith_ofSign,
    ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  conv_rhs => rw [PMF.bind_comm]
  refine PMF.bind_apply_mono_on_support _ true fun ck _ =>
    PMF.bind_apply_mono_on_support _ true fun ⟨pk, sk⟩ _ => ?_
  have hsim := runLog_simulate_obliviousSign sigPO sk cands (A ck pk)
  simp only [ProbOracleComp.runLog] at hsim
  rw [hsim, ProbComp.eval_map, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨⟨cand, osig⟩, oblLog⟩ _ => ?_
  simp only [obliviousSigValid, freshMessage, PMF.pure_apply]
  cases commitScheme.verify ck cand osig.comm osig.opening <;>
    cases hS : sigPO.verify pk (.ballot cand osig.comm) osig.sig <;>
    simp [hS]
  by_cases hmem :
      (POMessage.ballot cand osig.comm : POMessage Candidate Comm EVCT) ∈
        (expandObliviousLog cands oblLog).map Prod.fst <;>
    simp [hmem]

/-! #### `Q`-Query One-More Oblivious Forgery (EUF-CMA + Commitment Binding, `main.tex:322`) -/

/-- Winning predicate for a `Q`-query one-more oblivious forgery: the adversary produces strictly
more than `Q` valid oblivious signatures whose `(candidate, commitment)` pairs are pairwise
distinct. -/
def isOneMoreObliviousForgery [DecidableEq Candidate] [DecidableEq Comm]
    (commitScheme : Commitment.Scheme CommitKey Candidate Comm Open)
    (sigPO : Signature.Scheme PK_S SK_S (POMessage Candidate Comm EVCT) Sig)
    (ck : CommitKey) (pk : PK_S) (Q : ℕ)
    (outs : List (Candidate × ObliviousSig Sig Comm Open)) : Bool :=
  decide (Q < outs.length) &&
    decide (outs.map fun p => (p.1, p.2.comm)).Nodup &&
    outs.all fun p => obliviousSigValid commitScheme sigPO ck pk p.1 p.2

/-- The `Q`-query one-more oblivious forgery experiment (`main.tex:322`): given `(ck, pk)` and
`PO`'s oblivious signing oracle over `cands`, a `Q`-query bounded adversary wins iff it outputs
strictly more than `Q` valid oblivious signatures on distinct `(candidate, commitment)` pairs. -/
def oneMoreObliviousForgeryExperiment [DecidableEq Candidate] [DecidableEq Comm]
    (commitScheme : Commitment.Scheme CommitKey Candidate Comm Open)
    (sigPO : Signature.Scheme PK_S SK_S (POMessage Candidate Comm EVCT) Sig)
    {L : ℕ} (cands : Fin L → Candidate) (Q : ℕ)
    (A : CommitKey → PK_S →
      ProbOracleComp (fun _ : Comm => Fin L → Sig)
        (List (Candidate × ObliviousSig Sig Comm Open))) : Experiment := do
  let ck ← commitScheme.keyGen
  let (pk, sk) ← sigPO.keyGen
  let (outs, _) ← (A ck pk).runLog (poObliviousSignResponse sigPO sk cands)
  return isOneMoreObliviousForgery commitScheme sigPO ck pk Q outs

/-- Deterministic search for a fresh `MQS` forgery among a list of oblivious signatures given the
list of already-signed messages. -/
def findFreshMQSForgery [DecidableEq Candidate] [DecidableEq Comm] [DecidableEq EVCT]
    (signedMsgs : List (POMessage Candidate Comm EVCT))
    (outs : List (Candidate × ObliviousSig Sig Comm Open)) :
    Option (POMessage Candidate Comm EVCT × Sig) :=
  (outs.find? fun p =>
    decide ((POMessage.ballot p.1 p.2.comm : POMessage Candidate Comm EVCT) ∉ signedMsgs)).map
    fun p => (.ballot p.1 p.2.comm, p.2.sig)

/-- Deterministic search for a commitment binding collision (two outputs opening the same
commitment `c` to distinct candidates `m₀ ≠ m₁`) among a list of oblivious signatures. -/
def findBindingCollision [DecidableEq Candidate] [DecidableEq Comm] :
    List (Candidate × ObliviousSig Sig Comm Open) →
    Option (Commitment.BindingCollision Candidate Comm Open)
  | [] => none
  | p :: rest =>
    match rest.find? fun q => decide (q.2.comm = p.2.comm ∧ q.1 ≠ p.1) with
    | some q => some ⟨p.2.comm, p.1, p.2.opening, q.1, q.2.opening⟩
    | none => findBindingCollision rest

private theorem findBindingCollision_spec [DecidableEq Candidate] [DecidableEq Comm] :
    ∀ {outs : List (Candidate × ObliviousSig Sig Comm Open)}
      {col : Commitment.BindingCollision Candidate Comm Open},
      findBindingCollision outs = some col →
      col.msg₀ ≠ col.msg₁ ∧
      (∃ s₀, (col.msg₀, ⟨s₀, col.commitment, col.opening₀⟩) ∈ outs) ∧
      (∃ s₁, (col.msg₁, ⟨s₁, col.commitment, col.opening₁⟩) ∈ outs)
  | [], _, h => by simp [findBindingCollision] at h
  | p :: rest, col, h => by
    unfold findBindingCollision at h
    cases hFind : rest.find? (fun q => decide (q.2.comm = p.2.comm ∧ q.1 ≠ p.1)) with
    | some q =>
      rw [hFind] at h
      simp only [Option.some.injEq] at h
      subst h
      have hmem : q ∈ rest := List.mem_of_find?_eq_some hFind
      have hpred := List.find?_some hFind
      simp only [decide_eq_true_eq] at hpred
      refine ⟨Ne.symm hpred.2, ⟨p.2.sig, List.mem_cons_self⟩, ?_⟩
      refine ⟨q.2.sig, List.mem_cons_of_mem p ?_⟩
      cases q with
      | mk qm qos =>
        cases qos with
        | mk qs qc qo =>
          simp only at hpred
          rcases hpred with ⟨hc, -⟩
          subst hc
          exact hmem
    | none =>
      rw [hFind] at h
      obtain ⟨hne, ⟨s₀, h₀⟩, ⟨s₁, h₁⟩⟩ := findBindingCollision_spec h
      exact ⟨hne, ⟨s₀, List.mem_cons_of_mem p h₀⟩, ⟨s₁, List.mem_cons_of_mem p h₁⟩⟩

private theorem exists_findBindingCollision_of_not_nodup_comm
    [DecidableEq Candidate] [DecidableEq Comm] :
    ∀ {outs : List (Candidate × ObliviousSig Sig Comm Open)},
      (outs.map fun p => (p.1, p.2.comm)).Nodup →
      ¬ (outs.map fun p => p.2.comm).Nodup →
      ∃ col, findBindingCollision outs = some col
  | [], _, hnot => (hnot List.nodup_nil).elim
  | p :: rest, hndPair, hnot => by
    simp only [List.map_cons, List.nodup_cons] at hndPair hnot
    by_cases hmem : p.2.comm ∈ rest.map fun q => q.2.comm
    · obtain ⟨q, hqmem, hqcomm⟩ := List.mem_map.mp hmem
      have hqne : q.1 ≠ p.1 := by
        intro heq
        apply hndPair.1
        refine List.mem_map.mpr ⟨q, hqmem, ?_⟩
        exact Prod.ext heq hqcomm
      have hSome :
          (rest.find? fun q => decide (q.2.comm = p.2.comm ∧ q.1 ≠ p.1)).isSome = true :=
        List.find?_isSome.mpr ⟨q, hqmem, decide_eq_true ⟨hqcomm, hqne⟩⟩
      obtain ⟨q', hFind⟩ := Option.isSome_iff_exists.mp hSome
      refine ⟨⟨p.2.comm, p.1, p.2.opening, q'.1, q'.2.opening⟩, ?_⟩
      unfold findBindingCollision
      rw [hFind]
    · have hrestNot : ¬ (rest.map fun q => q.2.comm).Nodup := fun hr => hnot ⟨hmem, hr⟩
      obtain ⟨col, hcol⟩ := exists_findBindingCollision_of_not_nodup_comm hndPair.2 hrestNot
      cases hFind : rest.find? (fun q => decide (q.2.comm = p.2.comm ∧ q.1 ≠ p.1)) with
      | some q' =>
        refine ⟨⟨p.2.comm, p.1, p.2.opening, q'.1, q'.2.opening⟩, ?_⟩
        unfold findBindingCollision
        rw [hFind]
      | none =>
        refine ⟨col, ?_⟩
        unfold findBindingCollision
        rw [hFind]
        exact hcol

/-- **Pigeonhole Dichotomy**: if an adversary issues at most `Q` commitment queries in `oblLog`
and outputs a valid `Q`-query one-more oblivious forgery `outs`, then EITHER `outs` contains a
fresh `MQS` forgery (not in `expandObliviousLog cands oblLog`), OR `findBindingCollision outs`
extracts a valid `Commitment.BindingCollision`. -/
theorem oneMore_pigeonhole_dichotomy [DecidableEq Candidate] [DecidableEq Comm] [DecidableEq EVCT]
    (commitScheme : Commitment.Scheme CommitKey Candidate Comm Open)
    (sigPO : Signature.Scheme PK_S SK_S (POMessage Candidate Comm EVCT) Sig)
    {L : ℕ} (cands : Fin L → Candidate) (ck : CommitKey) (pk : PK_S) (Q : ℕ)
    (oblLog : List (Comm × (Fin L → Sig)))
    (outs : List (Candidate × ObliviousSig Sig Comm Open))
    (hQ : oblLog.length ≤ Q)
    (hWin : isOneMoreObliviousForgery commitScheme sigPO ck pk Q outs = true) :
    (∃ m σ, findFreshMQSForgery ((expandObliviousLog (EVCT := EVCT) cands oblLog).map Prod.fst)
        outs = some (m, σ) ∧
      sigPO.verify pk m σ = true ∧
      m ∉ (expandObliviousLog (EVCT := EVCT) cands oblLog).map Prod.fst) ∨
    (∃ col, findBindingCollision outs = some col ∧
      commitScheme.isBindingCollision ck col = true) := by
  simp only [isOneMoreObliviousForgery, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hWin
  rcases hWin with ⟨⟨hLen, hNodup⟩, hAllValid⟩
  let signedMsgs := (expandObliviousLog (EVCT := EVCT) cands oblLog).map Prod.fst
  by_cases hFresh : ∃ p ∈ outs, (POMessage.ballot p.1 p.2.comm : POMessage Candidate Comm EVCT) ∉
      signedMsgs
  · left
    have hIsSome : (outs.find? fun p =>
        decide ((POMessage.ballot p.1 p.2.comm : POMessage Candidate Comm EVCT) ∉
          signedMsgs)).isSome = true := by
      obtain ⟨p, hp, hnot⟩ := hFresh
      exact List.find?_isSome.mpr ⟨p, hp, decide_eq_true hnot⟩
    obtain ⟨p, hFind⟩ := Option.isSome_iff_exists.mp hIsSome
    have hpmem : p ∈ outs := List.mem_of_find?_eq_some hFind
    have hpnot : (POMessage.ballot p.1 p.2.comm : POMessage Candidate Comm EVCT) ∉ signedMsgs := by
      simpa only [decide_eq_true_eq] using List.find?_some hFind
    have hpvalid := hAllValid p hpmem
    simp only [obliviousSigValid, Bool.and_eq_true] at hpvalid
    refine ⟨.ballot p.1 p.2.comm, p.2.sig, ?_, hpvalid.2, hpnot⟩
    unfold findFreshMQSForgery
    change (outs.find? fun p =>
      decide ((POMessage.ballot p.1 p.2.comm : POMessage Candidate Comm EVCT) ∉
        signedMsgs)).map (fun p => (POMessage.ballot p.1 p.2.comm, p.2.sig)) = _
    rw [hFind]
    rfl
  · right
    push Not at hFresh
    have hSub : ∀ c ∈ outs.map fun p => p.2.comm, c ∈ oblLog.map Prod.fst := by
      intro c hc
      obtain ⟨p, hpmem, rfl⟩ := List.mem_map.mp hc
      exact ((mem_map_fst_expandObliviousLog_iff cands oblLog p.1 p.2.comm).mp
        (hFresh p hpmem)).1
    have hNotNodup : ¬ (outs.map fun p => p.2.comm).Nodup := by
      intro hnd
      have hcard : (outs.map fun p => p.2.comm).toFinset.card ≤
          (oblLog.map Prod.fst).toFinset.card :=
        Finset.card_le_card fun c hc =>
          List.mem_toFinset.mpr (hSub c (List.mem_toFinset.mp hc))
      rw [List.toFinset_card_of_nodup hnd, List.length_map] at hcard
      have hcard2 : (oblLog.map Prod.fst).toFinset.card ≤ oblLog.length :=
        (List.toFinset_card_le _).trans (by simp)
      omega
    obtain ⟨col, hcol⟩ := exists_findBindingCollision_of_not_nodup_comm hNodup hNotNodup
    obtain ⟨hne, ⟨s₀, h₀⟩, ⟨s₁, h₁⟩⟩ := findBindingCollision_spec hcol
    have hv₀ := hAllValid _ h₀
    have hv₁ := hAllValid _ h₁
    simp only [obliviousSigValid, Bool.and_eq_true] at hv₀ hv₁
    refine ⟨col, hcol, ?_⟩
    simp only [Commitment.Scheme.isBindingCollision, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hne, hv₀.1⟩, hv₁.1⟩

/-- Pure `ProbOracleComp` transformer that simulates `PO`'s oblivious signing oracle using
`sigPO`'s signing oracle while tracking the commitment query log. -/
private def simulateWithOblLog {L : ℕ} (cands : Fin L → Candidate) {α : Type} :
    ProbOracleComp (fun _ : Comm => Fin L → Sig) α →
    List (Comm × (Fin L → Sig)) →
    ProbOracleComp (fun _ : POMessage Candidate Comm EVCT => Sig)
      (α × List (Comm × (Fin L → Sig)))
  | .pure a, log => pure (a, log)
  | .liftBind (.inl n) cont, log =>
    ProbOracleComp.sample (ProbComp.unifFin n) >>= fun r =>
      simulateWithOblLog cands (cont r) log
  | .liftBind (.inr c) cont, log =>
    obliviousSignOracle (EVCT := EVCT) cands c >>= fun sigs =>
      simulateWithOblLog cands (cont sigs) (log ++ [(c, sigs)])

private theorem runState_simulateWithOblLog
    (sigPO : Signature.Scheme PK_S SK_S (POMessage Candidate Comm EVCT) Sig)
    (skSigPO : SK_S) {L : ℕ} (cands : Fin L → Candidate) {α : Type}
    (A : ProbOracleComp (fun _ : Comm => Fin L → Sig) α)
    (oblLog : List (Comm × (Fin L → Sig))) :
    ((simulateWithOblLog (EVCT := EVCT) cands A oblLog).runState
      (fun q seen => (fun r => (r, seen ++ [(q, r)])) <$> sigPO.sign skSigPO q)).run
        (expandObliviousLog cands oblLog) =
      (fun res => (res, expandObliviousLog cands res.2)) <$>
        (A.runState (fun c seen =>
          (fun sigs => (sigs, seen ++ [(c, sigs)])) <$>
            poObliviousSignResponse sigPO skSigPO cands c)).run oblLog := by
  induction A using ProbOracleComp.induction generalizing oblLog with
  | pure a => rfl
  | sample_bind n cont ih =>
    change ((ProbOracleComp.sample (ProbComp.unifFin n) >>= fun r =>
      simulateWithOblLog (EVCT := EVCT) cands (cont r) oblLog).runState _).run _ = _
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
      StateT.run_lift, bind_assoc, pure_bind, map_bind]
    exact bind_congr fun v => ih v oblLog
  | query_bind c cont ih =>
    change ((obliviousSignOracle (EVCT := EVCT) cands c >>= fun sigs =>
      simulateWithOblLog (EVCT := EVCT) cands (cont sigs) (oblLog ++ [(c, sigs)])).runState _).run
        _ = _
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind]
    simp only [obliviousSignOracle, poObliviousSignResponse]
    rw [runState_pi_query_log (sigPO.sign skSigPO) (fun i => POMessage.ballot (cands i) c)
      (expandObliviousLog cands oblLog)]
    simp only [StateT.run, bind_map_left, map_bind]
    apply bind_congr
    intro sigs
    have hlog :
        expandObliviousLog (EVCT := EVCT) cands oblLog ++
          List.ofFn (fun i => (POMessage.ballot (cands i) c, sigs i)) =
        expandObliviousLog (EVCT := EVCT) cands (oblLog ++ [(c, sigs)]) := by
      simp [expandObliviousLog, List.flatMap_append]
    rw [hlog]
    exact ih sigs (oblLog ++ [(c, sigs)])

/-- Clean EUF-CMA forger against `sigPO` extracted from a `Q`-query one-more oblivious adversary
`A` (`main.tex:322`). -/
def oneMoreToMQSForger [DecidableEq Candidate] [DecidableEq Comm] [DecidableEq EVCT]
    [Inhabited Candidate] [Inhabited Comm] [Inhabited Sig]
    (commitScheme : Commitment.Scheme CommitKey Candidate Comm Open)
    {L : ℕ} (cands : Fin L → Candidate)
    (A : CommitKey → PK_S →
      ProbOracleComp (fun _ : Comm => Fin L → Sig)
        (List (Candidate × ObliviousSig Sig Comm Open))) :
    Signature.Forger PK_S (POMessage Candidate Comm EVCT) Sig := fun pk => do
  let ck ← ProbOracleComp.sample commitScheme.keyGen
  let (outs, oblLog) ← simulateWithOblLog (EVCT := EVCT) cands (A ck pk) []
  let signedMsgs := (expandObliviousLog (EVCT := EVCT) cands oblLog).map Prod.fst
  match findFreshMQSForgery signedMsgs outs with
  | some p => return p
  | none => return (.ballot default default, default)

/-- Explicit commitment-binding adversary extracted from a `Q`-query one-more oblivious adversary
`A` (`main.tex:322`): generates `(pk, sk) ← sigPO.keyGen`, simulates `PO`'s oblivious signing
oracle using `sk`, and extracts a `BindingCollision` from `A`'s output list. -/
def oneMoreToBindingAdversary [DecidableEq Candidate] [DecidableEq Comm]
    [Inhabited Candidate] [Inhabited Comm] [Inhabited Open]
    (sigPO : Signature.Scheme PK_S SK_S (POMessage Candidate Comm EVCT) Sig)
    {L : ℕ} (cands : Fin L → Candidate)
    (A : CommitKey → PK_S →
      ProbOracleComp (fun _ : Comm => Fin L → Sig)
        (List (Candidate × ObliviousSig Sig Comm Open))) :
    CommitKey → ProbComp (Commitment.BindingCollision Candidate Comm Open) := fun ck => do
  let (pk, sk) ← sigPO.keyGen
  let (outs, _) ← (A ck pk).runLog (poObliviousSignResponse sigPO sk cands)
  match findBindingCollision outs with
  | some col => return col
  | none => return ⟨default, default, default, default, default⟩

/-- **Theorem 4 (`main.tex:317-323`), Part 4b — `Q`-query one-more oblivious signature
unforgeability**: any adversary making at most `Q` oblivious signing queries to `PO` wins the
one-more forgery experiment with probability at most the sum of `oneMoreToMQSForger`'s
EUF-CMA forgery probability against `sigPO` and `oneMoreToBindingAdversary`'s binding-collision
probability against `commitScheme`. -/
theorem theorem_4_one_more_oblivious_forgery_bound
    [DecidableEq Candidate] [DecidableEq Comm] [DecidableEq EVCT]
    [Inhabited Candidate] [Inhabited Comm] [Inhabited Open] [Inhabited Sig]
    (commitScheme : Commitment.Scheme CommitKey Candidate Comm Open)
    (sigPO : Signature.Scheme PK_S SK_S (POMessage Candidate Comm EVCT) Sig)
    {L : ℕ} (cands : Fin L → Candidate) (Q : ℕ)
    (A : CommitKey → PK_S →
      ProbOracleComp (fun _ : Comm => Fin L → Sig)
        (List (Candidate × ObliviousSig Sig Comm Open)))
    (hQ : ∀ ck pk, (A ck pk).IsQueryBounded Q) :
    Experiment.succProbability
        (oneMoreObliviousForgeryExperiment commitScheme sigPO cands Q A) ≤
      Experiment.succProbability
        (sigPO.eufCmaExperiment (oneMoreToMQSForger commitScheme cands A)) +
      Experiment.succProbability
        (commitScheme.bindingExperiment (oneMoreToBindingAdversary sigPO cands A)) := by
  have hENN :
      ProbComp.eval (oneMoreObliviousForgeryExperiment commitScheme sigPO cands Q A) true ≤
        ProbComp.eval (sigPO.eufCmaExperiment (oneMoreToMQSForger commitScheme cands A)) true +
        ProbComp.eval
          (commitScheme.bindingExperiment (oneMoreToBindingAdversary sigPO cands A)) true := by
    have hSigEval :
        ProbComp.eval (sigPO.eufCmaExperiment (oneMoreToMQSForger commitScheme cands A)) =
          (ProbComp.eval commitScheme.keyGen).bind fun ck =>
            (ProbComp.eval sigPO.keyGen).bind fun ⟨pk, sk⟩ =>
              (ProbComp.eval ((A ck pk).runLog (poObliviousSignResponse sigPO sk cands))).bind
                fun ⟨outs, oblLog⟩ =>
                  let signedMsgs := (expandObliviousLog (EVCT := EVCT) cands oblLog).map Prod.fst
                  PMF.pure (match findFreshMQSForgery signedMsgs outs with
                    | some p => sigPO.verify pk p.1 p.2 && decide (p.1 ∉ signedMsgs)
                    | none => sigPO.verify pk (.ballot default default) default &&
                        decide ((POMessage.ballot default default :
                          POMessage Candidate Comm EVCT) ∉ signedMsgs)) := by
      simp only [Signature.Scheme.eufCmaExperiment, oneMoreToMQSForger, forgeExperiment,
        PQEVot.runLogWith_ofSign, ProbOracleComp.runLog,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
        StateT.run_bind, StateT.run_lift, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_comm]
      congr 1; funext ck
      congr 1; funext ⟨pk, sk⟩
      have hsim := runState_simulateWithOblLog sigPO sk cands (A ck pk) []
      simp only [expandObliviousLog, List.flatMap_nil] at hsim
      rw [hsim, ProbComp.eval_map, PMF.bind_map]
      congr 1; funext ⟨outs, oblLog⟩
      simp only [Function.comp_apply]
      cases findFreshMQSForgery
          ((expandObliviousLog (EVCT := EVCT) cands oblLog).map Prod.fst) outs with
      | some p =>
        simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
          PMF.pure_bind, freshMessage, expandObliviousLog]
        rfl
      | none =>
        simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
          PMF.pure_bind, freshMessage, expandObliviousLog]
        rfl
    rw [hSigEval]
    simp only [oneMoreObliviousForgeryExperiment, Commitment.Scheme.bindingExperiment,
      oneMoreToBindingAdversary, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
    refine PMF.bind_apply_le_add_on_support _ true fun ck _ =>
      PMF.bind_apply_le_add_on_support _ true fun ⟨pk, sk⟩ _ =>
      PMF.bind_apply_le_add_on_support _ true fun ⟨outs, oblLog⟩ hsupp => ?_
    have hLen : oblLog.length ≤ Q :=
      (hQ ck pk).length_runLog_le (poObliviousSignResponse sigPO sk cands) (outs, oblLog) hsupp
    cases hWin : isOneMoreObliviousForgery commitScheme sigPO ck pk Q outs
    · simp
    · rcases oneMore_pigeonhole_dichotomy commitScheme sigPO cands ck pk Q oblLog outs hLen hWin
        with ⟨m, σ, hFind, hVer, hNotMem⟩ | ⟨col, hFind, hCol⟩
      · simp only [hFind, hVer, hNotMem, not_false_eq_true, decide_true, Bool.and_self,
          PMF.pure_apply, ite_true]
        exact le_self_add
      · simp only [hFind, ProbComp.eval_pure, PMF.pure_bind, hCol, PMF.pure_apply, ite_true]
        exact le_add_self
  rw [← NNReal.coe_le_coe, NNReal.coe_add, Experiment.coe_succProbability,
    Experiment.coe_succProbability, Experiment.coe_succProbability]
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hENN

/-- Asymptotic corollary of **Theorem 4, Part 4b**: if `sigPO` is EUF-CMA secure against
`oneMoreToMQSForger` and `commitScheme` is binding against `oneMoreToBindingAdversary`, then
any `Q`-query bounded adversary wins the one-more oblivious forgery game with `Negligible`
probability. -/
theorem theorem_4_one_more_oblivious_forgery_negligible
    {CommitKey PK_S SK_S Candidate Comm Open Sig EVCT : ℕ → Type}
    [∀ κ, DecidableEq (Candidate κ)] [∀ κ, DecidableEq (Comm κ)] [∀ κ, DecidableEq (EVCT κ)]
    [∀ κ, Inhabited (Candidate κ)] [∀ κ, Inhabited (Comm κ)] [∀ κ, Inhabited (Open κ)]
    [∀ κ, Inhabited (Sig κ)]
    (commitScheme : ∀ κ, Commitment.Scheme (CommitKey κ) (Candidate κ) (Comm κ) (Open κ))
    (sigPO : ∀ κ, Signature.Scheme (PK_S κ) (SK_S κ)
      (POMessage (Candidate κ) (Comm κ) (EVCT κ)) (Sig κ))
    {L : ℕ → ℕ} (cands : ∀ κ, Fin (L κ) → Candidate κ) (Q : ℕ → ℕ)
    (A : ∀ κ, CommitKey κ → PK_S κ →
      ProbOracleComp (fun _ : Comm κ => Fin (L κ) → Sig κ)
        (List (Candidate κ × ObliviousSig (Sig κ) (Comm κ) (Open κ))))
    (hQ : ∀ κ ck pk, (A κ ck pk).IsQueryBounded (Q κ))
    (hEUF :
      Negligible fun κ =>
        Experiment.succProbability
          ((sigPO κ).eufCmaExperiment
            (oneMoreToMQSForger (commitScheme κ) (cands κ) (A κ))))
    (hBind :
      Negligible fun κ =>
        Experiment.succProbability
          ((commitScheme κ).bindingExperiment
            (oneMoreToBindingAdversary (sigPO κ) (cands κ) (A κ)))) :
    Negligible fun κ =>
      Experiment.succProbability
        (oneMoreObliviousForgeryExperiment (commitScheme κ) (sigPO κ) (cands κ) (Q κ) (A κ)) :=
  negligible_of_le (hEUF.add hBind) fun κ =>
    theorem_4_one_more_oblivious_forgery_bound (commitScheme κ) (sigPO κ) (cands κ) (Q κ) (A κ)
      (hQ κ)

end ObliviousUnforgeability

end Papers.arxiv_2512_17613
