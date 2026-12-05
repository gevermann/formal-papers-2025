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
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Negligible.Basic
public import Papers.arxiv_2512_17613.Protocol
import CslibFrontier.Probability.PMF.Bind

/-!
# Theorem 1: Security Against a Malicious Poll-Officer (`main.tex:283-299`)

This module formalizes **Theorem 1** (`main.tex:283-299`) of Srivastava et al.
(`arXiv:2512.17613`): a malicious `Poll-Officer` (`PO`) cannot learn which candidate
`CAN_j ∈ {CAN_1, …, CAN_L}` a voter commits to in the Voting Phase, by an exact black-box
reduction to the hiding property of the underlying commitment scheme `Commit`.

Following `main.tex:289-298` step by step:

1. Given a malicious `PO` adversary `A` that takes the commitment parameter `ck` and its own `MQS`
   key pair `(pk, sk)`, chooses `L = L' + 1` candidates `(CAN_1, …, CAN_L)`, receives a commitment
   `c` to `CAN_j` for a uniformly random `j : Fin (L' + 1)`, and outputs a guess `j*`, we construct
   the explicit two-stage commitment-hiding adversary `poToHidingAdversary` (`C` in `main.tex:289`).
2. When the hiding challenge bit is `false` (`c*` commits to `CAN_0' = CAN_j`), `C` simulates
   `poCandidateGuessExperiment` identically (`eval_hidingExperiment_false_eq_poCandidateGuess`).
3. When the hiding challenge bit is `true` (`c*` commits to an independent message `CAN_1'`), the
   target index `j` is completely hidden from `PO`, so `C` outputs `true` with probability exactly
   `1 / (L' + 1)` (`succProbability_hidingExperiment_true_eq_inv`).
4. Consequently, the hiding advantage of `C` equals `|Pr[PO guesses j] - 1 / (L' + 1)|` identically
   (`theorem_1_malicious_po_advantage_eq`), yielding asymptotic negligibility whenever `Commit` is
   hiding (`theorem_1_malicious_po_negligible`) and exact `1 / (L' + 1)` guessing probability when
   `Commit` is perfectly hiding (`theorem_1_malicious_po_perfect_hiding`).

## Main definitions

* `Papers.arxiv_2512_17613.MaliciousPOAdversary`: two-stage malicious `PO` guessing adversary.
* `Papers.arxiv_2512_17613.poCandidateGuessExperiment`: the `PO` candidate-guessing experiment.
* `Papers.arxiv_2512_17613.poGuessAdvantage`: guessing advantage `|Pr[j* = j] - 1 / L|` in `ℝ≥0`.
* `Papers.arxiv_2512_17613.poToHidingAdversary`: the reduction `C` of `main.tex:289-295`.

## Main results

* `Papers.arxiv_2512_17613.eval_hidingExperiment_false_eq_poCandidateGuess`
* `Papers.arxiv_2512_17613.succProbability_hidingExperiment_true_eq_inv`
* `Papers.arxiv_2512_17613.theorem_1_malicious_po_advantage_eq`
* `Papers.arxiv_2512_17613.theorem_1_malicious_po_negligible`
* `Papers.arxiv_2512_17613.PQEVot.theorem_1_malicious_po_security`
-/

public section

namespace Papers.arxiv_2512_17613

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-- A two-stage malicious `Poll-Officer` adversary trying to guess which candidate index
`j : Fin L` out of `{CAN_1, …, CAN_L}` a voter committed to (`main.tex:287-295`). -/
structure MaliciousPOAdversary (CommitKey PK_S SK_S Candidate Comm σ : Type) (L : ℕ) where
  /-- Stage 1: given commitment parameter `ck` and `PO`'s `MQS` key pair `(pk, sk)`, output `L`
  candidate messages and saved state `σ` (`main.tex:289`). -/
  chooseCandidates : CommitKey → PK_S × SK_S → ProbComp ((Fin L → Candidate) × σ)
  /-- Stage 2: given saved state `σ` and the voter's commitment `δ`, output a candidate-index
  guess `j* : Fin L` (`main.tex:293-294`). -/
  guessIndex : σ → Comm → ProbComp (Fin L)

section FixedParameters

variable {CommitKey PK_S SK_S M_PO Sig Candidate Comm Open σ : Type}

/-- The malicious `Poll-Officer` candidate-guessing experiment (`main.tex:287-298`) for
`L = L' + 1 ≥ 1` candidates: sample commitment key `ck` and `PO`'s signature key pair `(pk, sk)`,
let `PO` output `L` candidates, sample `j` uniformly from `Fin (L' + 1)`, commit to `CAN_j`, and
accept iff `PO` guesses `j* = j`. -/
def poCandidateGuessExperiment (commitScheme : Commitment.Scheme CommitKey Candidate Comm Open)
    (sigPO : Signature.Scheme PK_S SK_S M_PO Sig) (L' : ℕ)
    (A : MaliciousPOAdversary CommitKey PK_S SK_S Candidate Comm σ (L' + 1)) : Experiment := do
  let ck ← commitScheme.keyGen
  let keys ← sigPO.keyGen
  let (cands, st) ← A.chooseCandidates ck keys
  let j ← ProbComp.unifFin L'
  let c ← commitScheme.commitment ck (cands j)
  let jStar ← A.guessIndex st c
  return decide (jStar = j)

/-- Nonnegative guessing advantage `|Pr[PO guesses j] - 1 / (L' + 1)|` of a malicious `PO` over
random guessing (`main.tex:298`). -/
noncomputable def poGuessAdvantage (commitScheme : Commitment.Scheme CommitKey Candidate Comm Open)
    (sigPO : Signature.Scheme PK_S SK_S M_PO Sig) (L' : ℕ)
    (A : MaliciousPOAdversary CommitKey PK_S SK_S Candidate Comm σ (L' + 1)) : ℝ≥0 :=
  ⟨|(Experiment.succProbability (poCandidateGuessExperiment commitScheme sigPO L' A) : ℝ) -
      1 / ((L' + 1 : ℕ) : ℝ)|, abs_nonneg _⟩

/-- The explicit reduction `C` (`main.tex:289-295`) turning a malicious `Poll-Officer` adversary `A`
into a two-stage commitment-hiding adversary against `commitScheme`. Given `dummyMsg` (e.g.
`ProbComp.uniform Candidate` as in `main.tex:291`), `C` generates `(pk, sk) ← MQS.Kg`, gets
`{CAN_1, …, CAN_L}` from `A`, samples uniform `j : Fin (L' + 1)` and independent
`CAN_1' ← dummyMsg`, submits `(CAN_j, CAN_1')` to the hiding challenger, forwards the challenge
`c*` to `A`, and returns `decide (j* = j)`. -/
def poToHidingAdversary (sigPO : Signature.Scheme PK_S SK_S M_PO Sig)
    (dummyMsg : ProbComp Candidate) (L' : ℕ)
    (A : MaliciousPOAdversary CommitKey PK_S SK_S Candidate Comm σ (L' + 1)) :
    TwoStage CommitKey (MessagePair Candidate) Comm Bool (σ × Fin (L' + 1)) where
  choose ck := do
    let keys ← sigPO.keyGen
    let (cands, st) ← A.chooseCandidates ck keys
    let j ← ProbComp.unifFin L'
    let m₁ ← dummyMsg
    return (⟨cands j, m₁⟩, (st, j))
  guess stj cStar := do
    let jStar ← A.guessIndex stj.1 cStar
    return decide (jStar = stj.2)

/-- **Left world (`b = false`)**: when the hiding challenger commits to `CAN_0' = CAN_j`, the
reduction `poToHidingAdversary` simulates `poCandidateGuessExperiment` identically
(`main.tex:298`). -/
theorem eval_hidingExperiment_false_eq_poCandidateGuess
    (commitScheme : Commitment.Scheme CommitKey Candidate Comm Open)
    (sigPO : Signature.Scheme PK_S SK_S M_PO Sig) (dummyMsg : ProbComp Candidate) (L' : ℕ)
    (A : MaliciousPOAdversary CommitKey PK_S SK_S Candidate Comm σ (L' + 1)) :
    ProbComp.eval
        (commitScheme.hidingExperiment (poToHidingAdversary sigPO dummyMsg L' A) false) =
      ProbComp.eval (poCandidateGuessExperiment commitScheme sigPO L' A) := by
  simp only [Commitment.Scheme.hidingExperiment, poCandidateGuessExperiment, poToHidingAdversary,
    ProbComp.eval_bind, eval_lrExperiment, ite_true, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, MessagePair.select_false]
  congr 1; funext ck
  congr 1; funext keys
  congr 1; funext p
  congr 1; funext j
  ext b
  exact PMF.bind_apply_of_forall dummyMsg.eval fun _ => rfl

/-- Helper: for any fixed guess `jStar : Fin (L' + 1)`, a uniform independent index `j` equals
`jStar` with probability `((L' + 1 : ℕ) : ℝ≥0∞)⁻¹`. -/
private theorem uniformOfFintype_decide_eq_apply (L' : ℕ) (jStar : Fin (L' + 1)) :
    ((PMF.uniformOfFintype (Fin (L' + 1))).bind fun j => PMF.pure (decide (jStar = j))) true =
      ((L' + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [PMF.bind_apply, tsum_fintype]
  have hterm : ∀ j : Fin (L' + 1),
      (PMF.uniformOfFintype (Fin (L' + 1))) j * PMF.pure (decide (jStar = j)) true =
        if j = jStar then ((L' + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
    intro j
    rw [PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply]
    by_cases h : j = jStar
    · subst h
      simp
    · have h' : ¬ (jStar = j) := Ne.symm h
      simp [h, h']
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Right world (`b = true`)**: when the hiding challenger commits to the independent message
`CAN_1'`, the index `j` is completely hidden from `PO`, so `poToHidingAdversary` outputs `true`
with probability exactly `1 / (L' + 1)` (`main.tex:298`). -/
theorem succProbability_hidingExperiment_true_eq_inv
    (commitScheme : Commitment.Scheme CommitKey Candidate Comm Open)
    (sigPO : Signature.Scheme PK_S SK_S M_PO Sig) (dummyMsg : ProbComp Candidate) (L' : ℕ)
    (A : MaliciousPOAdversary CommitKey PK_S SK_S Candidate Comm σ (L' + 1)) :
    (Experiment.succProbability
        (commitScheme.hidingExperiment (poToHidingAdversary sigPO dummyMsg L' A) true) : ℝ) =
      1 / ((L' + 1 : ℕ) : ℝ) := by
  have hApply :
      ProbComp.eval
          (commitScheme.hidingExperiment (poToHidingAdversary sigPO dummyMsg L' A) true) true =
        ((L' + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simp only [Commitment.Scheme.hidingExperiment, poToHidingAdversary, ProbComp.eval_bind,
      eval_lrExperiment, ite_true, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      MessagePair.select_true, ProbComp.eval_unifFin]
    refine PMF.bind_apply_of_forall _ fun ck =>
      PMF.bind_apply_of_forall _ fun keys =>
      PMF.bind_apply_of_forall _ fun p => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_apply_of_forall _ fun m₁ => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_apply_of_forall _ fun cStar => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_apply_of_forall _ fun jStar => ?_
    exact uniformOfFintype_decide_eq_apply L' jStar
  rw [Experiment.coe_succProbability]
  change (ProbComp.eval _ true).toReal = 1 / ((L' + 1 : ℕ) : ℝ)
  rw [hApply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- **Theorem 1 (`main.tex:283-299`), exact concrete reduction**: for any commitment scheme
`commitScheme`, any signature scheme `sigPO`, any number of candidates `L = L' + 1 ≥ 1`, any
independent dummy-message distribution `dummyMsg`, and any malicious `Poll-Officer` adversary `A`,
the candidate-guessing advantage `|Pr[PO guesses j] - 1 / (L' + 1)|` equals the commitment-hiding
advantage of `poToHidingAdversary` identically. -/
theorem theorem_1_malicious_po_advantage_eq
    (commitScheme : Commitment.Scheme CommitKey Candidate Comm Open)
    (sigPO : Signature.Scheme PK_S SK_S M_PO Sig) (dummyMsg : ProbComp Candidate) (L' : ℕ)
    (A : MaliciousPOAdversary CommitKey PK_S SK_S Candidate Comm σ (L' + 1)) :
    poGuessAdvantage commitScheme sigPO L' A =
      Experiment.advantage
        (commitScheme.hidingExperiment (poToHidingAdversary sigPO dummyMsg L' A) false)
        (commitScheme.hidingExperiment (poToHidingAdversary sigPO dummyMsg L' A) true) := by
  ext
  change |(Experiment.succProbability (poCandidateGuessExperiment commitScheme sigPO L' A) : ℝ) -
      1 / ((L' + 1 : ℕ) : ℝ)| = _
  rw [Experiment.coe_advantage]
  have hFalse :
      (Experiment.succProbability
          (commitScheme.hidingExperiment (poToHidingAdversary sigPO dummyMsg L' A) false) : ℝ) =
        (Experiment.succProbability
          (poCandidateGuessExperiment commitScheme sigPO L' A) : ℝ) := by
    simp only [Experiment.succProbability,
      eval_hidingExperiment_false_eq_poCandidateGuess commitScheme sigPO dummyMsg L' A]
  rw [← Experiment.coe_succProbability, ← Experiment.coe_succProbability, hFalse,
    succProbability_hidingExperiment_true_eq_inv]

/-- **Theorem 1 (real-valued form)**: `|Pr[PO guesses j] - 1 / (L' + 1)|` equals the real-valued
hiding advantage of `poToHidingAdversary`. -/
theorem theorem_1_malicious_po_abs_eq
    (commitScheme : Commitment.Scheme CommitKey Candidate Comm Open)
    (sigPO : Signature.Scheme PK_S SK_S M_PO Sig) (dummyMsg : ProbComp Candidate) (L' : ℕ)
    (A : MaliciousPOAdversary CommitKey PK_S SK_S Candidate Comm σ (L' + 1)) :
    |(Experiment.succProbability (poCandidateGuessExperiment commitScheme sigPO L' A) : ℝ) -
        1 / ((L' + 1 : ℕ) : ℝ)| =
      (Experiment.advantage
        (commitScheme.hidingExperiment (poToHidingAdversary sigPO dummyMsg L' A) false)
        (commitScheme.hidingExperiment (poToHidingAdversary sigPO dummyMsg L' A) true) : ℝ) :=
  congrArg NNReal.toReal
    (theorem_1_malicious_po_advantage_eq commitScheme sigPO dummyMsg L' A)

/-- **Perfect-hiding corollary of Theorem 1**: if `commitScheme` is perfectly hiding at every
supported commitment key, then every (even computationally unbounded) malicious `Poll-Officer`
guesses `j` with probability exactly `1 / (L' + 1)`. -/
theorem theorem_1_malicious_po_perfect_hiding
    (commitScheme : Commitment.Scheme CommitKey Candidate Comm Open)
    (sigPO : Signature.Scheme PK_S SK_S M_PO Sig) (dummyMsg : ProbComp Candidate) (L' : ℕ)
    (hPerf : ∀ ck ∈ (ProbComp.eval commitScheme.keyGen).support, commitScheme.PerfectlyHidingAt ck)
    (A : MaliciousPOAdversary CommitKey PK_S SK_S Candidate Comm σ (L' + 1)) :
    (Experiment.succProbability (poCandidateGuessExperiment commitScheme sigPO L' A) : ℝ) =
      1 / ((L' + 1 : ℕ) : ℝ) := by
  have hAdvZero :
      Experiment.advantage
        (commitScheme.hidingExperiment (poToHidingAdversary sigPO dummyMsg L' A) false)
        (commitScheme.hidingExperiment (poToHidingAdversary sigPO dummyMsg L' A) true) = 0 := by
    apply le_antisymm _ zero_le
    rw [Experiment.advantage, Commitment.Scheme.eval_hidingExperiment,
      Commitment.Scheme.eval_hidingExperiment]
    refine Game.advantage_withSetup_le _ _ _ fun ck hck => ?_
    exact (Commitment.Scheme.advantage_lrExperiment_eq_zero (hPerf ck hck) _).le
  have hAbs := theorem_1_malicious_po_abs_eq commitScheme sigPO dummyMsg L' A
  rw [hAdvZero, NNReal.coe_zero, abs_eq_zero, sub_eq_zero] at hAbs
  exact hAbs

end FixedParameters

/-- **Theorem 1 (`main.tex:283-299`), asymptotic security**: for any security-parameter-indexed
family of `Commit` and `MQS` schemes and any malicious `Poll-Officer` family `A`, if `Commit` is
hiding against the reduced adversary family `poToHidingAdversary` (in particular, whenever `Commit`
is computationally hiding and `A`, `sigPO.keyGen`, `dummyMsg` are PPT), then the malicious `PO`
candidate-guessing advantage `κ ↦ |Pr[PO guesses j] - 1 / (L'(κ) + 1)|` is `Negligible`. -/
theorem theorem_1_malicious_po_negligible
    {CommitKey PK_S SK_S M_PO Sig Candidate Comm Open σ : ℕ → Type}
    (commitScheme : ∀ κ, Commitment.Scheme (CommitKey κ) (Candidate κ) (Comm κ) (Open κ))
    (sigPO : ∀ κ, Signature.Scheme (PK_S κ) (SK_S κ) (M_PO κ) (Sig κ))
    (dummyMsg : ∀ κ, ProbComp (Candidate κ)) (L' : ℕ → ℕ)
    (A : ∀ κ, MaliciousPOAdversary (CommitKey κ) (PK_S κ) (SK_S κ) (Candidate κ) (Comm κ) (σ κ)
      (L' κ + 1))
    (hHiding :
      Negligible fun κ =>
        Experiment.advantage
          ((commitScheme κ).hidingExperiment
            (poToHidingAdversary (sigPO κ) (dummyMsg κ) (L' κ) (A κ)) false)
          ((commitScheme κ).hidingExperiment
            (poToHidingAdversary (sigPO κ) (dummyMsg κ) (L' κ) (A κ)) true)) :
    Negligible fun κ =>
      poGuessAdvantage (commitScheme κ) (sigPO κ) (L' κ) (A κ) := by
  have heq :
      (fun κ => poGuessAdvantage (commitScheme κ) (sigPO κ) (L' κ) (A κ)) =
        fun κ =>
          Experiment.advantage
            ((commitScheme κ).hidingExperiment
              (poToHidingAdversary (sigPO κ) (dummyMsg κ) (L' κ) (A κ)) false)
            ((commitScheme κ).hidingExperiment
              (poToHidingAdversary (sigPO κ) (dummyMsg κ) (L' κ) (A κ)) true) := by
    funext κ
    exact theorem_1_malicious_po_advantage_eq (commitScheme κ) (sigPO κ) (dummyMsg κ) (L' κ) (A κ)
  rw [heq]
  exact hHiding

/-- Specialization of **Theorem 1** (`main.tex:283-299`) directly to an instance of `PQEVot`. -/
theorem PQEVot.theorem_1_malicious_po_security
    {F : Type} [Field F] [DecidableEq F] {nId nRand mP : ℕ}
    {Candidate TimeStamp PK_E SK_E PK_S SK_S CommitKey Comm Open Sig ETCT BallotCT EVCT σ : Type}
    (E : PQEVot F nId nRand mP Candidate TimeStamp PK_E SK_E PK_S SK_S CommitKey Comm Open Sig
      ETCT BallotCT EVCT)
    (dummyMsg : ProbComp Candidate) (L' : ℕ)
    (A : MaliciousPOAdversary CommitKey PK_S SK_S Candidate Comm σ (L' + 1)) :
    poGuessAdvantage E.commitScheme E.sigPO L' A =
      Experiment.advantage
        (E.commitScheme.hidingExperiment (poToHidingAdversary E.sigPO dummyMsg L' A) false)
        (E.commitScheme.hidingExperiment (poToHidingAdversary E.sigPO dummyMsg L' A) true) :=
  theorem_1_malicious_po_advantage_eq E.commitScheme E.sigPO dummyMsg L' A

end Papers.arxiv_2512_17613
