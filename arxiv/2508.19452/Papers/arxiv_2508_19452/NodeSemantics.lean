module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Esposito, Francesco P. Rossi, Marco
   Bernardo, Francesco Fabris, Hubert Garavel, "Formal Modeling and Verification of the Algorand
   Consensus Protocol in CADP", arXiv:2508.19452, https://arxiv.org/abs/2508.19452. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19452.AlgorandModel

import Mathlib.Data.List.Forall2

/-!
# Symbolic Node State Semantics & Global Lockstep Phase Invariant

Exact finite symbolic classification of every reachable sequential behavioral subterm, counter
subterm, and global lockstep phase for the Algorand BBA* honest (`Algorand`) and malicious
(`MAlgorand`) process models.

## Main definitions

- `RoundPhase`, `BehState`, `CtrState`, `NodeState`: symbolic representation of all reachable
  behavioral and counter states of a node process `Node_i` / `MNode_i`.
- `BehState.toProc`, `CtrState.toProc`, `NodeState.toProc`: exact embedding into
  `Proc AlgAct AlgConst`.
- `HonestListInv`, `MalListInv`: lockstep phase and role invariants on parallel node lists.

## Main results

- `behState_tr_closed`, `ctrState_tr_closed`, `nodeState_tr_closed`: complete single-step closure
  and role/mode/phase/counter preservation lemmas for individual nodes.
- `honestListInv_step` and `malListInv_step`: single-step preservation of global phase invariants.
-/

public section

namespace Papers.arxiv_2508_19452

section LocalStateClassification

/-- Global lockstep phase of a round, synchronized at `receiveBlockProposal`, `sync`, and
`commit*`. -/
inductive RoundPhase where
  /-- Waiting for `receiveBlockProposal` at the start of a round. -/
  | beforeReceive : RoundPhase
  /-- Epoch `S_INIT` (also entered after `sync` from `S_ONE` via `N''''_{≡2}`). -/
  | inInit : RoundPhase
  /-- Epoch `S_ZERO` (entered after `sync` from `S_INIT`; only phase with proposed-block commit). -/
  | inZero : RoundPhase
  /-- Epoch `S_ONE` (entered after `sync` from `S_ZERO`; only phase with empty-block commit). -/
  | inOne : RoundPhase
  deriving DecidableEq

/-- Exact symbolic enumeration of all reachable behavioral subterms of `N_i`, `MN_i`, `HN_i`. -/
inductive BehState where
  | start (isMal : Bool) : BehState
  | malDecide : BehState
  | prime (mode : NodeMode) : BehState
  | primeChoice (mode : NodeMode) : BehState
  | second (mode : NodeMode) (step : SecondStep) (b : Bit) : BehState
  | secondChoice (mode : NodeMode) (step : SecondStep) (b : Bit) : BehState
  | secondProp (mode : NodeMode) (step : SecondStep) (b : Bit) : BehState
  | secondSync (mode : NodeMode) (step : SecondStep) : BehState
  | third (mode : NodeMode) (step : ThirdStep) : BehState
  | thirdReply (mode : NodeMode) (step : ThirdStep) : BehState
  | commitProposed (mode : NodeMode) : BehState
  | commitEmpty (mode : NodeMode) : BehState
  | fourth (mode : NodeMode) (step : FourthStep) : BehState
  | fourthAsk (mode : NodeMode) (step : FourthStep) : BehState
  | fourthReply (mode : NodeMode) (step : FourthStep) : BehState
  | fourthTwoAsk1 (mode : NodeMode) : BehState
  | fourthTwoReply1 (mode : NodeMode) : BehState
  deriving DecidableEq

/-- Exact symbolic enumeration of all reachable counter subterms of `C_{i, k₀, k₁}`. -/
inductive CtrState where
  | idle (k₀ k₁ : ℕ) : CtrState
  | replying (k k₀ k₁ : ℕ) : CtrState
  deriving DecidableEq

/-- Paired behavioral and counter state of a single node process `B_i ‖_{S'} C_i`. -/
@[ext]
structure NodeState where
  /-- Sequential behavioral state. -/
  beh : BehState
  /-- Local vote counter state. -/
  ctr : CtrState
  deriving DecidableEq

/-- Helper subterm for `fourthTwoReply1`. -/
@[expose]
def fourthTwoReply1Proc (cfg : AlgorandParams) (mode : NodeMode) (id : ℕ) :
    Proc AlgAct AlgConst :=
  replySum cfg.totalNodes fun k' ↦
    if cfg.voteThreshold ≤ k' then
      .const (.nodeSecond mode id .sInit .b1)
    else
      .const (.nodePrime mode id)

/-- Helper subterm for `fourthReply`. -/
@[expose]
def fourthReplyProc (cfg : AlgorandParams) (mode : NodeMode) (id : ℕ) :
    FourthStep → Proc AlgAct AlgConst
  | .sZero =>
      replySum cfg.totalNodes fun k ↦
        if cfg.voteThreshold ≤ k then
          .const (.nodeSecond mode id .sZero .b1)
        else
          .const (.nodeSecond mode id .sZero .b0)
  | .sOne =>
      replySum cfg.totalNodes fun k ↦
        if cfg.voteThreshold ≤ k then
          .const (.nodeSecond mode id .sOne .b0)
        else
          .const (.nodeSecond mode id .sOne .b1)
  | .sTwo =>
      replySum cfg.totalNodes fun k ↦
        if cfg.voteThreshold ≤ k then
          .const (.nodeSecond mode id .sInit .b0)
        else
          .actPrefix (.ask .b1) (fourthTwoReply1Proc cfg mode id)

/-- Process term represented by a symbolic `BehState`. -/
@[expose]
def BehState.toProc (cfg : AlgorandParams) (id : ℕ) : BehState → Proc AlgAct AlgConst
  | .start isMal => .const (.nodeStart isMal id)
  | .malDecide =>
      .choice (.actPrefix .boycott (.const (.nodePrime .boycott id)))
        (.tauPrefix (.const (.nodePrime .malHonest id)))
  | .prime mode => .const (.nodePrime mode id)
  | .primeChoice mode =>
      .probChoice cfg.pInitZero
        (.const (.nodeSecond mode id .sInit .b0))
        (.const (.nodeSecond mode id .sInit .b1))
  | .second mode step b => .const (.nodeSecond mode id step b)
  | .secondChoice mode step b =>
      let next := Proc.const (afterSyncConst mode id step)
      .probChoice cfg.pCommitteeIn
        (.actPrefix (.propagate id (effectiveBit mode b)) (.actPrefix .sync next))
        (.actPrefix .sync next)
  | .secondProp mode step b =>
      .actPrefix (.propagate id (effectiveBit mode b))
        (.actPrefix .sync (.const (afterSyncConst mode id step)))
  | .secondSync mode step =>
      .actPrefix .sync (.const (afterSyncConst mode id step))
  | .third mode step => .const (.nodeThird mode id step)
  | .thirdReply mode .sZero =>
      replySum cfg.totalNodes fun k ↦
        if cfg.voteThreshold ≤ k then
          .actPrefix .commitProposedBlock (.const (restartConst mode id))
        else
          .const (.nodeFourth mode id .sZero)
  | .thirdReply mode .sOne =>
      replySum cfg.totalNodes fun k ↦
        if cfg.voteThreshold ≤ k then
          .actPrefix .commitEmptyBlock (.const (restartConst mode id))
        else
          .const (.nodeFourth mode id .sOne)
  | .commitProposed mode =>
      .actPrefix .commitProposedBlock (.const (restartConst mode id))
  | .commitEmpty mode =>
      .actPrefix .commitEmptyBlock (.const (restartConst mode id))
  | .fourth mode step => .const (.nodeFourth mode id step)
  | .fourthAsk mode .sZero => .actPrefix (.ask .b1) (fourthReplyProc cfg mode id .sZero)
  | .fourthAsk mode .sOne => .actPrefix (.ask .b0) (fourthReplyProc cfg mode id .sOne)
  | .fourthAsk mode .sTwo => .actPrefix (.ask .b0) (fourthReplyProc cfg mode id .sTwo)
  | .fourthReply mode step => fourthReplyProc cfg mode id step
  | .fourthTwoAsk1 mode => .actPrefix (.ask .b1) (fourthTwoReply1Proc cfg mode id)
  | .fourthTwoReply1 mode => fourthTwoReply1Proc cfg mode id

/-- Process term represented by a symbolic `CtrState`. -/
@[expose]
def CtrState.toProc (id : ℕ) : CtrState → Proc AlgAct AlgConst
  | .idle k₀ k₁ => .const (.counter id k₀ k₁)
  | .replying k k₀ k₁ => .actPrefix (.reply k) (.const (.counter id k₀ k₁))

/-- Process term represented by a symbolic `NodeState`. -/
@[expose]
def NodeState.toProc (cfg : AlgorandParams) (id : ℕ) (st : NodeState) : Proc AlgAct AlgConst :=
  .par (localSyncSet cfg.totalNodes) (st.beh.toProc cfg id) (st.ctr.toProc id)

/-- Global lockstep phase of a behavioral state. -/
@[expose]
def BehState.phase : BehState → RoundPhase
  | .start _ => .beforeReceive
  | .malDecide => .inInit
  | .prime _ => .inInit
  | .primeChoice _ => .inInit
  | .second _ .sInit _ => .inInit
  | .secondChoice _ .sInit _ => .inInit
  | .secondProp _ .sInit _ => .inInit
  | .secondSync _ .sInit => .inInit
  | .fourth _ .sTwo => .inInit
  | .fourthAsk _ .sTwo => .inInit
  | .fourthReply _ .sTwo => .inInit
  | .fourthTwoAsk1 _ => .inInit
  | .fourthTwoReply1 _ => .inInit
  | .third _ .sZero => .inZero
  | .thirdReply _ .sZero => .inZero
  | .commitProposed _ => .inZero
  | .fourth _ .sZero => .inZero
  | .fourthAsk _ .sZero => .inZero
  | .fourthReply _ .sZero => .inZero
  | .second _ .sZero _ => .inZero
  | .secondChoice _ .sZero _ => .inZero
  | .secondProp _ .sZero _ => .inZero
  | .secondSync _ .sZero => .inZero
  | .third _ .sOne => .inOne
  | .thirdReply _ .sOne => .inOne
  | .commitEmpty _ => .inOne
  | .fourth _ .sOne => .inOne
  | .fourthAsk _ .sOne => .inOne
  | .fourthReply _ .sOne => .inOne
  | .second _ .sOne _ => .inOne
  | .secondChoice _ .sOne _ => .inOne
  | .secondProp _ .sOne _ => .inOne
  | .secondSync _ .sOne => .inOne

/-- Whether a behavioral state belongs strictly to an honest node (`N_i` family). -/
@[expose]
def BehState.isHonestRole : BehState → Bool
  | .start false => true
  | .start true => false
  | .malDecide => false
  | .prime m | .primeChoice m | .second m _ _ | .secondChoice m _ _ | .secondProp m _ _
  | .secondSync m _ | .third m _ | .thirdReply m _ | .commitProposed m | .commitEmpty m
  | .fourth m _ | .fourthAsk m _ | .fourthReply m _ | .fourthTwoAsk1 m | .fourthTwoReply1 m =>
      m == .honest

/-- Whether a behavioral state belongs strictly to a boycotting malicious node (`MN'_i` ..). -/
@[expose]
def BehState.inBoycottMode : BehState → Bool
  | .start _ => false
  | .malDecide => false
  | .prime m | .primeChoice m | .second m _ _ | .secondChoice m _ _ | .secondProp m _ _
  | .secondSync m _ | .third m _ | .thirdReply m _ | .commitProposed m | .commitEmpty m
  | .fourth m _ | .fourthAsk m _ | .fourthReply m _ | .fourthTwoAsk1 m | .fourthTwoReply1 m =>
      m == .boycott

/-- Whether a behavioral state has already performed `selfVerify` in the current epoch. -/
@[expose]
def BehState.didSelfVerify : BehState → Bool
  | .secondChoice _ _ _ | .secondProp _ _ _ | .secondSync _ _ => true
  | _ => false

/-- Whether a behavioral state is waiting at `sync` after `selfVerify` (and optional
`propagate`). -/
@[expose]
def BehState.inSecondSync : BehState → Bool
  | .secondSync _ _ => true
  | _ => false

/-- Whether a behavioral state is still at the `S_ZERO` commit check (`N'''_{≡0}`, waiting for
`reply`, or ready for `commitProposedBlock`). -/
@[expose]
def BehState.inZeroCommitCheck : BehState → Bool
  | .third _ .sZero | .thirdReply _ .sZero | .commitProposed _ => true
  | _ => false

/-- Next round phase after a `sync` transition. -/
@[expose]
def RoundPhase.afterSync : RoundPhase → RoundPhase
  | .beforeReceive => .beforeReceive
  | .inInit => .inZero
  | .inZero => .inOne
  | .inOne => .inInit

/-- Counter `k₀` component of a `CtrState`. -/
@[expose]
def CtrState.k0 : CtrState → ℕ
  | .idle k₀ _ => k₀
  | .replying _ k₀ _ => k₀

/-- Helper constructor selecting `.idle cnt 0` for `.b0` and `.idle 0 cnt` for `.b1`. -/
@[expose]
def CtrState.idleForBit (b : Bit) (cnt : ℕ) : CtrState :=
  match b with
  | .b0 => .idle cnt 0
  | .b1 => .idle 0 cnt

@[simp]
theorem CtrState.idleForBit_b0 (cnt : ℕ) : CtrState.idleForBit .b0 cnt = .idle cnt 0 := rfl

@[simp]
theorem CtrState.idleForBit_b1 (cnt : ℕ) : CtrState.idleForBit .b1 cnt = .idle 0 cnt := rfl

@[simp]
theorem RoundPhase.afterSync_beforeReceive : RoundPhase.beforeReceive.afterSync = .beforeReceive :=
  rfl

@[simp]
theorem RoundPhase.afterSync_inInit : RoundPhase.inInit.afterSync = .inZero := rfl

@[simp]
theorem RoundPhase.afterSync_inZero : RoundPhase.inZero.afterSync = .inOne := rfl

@[simp]
theorem RoundPhase.afterSync_inOne : RoundPhase.inOne.afterSync = .inInit := rfl

@[simp]
theorem CtrState.toProc_idle (id k₀ k₁ : ℕ) :
    (CtrState.idle k₀ k₁).toProc id = .const (.counter id k₀ k₁) := rfl

@[simp]
theorem CtrState.toProc_replying (id k k₀ k₁ : ℕ) :
    (CtrState.replying k k₀ k₁).toProc id = .actPrefix (.reply k) (.const (.counter id k₀ k₁)) :=
  rfl

/-- Structural parallel form of `NodeState.toProc`. -/
theorem NodeState.toProc_eq_par (cfg : AlgorandParams) (id : ℕ) (st : NodeState) :
    st.toProc cfg id =
      .par (localSyncSet cfg.totalNodes) (st.beh.toProc cfg id) (st.ctr.toProc id) := rfl

theorem BehState.toProc_start (cfg : AlgorandParams) (id : ℕ) (isMal : Bool) :
    (BehState.start isMal).toProc cfg id = .const (.nodeStart isMal id) := rfl

theorem BehState.toProc_malDecide (cfg : AlgorandParams) (id : ℕ) :
    BehState.malDecide.toProc cfg id =
      .choice (.actPrefix .boycott (.const (.nodePrime .boycott id)))
        (.tauPrefix (.const (.nodePrime .malHonest id))) := rfl

theorem BehState.toProc_prime (cfg : AlgorandParams) (id : ℕ) (mode : NodeMode) :
    (BehState.prime mode).toProc cfg id = .const (.nodePrime mode id) := rfl

theorem BehState.toProc_second (cfg : AlgorandParams) (id : ℕ) (mode : NodeMode)
    (step : SecondStep) (b : Bit) :
    (BehState.second mode step b).toProc cfg id = .const (.nodeSecond mode id step b) := rfl

theorem BehState.toProc_secondProp (cfg : AlgorandParams) (id : ℕ) (mode : NodeMode)
    (step : SecondStep) (b : Bit) :
    (BehState.secondProp mode step b).toProc cfg id =
      .actPrefix (.propagate id (effectiveBit mode b))
        (.actPrefix .sync (.const (afterSyncConst mode id step))) := rfl

theorem BehState.toProc_thirdReply_sZero (cfg : AlgorandParams) (id : ℕ) (mode : NodeMode) :
    (BehState.thirdReply mode .sZero).toProc cfg id =
      replySum cfg.totalNodes fun k ↦
        if cfg.voteThreshold ≤ k then
          .actPrefix .commitProposedBlock (.const (restartConst mode id))
        else .const (.nodeFourth mode id .sZero) := rfl

theorem BehState.toProc_thirdReply_sOne (cfg : AlgorandParams) (id : ℕ) (mode : NodeMode) :
    (BehState.thirdReply mode .sOne).toProc cfg id =
      replySum cfg.totalNodes fun k ↦
        if cfg.voteThreshold ≤ k then
          .actPrefix .commitEmptyBlock (.const (restartConst mode id))
        else .const (.nodeFourth mode id .sOne) := rfl

theorem BehState.toProc_commitProposed (cfg : AlgorandParams) (id : ℕ) (mode : NodeMode) :
    (BehState.commitProposed mode).toProc cfg id =
      .actPrefix .commitProposedBlock (.const (restartConst mode id)) := rfl

theorem BehState.toProc_commitEmpty (cfg : AlgorandParams) (id : ℕ) (mode : NodeMode) :
    (BehState.commitEmpty mode).toProc cfg id =
      .actPrefix .commitEmptyBlock (.const (restartConst mode id)) := rfl

theorem BehState.toProc_fourth (cfg : AlgorandParams) (id : ℕ) (mode : NodeMode)
    (step : FourthStep) :
    (BehState.fourth mode step).toProc cfg id = .const (.nodeFourth mode id step) := rfl

/-- Single-step symbolic transition characterization for `BehState.toProc`. -/
theorem behState_tr_closed (cfg : AlgorandParams) (id : ℕ) {b : BehState}
    {μ : Label AlgAct} {Q : Proc AlgAct AlgConst}
    (htr : Proc.Tr (algDefs cfg) (b.toProc cfg id) μ Q) :
    ∃ b' : BehState, Q = b'.toProc cfg id ∧
      -- Role preservation
      (b.isHonestRole = true → b'.isHonestRole = true ∧ μ ≠ .obs .boycott) ∧
      -- Boycott mode preservation (for non-commit actions)
      (b.inBoycottMode = true →
        μ ≠ .obs .commitProposedBlock → μ ≠ .obs .commitEmptyBlock →
        b'.inBoycottMode = true) ∧
      -- Boycotting nodes never propagate bit `0`
      (b.inBoycottMode = true → ∀ j, μ ≠ .obs (.propagate j .b0)) ∧
      -- Any propagate action emitted by `BehState` carries its own `id`
      (∀ j bit, μ = .obs (.propagate j bit) →
        j = id ∧ ((∃ m step, b = .secondProp m step bit ∧ b' = .secondSync m step) ∨
          (bit = .b1 ∧ ∃ step bit0,
            b = .secondProp .boycott step bit0 ∧ b' = .secondSync .boycott step))) ∧
      -- Phase discipline
      (μ = .obs .receiveBlockProposal → b.phase = .beforeReceive ∧ b'.phase = .inInit) ∧
      (μ = .obs .sync → b.phase ≠ .beforeReceive ∧ b'.phase = b.phase.afterSync ∧
        b.didSelfVerify = true ∧ b'.didSelfVerify = false ∧ b'.inSecondSync = false) ∧
      (μ = .obs .commitProposedBlock → b.phase = .inZero ∧ b'.phase = .beforeReceive ∧
        ∃ m, b = .commitProposed m) ∧
      (μ = .obs .commitEmptyBlock → b.phase = .inOne ∧ b'.phase = .beforeReceive ∧
        ∃ m, b = .commitEmpty m) ∧
      (μ ≠ .obs .receiveBlockProposal → μ ≠ .obs .sync →
        μ ≠ .obs .commitProposedBlock → μ ≠ .obs .commitEmptyBlock →
        b'.phase = b.phase) := by
  cases b with
  | start isMal =>
    cases isMal
    · rw [BehState.toProc, Proc.const_tr_iff] at htr
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
      exact ⟨.prime .honest, rfl, by simp [BehState.isHonestRole], by simp [BehState.inBoycottMode],
        by simp [BehState.inBoycottMode], by simp, by simp [BehState.phase], by simp, by simp,
        by simp, by simp⟩
    · rw [BehState.toProc, Proc.const_tr_iff] at htr
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
      exact ⟨.malDecide, rfl, by simp [BehState.isHonestRole], by simp [BehState.inBoycottMode],
        by simp [BehState.inBoycottMode], by simp, by simp [BehState.phase], by simp, by simp,
        by simp, by simp⟩
  | malDecide =>
    rw [BehState.toProc, Proc.choice_tr_iff] at htr
    rcases htr with h1 | h2
    · obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp h1
      exact ⟨.prime .boycott, rfl, by simp [BehState.isHonestRole],
        by simp [BehState.inBoycottMode], by simp [BehState.inBoycottMode], by simp, by simp,
        by simp, by simp, by simp, by simp [BehState.phase]⟩
    · obtain ⟨rfl, rfl⟩ := Proc.tauPrefix_tr_iff.mp h2
      exact ⟨.prime .malHonest, rfl, by simp [BehState.isHonestRole],
        by simp [BehState.inBoycottMode], by simp [BehState.inBoycottMode], by simp, by simp,
        by simp, by simp, by simp, by simp [BehState.phase]⟩
  | prime m =>
    rw [BehState.toProc, Proc.const_tr_iff] at htr
    obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
    exact ⟨.primeChoice m, rfl, by cases m <;> simp [BehState.isHonestRole],
      by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
      by simp, by simp [BehState.phase]⟩
  | primeChoice m =>
    rw [BehState.toProc, Proc.probChoice_tr_iff] at htr
    rcases htr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.second m .sInit .b0, rfl, by cases m <;> simp [BehState.isHonestRole],
        by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
        by simp, by simp [BehState.phase]⟩
    · exact ⟨.second m .sInit .b1, rfl, by cases m <;> simp [BehState.isHonestRole],
        by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
        by simp, by simp [BehState.phase]⟩
  | second m step bit =>
    rw [BehState.toProc, Proc.const_tr_iff] at htr
    obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
    exact ⟨.secondChoice m step bit, rfl, by cases m <;> simp [BehState.isHonestRole],
      by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
      by simp, by cases step <;> simp [BehState.phase]⟩
  | secondChoice m step bit =>
    rw [BehState.toProc, Proc.probChoice_tr_iff] at htr
    rcases htr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.secondProp m step bit, rfl, by cases m <;> simp [BehState.isHonestRole],
        by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
        by simp, by cases step <;> simp [BehState.phase]⟩
    · exact ⟨.secondSync m step, rfl, by cases m <;> simp [BehState.isHonestRole],
        by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
        by simp, by cases step <;> simp [BehState.phase]⟩
  | secondProp m step bit =>
    rw [BehState.toProc] at htr
    obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
    refine ⟨.secondSync m step, rfl, by cases m <;> simp [BehState.isHonestRole],
      by cases m <;> simp [BehState.inBoycottMode], ?_, ?_, by simp, by simp, by simp, by simp,
      by cases step <;> simp [BehState.phase]⟩
    · cases m <;> simp [BehState.inBoycottMode]
    · intro j bit' hEq
      have h1 := Label.obs.inj hEq
      obtain ⟨rfl, hbit⟩ := AlgAct.propagate.inj h1
      refine ⟨rfl, ?_⟩
      cases m with
      | honest =>
        simp only [effectiveBit_honest] at hbit
        subst hbit
        exact Or.inl ⟨.honest, step, rfl, rfl⟩
      | malHonest =>
        simp only [effectiveBit_malHonest] at hbit
        subst hbit
        exact Or.inl ⟨.malHonest, step, rfl, rfl⟩
      | boycott =>
        simp only [effectiveBit_boycott] at hbit
        subst hbit
        exact Or.inr ⟨rfl, step, bit, rfl, rfl⟩
  | secondSync m step =>
    rw [BehState.toProc] at htr
    obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
    cases step with
    | sInit =>
      exact ⟨.third m .sZero, rfl, by cases m <;> simp [BehState.isHonestRole],
        by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp,
        by simp [BehState.phase, RoundPhase.afterSync, BehState.didSelfVerify,
          BehState.inSecondSync],
        by simp, by simp, by simp⟩
    | sZero =>
      exact ⟨.third m .sOne, rfl, by cases m <;> simp [BehState.isHonestRole],
        by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp,
        by simp [BehState.phase, RoundPhase.afterSync, BehState.didSelfVerify,
          BehState.inSecondSync],
        by simp, by simp, by simp⟩
    | sOne =>
      exact ⟨.fourth m .sTwo, rfl, by cases m <;> simp [BehState.isHonestRole],
        by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp,
        by simp [BehState.phase, RoundPhase.afterSync, BehState.didSelfVerify,
          BehState.inSecondSync],
        by simp, by simp, by simp⟩
  | third m step =>
    cases step with
    | sZero =>
      rw [BehState.toProc, Proc.const_tr_iff] at htr
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
      exact ⟨.thirdReply m .sZero, rfl, by cases m <;> simp [BehState.isHonestRole],
        by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
        by simp, by simp [BehState.phase]⟩
    | sOne =>
      rw [BehState.toProc, Proc.const_tr_iff] at htr
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
      exact ⟨.thirdReply m .sOne, rfl, by cases m <;> simp [BehState.isHonestRole],
        by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
        by simp, by simp [BehState.phase]⟩
  | thirdReply m step =>
    cases step with
    | sZero =>
      rw [BehState.toProc, replySum_tr_iff] at htr
      obtain ⟨k, _, rfl, rfl⟩ := htr
      split_ifs
      · exact ⟨.commitProposed m, rfl, by cases m <;> simp [BehState.isHonestRole],
          by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
          by simp, by simp [BehState.phase]⟩
      · exact ⟨.fourth m .sZero, rfl, by cases m <;> simp [BehState.isHonestRole],
          by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
          by simp, by simp [BehState.phase]⟩
    | sOne =>
      rw [BehState.toProc, replySum_tr_iff] at htr
      obtain ⟨k, _, rfl, rfl⟩ := htr
      split_ifs
      · exact ⟨.commitEmpty m, rfl, by cases m <;> simp [BehState.isHonestRole],
          by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
          by simp, by simp [BehState.phase]⟩
      · exact ⟨.fourth m .sOne, rfl, by cases m <;> simp [BehState.isHonestRole],
          by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
          by simp, by simp [BehState.phase]⟩
  | commitProposed m =>
    rw [BehState.toProc] at htr
    obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
    cases m
    · exact ⟨.start false, rfl, by simp [BehState.isHonestRole], by simp, by simp, by simp, by simp,
        by simp, by simp [BehState.phase], by simp, by simp⟩
    · exact ⟨.start true, rfl, by simp [BehState.isHonestRole], by simp, by simp, by simp, by simp,
        by simp, by simp [BehState.phase], by simp, by simp⟩
    · exact ⟨.start true, rfl, by simp [BehState.isHonestRole], by simp, by simp, by simp, by simp,
        by simp, by simp [BehState.phase], by simp, by simp⟩
  | commitEmpty m =>
    rw [BehState.toProc] at htr
    obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
    cases m
    · exact ⟨.start false, rfl, by simp [BehState.isHonestRole], by simp, by simp, by simp, by simp,
        by simp, by simp, by simp [BehState.phase], by simp⟩
    · exact ⟨.start true, rfl, by simp [BehState.isHonestRole], by simp, by simp, by simp, by simp,
        by simp, by simp, by simp [BehState.phase], by simp⟩
    · exact ⟨.start true, rfl, by simp [BehState.isHonestRole], by simp, by simp, by simp, by simp,
        by simp, by simp, by simp [BehState.phase], by simp⟩
  | fourth m step =>
    cases step with
    | sZero =>
      rw [BehState.toProc, Proc.const_tr_iff] at htr
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
      exact ⟨.fourthAsk m .sZero, rfl, by cases m <;> simp [BehState.isHonestRole],
        by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
        by simp, by simp [BehState.phase]⟩
    | sOne =>
      rw [BehState.toProc, Proc.const_tr_iff] at htr
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
      exact ⟨.fourthAsk m .sOne, rfl, by cases m <;> simp [BehState.isHonestRole],
        by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
        by simp, by simp [BehState.phase]⟩
    | sTwo =>
      rw [BehState.toProc, Proc.const_tr_iff] at htr
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
      exact ⟨.fourthAsk m .sTwo, rfl, by cases m <;> simp [BehState.isHonestRole],
        by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
        by simp, by simp [BehState.phase]⟩
  | fourthAsk m step =>
    cases step with
    | sZero =>
      rw [BehState.toProc] at htr
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
      exact ⟨.fourthReply m .sZero, rfl, by cases m <;> simp [BehState.isHonestRole],
        by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
        by simp, by simp [BehState.phase]⟩
    | sOne =>
      rw [BehState.toProc] at htr
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
      exact ⟨.fourthReply m .sOne, rfl, by cases m <;> simp [BehState.isHonestRole],
        by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
        by simp, by simp [BehState.phase]⟩
    | sTwo =>
      rw [BehState.toProc] at htr
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
      exact ⟨.fourthReply m .sTwo, rfl, by cases m <;> simp [BehState.isHonestRole],
        by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
        by simp, by simp [BehState.phase]⟩
  | fourthReply m step =>
    cases step with
    | sZero =>
      rw [BehState.toProc, fourthReplyProc, replySum_tr_iff] at htr
      obtain ⟨k, _, rfl, rfl⟩ := htr
      split_ifs
      · exact ⟨.second m .sZero .b1, rfl, by cases m <;> simp [BehState.isHonestRole],
          by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
          by simp, by simp [BehState.phase]⟩
      · exact ⟨.second m .sZero .b0, rfl, by cases m <;> simp [BehState.isHonestRole],
          by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
          by simp, by simp [BehState.phase]⟩
    | sOne =>
      rw [BehState.toProc, fourthReplyProc, replySum_tr_iff] at htr
      obtain ⟨k, _, rfl, rfl⟩ := htr
      split_ifs
      · exact ⟨.second m .sOne .b0, rfl, by cases m <;> simp [BehState.isHonestRole],
          by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
          by simp, by simp [BehState.phase]⟩
      · exact ⟨.second m .sOne .b1, rfl, by cases m <;> simp [BehState.isHonestRole],
          by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
          by simp, by simp [BehState.phase]⟩
    | sTwo =>
      rw [BehState.toProc, fourthReplyProc, replySum_tr_iff] at htr
      obtain ⟨k, _, rfl, rfl⟩ := htr
      split_ifs
      · exact ⟨.second m .sInit .b0, rfl, by cases m <;> simp [BehState.isHonestRole],
          by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
          by simp, by simp [BehState.phase]⟩
      · exact ⟨.fourthTwoAsk1 m, rfl, by cases m <;> simp [BehState.isHonestRole],
          by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
          by simp, by simp [BehState.phase]⟩
  | fourthTwoAsk1 m =>
    rw [BehState.toProc] at htr
    obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
    exact ⟨.fourthTwoReply1 m, rfl, by cases m <;> simp [BehState.isHonestRole],
      by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
      by simp, by simp [BehState.phase]⟩
  | fourthTwoReply1 m =>
    rw [BehState.toProc, fourthTwoReply1Proc, replySum_tr_iff] at htr
    obtain ⟨k, _, rfl, rfl⟩ := htr
    split_ifs
    · exact ⟨.second m .sInit .b1, rfl, by cases m <;> simp [BehState.isHonestRole],
        by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
        by simp, by simp [BehState.phase]⟩
    · exact ⟨.prime m, rfl, by cases m <;> simp [BehState.isHonestRole],
        by cases m <;> simp [BehState.inBoycottMode], by simp, by simp, by simp, by simp, by simp,
        by simp, by simp [BehState.phase]⟩

/-- Single-step symbolic transition characterization for `CtrState.toProc`. -/
theorem ctrState_tr_closed (cfg : AlgorandParams) (id : ℕ) {c : CtrState}
    {μ : Label AlgAct} {Q : Proc AlgAct AlgConst}
    (htr : Proc.Tr (algDefs cfg) (c.toProc id) μ Q) :
    ∃ c' : CtrState, Q = c'.toProc id ∧
      μ ≠ .obs .receiveBlockProposal ∧ μ ≠ .obs .sync ∧
      μ ≠ .obs .commitProposedBlock ∧ μ ≠ .obs .commitEmptyBlock ∧
      μ ≠ .obs .boycott ∧
      (∀ j b, μ = .obs (.propagate j b) → j ≠ id) ∧
      (∀ j, μ = .obs (.propagate j .b0) → c'.k0 = c.k0 + 1) ∧
      (∀ j, μ = .obs (.propagate j .b1) → c'.k0 = c.k0) ∧
      (μ = .obs .selfVerify → c' = .idle 0 0) ∧
      (∀ b, μ = .obs (.ask b) → c'.k0 = c.k0) ∧
      (∀ k, μ = .obs (.reply k) → c'.k0 = c.k0) := by
  cases c with
  | idle k₀ k₁ =>
    rw [CtrState.toProc, counter_tr_iff] at htr
    rcases htr with
      ⟨j, _, _, hne, rfl, rfl⟩ | ⟨j, _, _, hne, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨.idle (k₀ + 1) k₁, rfl, by simp, by simp, by simp, by simp, by simp, ?_, ?_,
        by simp, by simp, by simp, by simp⟩
      · intro j' _ h; obtain ⟨rfl, _⟩ := AlgAct.propagate.inj (Label.obs.inj h); exact hne
      · intro _ _; rfl
    · refine ⟨.idle k₀ (k₁ + 1), rfl, by simp, by simp, by simp, by simp, by simp, ?_, by simp,
        ?_, by simp, by simp, by simp⟩
      · intro j' _ h; obtain ⟨rfl, _⟩ := AlgAct.propagate.inj (Label.obs.inj h); exact hne
      · intro _ _; rfl
    · exact ⟨.replying k₀ k₀ k₁, rfl, by simp, by simp, by simp, by simp, by simp, by simp,
        by simp, by simp, by simp, fun _ _ ↦ rfl, by simp⟩
    · exact ⟨.replying k₁ k₀ k₁, rfl, by simp, by simp, by simp, by simp, by simp, by simp,
        by simp, by simp, by simp, fun _ _ ↦ rfl, by simp⟩
    · exact ⟨.idle 0 0, rfl, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
        by simp, fun _ ↦ rfl, by simp, by simp⟩
  | replying k k₀ k₁ =>
    rw [CtrState.toProc] at htr
    obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
    exact ⟨.idle k₀ k₁, rfl, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, fun _ _ ↦ rfl⟩

/-- Single-step symbolic transition closure for `NodeState.toProc`. -/
theorem nodeState_tr_closed (cfg : AlgorandParams) (id : ℕ) {st : NodeState}
    {μ : Label AlgAct} {Q : Proc AlgAct AlgConst}
    (htr : Proc.Tr (algDefs cfg) (st.toProc cfg id) μ Q) :
    ∃ st' : NodeState, Q = st'.toProc cfg id ∧
      -- Role preservation
      (st.beh.isHonestRole = true → st'.beh.isHonestRole = true ∧ μ ≠ .obs .boycott) ∧
      -- Boycott preservation on non-commit transitions
      (st.beh.inBoycottMode = true →
        μ ≠ .obs .commitProposedBlock → μ ≠ .obs .commitEmptyBlock →
        st'.beh.inBoycottMode = true) ∧
      -- Boycotting node `id` never emits its own `propagate id .b0`
      (st.beh.inBoycottMode = true → μ ≠ .obs (.propagate id .b0)) ∧
      -- Phase discipline
      (μ = .obs .receiveBlockProposal → st.beh.phase = .beforeReceive ∧ st'.beh.phase = .inInit) ∧
      (μ = .obs .sync → st.beh.phase ≠ .beforeReceive ∧ st'.beh.phase = st.beh.phase.afterSync ∧
        st.beh.didSelfVerify = true ∧ st'.beh.didSelfVerify = false ∧
        st'.beh.inSecondSync = false ∧ st'.ctr = st.ctr) ∧
      (μ = .obs .commitProposedBlock → st.beh.phase = .inZero ∧
        st'.beh.phase = .beforeReceive ∧ ∃ m, st.beh = .commitProposed m) ∧
      (μ = .obs .commitEmptyBlock → st.beh.phase = .inOne ∧
        st'.beh.phase = .beforeReceive ∧ ∃ m, st.beh = .commitEmpty m) ∧
      (μ ≠ .obs .receiveBlockProposal → μ ≠ .obs .sync →
        μ ≠ .obs .commitProposedBlock → μ ≠ .obs .commitEmptyBlock →
        st'.beh.phase = st.beh.phase) := by
  rw [NodeState.toProc] at htr
  cases htr with
  | parL hnot hB =>
    obtain ⟨b', rfl, hhon, hboy, hnob0, _, hrec, hsync, hcp, hce, hsame⟩ :=
      behState_tr_closed cfg id hB
    refine ⟨⟨b', st.ctr⟩, rfl, hhon, hboy, fun hb hEq ↦ hnob0 hb id hEq, hrec, ?_, hcp, hce, hsame⟩
    intro hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := hsync hs
    exact ⟨h1, h2, h3, h4, h5, rfl⟩
  | parR hnot hC =>
    obtain ⟨c', rfl, hrec, hsync, hcp, hce, hboy, hprop, _, _, _, _, _⟩ :=
      ctrState_tr_closed cfg id hC
    refine ⟨⟨st.beh, c'⟩, rfl, fun hh ↦ ⟨hh, hboy⟩, fun hb _ _ ↦ hb, ?_,
      fun h ↦ False.elim (hrec h), fun h ↦ False.elim (hsync h),
      fun h ↦ False.elim (hcp h), fun h ↦ False.elim (hce h), fun _ _ _ _ ↦ rfl⟩
    · intro _ hEq
      exact hprop id .b0 hEq rfl
  | parSync ha hB hC =>
    obtain ⟨b', rfl, hhon, hboy, hnob0, _, _, _, _, _, hsame⟩ :=
      behState_tr_closed cfg id hB
    obtain ⟨c', rfl, hrecC, hsyncC, hcpC, hceC, _, _, _, _, _, _, _⟩ :=
      ctrState_tr_closed cfg id hC
    exact ⟨⟨b', c'⟩, rfl, hhon, hboy, fun hb hEq ↦ hnob0 hb id hEq,
      fun h ↦ False.elim (hrecC h), fun h ↦ False.elim (hsyncC h),
      fun h ↦ False.elim (hcpC h), fun h ↦ False.elim (hceC h), hsame⟩

end LocalStateClassification

section GlobalPhaseInvariant

/-- Global well-formedness predicate for a list of honest node states in `bigPar S`. -/
def HonestListInv (cfg : AlgorandParams) (phase : RoundPhase)
    (ps : List (Proc AlgAct AlgConst)) : Prop :=
  ps.length = cfg.nHon ∧
  ∀ (i : ℕ) (hi : i < ps.length),
    ∃ st : NodeState, ps[i] = st.toProc cfg (i + 1) ∧
      st.beh.phase = phase ∧ st.beh.isHonestRole = true

/-- Global well-formedness predicate for a list of malicious node states in
`bigPar (S ∪ {boycott})`. -/
def MalListInv (cfg : AlgorandParams) (phase : RoundPhase)
    (ps : List (Proc AlgAct AlgConst)) : Prop :=
  ps.length = cfg.nMal ∧
  ∀ (i : ℕ) (hi : i < ps.length),
    ∃ st : NodeState, ps[i] = st.toProc cfg (i + cfg.nHon + 1) ∧ st.beh.phase = phase

/-- Initial honest node list satisfies `HonestListInv cfg .beforeReceive`. -/
theorem honestListInv_init (cfg : AlgorandParams) :
    HonestListInv cfg .beforeReceive (honestNodes cfg) := by
  refine ⟨honestNodes_length cfg, ?_⟩
  intro i hi
  refine ⟨⟨.start false, .idle 0 0⟩, ?_, rfl, rfl⟩
  rw [honestNodes_getElem cfg i hi]
  rfl

/-- Initial malicious node list satisfies `MalListInv cfg .beforeReceive`. -/
theorem malListInv_init (cfg : AlgorandParams) :
    MalListInv cfg .beforeReceive (maliciousNodes cfg) := by
  refine ⟨maliciousNodes_length cfg, ?_⟩
  intro i hi
  refine ⟨⟨.start true, .idle 0 0⟩, ?_, rfl⟩
  rw [maliciousNodes_getElem cfg i hi]
  rfl

/-- Single-step preservation of `HonestListInv` under `bigPar (fullSyncSet N)` transitions. -/
theorem honestListInv_step (cfg : AlgorandParams) (hn : 1 ≤ cfg.nHon)
    {phase : RoundPhase} {ps : List (Proc AlgAct AlgConst)} {μ : Label AlgAct}
    {Q : Proc AlgAct AlgConst}
    (hinv : HonestListInv cfg phase ps)
    (htr : Proc.Tr (algDefs cfg) (Proc.bigPar (fullSyncSet cfg.totalNodes) ps) μ Q) :
    ∃ phase' ps', Q = Proc.bigPar (fullSyncSet cfg.totalNodes) ps' ∧
      HonestListInv cfg phase' ps' ∧ μ ≠ .obs .boycott ∧
      (μ = .obs .receiveBlockProposal → phase = .beforeReceive ∧ phase' = .inInit) ∧
      (μ = .obs .sync → phase ≠ .beforeReceive ∧ phase' = phase.afterSync) ∧
      (μ = .obs .commitProposedBlock → phase = .inZero ∧ phase' = .beforeReceive) ∧
      (μ = .obs .commitEmptyBlock → phase = .inOne ∧ phase' = .beforeReceive) ∧
      (μ ≠ .obs .receiveBlockProposal → μ ≠ .obs .sync →
        μ ≠ .obs .commitProposedBlock → μ ≠ .obs .commitEmptyBlock → phase' = phase) := by
  have hne : ps ≠ [] := by
    intro hnil; have hlen := hinv.1; rw [hnil] at hlen; simp only [List.length_nil] at hlen; omega
  by_cases hsync : μ.InSyncSet (fullSyncSet cfg.totalNodes)
  · cases μ with
    | tau => exact False.elim (Label.not_inSyncSet_tau _ hsync)
    | prob _ => exact False.elim (Label.not_inSyncSet_prob _ _ hsync)
    | obs a =>
      have ha : a ∈ fullSyncSet cfg.totalNodes := (Label.inSyncSet_obs _ _).mp hsync
      obtain ⟨qs, hfa, rfl⟩ := (Proc.bigPar_tr_sync_iff hne ha).mp htr
      have hlen : qs.length = cfg.nHon := by rw [← hfa.length_eq, hinv.1]
      have h0_lt : 0 < ps.length := by rw [hinv.1]; omega
      obtain ⟨st0, hst0, hph0, hhon0⟩ := hinv.2 0 h0_lt
      have htr0 : Proc.Tr (algDefs cfg) (st0.toProc cfg 1) (.obs a) qs[0] := by
        rw [← hst0]
        exact List.forall₂_iff_get.mp hfa |>.2 0 h0_lt (by rw [← hfa.length_eq]; exact h0_lt)
      obtain ⟨st0', _, hhon0', _, _, hrec0, hsync0, hcp0, hce0, hsame0⟩ :=
        nodeState_tr_closed cfg 1 htr0
      refine ⟨st0'.beh.phase, qs, rfl, ⟨hlen, ?_⟩, (hhon0' hhon0).2, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have hi_ps : i < ps.length := by rw [hfa.length_eq]; exact hi
        obtain ⟨sti, hsti, hphi, hhoni⟩ := hinv.2 i hi_ps
        have htri : Proc.Tr (algDefs cfg) (sti.toProc cfg (i + 1)) (.obs a) qs[i] := by
          rw [← hsti]
          exact (List.forall₂_iff_get.mp hfa).2 i hi_ps hi
        obtain ⟨sti', hqsi, hhoni', _, _, hreci, hsynci, hcpi, hcei, hsamei⟩ :=
          nodeState_tr_closed cfg (i + 1) htri
        refine ⟨sti', hqsi, ?_, (hhoni' hhoni).1⟩
        by_cases ha_rec : a = .receiveBlockProposal
        · subst ha_rec
          rw [(hreci rfl).2, (hrec0 rfl).2]
        · by_cases ha_sync : a = .sync
          · subst ha_sync
            rw [(hsynci rfl).2.1, (hsync0 rfl).2.1, hphi, hph0]
          · by_cases ha_cp : a = .commitProposedBlock
            · subst ha_cp
              rw [(hcpi rfl).2.1, (hcp0 rfl).2.1]
            · by_cases ha_ce : a = .commitEmptyBlock
              · subst ha_ce
                rw [(hcei rfl).2.1, (hce0 rfl).2.1]
              · have hne1 : Label.obs a ≠ .obs .receiveBlockProposal :=
                  fun h ↦ ha_rec (Label.obs.inj h)
                have hne2 : Label.obs a ≠ .obs .sync := fun h ↦ ha_sync (Label.obs.inj h)
                have hne3 : Label.obs a ≠ .obs .commitProposedBlock :=
                  fun h ↦ ha_cp (Label.obs.inj h)
                have hne4 : Label.obs a ≠ .obs .commitEmptyBlock :=
                  fun h ↦ ha_ce (Label.obs.inj h)
                rw [hsamei hne1 hne2 hne3 hne4, hsame0 hne1 hne2 hne3 hne4, hphi, hph0]
      · intro h; rw [← hph0]; exact hrec0 h
      · intro h; rw [← hph0]; exact ⟨(hsync0 h).1, (hsync0 h).2.1⟩
      · intro h; rw [← hph0]; exact ⟨(hcp0 h).1, (hcp0 h).2.1⟩
      · intro h; rw [← hph0]; exact ⟨(hce0 h).1, (hce0 h).2.1⟩
      · intro h1 h2 h3 h4; rw [← hph0]; exact hsame0 h1 h2 h3 h4
  · obtain ⟨i, hi, p', htr_i, rfl⟩ := (Proc.bigPar_tr_unsync_iff hsync).mp htr
    obtain ⟨sti, hsti, hphi, hhoni⟩ := hinv.2 i hi
    rw [hsti] at htr_i
    obtain ⟨sti', rfl, hhoni', _, _, _, _, _, _, hsamei⟩ := nodeState_tr_closed cfg (i + 1) htr_i
    have hne_rec : μ ≠ .obs .receiveBlockProposal := fun h ↦
      hsync (h ▸ (Label.inSyncSet_obs _ _).mpr (receiveBlockProposal_mem_fullSyncSet _))
    have hne_sync : μ ≠ .obs .sync := fun h ↦
      hsync (h ▸ (Label.inSyncSet_obs _ _).mpr (sync_mem_fullSyncSet _))
    have hne_cp : μ ≠ .obs .commitProposedBlock := fun h ↦
      hsync (h ▸ (Label.inSyncSet_obs _ _).mpr (commitProposedBlock_mem_fullSyncSet _))
    have hne_ce : μ ≠ .obs .commitEmptyBlock := fun h ↦
      hsync (h ▸ (Label.inSyncSet_obs _ _).mpr (commitEmptyBlock_mem_fullSyncSet _))
    refine ⟨phase, ps.set i (sti'.toProc cfg (i + 1)), rfl, ?_, (hhoni' hhoni).2,
      fun h ↦ False.elim (hne_rec h), fun h ↦ False.elim (hne_sync h),
      fun h ↦ False.elim (hne_cp h), fun h ↦ False.elim (hne_ce h), fun _ _ _ _ ↦ rfl⟩
    refine ⟨by rw [List.length_set, hinv.1], ?_⟩
    intro j hj
    rw [List.length_set] at hj
    by_cases hij : j = i
    · subst hij
      refine ⟨sti', by simp, ?_, (hhoni' hhoni).1⟩
      rw [hsamei hne_rec hne_sync hne_cp hne_ce, hphi]
    · obtain ⟨stj, hstj, hphj, hhonj⟩ := hinv.2 j hj
      exact ⟨stj, by simp [List.getElem_set_ne (Ne.symm hij), hstj], hphj, hhonj⟩

/-- Single-step preservation of `MalListInv` under `bigPar (fullSyncSet N ∪ boycottSet)`. -/
theorem malListInv_step (cfg : AlgorandParams) (hm : 1 ≤ cfg.nMal)
    {phase : RoundPhase} {ps : List (Proc AlgAct AlgConst)} {μ : Label AlgAct}
    {Q : Proc AlgAct AlgConst}
    (hinv : MalListInv cfg phase ps)
    (htr : Proc.Tr (algDefs cfg)
      (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet) ps) μ Q) :
    ∃ phase' ps', Q = Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet) ps' ∧
      MalListInv cfg phase' ps' ∧
      (μ = .obs .receiveBlockProposal → phase = .beforeReceive ∧ phase' = .inInit) ∧
      (μ = .obs .sync → phase ≠ .beforeReceive ∧ phase' = phase.afterSync) ∧
      (μ = .obs .commitProposedBlock → phase = .inZero ∧ phase' = .beforeReceive) ∧
      (μ = .obs .commitEmptyBlock → phase = .inOne ∧ phase' = .beforeReceive) ∧
      (μ ≠ .obs .receiveBlockProposal → μ ≠ .obs .sync →
        μ ≠ .obs .commitProposedBlock → μ ≠ .obs .commitEmptyBlock → phase' = phase) := by
  have hne : ps ≠ [] := by
    intro hnil; have hlen := hinv.1; rw [hnil] at hlen; simp only [List.length_nil] at hlen; omega
  by_cases hsync : μ.InSyncSet (fullSyncSet cfg.totalNodes ∪ boycottSet)
  · cases μ with
    | tau => exact False.elim (Label.not_inSyncSet_tau _ hsync)
    | prob _ => exact False.elim (Label.not_inSyncSet_prob _ _ hsync)
    | obs a =>
      have ha : a ∈ fullSyncSet cfg.totalNodes ∪ boycottSet := (Label.inSyncSet_obs _ _).mp hsync
      obtain ⟨qs, hfa, rfl⟩ := (Proc.bigPar_tr_sync_iff hne ha).mp htr
      have hlen : qs.length = cfg.nMal := by rw [← hfa.length_eq, hinv.1]
      have h0_lt : 0 < ps.length := by rw [hinv.1]; omega
      obtain ⟨st0, hst0, hph0⟩ := hinv.2 0 h0_lt
      have htr0 : Proc.Tr (algDefs cfg) (st0.toProc cfg (0 + cfg.nHon + 1)) (.obs a) qs[0] := by
        rw [← hst0]
        exact (List.forall₂_iff_get.mp hfa).2 0 h0_lt (by rw [← hfa.length_eq]; exact h0_lt)
      obtain ⟨st0', _, _, _, _, hrec0, hsync0, hcp0, hce0, hsame0⟩ :=
        nodeState_tr_closed cfg (0 + cfg.nHon + 1) htr0
      refine ⟨st0'.beh.phase, qs, rfl, ⟨hlen, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have hi_ps : i < ps.length := by rw [hfa.length_eq]; exact hi
        obtain ⟨sti, hsti, hphi⟩ := hinv.2 i hi_ps
        have htri : Proc.Tr (algDefs cfg) (sti.toProc cfg (i + cfg.nHon + 1)) (.obs a) qs[i] := by
          rw [← hsti]
          exact (List.forall₂_iff_get.mp hfa).2 i hi_ps hi
        obtain ⟨sti', hqsi, _, _, _, hreci, hsynci, hcpi, hcei, hsamei⟩ :=
          nodeState_tr_closed cfg (i + cfg.nHon + 1) htri
        refine ⟨sti', hqsi, ?_⟩
        by_cases ha_rec : a = .receiveBlockProposal
        · subst ha_rec; rw [(hreci rfl).2, (hrec0 rfl).2]
        · by_cases ha_sync : a = .sync
          · subst ha_sync; rw [(hsynci rfl).2.1, (hsync0 rfl).2.1, hphi, hph0]
          · by_cases ha_cp : a = .commitProposedBlock
            · subst ha_cp; rw [(hcpi rfl).2.1, (hcp0 rfl).2.1]
            · by_cases ha_ce : a = .commitEmptyBlock
              · subst ha_ce; rw [(hcei rfl).2.1, (hce0 rfl).2.1]
              · have h1 : Label.obs a ≠ .obs .receiveBlockProposal :=
                  fun h ↦ ha_rec (Label.obs.inj h)
                have h2 : Label.obs a ≠ .obs .sync := fun h ↦ ha_sync (Label.obs.inj h)
                have h3 : Label.obs a ≠ .obs .commitProposedBlock :=
                  fun h ↦ ha_cp (Label.obs.inj h)
                have h4 : Label.obs a ≠ .obs .commitEmptyBlock :=
                  fun h ↦ ha_ce (Label.obs.inj h)
                rw [hsamei h1 h2 h3 h4, hsame0 h1 h2 h3 h4, hphi, hph0]
      · intro h; rw [← hph0]; exact hrec0 h
      · intro h; rw [← hph0]; exact ⟨(hsync0 h).1, (hsync0 h).2.1⟩
      · intro h; rw [← hph0]; exact ⟨(hcp0 h).1, (hcp0 h).2.1⟩
      · intro h; rw [← hph0]; exact ⟨(hce0 h).1, (hce0 h).2.1⟩
      · intro h1 h2 h3 h4; rw [← hph0]; exact hsame0 h1 h2 h3 h4
  · obtain ⟨i, hi, p', htr_i, rfl⟩ := (Proc.bigPar_tr_unsync_iff hsync).mp htr
    obtain ⟨sti, hsti, hphi⟩ := hinv.2 i hi
    rw [hsti] at htr_i
    obtain ⟨sti', rfl, _, _, _, _, _, _, _, hsamei⟩ :=
      nodeState_tr_closed cfg (i + cfg.nHon + 1) htr_i
    have hne_rec : μ ≠ .obs .receiveBlockProposal := fun h ↦
      hsync (h ▸ (Label.inSyncSet_obs _ _).mpr (Or.inl (receiveBlockProposal_mem_fullSyncSet _)))
    have hne_sync : μ ≠ .obs .sync := fun h ↦
      hsync (h ▸ (Label.inSyncSet_obs _ _).mpr (Or.inl (sync_mem_fullSyncSet _)))
    have hne_cp : μ ≠ .obs .commitProposedBlock := fun h ↦
      hsync (h ▸ (Label.inSyncSet_obs _ _).mpr (Or.inl (commitProposedBlock_mem_fullSyncSet _)))
    have hne_ce : μ ≠ .obs .commitEmptyBlock := fun h ↦
      hsync (h ▸ (Label.inSyncSet_obs _ _).mpr (Or.inl (commitEmptyBlock_mem_fullSyncSet _)))
    refine ⟨phase, ps.set i (sti'.toProc cfg (i + cfg.nHon + 1)), rfl, ?_,
      fun h ↦ False.elim (hne_rec h), fun h ↦ False.elim (hne_sync h),
      fun h ↦ False.elim (hne_cp h), fun h ↦ False.elim (hne_ce h), fun _ _ _ _ ↦ rfl⟩
    refine ⟨by rw [List.length_set, hinv.1], ?_⟩
    intro j hj
    rw [List.length_set] at hj
    by_cases hij : j = i
    · subst hij
      exact ⟨sti', by simp, by rw [hsamei hne_rec hne_sync hne_cp hne_ce, hphi]⟩
    · obtain ⟨stj, hstj, hphj⟩ := hinv.2 j hj
      exact ⟨stj, by simp [List.getElem_set_ne (Ne.symm hij), hstj], hphj⟩


/-- Detailed single-step counter/beh transition lemma for an honest node `st` under `NodeState`,
exposing exact `didSelfVerify`, `inSecondSync`, `inZeroCommitCheck`, `ctr`, and `k0` updates. -/
theorem honest_nodeState_detail_step (cfg : AlgorandParams) {id : ℕ}
    {st : NodeState} {μ : Label AlgAct} {Q : Proc AlgAct AlgConst}
    (hhon : st.beh.isHonestRole = true)
    (htr : Proc.Tr (algDefs cfg) (st.toProc cfg id) μ Q) :
    ∃ st' : NodeState, Q = st'.toProc cfg id ∧
      st'.beh.isHonestRole = true ∧
      -- Phase updates
      (μ = .obs .receiveBlockProposal → st.beh.phase = .beforeReceive ∧ st'.beh.phase = .inInit) ∧
      (μ = .obs .sync → st.beh.phase ≠ .beforeReceive ∧ st'.beh.phase = st.beh.phase.afterSync ∧
        st.beh.didSelfVerify = true ∧ st'.beh.didSelfVerify = false ∧
        st'.beh.inSecondSync = false ∧ st'.ctr = st.ctr ∧
        (st.beh.phase = .inInit → st'.beh = .third .honest .sZero)) ∧
      (μ = .obs .commitProposedBlock → st.beh = .commitProposed .honest) ∧
      (μ = .obs .commitEmptyBlock → st.beh = .commitEmpty .honest) ∧
      (μ ≠ .obs .receiveBlockProposal → μ ≠ .obs .sync →
        μ ≠ .obs .commitProposedBlock → μ ≠ .obs .commitEmptyBlock →
        st'.beh.phase = st.beh.phase) ∧
      -- `inInit` selfVerify / idle / k0 / inSecondSync tracking
      (st.beh.phase = .inInit → μ ≠ .obs .sync →
        -- `inSecondSync` never turns from true to false in `inInit`
        (st.beh.inSecondSync = true → st'.beh.inSecondSync = true) ∧
        -- if `st` emits `propagate j .b0` (`j = id`), `inSecondSync` flips `false → true`
        (∀ j, μ = .obs (.propagate j .b0) →
          (j = id ∧ st.beh.inSecondSync = false ∧ st'.beh.inSecondSync = true ∧ st'.ctr = st.ctr) ∨
          (j ≠ id ∧ st'.beh = st.beh ∧ st'.ctr.k0 = st.ctr.k0 + 1 ∧
            (∀ k₀ k₁, st.ctr = .idle k₀ k₁ → st'.ctr = .idle (k₀ + 1) k₁))) ∧
        -- if `st'` has `didSelfVerify = true`
        (st'.beh.didSelfVerify = true →
          (st'.ctr = .idle 0 0) ∨
          (st.beh.didSelfVerify = true ∧
            (∀ k₀ k₁, st.ctr = .idle k₀ k₁ →
              (st'.ctr = .idle k₀ k₁) ∨
              (∃ k₁', st'.ctr = .idle k₀ k₁') ∨
              (∃ j, j ≠ id ∧ μ = .obs (.propagate j .b0) ∧ st'.ctr = .idle (k₀ + 1) k₁))))) ∧
      -- `inZero` commit-check tracking
      (st.beh.phase = .inZero → μ ≠ .obs .sync → μ ≠ .obs .commitProposedBlock →
        -- `inZeroCommitCheck = false` is monotone in `inZero`
        (st.beh.inZeroCommitCheck = false → st'.beh.inZeroCommitCheck = false) ∧
        -- if `st.beh.inZeroCommitCheck = true` and `st.beh ≠ .commitProposed .honest`
        -- and `st.ctr` matches `st.beh` with `k0 < cfg.voteThreshold` and `k0 ≤ cfg.totalNodes`
        (st.beh.inZeroCommitCheck = true → st.beh ≠ .commitProposed .honest →
          st.ctr.k0 < cfg.voteThreshold → st.ctr.k0 ≤ cfg.totalNodes →
          (st.beh = .third .honest .sZero → ∃ k₀ k₁, st.ctr = .idle k₀ k₁) →
          (st.beh = .thirdReply .honest .sZero → ∃ k₀ k₁, st.ctr = .replying k₀ k₀ k₁) →
          (∀ j, μ ≠ .obs (.propagate j .b0) ∨ j ≠ id) ∧
          ((∀ j, μ ≠ .obs (.propagate j .b0)) →
            st'.beh.inZeroCommitCheck = false ∨
            (st'.beh.inZeroCommitCheck = true ∧ st'.beh ≠ .commitProposed .honest ∧
              st'.ctr.k0 = st.ctr.k0 ∧
              (st'.beh = .third .honest .sZero → ∃ k₀ k₁, st'.ctr = .idle k₀ k₁) ∧
              (st'.beh = .thirdReply .honest .sZero →
                ∃ k₀ k₁, st'.ctr = .replying k₀ k₀ k₁))))) := by
  -- Helper: extract `m = .honest` from `isHonestRole = true`
  rw [NodeState.toProc] at htr
  cases htr with
  | parL hnot hB =>
    cases hb : st.beh with
    | start isMal =>
      cases isMal
      · rw [hb, BehState.toProc, Proc.const_tr_iff] at hB
        obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
        refine ⟨⟨.prime .honest, st.ctr⟩, rfl, rfl, by simp [BehState.phase], by simp, by simp,
          by simp, by simp, by simp [BehState.phase], by simp [BehState.phase]⟩
      · simp [hb, BehState.isHonestRole] at hhon
    | malDecide => simp [hb, BehState.isHonestRole] at hhon
    | prime m =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      rw [hb, BehState.toProc, Proc.const_tr_iff] at hB
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
      exact ⟨⟨.primeChoice .honest, st.ctr⟩, rfl, rfl, by simp, by simp, by simp, by simp,
        by simp [BehState.phase],
        fun _ _ ↦ ⟨by simp [BehState.inSecondSync], by simp, by simp [BehState.didSelfVerify]⟩,
        by simp [BehState.phase]⟩
    | primeChoice m =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      rw [hb, BehState.toProc, Proc.probChoice_tr_iff] at hB
      rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨.second .honest .sInit .b0, st.ctr⟩, rfl, rfl, by simp, by simp, by simp, by simp,
          by simp [BehState.phase],
          fun _ _ ↦ ⟨by simp [BehState.inSecondSync], by simp, by simp [BehState.didSelfVerify]⟩,
          by simp [BehState.phase]⟩
      · exact ⟨⟨.second .honest .sInit .b1, st.ctr⟩, rfl, rfl, by simp, by simp, by simp, by simp,
          by simp [BehState.phase],
          fun _ _ ↦ ⟨by simp [BehState.inSecondSync], by simp, by simp [BehState.didSelfVerify]⟩,
          by simp [BehState.phase]⟩
    | second m step bit =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      rw [hb, BehState.toProc, Proc.const_tr_iff] at hB
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
      exact False.elim (hnot ((Label.inSyncSet_obs _ _).mpr (selfVerify_mem_localSyncSet _)))
    | secondChoice m step bit =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      rw [hb, BehState.toProc, Proc.probChoice_tr_iff] at hB
      rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨⟨.secondProp .honest step bit, st.ctr⟩, rfl, rfl, by simp, by simp, by simp,
          by simp, by cases step <;> simp [BehState.phase], ?_, ?_⟩
        · intro _ _
          exact ⟨by simp [BehState.inSecondSync], by simp,
            fun _ ↦ Or.inr ⟨rfl, fun k₀ k₁ h ↦ Or.inl h⟩⟩
        · intro _ _ _
          exact ⟨fun _ ↦ by cases step <;> simp [BehState.inZeroCommitCheck],
            by cases step <;> simp [BehState.inZeroCommitCheck]⟩
      · refine ⟨⟨.secondSync .honest step, st.ctr⟩, rfl, rfl, by simp, by simp, by simp,
          by simp, by cases step <;> simp [BehState.phase], ?_, ?_⟩
        · intro _ _
          exact ⟨by simp [BehState.inSecondSync], by simp,
            fun _ ↦ Or.inr ⟨rfl, fun k₀ k₁ h ↦ Or.inl h⟩⟩
        · intro _ _ _
          exact ⟨fun _ ↦ by cases step <;> simp [BehState.inZeroCommitCheck],
            by cases step <;> simp [BehState.inZeroCommitCheck]⟩
    | secondProp m step bit =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      rw [hb, BehState.toProc] at hB
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
      refine ⟨⟨.secondSync .honest step, st.ctr⟩, rfl, rfl, by simp, by simp, by simp, by simp,
        by cases step <;> simp [BehState.phase], ?_, ?_⟩
      · intro _ _
        refine ⟨by simp [BehState.inSecondSync], ?_,
          fun _ ↦ Or.inr ⟨rfl, fun k₀ k₁ h ↦ Or.inl h⟩⟩
        intro j hEq
        obtain ⟨rfl, _⟩ := AlgAct.propagate.inj (Label.obs.inj hEq)
        exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · intro _ _ _
        exact ⟨fun _ ↦ by cases step <;> simp [BehState.inZeroCommitCheck],
          by cases step <;> simp [BehState.inZeroCommitCheck]⟩
    | secondSync m step =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      rw [hb, BehState.toProc] at hB
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
      cases step with
      | sInit =>
        exact ⟨⟨.third .honest .sZero, st.ctr⟩, rfl, rfl, by simp,
          fun _ ↦ ⟨by simp [BehState.phase], rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩,
          by simp, by simp, by simp, fun _ hne ↦ False.elim (hne rfl),
          fun _ hne _ ↦ False.elim (hne rfl)⟩
      | sZero =>
        exact ⟨⟨.third .honest .sOne, st.ctr⟩, rfl, rfl, by simp,
          fun _ ↦ ⟨by simp [BehState.phase], rfl, rfl, rfl, rfl, rfl, by simp [BehState.phase]⟩,
          by simp, by simp, by simp, fun _ hne ↦ False.elim (hne rfl),
          fun _ hne _ ↦ False.elim (hne rfl)⟩
      | sOne =>
        exact ⟨⟨.fourth .honest .sTwo, st.ctr⟩, rfl, rfl, by simp,
          fun _ ↦ ⟨by simp [BehState.phase], rfl, rfl, rfl, rfl, rfl, by simp [BehState.phase]⟩,
          by simp, by simp, by simp, fun _ hne ↦ False.elim (hne rfl),
          fun _ hne _ ↦ False.elim (hne rfl)⟩
    | third m step =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      cases step <;>
      · rw [hb, BehState.toProc, Proc.const_tr_iff] at hB
        obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
        exact False.elim (hnot ((Label.inSyncSet_obs _ _).mpr (ask_mem_localSyncSet _ _)))
    | thirdReply m step =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      cases step <;>
      · rw [hb, BehState.toProc, replySum_tr_iff] at hB
        obtain ⟨k, hk, rfl, rfl⟩ := hB
        exact False.elim (hnot ((Label.inSyncSet_obs _ _).mpr (reply_mem_localSyncSet_iff.mpr hk)))
    | commitProposed m =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      rw [hb, BehState.toProc] at hB
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
      exact ⟨⟨.start false, st.ctr⟩, rfl, rfl, by simp, by simp, fun _ ↦ rfl, by simp, by simp,
        by simp [BehState.phase], fun _ _ hne ↦ False.elim (hne rfl)⟩
    | commitEmpty m =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      rw [hb, BehState.toProc] at hB
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
      exact ⟨⟨.start false, st.ctr⟩, rfl, rfl, by simp, by simp, by simp, fun _ ↦ rfl, by simp,
        by simp [BehState.phase], by simp [BehState.phase]⟩
    | fourth m step =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      cases step with
      | sZero =>
        rw [hb, BehState.toProc, Proc.const_tr_iff] at hB
        obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
        exact ⟨⟨.fourthAsk .honest .sZero, st.ctr⟩, rfl, rfl, by simp, by simp, by simp, by simp,
          by simp [BehState.phase], by simp [BehState.phase],
          fun _ _ _ ↦ ⟨by simp [BehState.inZeroCommitCheck], by simp [BehState.inZeroCommitCheck]⟩⟩
      | sOne =>
        rw [hb, BehState.toProc, Proc.const_tr_iff] at hB
        obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
        exact ⟨⟨.fourthAsk .honest .sOne, st.ctr⟩, rfl, rfl, by simp, by simp, by simp, by simp,
          by simp [BehState.phase], by simp [BehState.phase], by simp [BehState.phase]⟩
      | sTwo =>
        rw [hb, BehState.toProc, Proc.const_tr_iff] at hB
        obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
        exact ⟨⟨.fourthAsk .honest .sTwo, st.ctr⟩, rfl, rfl, by simp, by simp, by simp, by simp,
          by simp [BehState.phase],
          fun _ _ ↦ ⟨by simp [BehState.inSecondSync], by simp, by simp [BehState.didSelfVerify]⟩,
          by simp [BehState.phase]⟩
    | fourthAsk m step =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      cases step <;>
      · rw [hb, BehState.toProc] at hB
        obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
        exact False.elim (hnot ((Label.inSyncSet_obs _ _).mpr (ask_mem_localSyncSet _ _)))
    | fourthReply m step =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      cases step <;>
      · rw [hb, BehState.toProc, fourthReplyProc, replySum_tr_iff] at hB
        obtain ⟨k, hk, rfl, rfl⟩ := hB
        exact False.elim (hnot ((Label.inSyncSet_obs _ _).mpr (reply_mem_localSyncSet_iff.mpr hk)))
    | fourthTwoAsk1 m =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      rw [hb, BehState.toProc] at hB
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
      exact False.elim (hnot ((Label.inSyncSet_obs _ _).mpr (ask_mem_localSyncSet _ _)))
    | fourthTwoReply1 m =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      rw [hb, BehState.toProc, fourthTwoReply1Proc, replySum_tr_iff] at hB
      obtain ⟨k, hk, rfl, rfl⟩ := hB
      exact False.elim (hnot ((Label.inSyncSet_obs _ _).mpr (reply_mem_localSyncSet_iff.mpr hk)))
  | parR hnot hC =>
    cases hc : st.ctr with
    | idle k₀ k₁ =>
      rw [hc, CtrState.toProc, counter_tr_iff] at hC
      rcases hC with ⟨j, _, _, hne, rfl, rfl⟩ | ⟨j, _, _, hne, rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨⟨st.beh, .idle (k₀ + 1) k₁⟩, rfl, hhon, by simp, by simp, by simp, by simp,
          fun _ _ _ _ ↦ rfl, ?_, ?_⟩
        · intro _ _
          refine ⟨fun h ↦ h, ?_, ?_⟩
          · intro j' hEq
            obtain ⟨rfl, _⟩ := AlgAct.propagate.inj (Label.obs.inj hEq)
            exact Or.inr ⟨hne, rfl, by simp [CtrState.k0], fun a b h ↦ by cases h; rfl⟩
          · intro hdv
            refine Or.inr ⟨hdv, fun a b h ↦ ?_⟩
            cases h
            exact Or.inr (Or.inr ⟨j, hne, rfl, rfl⟩)
        · intro _ _ _
          refine ⟨fun h ↦ h, ?_⟩
          intro _ _ _ _ _ _
          refine ⟨fun j' ↦ ?_, fun hnop ↦ False.elim (hnop j rfl)⟩
          by_cases hj' : j = j'
          · subst hj'; exact Or.inr hne
          · exact Or.inl fun h ↦ hj' (AlgAct.propagate.inj (Label.obs.inj h)).1
      · refine ⟨⟨st.beh, .idle k₀ (k₁ + 1)⟩, rfl, hhon, by simp, by simp, by simp, by simp,
          fun _ _ _ _ ↦ rfl, ?_, ?_⟩
        · intro _ _
          refine ⟨fun h ↦ h, by simp, fun hdv ↦ Or.inr ⟨hdv, fun a b h ↦ ?_⟩⟩
          cases h
          exact Or.inr (Or.inl ⟨k₁ + 1, rfl⟩)
        · intro _ _ _
          refine ⟨fun h ↦ h, fun hchk hncp _ _ h3 h3r ↦ ⟨by simp, fun _ ↦ Or.inr ?_⟩⟩
          refine ⟨hchk, hncp, rfl, fun _ ↦ ⟨k₀, k₁ + 1, rfl⟩, ?_⟩
          intro hEq
          obtain ⟨_, _, hrep⟩ := h3r hEq
          cases hrep
      · exact False.elim (hnot ((Label.inSyncSet_obs _ _).mpr (ask_mem_localSyncSet _ .b0)))
      · exact False.elim (hnot ((Label.inSyncSet_obs _ _).mpr (ask_mem_localSyncSet _ .b1)))
      · exact False.elim (hnot ((Label.inSyncSet_obs _ _).mpr (selfVerify_mem_localSyncSet _)))
    | replying k k₀ k₁ =>
      rw [hc, CtrState.toProc] at hC
      obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp hC
      refine ⟨⟨st.beh, .idle k₀ k₁⟩, rfl, hhon, by simp, by simp, by simp, by simp,
        fun _ _ _ _ ↦ rfl, ?_, ?_⟩
      · intro _ _
        exact ⟨fun h ↦ h, by simp, fun hdv ↦ Or.inr ⟨hdv, fun _ _ h ↦ by cases h⟩⟩
      · intro _ _ _
        refine ⟨fun h ↦ h, fun hchk hncp _ hkN h3 h3r ↦ ⟨by simp, fun _ ↦ ?_⟩⟩
        have hbeh_cases : st.beh = .third .honest .sZero ∨ st.beh = .thirdReply .honest .sZero := by
          cases hb : st.beh with
          | third m step =>
            cases m <;> cases step <;>
              simp [hb, BehState.isHonestRole, BehState.inZeroCommitCheck] at hhon hchk ⊢
          | thirdReply m step =>
            cases m <;> cases step <;>
              simp [hb, BehState.isHonestRole, BehState.inZeroCommitCheck] at hhon hchk ⊢
          | commitProposed m =>
            cases m <;> simp [hb, BehState.isHonestRole] at hhon hncp
          | _ => simp [hb, BehState.inZeroCommitCheck] at hchk
        rcases hbeh_cases with hEq3 | hEq3r
        · obtain ⟨_, _, hidle⟩ := h3 hEq3
          cases hidle
        · obtain ⟨a, b, hrep⟩ := h3r hEq3r
          cases hrep
          exact False.elim (hnot ((Label.inSyncSet_obs _ _).mpr
            (reply_mem_localSyncSet_iff.mpr hkN)))
  | @parSync _ _ _ _ _ a ha hB hC =>
    -- Synchronized action in `localSyncSet`: `selfVerify`, `ask b`, or `reply k`
    cases hb : st.beh with
    | second m step bit =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      rw [hb, BehState.toProc, Proc.const_tr_iff] at hB
      obtain ⟨hobs, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
      obtain rfl : a = .selfVerify := Label.obs.inj hobs
      obtain ⟨c', rfl, _, _, _, _, _, _, _, _, hreset, _, _⟩ := ctrState_tr_closed cfg id hC
      have hc' : c' = .idle 0 0 := hreset rfl
      subst hc'
      refine ⟨⟨.secondChoice .honest step bit, .idle 0 0⟩, rfl, rfl, by simp, by simp, by simp,
        by simp, by cases step <;> simp [BehState.phase], ?_, ?_⟩
      · intro _ _
        exact ⟨by simp [BehState.inSecondSync], by simp, fun _ ↦ Or.inl rfl⟩
      · intro _ _ _
        exact ⟨fun _ ↦ by cases step <;> simp [BehState.inZeroCommitCheck],
          by cases step <;> simp [BehState.inZeroCommitCheck]⟩
    | third m step =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      cases step with
      | sZero =>
        rw [hb, BehState.toProc, Proc.const_tr_iff] at hB
        obtain ⟨hobs, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
        obtain rfl : a = .ask .b0 := Label.obs.inj hobs
        cases hc : st.ctr with
        | idle k₀ k₁ =>
          rw [hc, CtrState.toProc, counter_tr_iff] at hC
          rcases hC with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
              ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · cases h
          · cases h
          · refine ⟨⟨.thirdReply .honest .sZero, .replying k₀ k₀ k₁⟩, rfl, rfl, by simp, by simp,
              by simp, by simp, by simp [BehState.phase], by simp [BehState.phase], ?_⟩
            intro _ _ _
            refine ⟨by simp [BehState.inZeroCommitCheck],
              fun _ _ _ _ _ _ ↦ ⟨by simp, fun _ ↦ Or.inr ?_⟩⟩
            exact ⟨rfl, by simp, rfl, by simp, fun _ ↦ ⟨k₀, k₁, rfl⟩⟩
          · cases h
          · cases h
        | replying k k₀ k₁ =>
          rw [hc, CtrState.toProc] at hC
          obtain ⟨h, _⟩ := Proc.actPrefix_tr_iff.mp hC
          cases h
      | sOne =>
        rw [hb, BehState.toProc, Proc.const_tr_iff] at hB
        obtain ⟨hobs, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
        obtain rfl : a = .ask .b1 := Label.obs.inj hobs
        obtain ⟨c', rfl, _, _, _, _, _, _, _, _, _, _, _⟩ := ctrState_tr_closed cfg id hC
        exact ⟨⟨.thirdReply .honest .sOne, c'⟩, rfl, rfl, by simp, by simp, by simp, by simp,
          by simp [BehState.phase], by simp [BehState.phase], by simp [BehState.phase]⟩
    | thirdReply m step =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      cases step with
      | sZero =>
        rw [hb, BehState.toProc, replySum_tr_iff] at hB
        obtain ⟨k, hkN, hobs, rfl⟩ := hB
        obtain rfl : a = .reply k := Label.obs.inj hobs
        cases hc : st.ctr with
        | idle k₀ k₁ =>
          rw [hc, CtrState.toProc, counter_tr_iff] at hC
          rcases hC with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
              ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        | replying kr k₀ k₁ =>
          rw [hc, CtrState.toProc] at hC
          obtain ⟨hobsC, rfl⟩ := Proc.actPrefix_tr_iff.mp hC
          obtain rfl : k = kr := AlgAct.reply.inj (Label.obs.inj hobsC)
          split_ifs with hge
          · refine ⟨⟨.commitProposed .honest, .idle k₀ k₁⟩, rfl, rfl, by simp, by simp, by simp,
              by simp, by simp [BehState.phase], by simp [BehState.phase], ?_⟩
            intro _ _ _
            refine ⟨by simp [BehState.inZeroCommitCheck], ?_⟩
            intro _ _ hklt _ _ h3r
            obtain ⟨a', b', hrep⟩ := h3r rfl
            cases hrep
            simp only [CtrState.k0] at hklt
            omega
          · refine ⟨⟨.fourth .honest .sZero, .idle k₀ k₁⟩, rfl, rfl, by simp, by simp, by simp,
              by simp, by simp [BehState.phase], by simp [BehState.phase], ?_⟩
            intro _ _ _
            exact ⟨by simp [BehState.inZeroCommitCheck],
              fun _ _ _ _ _ _ ↦ ⟨by simp, fun _ ↦ Or.inl rfl⟩⟩
      | sOne =>
        rw [hb, BehState.toProc, replySum_tr_iff] at hB
        obtain ⟨k, _, hobs, rfl⟩ := hB
        obtain rfl : a = .reply k := Label.obs.inj hobs
        obtain ⟨c', rfl, _, _, _, _, _, _, _, _, _, _, _⟩ := ctrState_tr_closed cfg id hC
        split_ifs
        · exact ⟨⟨.commitEmpty .honest, c'⟩, rfl, rfl, by simp, by simp, by simp, by simp,
            by simp [BehState.phase], by simp [BehState.phase], by simp [BehState.phase]⟩
        · exact ⟨⟨.fourth .honest .sOne, c'⟩, rfl, rfl, by simp, by simp, by simp, by simp,
            by simp [BehState.phase], by simp [BehState.phase], by simp [BehState.phase]⟩
    | fourthAsk m step =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      obtain ⟨c', rfl, _, _, _, _, _, _, _, _, _, _, _⟩ := ctrState_tr_closed cfg id hC
      cases step with
      | sZero =>
        rw [hb, BehState.toProc] at hB
        obtain ⟨hobs, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
        obtain rfl : a = .ask .b1 := Label.obs.inj hobs
        exact ⟨⟨.fourthReply .honest .sZero, c'⟩, rfl, rfl, by simp, by simp, by simp, by simp,
          by simp [BehState.phase], by simp [BehState.phase],
          fun _ _ _ ↦ ⟨by simp [BehState.inZeroCommitCheck], by simp [BehState.inZeroCommitCheck]⟩⟩
      | sOne =>
        rw [hb, BehState.toProc] at hB
        obtain ⟨hobs, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
        obtain rfl : a = .ask .b0 := Label.obs.inj hobs
        exact ⟨⟨.fourthReply .honest .sOne, c'⟩, rfl, rfl, by simp, by simp, by simp, by simp,
          by simp [BehState.phase], by simp [BehState.phase], by simp [BehState.phase]⟩
      | sTwo =>
        rw [hb, BehState.toProc] at hB
        obtain ⟨hobs, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
        obtain rfl : a = .ask .b0 := Label.obs.inj hobs
        exact ⟨⟨.fourthReply .honest .sTwo, c'⟩, rfl, rfl, by simp, by simp, by simp, by simp,
          by simp [BehState.phase],
          fun _ _ ↦ ⟨by simp [BehState.inSecondSync], by simp, by simp [BehState.didSelfVerify]⟩,
          by simp [BehState.phase]⟩
    | fourthReply m step =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      obtain ⟨c', rfl, _, _, _, _, _, _, _, _, _, _, _⟩ := ctrState_tr_closed cfg id hC
      cases step with
      | sZero =>
        rw [hb, BehState.toProc, fourthReplyProc, replySum_tr_iff] at hB
        obtain ⟨k, _, hobs, rfl⟩ := hB
        obtain rfl : a = .reply k := Label.obs.inj hobs
        split_ifs
        · exact ⟨⟨.second .honest .sZero .b1, c'⟩, rfl, rfl, by simp, by simp, by simp, by simp,
            by simp [BehState.phase], by simp [BehState.phase], fun _ _ _ ↦
              ⟨by simp [BehState.inZeroCommitCheck], by simp [BehState.inZeroCommitCheck]⟩⟩
        · exact ⟨⟨.second .honest .sZero .b0, c'⟩, rfl, rfl, by simp, by simp, by simp, by simp,
            by simp [BehState.phase], by simp [BehState.phase], fun _ _ _ ↦
              ⟨by simp [BehState.inZeroCommitCheck], by simp [BehState.inZeroCommitCheck]⟩⟩
      | sOne =>
        rw [hb, BehState.toProc, fourthReplyProc, replySum_tr_iff] at hB
        obtain ⟨k, _, hobs, rfl⟩ := hB
        obtain rfl : a = .reply k := Label.obs.inj hobs
        split_ifs
        · exact ⟨⟨.second .honest .sOne .b0, c'⟩, rfl, rfl, by simp, by simp, by simp, by simp,
            by simp [BehState.phase], by simp [BehState.phase], by simp [BehState.phase]⟩
        · exact ⟨⟨.second .honest .sOne .b1, c'⟩, rfl, rfl, by simp, by simp, by simp, by simp,
            by simp [BehState.phase], by simp [BehState.phase], by simp [BehState.phase]⟩
      | sTwo =>
        rw [hb, BehState.toProc, fourthReplyProc, replySum_tr_iff] at hB
        obtain ⟨k, _, hobs, rfl⟩ := hB
        obtain rfl : a = .reply k := Label.obs.inj hobs
        split_ifs
        · exact ⟨⟨.second .honest .sInit .b0, c'⟩, rfl, rfl, by simp, by simp, by simp, by simp,
            by simp [BehState.phase],
            fun _ _ ↦ ⟨by simp [BehState.inSecondSync], by simp, by simp [BehState.didSelfVerify]⟩,
            by simp [BehState.phase]⟩
        · exact ⟨⟨.fourthTwoAsk1 .honest, c'⟩, rfl, rfl, by simp, by simp, by simp, by simp,
            by simp [BehState.phase],
            fun _ _ ↦ ⟨by simp [BehState.inSecondSync], by simp, by simp [BehState.didSelfVerify]⟩,
            by simp [BehState.phase]⟩
    | fourthTwoAsk1 m =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      obtain ⟨c', rfl, _, _, _, _, _, _, _, _, _, _, _⟩ := ctrState_tr_closed cfg id hC
      rw [hb, BehState.toProc] at hB
      obtain ⟨hobs, rfl⟩ := Proc.actPrefix_tr_iff.mp hB
      obtain rfl : a = .ask .b1 := Label.obs.inj hobs
      exact ⟨⟨.fourthTwoReply1 .honest, c'⟩, rfl, rfl, by simp, by simp, by simp, by simp,
        by simp [BehState.phase],
        fun _ _ ↦ ⟨by simp [BehState.inSecondSync], by simp, by simp [BehState.didSelfVerify]⟩,
        by simp [BehState.phase]⟩
    | fourthTwoReply1 m =>
      have hm : m = .honest := by cases m <;> simp [hb, BehState.isHonestRole] at hhon ⊢
      subst hm
      obtain ⟨c', rfl, _, _, _, _, _, _, _, _, _, _, _⟩ := ctrState_tr_closed cfg id hC
      rw [hb, BehState.toProc, fourthTwoReply1Proc, replySum_tr_iff] at hB
      obtain ⟨k, _, hobs, rfl⟩ := hB
      obtain rfl : a = .reply k := Label.obs.inj hobs
      split_ifs
      · exact ⟨⟨.second .honest .sInit .b1, c'⟩, rfl, rfl, by simp, by simp, by simp, by simp,
          by simp [BehState.phase],
          fun _ _ ↦ ⟨by simp [BehState.inSecondSync], by simp, by simp [BehState.didSelfVerify]⟩,
          by simp [BehState.phase]⟩
      · exact ⟨⟨.prime .honest, c'⟩, rfl, rfl, by simp, by simp, by simp, by simp,
          by simp [BehState.phase],
          fun _ _ ↦ ⟨by simp [BehState.inSecondSync], by simp, by simp [BehState.didSelfVerify]⟩,
          by simp [BehState.phase]⟩
    | start isMal =>
      cases isMal
      · rw [hb, BehState.toProc, Proc.const_tr_iff] at hB
        obtain ⟨hobs, _⟩ := Proc.actPrefix_tr_iff.mp hB
        have := Label.obs.inj hobs; subst this
        exact False.elim (receiveBlockProposal_not_mem_localSyncSet _ ha)
      · simp [hb, BehState.isHonestRole] at hhon
    | malDecide => simp [hb, BehState.isHonestRole] at hhon
    | prime m =>
      rw [hb, BehState.toProc, Proc.const_tr_iff] at hB
      obtain ⟨hobs, _⟩ := Proc.actPrefix_tr_iff.mp hB
      have := Label.obs.inj hobs; subst this
      exact False.elim (computeBit_not_mem_localSyncSet _ ha)
    | primeChoice m =>
      rw [hb, BehState.toProc, Proc.probChoice_tr_iff] at hB
      rcases hB with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    | secondChoice m step bit =>
      rw [hb, BehState.toProc, Proc.probChoice_tr_iff] at hB
      rcases hB with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    | secondProp m step bit =>
      rw [hb, BehState.toProc] at hB
      obtain ⟨hobs, _⟩ := Proc.actPrefix_tr_iff.mp hB
      have := Label.obs.inj hobs; subst this
      exact False.elim (propagate_not_mem_localSyncSet _ _ _ ha)
    | secondSync m step =>
      rw [hb, BehState.toProc] at hB
      obtain ⟨hobs, _⟩ := Proc.actPrefix_tr_iff.mp hB
      have := Label.obs.inj hobs; subst this
      exact False.elim (sync_not_mem_localSyncSet _ ha)
    | commitProposed m =>
      rw [hb, BehState.toProc] at hB
      obtain ⟨hobs, _⟩ := Proc.actPrefix_tr_iff.mp hB
      have := Label.obs.inj hobs; subst this
      exact False.elim (commitProposedBlock_not_mem_localSyncSet _ ha)
    | commitEmpty m =>
      rw [hb, BehState.toProc] at hB
      obtain ⟨hobs, _⟩ := Proc.actPrefix_tr_iff.mp hB
      have := Label.obs.inj hobs; subst this
      exact False.elim (commitEmptyBlock_not_mem_localSyncSet _ ha)
    | fourth m step =>
      cases step <;>
      · rw [hb, BehState.toProc, Proc.const_tr_iff] at hB
        obtain ⟨hobs, _⟩ := Proc.actPrefix_tr_iff.mp hB
        have := Label.obs.inj hobs; subst this
        exact False.elim (adjustBit_not_mem_localSyncSet _ ha)

end GlobalPhaseInvariant

end Papers.arxiv_2508_19452
