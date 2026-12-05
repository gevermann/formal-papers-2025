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

public import Papers.arxiv_2508_19452.Noninterference

import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum

/-!
# Algorand BBA* Process-Algebraic & LNT Model (`sec:background`, `sec:model_algorand`, `sec:lnt`)

Formalization of the Graded Consensus initial bit rule (`sec:gc`), Binary Byzantine Agreement
(`BBA*`) cyclic step types (`sec:bba`), model parameters (`sec:model_parameters`), and the full
honest (`Algorand`, `sec:model_honest`) and malicious (`MAlgorand`, `sec:model_malicious`,
`sec:lnt`, `sec:lnt_mal`) process-algebraic models of `arXiv:2508.19452`.

## Main definitions

- `Grade`, `Bit`, `initialBit`: Graded Consensus grade-to-bit assignment (`main.tex:1110-1116`).
- `BBAStepType`, `stepTypeOf`: cyclic three-step BBA* schedule (`main.tex:1136-1166`).
- `committeeProb`, `honestLeaderProb`, `voteThresholdRat`, `AlgorandParams`: protocol parameters
  and the paper's `n = 4, c = 3, V = 2, p_v = 0.75, h = 0.8, p_h = 0.7424` instantiations
  (`main.tex:1622-1665`).
- `AlgAct`, `globalSyncSet`, `fullSyncSet`, `localSyncSet`, `boycottSet`: action alphabet and
  synchronization interfaces (`main.tex:1448-1461, 1563-1575`).
- `AlgConst`, `algDefs`, `algLTS`, `nodeProc`, `mnodeProc`, `algorandProc`, `malgorandProc`,
  `malgorandSec34Proc`: exact recursive equations for honest and malicious nodes and counters
  (`main.tex:1444-1590, 1763-2114`).

## Main results

- `initialBit_eq_b0_iff`: GC assigns initial bit `0` iff grade is `2`.
- `stepTypeOf_add_three`: 3-step periodicity of BBA* step types.
- `committeeProb_paper`, `honestLeaderProb_paper`, `voteThresholdRat_paper`: exact rational
  verification of `p_v = 0.75`, `p_h = 0.7424`, and `t_H = 2`.
- Exact transition characterizations for `replySum`, `propSum`, and `counter`.
-/

public section

namespace Papers.arxiv_2508_19452

section Background

/-- Outcome grade `g_i ∈ {0, 1, 2}` from Graded Consensus (`sec:gc`, `main.tex:1088-1105`). -/
inductive Grade where
  /-- Grade `0`: inconsistent or insufficient votes. -/
  | grade0 : Grade
  /-- Grade `1`: majority support below threshold `t_H`. -/
  | grade1 : Grade
  /-- Grade `2`: qualified majority exceeding threshold `t_H`. -/
  | grade2 : Grade
  deriving DecidableEq

/-- Binary agreement vote bit (`0` = proposed block `B^r`, `1` = empty block). -/
inductive Bit where
  /-- Bit `0`: support for the candidate proposed block `B^r`. -/
  | b0 : Bit
  /-- Bit `1`: fallback support for the empty block. -/
  | b1 : Bit
  deriving DecidableEq

/-- Initial BBA* bit assigned by Graded Consensus (`main.tex:1110-1116`):
`b_i = 0` if `g_i = 2`, and `b_i = 1` otherwise. -/
def initialBit : Grade → Bit
  | .grade2 => .b0
  | .grade1 => .b1
  | .grade0 => .b1

@[simp]
theorem initialBit_grade2 : initialBit .grade2 = .b0 := by rfl

@[simp]
theorem initialBit_grade1 : initialBit .grade1 = .b1 := by rfl

@[simp]
theorem initialBit_grade0 : initialBit .grade0 = .b1 := by rfl

/-- Graded Consensus sets the initial bit to `0` if and only if the grade is `2`. -/
theorem initialBit_eq_b0_iff (g : Grade) : initialBit g = .b0 ↔ g = .grade2 := by
  cases g <;> simp

/-- The three cyclic BBA* step types (`sec:bba`, `main.tex:1136-1166`). -/
inductive BBAStepType where
  /-- `Coin-Fixed-To-0`: steps `s` with `s - 2 ≡ 0 (mod 3)`. -/
  | coinFixed0 : BBAStepType
  /-- `Coin-Fixed-To-1`: steps `s` with `s - 2 ≡ 1 (mod 3)`. -/
  | coinFixed1 : BBAStepType
  /-- `Coin-Genuinely-Flipped`: steps `s` with `s - 2 ≡ 2 (mod 3)`. -/
  | coinGenuinelyFlipped : BBAStepType
  deriving DecidableEq

/-- Step type of BBA* step `s ≥ 2` according to `s - 2 mod 3` (`main.tex:1152, 1158, 1164`). -/
def stepTypeOf (s : ℕ) : BBAStepType :=
  match (s - 2) % 3 with
  | 0 => .coinFixed0
  | 1 => .coinFixed1
  | _ => .coinGenuinelyFlipped

/-- BBA* step types repeat with period `3` for all steps `s ≥ 2`. -/
theorem stepTypeOf_add_three {s : ℕ} (hs : 2 ≤ s) : stepTypeOf (s + 3) = stepTypeOf s := by
  unfold stepTypeOf
  have hsub : s + 3 - 2 = (s - 2) + 3 := by omega
  rw [hsub, Nat.add_mod_right]

/-- Step `s` has type `Coin-Fixed-To-0` iff `(s - 2) % 3 = 0`. -/
theorem stepTypeOf_eq_coinFixed0_iff (s : ℕ) :
    stepTypeOf s = .coinFixed0 ↔ (s - 2) % 3 = 0 := by
  unfold stepTypeOf
  have hlt : (s - 2) % 3 < 3 := Nat.mod_lt _ (by decide)
  rcases h : (s - 2) % 3 with _ | _ | _ | k
  · simp
  · simp
  · simp
  · omega

/-- Step `s` has type `Coin-Fixed-To-1` iff `(s - 2) % 3 = 1`. -/
theorem stepTypeOf_eq_coinFixed1_iff (s : ℕ) :
    stepTypeOf s = .coinFixed1 ↔ (s - 2) % 3 = 1 := by
  unfold stepTypeOf
  have hlt : (s - 2) % 3 < 3 := Nat.mod_lt _ (by decide)
  rcases h : (s - 2) % 3 with _ | _ | _ | k
  · simp
  · simp
  · simp
  · omega

/-- Step `s` has type `Coin-Genuinely-Flipped` iff `(s - 2) % 3 = 2`. -/
theorem stepTypeOf_eq_coinGenuinelyFlipped_iff (s : ℕ) :
    stepTypeOf s = .coinGenuinelyFlipped ↔ (s - 2) % 3 = 2 := by
  unfold stepTypeOf
  have hlt : (s - 2) % 3 < 3 := Nat.mod_lt _ (by decide)
  rcases h : (s - 2) % 3 with _ | _ | _ | k
  · simp
  · simp
  · simp
  · omega

end Background

section Parameters

/-- Committee selection probability `p_v = c / n` (`sec:model_parameters`, `main.tex:1639-1641`). -/
def committeeProb (c n : ℕ) : ℚ := (c : ℚ) / (n : ℚ)

/-- Honest leader probability `p_h = h^2 (1 + h - h^2)` from [CM19] (`main.tex:1652-1654`). -/
def honestLeaderProb (h : ℚ) : ℚ := h ^ 2 * (1 + h - h ^ 2)

/-- Vote commitment threshold `t_H = (2 / 3) * c` (`main.tex:1469`). -/
def voteThresholdRat (c : ℕ) : ℚ := (2 / 3 : ℚ) * (c : ℚ)

/-- Exact verification of `p_v = 3 / 4 = 0.75` for `c = 3, n = 4` (`main.tex:1640`). -/
theorem committeeProb_paper : committeeProb 3 4 = 3 / 4 := by
  unfold committeeProb
  norm_num

/-- Exact verification of `p_h = 0.8^2 * (1 + 0.8 - 0.8^2) = 0.7424 = 464 / 625`
(`main.tex:1653`). -/
theorem honestLeaderProb_paper : honestLeaderProb (4 / 5) = 464 / 625 := by
  unfold honestLeaderProb
  norm_num

/-- Exact verification of `t_H = (2 / 3) * 3 = 2` (`main.tex:1469, 1681, 1744-1746`). -/
theorem voteThresholdRat_paper : voteThresholdRat 3 = 2 := by
  unfold voteThresholdRat
  norm_num

/-- Parameter bundle for an instance of the synchronous Algorand BBA* process-algebraic model. -/
@[ext]
structure AlgorandParams where
  /-- Number of honest stake-unit processes (`1 .. nHon`). -/
  nHon : ℕ
  /-- Number of malicious stake-unit processes (`nHon + 1 .. nHon + nMal`). -/
  nMal : ℕ
  /-- Qualified majority vote threshold `V = t_H`. -/
  voteThreshold : ℕ
  /-- Probability `p_0` of selecting initial bit `0`. -/
  pInitZero : UnitProb
  /-- Probability `p_in` of committee membership in each step. -/
  pCommitteeIn : UnitProb
  deriving DecidableEq

/-- Total population size `N = n + m`. -/
@[expose]
def AlgorandParams.totalNodes (cfg : AlgorandParams) : ℕ := cfg.nHon + cfg.nMal

/-- Total population size equals `nHon + nMal`. -/
theorem AlgorandParams.totalNodes_eq_add (cfg : AlgorandParams) :
    cfg.totalNodes = cfg.nHon + cfg.nMal := rfl

/-- Paper initial-bit probability `p_0 = 0.7424 = 464 / 625` (`main.tex:1653, 1807`). -/
def paperP0 : UnitProb where
  val := 464 / 625
  pos := by norm_num
  lt_one := by norm_num

/-- Paper committee-selection probability `p_in = 0.75 = 3 / 4` (`main.tex:1640, 1840`). -/
def paperPin : UnitProb where
  val := 3 / 4
  pos := by norm_num
  lt_one := by norm_num

/-- Paper parameter configuration with `4` honest nodes and `0` malicious nodes (`V = 2`). -/
def paperHonestParams : AlgorandParams where
  nHon := 4
  nMal := 0
  voteThreshold := 2
  pInitZero := paperP0
  pCommitteeIn := paperPin

/-- Paper parameter configuration with `3` honest nodes and `1` malicious node (`V = 2`). -/
def paperOneMaliciousParams : AlgorandParams where
  nHon := 3
  nMal := 1
  voteThreshold := 2
  pInitZero := paperP0
  pCommitteeIn := paperPin

/-- Paper parameter configuration with `2` honest nodes and `2` malicious nodes (`V = 2`). -/
def paperTwoMaliciousParams : AlgorandParams where
  nHon := 2
  nMal := 2
  voteThreshold := 2
  pInitZero := paperP0
  pCommitteeIn := paperPin

@[simp]
theorem paperP0_val : paperP0.val = 464 / 625 := by rfl

@[simp]
theorem paperPin_val : paperPin.val = 3 / 4 := by rfl

@[simp]
theorem paperHonestParams_nHon : paperHonestParams.nHon = 4 := by rfl

@[simp]
theorem paperHonestParams_nMal : paperHonestParams.nMal = 0 := by rfl

@[simp]
theorem paperHonestParams_voteThreshold : paperHonestParams.voteThreshold = 2 := by rfl

@[simp]
theorem paperHonestParams_pInitZero : paperHonestParams.pInitZero = paperP0 := by rfl

@[simp]
theorem paperHonestParams_pCommitteeIn : paperHonestParams.pCommitteeIn = paperPin := by rfl

@[simp]
theorem paperOneMaliciousParams_nHon : paperOneMaliciousParams.nHon = 3 := by rfl

@[simp]
theorem paperOneMaliciousParams_nMal : paperOneMaliciousParams.nMal = 1 := by rfl

@[simp]
theorem paperOneMaliciousParams_voteThreshold : paperOneMaliciousParams.voteThreshold = 2 := by rfl

@[simp]
theorem paperOneMaliciousParams_pInitZero : paperOneMaliciousParams.pInitZero = paperP0 := by rfl

@[simp]
theorem paperOneMaliciousParams_pCommitteeIn :
    paperOneMaliciousParams.pCommitteeIn = paperPin := by rfl

@[simp]
theorem paperTwoMaliciousParams_nHon : paperTwoMaliciousParams.nHon = 2 := by rfl

@[simp]
theorem paperTwoMaliciousParams_nMal : paperTwoMaliciousParams.nMal = 2 := by rfl

@[simp]
theorem paperTwoMaliciousParams_voteThreshold : paperTwoMaliciousParams.voteThreshold = 2 := by rfl

@[simp]
theorem paperTwoMaliciousParams_pInitZero : paperTwoMaliciousParams.pInitZero = paperP0 := by rfl

@[simp]
theorem paperTwoMaliciousParams_pCommitteeIn :
    paperTwoMaliciousParams.pCommitteeIn = paperPin := by rfl

end Parameters

section ActionsAndSync

/-- Observable action labels of the Algorand BBA* process calculus (`main.tex:1418-1431,
1546-1548, 1697-1741`). -/
inductive AlgAct where
  /-- Global start of a round upon receiving a block proposal. -/
  | receiveBlockProposal : AlgAct
  /-- Local initial bit computation. -/
  | computeBit : AlgAct
  /-- Local bit adjustment after an unsuccessful commit check. -/
  | adjustBit : AlgAct
  /-- Local self-verification action resetting the node's vote counter. -/
  | selfVerify : AlgAct
  /-- Broadcast of bit `b` by node `id`. -/
  | propagate (id : ℕ) (b : Bit) : AlgAct
  /-- Local query to the node's vote counter for bit `b`. -/
  | ask (b : Bit) : AlgAct
  /-- Local counter reply carrying vote count `k`. -/
  | reply (k : ℕ) : AlgAct
  /-- Global lockstep synchronization barrier between protocol steps. -/
  | sync : AlgAct
  /-- Global commitment of the proposed block (consensus on bit `0`). -/
  | commitProposedBlock : AlgAct
  /-- Global commitment of the empty block (consensus on bit `1`). -/
  | commitEmptyBlock : AlgAct
  /-- High-level adversarial coordination action among malicious nodes. -/
  | boycott : AlgAct
  deriving DecidableEq

/-- Range-indexed synchronization set `S_{l .. l'}` (`main.tex:1448-1450, 1563-1565`). -/
def globalSyncSet (l l' : ℕ) : Set AlgAct :=
  {a | a = .receiveBlockProposal ∨ a = .sync ∨
    a = .commitProposedBlock ∨ a = .commitEmptyBlock ∨
    ∃ id b, l ≤ id ∧ id ≤ l' ∧ a = .propagate id b}

/-- Full network synchronization set `S = S_{1 .. N}` (`main.tex:1448-1450, 2102-2103`). -/
def fullSyncSet (N : ℕ) : Set AlgAct := globalSyncSet 1 N

/-- Local node-counter synchronization set `S'_N` (`main.tex:1458-1460, 1573-1575`). -/
def localSyncSet (N : ℕ) : Set AlgAct :=
  {a | (∃ b, a = .ask b) ∨ (∃ j, j ≤ N ∧ a = .reply j) ∨ a = .selfVerify}

/-- High-level action set `{boycott}` for BSNNI noninterference (`main.tex:2143-2146`). -/
def boycottSet : Set AlgAct := {.boycott}

@[simp]
theorem mem_boycottSet_iff {a : AlgAct} : a ∈ boycottSet ↔ a = .boycott :=
  Set.mem_singleton_iff

theorem receiveBlockProposal_mem_globalSyncSet (l l' : ℕ) :
    AlgAct.receiveBlockProposal ∈ globalSyncSet l l' := Or.inl rfl

theorem sync_mem_globalSyncSet (l l' : ℕ) :
    AlgAct.sync ∈ globalSyncSet l l' := Or.inr (Or.inl rfl)

theorem commitProposedBlock_mem_globalSyncSet (l l' : ℕ) :
    AlgAct.commitProposedBlock ∈ globalSyncSet l l' := Or.inr (Or.inr (Or.inl rfl))

theorem commitEmptyBlock_mem_globalSyncSet (l l' : ℕ) :
    AlgAct.commitEmptyBlock ∈ globalSyncSet l l' := Or.inr (Or.inr (Or.inr (Or.inl rfl)))

theorem mem_fullSyncSet_iff {N : ℕ} {a : AlgAct} :
    a ∈ fullSyncSet N ↔ a ∈ globalSyncSet 1 N := Iff.rfl

theorem receiveBlockProposal_mem_fullSyncSet (N : ℕ) :
    AlgAct.receiveBlockProposal ∈ fullSyncSet N :=
  receiveBlockProposal_mem_globalSyncSet 1 N

theorem sync_mem_fullSyncSet (N : ℕ) :
    AlgAct.sync ∈ fullSyncSet N :=
  sync_mem_globalSyncSet 1 N

theorem commitProposedBlock_mem_fullSyncSet (N : ℕ) :
    AlgAct.commitProposedBlock ∈ fullSyncSet N :=
  commitProposedBlock_mem_globalSyncSet 1 N

theorem commitEmptyBlock_mem_fullSyncSet (N : ℕ) :
    AlgAct.commitEmptyBlock ∈ fullSyncSet N :=
  commitEmptyBlock_mem_globalSyncSet 1 N

theorem propagate_mem_globalSyncSet_iff {l l' id : ℕ} {b : Bit} :
    AlgAct.propagate id b ∈ globalSyncSet l l' ↔ l ≤ id ∧ id ≤ l' := by
  unfold globalSyncSet
  simp only [Set.mem_ofPred_eq, reduceCtorEq, false_or, AlgAct.propagate.injEq]
  constructor
  · rintro ⟨id', b', h1, h2, rfl, rfl⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨id, b, h1, h2, rfl, rfl⟩

theorem boycott_not_mem_globalSyncSet (l l' : ℕ) :
    AlgAct.boycott ∉ globalSyncSet l l' := by
  unfold globalSyncSet
  simp only [Set.mem_ofPred_eq, reduceCtorEq, false_or, not_exists, not_and]
  intro _ _ _ _ h
  cases h

theorem computeBit_not_mem_globalSyncSet (l l' : ℕ) :
    AlgAct.computeBit ∉ globalSyncSet l l' := by
  unfold globalSyncSet
  simp only [Set.mem_ofPred_eq, reduceCtorEq, false_or, not_exists, not_and]
  intro _ _ _ _ h
  cases h

theorem adjustBit_not_mem_globalSyncSet (l l' : ℕ) :
    AlgAct.adjustBit ∉ globalSyncSet l l' := by
  unfold globalSyncSet
  simp only [Set.mem_ofPred_eq, reduceCtorEq, false_or, not_exists, not_and]
  intro _ _ _ _ h
  cases h

theorem selfVerify_not_mem_globalSyncSet (l l' : ℕ) :
    AlgAct.selfVerify ∉ globalSyncSet l l' := by
  unfold globalSyncSet
  simp only [Set.mem_ofPred_eq, reduceCtorEq, false_or, not_exists, not_and]
  intro _ _ _ _ h
  cases h

theorem ask_not_mem_globalSyncSet (l l' : ℕ) (b : Bit) :
    AlgAct.ask b ∉ globalSyncSet l l' := by
  unfold globalSyncSet
  simp only [Set.mem_ofPred_eq, reduceCtorEq, false_or, not_exists, not_and]
  intro _ _ _ _ h
  cases h

theorem reply_not_mem_globalSyncSet (l l' k : ℕ) :
    AlgAct.reply k ∉ globalSyncSet l l' := by
  unfold globalSyncSet
  simp only [Set.mem_ofPred_eq, reduceCtorEq, false_or, not_exists, not_and]
  intro _ _ _ _ h
  cases h

theorem ask_mem_localSyncSet (N : ℕ) (b : Bit) :
    AlgAct.ask b ∈ localSyncSet N := Or.inl ⟨b, rfl⟩

theorem reply_mem_localSyncSet_iff {N j : ℕ} :
    AlgAct.reply j ∈ localSyncSet N ↔ j ≤ N := by
  unfold localSyncSet
  simp only [Set.mem_ofPred_eq, reduceCtorEq, exists_false, false_or, or_false, AlgAct.reply.injEq]
  constructor
  · rintro ⟨j', hj', rfl⟩
    exact hj'
  · intro hj
    exact ⟨j, hj, rfl⟩

theorem selfVerify_mem_localSyncSet (N : ℕ) :
    AlgAct.selfVerify ∈ localSyncSet N := Or.inr (Or.inr rfl)

theorem propagate_not_mem_localSyncSet (N id : ℕ) (b : Bit) :
    AlgAct.propagate id b ∉ localSyncSet N := by
  unfold localSyncSet
  simp only [Set.mem_ofPred_eq, reduceCtorEq, exists_false, false_or, or_false, not_exists, not_and]
  intro _ _ h
  cases h

theorem receiveBlockProposal_not_mem_localSyncSet (N : ℕ) :
    AlgAct.receiveBlockProposal ∉ localSyncSet N := by
  unfold localSyncSet
  simp only [Set.mem_ofPred_eq, reduceCtorEq, exists_false, false_or, or_false, not_exists, not_and]
  intro _ _ h
  cases h

theorem sync_not_mem_localSyncSet (N : ℕ) :
    AlgAct.sync ∉ localSyncSet N := by
  unfold localSyncSet
  simp only [Set.mem_ofPred_eq, reduceCtorEq, exists_false, false_or, or_false, not_exists, not_and]
  intro _ _ h
  cases h

theorem commitProposedBlock_not_mem_localSyncSet (N : ℕ) :
    AlgAct.commitProposedBlock ∉ localSyncSet N := by
  unfold localSyncSet
  simp only [Set.mem_ofPred_eq, reduceCtorEq, exists_false, false_or, or_false, not_exists, not_and]
  intro _ _ h
  cases h

theorem commitEmptyBlock_not_mem_localSyncSet (N : ℕ) :
    AlgAct.commitEmptyBlock ∉ localSyncSet N := by
  unfold localSyncSet
  simp only [Set.mem_ofPred_eq, reduceCtorEq, exists_false, false_or, or_false, not_exists, not_and]
  intro _ _ h
  cases h

theorem computeBit_not_mem_localSyncSet (N : ℕ) :
    AlgAct.computeBit ∉ localSyncSet N := by
  unfold localSyncSet
  simp only [Set.mem_ofPred_eq, reduceCtorEq, exists_false, false_or, or_false, not_exists, not_and]
  intro _ _ h
  cases h

theorem adjustBit_not_mem_localSyncSet (N : ℕ) :
    AlgAct.adjustBit ∉ localSyncSet N := by
  unfold localSyncSet
  simp only [Set.mem_ofPred_eq, reduceCtorEq, exists_false, false_or, or_false, not_exists, not_and]
  intro _ _ h
  cases h

theorem boycott_not_mem_localSyncSet (N : ℕ) :
    AlgAct.boycott ∉ localSyncSet N := by
  unfold localSyncSet
  simp only [Set.mem_ofPred_eq, reduceCtorEq, exists_false, false_or, or_false, not_exists, not_and]
  intro _ _ h
  cases h

end ActionsAndSync

section ProcessDefinitions

/-- Behavioral mode of a node within a round (`N` = honest, `MN` = boycotting, `HN` = malicious
node acting honestly in the current round; `main.tex:1541-1590`). -/
inductive NodeMode where
  /-- Honest node (`N`). -/
  | honest : NodeMode
  /-- Boycotting malicious node (`MN`): always propagates bit `1`. -/
  | boycott : NodeMode
  /-- Malicious node that refrained from boycotting in the current round (`HN`). -/
  | malHonest : NodeMode
  deriving DecidableEq

/-- Step index for `N''` (`S_INIT`, `S_ZERO`, `S_ONE`; `main.tex:1476-1502, 1837`). -/
inductive SecondStep where
  /-- Initialization step before the first `≡ 0 (mod 3)` commit check. -/
  | sInit : SecondStep
  /-- Step after a failed `≡ 0 (mod 3)` commit check. -/
  | sZero : SecondStep
  /-- Step after a failed `≡ 1 (mod 3)` commit check. -/
  | sOne : SecondStep
  deriving DecidableEq

/-- Step index for `N'''` (`S_ZERO`, `S_ONE`; `main.tex:1480-1494, 1890`). -/
inductive ThirdStep where
  /-- `≡ 0 (mod 3)` commit check (proposed block). -/
  | sZero : ThirdStep
  /-- `≡ 1 (mod 3)` commit check (empty block). -/
  | sOne : ThirdStep
  deriving DecidableEq

/-- Step index for `N''''` (`S_ZERO`, `S_ONE`, `S_TWO`; `main.tex:1484-1508, 1929`). -/
inductive FourthStep where
  /-- `≡ 0 (mod 3)` bit adjustment. -/
  | sZero : FourthStep
  /-- `≡ 1 (mod 3)` bit adjustment. -/
  | sOne : FourthStep
  /-- `≡ 2 (mod 3)` bit adjustment (`Coin-Genuinely-Flipped`). -/
  | sTwo : FourthStep
  deriving DecidableEq

/-- Recursive process constants for Algorand BBA* nodes and counters. -/
inductive AlgConst where
  /-- Round entry `N_i` (`isMal = false`) or `MN_i` (`isMal = true`). -/
  | nodeStart (isMal : Bool) (id : ℕ) : AlgConst
  /-- Initial bit computation `N'_i`, `MN'_i`, `HN'_i`. -/
  | nodePrime (mode : NodeMode) (id : ℕ) : AlgConst
  /-- Self-verification and propagation `N''`, `MN''`, `HN''`. -/
  | nodeSecond (mode : NodeMode) (id : ℕ) (step : SecondStep) (b : Bit) : AlgConst
  /-- Commit check `N'''`, `MN'''`, `HN'''`. -/
  | nodeThird (mode : NodeMode) (id : ℕ) (step : ThirdStep) : AlgConst
  /-- Bit adjustment `N''''`, `MN''''`, `HN''''`. -/
  | nodeFourth (mode : NodeMode) (id : ℕ) (step : FourthStep) : AlgConst
  /-- Per-node vote counter `C_{id, k₀, k₁}`. -/
  | counter (id k₀ k₁ : ℕ) : AlgConst
  deriving DecidableEq

/-- The bit propagated by a node in mode `m` holding local bit `b`: boycotting nodes always
propagate `1` (`main.tex:1585-1586, 2083-2084`). -/
@[expose]
def effectiveBit (mode : NodeMode) (b : Bit) : Bit :=
  match mode with
  | .boycott => .b1
  | .honest => b
  | .malHonest => b

@[simp]
theorem effectiveBit_boycott (b : Bit) : effectiveBit .boycott b = .b1 := rfl

@[simp]
theorem effectiveBit_honest (b : Bit) : effectiveBit .honest b = b := rfl

@[simp]
theorem effectiveBit_malHonest (b : Bit) : effectiveBit .malHonest b = b := rfl

/-- The round-entry constant reached after committing a block from mode `m`
(`main.tex:1585-1589, 2085-2088`). -/
@[expose]
def restartConst (mode : NodeMode) (id : ℕ) : AlgConst :=
  match mode with
  | .honest => .nodeStart false id
  | .boycott => .nodeStart true id
  | .malHonest => .nodeStart true id

/-- The continuation process after `sync` in `N''` (`main.tex:1476-1502, 1843-1868`). -/
@[expose]
def afterSyncConst (mode : NodeMode) (id : ℕ) : SecondStep → AlgConst
  | .sInit => .nodeThird mode id .sZero
  | .sZero => .nodeThird mode id .sOne
  | .sOne => .nodeFourth mode id .sTwo

/-- Nondeterministic choice `∑_{k = 0}^{N} reply_k . f(k)` (`main.tex:1480-1507`). -/
@[expose]
def replySum (N : ℕ) (f : ℕ → Proc AlgAct AlgConst) : Proc AlgAct AlgConst :=
  Proc.bigChoice ((List.range (N + 1)).map (fun k ↦ .actPrefix (.reply k) (f k)))

/-- List of peer node identifiers `{1, ..., N} \ {id}` (`main.tex:1517-1520`). -/
@[expose]
def peerIds (N id : ℕ) : List ℕ :=
  ((List.range N).map (· + 1)).filter (· ≠ id)

/-- Nondeterministic choice `∑_{j ∈ {1..N} \ {id}} propagate_{j, b} . next`
(`main.tex:1517-1520`). -/
@[expose]
def propSum (N id : ℕ) (b : Bit) (next : Proc AlgAct AlgConst) : Proc AlgAct AlgConst :=
  Proc.bigChoice ((peerIds N id).map (fun j ↦ .actPrefix (.propagate j b) next))

/-- Behavioral process equations for all constants in `AlgConst` (`main.tex:1472-1525,
1579-1590, 1784-2088`). -/
@[expose]
def algDefs (cfg : AlgorandParams) : AlgConst → Proc AlgAct AlgConst
  | .nodeStart false id =>
      .actPrefix .receiveBlockProposal (.const (.nodePrime .honest id))
  | .nodeStart true id =>
      .actPrefix .receiveBlockProposal
        (.choice (.actPrefix .boycott (.const (.nodePrime .boycott id)))
          (.tauPrefix (.const (.nodePrime .malHonest id))))
  | .nodePrime mode id =>
      .actPrefix .computeBit
        (.probChoice cfg.pInitZero
          (.const (.nodeSecond mode id .sInit .b0))
          (.const (.nodeSecond mode id .sInit .b1)))
  | .nodeSecond mode id step b =>
      let next := Proc.const (afterSyncConst mode id step)
      .actPrefix .selfVerify
        (.probChoice cfg.pCommitteeIn
          (.actPrefix (.propagate id (effectiveBit mode b)) (.actPrefix .sync next))
          (.actPrefix .sync next))
  | .nodeThird mode id .sZero =>
      .actPrefix (.ask .b0)
        (replySum cfg.totalNodes fun k ↦
          if cfg.voteThreshold ≤ k then
            .actPrefix .commitProposedBlock (.const (restartConst mode id))
          else
            .const (.nodeFourth mode id .sZero))
  | .nodeThird mode id .sOne =>
      .actPrefix (.ask .b1)
        (replySum cfg.totalNodes fun k ↦
          if cfg.voteThreshold ≤ k then
            .actPrefix .commitEmptyBlock (.const (restartConst mode id))
          else
            .const (.nodeFourth mode id .sOne))
  | .nodeFourth mode id .sZero =>
      .actPrefix .adjustBit
        (.actPrefix (.ask .b1)
          (replySum cfg.totalNodes fun k ↦
            if cfg.voteThreshold ≤ k then
              .const (.nodeSecond mode id .sZero .b1)
            else
              .const (.nodeSecond mode id .sZero .b0)))
  | .nodeFourth mode id .sOne =>
      .actPrefix .adjustBit
        (.actPrefix (.ask .b0)
          (replySum cfg.totalNodes fun k ↦
            if cfg.voteThreshold ≤ k then
              .const (.nodeSecond mode id .sOne .b0)
            else
              .const (.nodeSecond mode id .sOne .b1)))
  | .nodeFourth mode id .sTwo =>
      .actPrefix .adjustBit
        (.actPrefix (.ask .b0)
          (replySum cfg.totalNodes fun k ↦
            if cfg.voteThreshold ≤ k then
              .const (.nodeSecond mode id .sInit .b0)
            else
              .actPrefix (.ask .b1)
                (replySum cfg.totalNodes fun k' ↦
                  if cfg.voteThreshold ≤ k' then
                    .const (.nodeSecond mode id .sInit .b1)
                  else
                    .const (.nodePrime mode id))))
  | .counter id k₀ k₁ =>
      .choice
        (propSum cfg.totalNodes id .b0 (.const (.counter id (k₀ + 1) k₁)))
        (.choice
          (propSum cfg.totalNodes id .b1 (.const (.counter id k₀ (k₁ + 1))))
          (.choice
            (.actPrefix (.ask .b0) (.actPrefix (.reply k₀) (.const (.counter id k₀ k₁))))
            (.choice
              (.actPrefix (.ask .b1) (.actPrefix (.reply k₁) (.const (.counter id k₀ k₁))))
              (.actPrefix .selfVerify (.const (.counter id 0 0))))))

/-- The canonical `Cslib.LTS` of the Algorand BBA* process-algebraic model. -/
@[expose]
def algLTS (cfg : AlgorandParams) : Cslib.LTS (Proc AlgAct AlgConst) (Label AlgAct) :=
  Proc.lts (algDefs cfg)

@[simp]
theorem algLTS_tr_iff (cfg : AlgorandParams) (P Q : Proc AlgAct AlgConst) (μ : Label AlgAct) :
    (algLTS cfg).Tr P μ Q ↔ Proc.Tr (algDefs cfg) P μ Q :=
  Proc.lts_tr_iff (algDefs cfg) P Q μ

/-- Honest node process `Node_i ≜ N_i ‖_{S'} C_{i, 0, 0}` (`main.tex:1454, 1763-1777`). -/
@[expose]
def nodeProc (cfg : AlgorandParams) (id : ℕ) : Proc AlgAct AlgConst :=
  .par (localSyncSet cfg.totalNodes) (.const (.nodeStart false id)) (.const (.counter id 0 0))

/-- Malicious node process `MNode_i ≜ MN_i ‖_{S'} C_{i, 0, 0}` (`main.tex:1569, 2042-2056`). -/
@[expose]
def mnodeProc (cfg : AlgorandParams) (id : ℕ) : Proc AlgAct AlgConst :=
  .par (localSyncSet cfg.totalNodes) (.const (.nodeStart true id)) (.const (.counter id 0 0))

/-- List of honest node processes `[Node_1, ..., Node_{nHon}]`. -/
@[expose]
def honestNodes (cfg : AlgorandParams) : List (Proc AlgAct AlgConst) :=
  ((List.range cfg.nHon).map (· + 1)).map (nodeProc cfg)

/-- List of malicious node processes `[MNode_{nHon + 1}, ..., MNode_{nHon + nMal}]`. -/
@[expose]
def maliciousNodes (cfg : AlgorandParams) : List (Proc AlgAct AlgConst) :=
  ((List.range cfg.nMal).map (· + cfg.nHon + 1)).map (mnodeProc cfg)

/-- Honest-only protocol `Algorand ≜ ‖_S_{1..n} Node_i` (`main.tex:1444, 2008-2026`). -/
@[expose]
def algorandProc (cfg : AlgorandParams) : Proc AlgAct AlgConst :=
  Proc.bigPar (fullSyncSet cfg.totalNodes) (honestNodes cfg)

/-- Full protocol `MAlgorand` with honest and malicious nodes under full broadcast synchronization
`S_{1..n+m}` and adversarial `boycott` synchronization, matching `ALGORAND.lnt` `MAIN`
(`main.tex:2095-2114`) and `Algorand` when `nMal = 0`. -/
@[expose]
def malgorandProc (cfg : AlgorandParams) : Proc AlgAct AlgConst :=
  if cfg.nMal = 0 then
    Proc.bigPar (fullSyncSet cfg.totalNodes) (honestNodes cfg)
  else if cfg.nHon = 0 then
    Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet) (maliciousNodes cfg)
  else
    .par (fullSyncSet cfg.totalNodes)
      (Proc.bigPar (fullSyncSet cfg.totalNodes) (honestNodes cfg))
      (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet) (maliciousNodes cfg))

/-- Literal nested-synchronization process term from Section 3.4 (`main.tex:1557-1559`), using
`S_{1..n}` inside the honest group and `S_{n+1..n+m} ∪ {boycott}` inside the malicious group. -/
@[expose]
def malgorandSec34Proc (cfg : AlgorandParams) : Proc AlgAct AlgConst :=
  .par (fullSyncSet cfg.totalNodes)
    (Proc.bigPar (globalSyncSet 1 cfg.nHon) (honestNodes cfg))
    (Proc.bigPar (globalSyncSet (cfg.nHon + 1) cfg.totalNodes ∪ boycottSet) (maliciousNodes cfg))

/-- Explicit mapped-list form of `honestNodes cfg`. -/
theorem honestNodes_eq_map (cfg : AlgorandParams) :
    honestNodes cfg = (List.range cfg.nHon).map fun i ↦ nodeProc cfg (i + 1) := by
  unfold honestNodes
  rw [List.map_map]
  rfl

/-- Explicit mapped-list form of `maliciousNodes cfg`. -/
theorem maliciousNodes_eq_map (cfg : AlgorandParams) :
    maliciousNodes cfg = (List.range cfg.nMal).map fun j ↦ mnodeProc cfg (j + cfg.nHon + 1) := by
  unfold maliciousNodes
  rw [List.map_map]
  rfl

/-- Structural form of `algorandProc cfg`. -/
theorem algorandProc_eq_bigPar (cfg : AlgorandParams) :
    algorandProc cfg = Proc.bigPar (fullSyncSet cfg.totalNodes) (honestNodes cfg) := rfl

/-- When `cfg.nMal = 0`, `malgorandProc cfg` coincides with `algorandProc cfg`. -/
theorem malgorandProc_eq_algorand (cfg : AlgorandParams) (hm0 : cfg.nMal = 0) :
    malgorandProc cfg = algorandProc cfg := by
  unfold malgorandProc algorandProc
  simp [hm0]

/-- When `cfg.nHon = 0` and `cfg.nMal ≠ 0`, `malgorandProc cfg` reduces to the malicious group. -/
theorem malgorandProc_eq_malicious (cfg : AlgorandParams) (hn0 : cfg.nHon = 0)
    (hm0 : cfg.nMal ≠ 0) :
    malgorandProc cfg =
      Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet) (maliciousNodes cfg) := by
  unfold malgorandProc
  simp [hn0, hm0]

/-- When both `cfg.nHon ≠ 0` and `cfg.nMal ≠ 0`, `malgorandProc cfg` is the parallel composition of
the honest and malicious groups under `fullSyncSet cfg.totalNodes`. -/
theorem malgorandProc_eq_par (cfg : AlgorandParams) (hn0 : cfg.nHon ≠ 0) (hm0 : cfg.nMal ≠ 0) :
    malgorandProc cfg =
      .par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes) (honestNodes cfg))
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet) (maliciousNodes cfg)) := by
  unfold malgorandProc
  simp [hn0, hm0]

/-- Structural form of `malgorandSec34Proc cfg`. -/
theorem malgorandSec34Proc_eq_par (cfg : AlgorandParams) :
    malgorandSec34Proc cfg =
      .par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (globalSyncSet 1 cfg.nHon) (honestNodes cfg))
        (Proc.bigPar (globalSyncSet (cfg.nHon + 1) cfg.totalNodes ∪ boycottSet)
          (maliciousNodes cfg)) := rfl

end ProcessDefinitions

section HelperLemmas

/-- Membership characterization for `peerIds N id`. -/
theorem mem_peerIds_iff {N id j : ℕ} :
    j ∈ peerIds N id ↔ 1 ≤ j ∧ j ≤ N ∧ j ≠ id := by
  unfold peerIds
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq, ne_eq]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hne⟩
    exact ⟨by omega, by omega, hne⟩
  · rintro ⟨h1, h2, hne⟩
    exact ⟨⟨j - 1, by omega, by omega⟩, hne⟩

/-- Transition inversion for `replySum N f`. -/
theorem replySum_tr_iff {defs : AlgConst → Proc AlgAct AlgConst} {N : ℕ}
    {f : ℕ → Proc AlgAct AlgConst} {μ : Label AlgAct} {Q : Proc AlgAct AlgConst} :
    Proc.Tr defs (replySum N f) μ Q ↔ ∃ k ≤ N, μ = .obs (.reply k) ∧ Q = f k := by
  unfold replySum
  rw [Proc.bigChoice_tr_iff]
  constructor
  · rintro ⟨p, hp, htr⟩
    rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
    obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
    exact ⟨k, Nat.lt_succ_iff.mp (List.mem_range.mp hk), rfl, rfl⟩
  · rintro ⟨k, hk, rfl, rfl⟩
    refine ⟨.actPrefix (.reply k) (f k), ?_, Proc.actPrefix_tr_iff.mpr ⟨rfl, rfl⟩⟩
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩

/-- Transition inversion for `propSum N id b next`. -/
theorem propSum_tr_iff {defs : AlgConst → Proc AlgAct AlgConst} {N id : ℕ} {b : Bit}
    {next Q : Proc AlgAct AlgConst} {μ : Label AlgAct} :
    Proc.Tr defs (propSum N id b next) μ Q ↔
      ∃ j, 1 ≤ j ∧ j ≤ N ∧ j ≠ id ∧ μ = .obs (.propagate j b) ∧ Q = next := by
  unfold propSum
  rw [Proc.bigChoice_tr_iff]
  constructor
  · rintro ⟨p, hp, htr⟩
    rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
    obtain ⟨rfl, rfl⟩ := Proc.actPrefix_tr_iff.mp htr
    obtain ⟨h1, h2, hne⟩ := mem_peerIds_iff.mp hj
    exact ⟨j, h1, h2, hne, rfl, rfl⟩
  · rintro ⟨j, h1, h2, hne, rfl, rfl⟩
    refine ⟨.actPrefix (.propagate j b) _, ?_, Proc.actPrefix_tr_iff.mpr ⟨rfl, rfl⟩⟩
    exact List.mem_map.mpr ⟨j, mem_peerIds_iff.mpr ⟨h1, h2, hne⟩, rfl⟩

/-- Exact transition inversion for counter process `C_{id, k₀, k₁}`. -/
theorem counter_tr_iff (cfg : AlgorandParams) {id k₀ k₁ : ℕ}
    {μ : Label AlgAct} {Q : Proc AlgAct AlgConst} :
    Proc.Tr (algDefs cfg) (.const (.counter id k₀ k₁)) μ Q ↔
      (∃ j, 1 ≤ j ∧ j ≤ cfg.totalNodes ∧ j ≠ id ∧
        μ = .obs (.propagate j .b0) ∧ Q = .const (.counter id (k₀ + 1) k₁)) ∨
      (∃ j, 1 ≤ j ∧ j ≤ cfg.totalNodes ∧ j ≠ id ∧
        μ = .obs (.propagate j .b1) ∧ Q = .const (.counter id k₀ (k₁ + 1))) ∨
      (μ = .obs (.ask .b0) ∧ Q = .actPrefix (.reply k₀) (.const (.counter id k₀ k₁))) ∨
      (μ = .obs (.ask .b1) ∧ Q = .actPrefix (.reply k₁) (.const (.counter id k₀ k₁))) ∨
      (μ = .obs .selfVerify ∧ Q = .const (.counter id 0 0)) := by
  rw [Proc.const_tr_iff]
  simp only [algDefs, Proc.choice_tr_iff, propSum_tr_iff, Proc.actPrefix_tr_iff]

/-- Length of `honestNodes cfg`. -/
@[simp]
theorem honestNodes_length (cfg : AlgorandParams) : (honestNodes cfg).length = cfg.nHon := by
  simp only [honestNodes, List.length_map, List.length_range]

/-- Length of `maliciousNodes cfg`. -/
@[simp]
theorem maliciousNodes_length (cfg : AlgorandParams) : (maliciousNodes cfg).length = cfg.nMal := by
  simp only [maliciousNodes, List.length_map, List.length_range]

/-- Indexing into `honestNodes cfg`. -/
theorem honestNodes_getElem (cfg : AlgorandParams) (i : ℕ) (hi : i < (honestNodes cfg).length) :
    (honestNodes cfg)[i] = nodeProc cfg (i + 1) := by
  simp only [honestNodes, List.getElem_map, List.getElem_range]

/-- Indexing into `maliciousNodes cfg`. -/
theorem maliciousNodes_getElem (cfg : AlgorandParams) (i : ℕ)
    (hi : i < (maliciousNodes cfg).length) :
    (maliciousNodes cfg)[i] = mnodeProc cfg (i + cfg.nHon + 1) := by
  simp only [maliciousNodes, List.getElem_map, List.getElem_range]

end HelperLemmas

end Papers.arxiv_2508_19452
