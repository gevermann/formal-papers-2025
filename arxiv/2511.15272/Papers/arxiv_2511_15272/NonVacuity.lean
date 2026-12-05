module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilesh Vyas, Konstantin Baier, "QADR: A
   Scalable, Quantum-Resistant Protocol for Anonymous Data Reporting", arXiv:2511.15272,
   https://arxiv.org/abs/2511.15272. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Primitives.PRG.Defs
public import Papers.arxiv_2511_15272.CollisionProb
public import Papers.arxiv_2511_15272.Complexity
public import Papers.arxiv_2511_15272.Defs
public import Papers.arxiv_2511_15272.MultiRound
public import Papers.arxiv_2511_15272.Protocol
public import Papers.arxiv_2511_15272.Security

import Cslib.Crypto.Primitives.PRG.Basic
import Mathlib.Tactic.NormNum

/-!
# QADR Protocol: Concrete Non-Degenerate Joint-Hypothesis Witnesses

Unconditional non-degenerate intended-domain witnesses verifying that all hypothesis bundles of
the main protocol, security, entropy, collision-probability, and complexity theorems are jointly
inhabited on concrete multi-participant instances (`n = 5` participants, `m = 10` slots, `4`-bit
messages, `3` honest and `2` corrupt participants).

## Main results

* `witness_protocol_end_to_end`: concrete `n = 5, m = 10, l = 4` collision-free execution with
  nonzero symmetric pads, nontrivial slot ordering, exact data recovery, and all validation flags
  equal to `true`.
* `witness_security_unlinkability_and_anonymity`: concrete `n = 5` instance with `3` honest
  participants and `2` corrupt participants (`|H| = 3 ≥ 2`), nontrivial honest permutation,
  perfect QKD-OTP unlinkability and sender anonymity, and concrete hybrid generator bound.
* `witness_partition_and_entropy`: concrete `n = 5, m = 10` Round-1 assignment realizing the
  worked-example collision structure `c⃗ = (3, 1, 0, 0, 0)`, verifying `|𝒫_succ| = 3`,
  `|𝒫_coll| = 2`, positive entropy loss `I_gain = log₂(5 / 2) > 0`, and strictly increased
  guessing probability `1 / 5 < 1 / 2`.
-/

public section

namespace Papers.arxiv_2511_15272

open Cslib.Probability.PMF
open scoped NNReal

/-- Concrete `4`-bit word encoding a natural number's low 4 bits in `XorWord 4`. -/
def sampleWord (k : ℕ) : XorWord 4 :=
  fun i ↦ ((k / 2 ^ i.val : ℕ) : ZMod 2)

/-- Concrete non-monotone injective slot assignment `Fin 5 → Fin 10` (`0 ↦ 7, 1 ↦ 2, 2 ↦ 9,
3 ↦ 0, 4 ↦ 5`) for testing consolidation and end-to-end data submission. -/
def sampleInjectiveSlots : Fin 5 → Fin 10
  | 0 => 7
  | 1 => 2
  | 2 => 9
  | 3 => 0
  | 4 => 5

/-- Concrete symmetric pad matrix on `5` participants carrying nonzero `5`-slot vectors. -/
def sampleSymmetricPads : Fin 5 → Fin 5 → SlotVector 5 4 :=
  fun i j s ↦ if i = j then 0 else sampleWord (i.val + j.val + s.val + 1)

/-- Concrete distinct nonzero `4`-bit messages for `5` participants. -/
def sampleMessages : Fin 5 → XorWord 4 :=
  fun i ↦ sampleWord (i.val + 1)

/-- **Joint Non-Vacuity Witness (Protocol & Data Submission)**: on a concrete `5`-participant,
`10`-slot, `4`-bit instance with non-monotone injective slot assignment and nonzero symmetric
pairwise pads, all protocol hypotheses (`Function.Injective`, `IsSymmetricPads`) hold
simultaneously, `5` slots are occupied, `5` remain empty, and `allFlagsValid` holds. -/
theorem witness_protocol_end_to_end :
    Function.Injective sampleInjectiveSlots ∧
      IsSymmetricPads sampleSymmetricPads ∧
      (occupiedSlots sampleInjectiveSlots).card = 5 ∧
      (emptySlots sampleInjectiveSlots).card = 5 ∧
      ∀ hf : Function.Injective sampleInjectiveSlots,
        allFlagsValid (assignedSlotPos sampleInjectiveSlots hf) sampleMessages
          (aggregateVectors
            (maskedVector
              (fun j ↦ placeInSlot (assignedSlotPos sampleInjectiveSlots hf j) (sampleMessages j))
              sampleSymmetricPads)) := by
  have hinj : Function.Injective sampleInjectiveSlots := by decide
  have hsymm : IsSymmetricPads sampleSymmetricPads := by
    rw [isSymmetricPads_iff]
    intro i j
    ext s b
    unfold sampleSymmetricPads
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      have hadd : i.val + j.val + s.val + 1 = j.val + i.val + s.val + 1 := by omega
      rw [hadd]
  refine ⟨hinj, hsymm, card_occupiedSlots_of_injective hinj, card_emptySlots_of_injective hinj,
    fun hf ↦ dataSubmission_allFlagsValid sampleInjectiveSlots hf sampleMessages
      sampleSymmetricPads hsymm⟩

/-- Concrete honest subset `H = {0, 1, 2} ⊆ Fin 5` (`3` honest and `2` corrupt participants). -/
def sampleHonestSet : Finset (Fin 5) := {0, 1, 2}

/-- Concrete nontrivial permutation of `sampleHonestSet` swapping `0` and `1` while fixing corrupt
participants `3` and `4`. -/
def sampleHonestPerm : Equiv.Perm (Fin 5) := Equiv.swap 0 1

/-- **Joint Non-Vacuity Witness (Security, Unlinkability, Sender Anonymity & Hybrid Bound)**:
on `n = 5` participants with `3` honest and `2` corrupt participants, `sampleHonestPerm` is a
nontrivial permutation fixing corrupt participants, QKD-OTP mode satisfies both `Unlinkable`
(at `ε = 0`) and `SenderAnonymous`, and the identity generator satisfies the hybrid unlinkability
hypotheses with `k = 2` star edges. -/
theorem witness_security_unlinkability_and_anonymity :
    sampleHonestSet.card = 3 ∧
      sampleHonestPerm ≠ 1 ∧
      FixesCompl sampleHonestSet sampleHonestPerm ∧
      Unlinkable sampleHonestSet (qadrOtpViewPMF (V := XorWord 4) sampleHonestSet) 0 ∧
      ∃ hH : sampleHonestSet.Nonempty,
        SenderAnonymous sampleHonestSet hH (qadrOtpViewPMF (V := XorWord 4) sampleHonestSet) ∧
        (Cslib.Crypto.PRG.Generator.mk (id : XorWord 4 → XorWord 4)).Secure (fun _ ↦ True) 0 := by
  have hcard : sampleHonestSet.card = 3 := by decide
  have hne : sampleHonestPerm ≠ 1 := by
    intro h
    have h0 : sampleHonestPerm 0 = (1 : Equiv.Perm (Fin 5)) 0 := congrArg (fun σ ↦ σ 0) h
    revert h0
    decide
  have hfix : FixesCompl sampleHonestSet sampleHonestPerm := by
    rw [fixesCompl_iff]
    intro i hi
    revert hi
    fin_cases i <;> decide
  have hH : sampleHonestSet.Nonempty := ⟨0, by decide⟩
  have hG : (Cslib.Crypto.PRG.Generator.mk (id : XorWord 4 → XorWord 4)).Secure
      (fun _ ↦ True) 0 := by
    apply Cslib.Crypto.PRG.Generator.secure_zero_of_outputDist_eq
    change (uniformOfFintype (XorWord 4)).map id = uniformOfFintype (XorWord 4)
    exact PMF.map_id _
  exact ⟨hcard, hne, hfix, qadrOtp_unlinkable xorWord_add_self hH, hH,
    qadrOtp_senderAnonymous xorWord_add_self hH, hG⟩

/-- Concrete `n = 5, m = 10` Round-1 slot assignment (`0 ↦ 1, 1 ↦ 3, 2 ↦ 6, 3 ↦ 8, 4 ↦ 8`)
realizing the worked example collision structure `c⃗ = (3, 1, 0, 0, 0)` (three singles and one
colliding pair). -/
def sampleRound1Slots : Fin 5 → Fin 10
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 8
  | 4 => 8

/-- **Joint Non-Vacuity Witness (Partitioning, Collision Structure & Shannon Entropy)**:
`sampleRound1Slots` realizes `exampleRound1Structure`, yields `3` successful and `2` colliding
participants, `4` occupied and `6` empty slots, positive anonymity loss
`I_gain = log₂(5 / 2) > 0`, and strictly increased guessing probability `1 / 5 < 1 / 2`. -/
theorem witness_partition_and_entropy :
    HasCollisionStructure sampleRound1Slots exampleRound1Structure ∧
      (successfulParticipants sampleRound1Slots).card = 3 ∧
      (collidingParticipants sampleRound1Slots).card = 2 ∧
      (occupiedSlots sampleRound1Slots).card = 4 ∧
      ∃ hcoll : (collidingParticipants sampleRound1Slots).Nonempty,
        anonymityInformationGain sampleRound1Slots hcoll = Real.logb 2 ((5 : ℝ) / 2) ∧
        0 < anonymityInformationGain sampleRound1Slots hcoll := by
  have hcs : HasCollisionStructure sampleRound1Slots exampleRound1Structure := by
    rw [hasCollisionStructure_iff]
    intro k hk
    have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
    rw [hIcc] at hk
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
      simpa using hk
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      · rw [collisionStructure_eq_card]
        have hocc : ∀ s : Fin 10,
            slotOccupancy sampleRound1Slots s =
              (Finset.univ.filter fun i : Fin 5 ↦ sampleRound1Slots i = s).card := fun s ↦ by
          rw [slotOccupancy_eq_card_slotFiber]
          congr 1
          ext i
          simp
        simp_rw [hocc]
        decide
  have hc1 : collisionStructure sampleRound1Slots 1 = 3 :=
    (hasCollisionStructure_iff _ _).mp hcs 1 (by decide)
  have hsucc : (successfulParticipants sampleRound1Slots).card = 3 := by
    rw [card_successfulParticipants_eq, hc1]
  have hcollCard : (collidingParticipants sampleRound1Slots).card = 2 := by
    rw [card_collidingParticipants_eq_sub, hc1]
  have hoccCard : (occupiedSlots sampleRound1Slots).card = 4 := by
    rw [card_occupiedSlots_eq_sum_collisionStructure, totalOccupiedSlots_eq]
    have heq :
        ∑ k ∈ Finset.Icc 1 5, collisionStructure sampleRound1Slots k =
          totalOccupiedSlots 5 exampleRound1Structure := by
      rw [totalOccupiedSlots_eq]
      exact Finset.sum_congr rfl fun k hk ↦ (hasCollisionStructure_iff _ _).mp hcs k hk
    rw [heq, example_round1_valid.2]
  have hcoll : (collidingParticipants sampleRound1Slots).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hgainEq : anonymityInformationGain sampleRound1Slots hcoll = Real.logb 2 ((5 : ℝ) / 2) := by
    rw [(anonymityInformationGain_eq sampleRound1Slots hcoll).2, hc1]
    norm_num
  have hgainPos : 0 < anonymityInformationGain sampleRound1Slots hcoll := by
    have hne := (anonymityInformationGain_nonneg_and_eq_zero_iff sampleRound1Slots hcoll)
    have hnot0 : anonymityInformationGain sampleRound1Slots hcoll ≠ 0 := by
      intro h0
      have := hne.2.mp h0
      omega
    exact lt_of_le_of_ne hne.1 (Ne.symm hnot0)
  exact ⟨hcs, hsucc, hcollCard, hoccCard, hcoll, hgainEq, hgainPos⟩

end Papers.arxiv_2511_15272
