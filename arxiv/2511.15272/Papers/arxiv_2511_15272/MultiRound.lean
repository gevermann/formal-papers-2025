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

public import Cslib.Probability.PMF
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2511_15272.CollisionProb
public import Papers.arxiv_2511_15272.Defs

import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum
import Papers.arxiv_2511_15272.Security

/-!
# QADR Protocol: Multi-Round Transition Model and Worked Example

Formalizes the multi-round collision-probability extension (Section VII.A.1 & Appendix A.3) and
the worked `n = 5, m = 10` two-round example (Appendix A.4 & `main.tex:401`) from *QADR: A
Scalable, Quantum-Resistant Protocol for Anonymous Data Reporting* by Nilesh Vyas and Konstantin
Baier (`arXiv:2511.15272`), together with exact witnesses for the `m' = 6` vs `m' = 7` and `5/6`
vs `6/7` discrepancy between `main.tex:401`, `main.tex:543-547`, and `main.tex:552`.

## Main definitions

* `twoRoundSlotPMF`: joint two-round slot-reservation Markov `PMF` with Round-2 parameters
  `n' = n - c₁` and `m' = m - j` (Appendix A.3, `main.tex:523-531`).
* `twoRoundCollisionProb`: joint probability of observing `(c⃗, c⃗')` across Rounds 1 and 2.
* `exampleRound1Structure`, `exampleRound2Structure`: the collision structure vectors
  `c⃗ = (3, 1, 0, 0, 0)` and `c⃗' = (2, 0)` of the paper's `n = 5, m = 10` example.

## Main results

* `twoRound_joint_prob_eq`: exact two-round joint probability factorization
  `P(c⃗ and c⃗') = P_{m, n}(c⃗) · P_{m - j, n - c₁}(c⃗')` (Appendix A.3, Eq. (22),
  `main.tex:528-531`).
* `example_round1_prob`, `example_round2_prob`, `example_twoRound_joint_prob`: exact values
  `63/125 = 0.504`, `5/6 ≈ 0.833`, and `21/50 = 0.42` for the `n = 5, m = 10` worked example.
* `formalization_note_round2_slots_ne_seven`, `formalization_note_round2_prob_discrepancy`,
  `formalization_note_recycled_slot_comparison`: formal witnesses clarifying the `m' = 7` /
  `6/7` discrepancy in `main.tex:401` and `main.tex:552`.
-/

public section

namespace Papers.arxiv_2511_15272

open Cslib.Probability.PMF

/-! ### Multi-Round Conditional and Joint Probability Model (Appendix A.3, `main.tex:523-531`) -/

/-- Joint distribution of the two-round QADR slot-reservation protocol for parameters
`(m, n, c)`: Round 1 samples `f₁` uniformly from `Fin n → Fin m`, and whenever Round 1 leaves
exactly `m - j > 0` empty slots, the `n - c₁` colliding participants sample uniformly from those
`m - j` remaining slots (Appendix A.3, `main.tex:523-531`). -/
noncomputable def twoRoundSlotPMF (m n : ℕ) [NeZero m] (c : ℕ → ℕ) :
    PMF ((Fin n → Fin m) × Option (Fin (n - c 1) → Fin (m - totalOccupiedSlots n c))) :=
  (uniformOfFintype (Fin n → Fin m)).bind fun f₁ ↦
    if h : (emptySlots f₁).card = m - totalOccupiedSlots n c ∧
        0 < m - totalOccupiedSlots n c then
      let _ : Nonempty (Fin (m - totalOccupiedSlots n c)) := ⟨⟨0, h.2⟩⟩
      (uniformOfFintype (Fin (n - c 1) → Fin (m - totalOccupiedSlots n c))).map
        fun g ↦ (f₁, some g)
    else
      PMF.pure (f₁, none)

/-- Joint probability in the two-round QADR slot-reservation protocol of observing collision
structure `c` in Round 1 followed by collision structure `c'` among the `n' = n - c₁` colliding
participants choosing from the `m' = m - j` empty slots in Round 2 (Appendix A.3, Eq. (22),
`main.tex:523-531`). -/
noncomputable def twoRoundCollisionProb (m n : ℕ) [NeZero m] (c c' : ℕ → ℕ) : ℝ :=
  ((twoRoundSlotPMF m n c).toOuterMeasure
    { p | HasCollisionStructure p.1 c ∧ ∃ g, p.2 = some g ∧ HasCollisionStructure g c' }).toReal

/-- **Multi-Round Joint Probability Factorization (Appendix A.3, Eq. (22), `main.tex:528-531`)**:
`P(c⃗ and c⃗') = P_{m, n}(c⃗) · P_{m - j, n - c₁}(c⃗')` for any valid Round-1 structure `c` with
remaining empty slots `j < m` and any valid Round-2 structure `c'` on `n' = n - c₁` colliding
participants and `m' = m - j` empty slots. -/
theorem twoRound_joint_prob_eq (m n : ℕ) [NeZero m] {c c' : ℕ → ℕ}
    (hc : IsValidCollisionStructure n c) (hjm : totalOccupiedSlots n c < m)
    (hc' : IsValidCollisionStructure (n - c 1) c')
    (hj' : totalOccupiedSlots (n - c 1) c' ≤ m - totalOccupiedSlots n c) :
    twoRoundCollisionProb m n c c' =
      collisionStructureProbFormula m n c *
        collisionStructureProbFormula (m - totalOccupiedSlots n c) (n - c 1) c' := by
  classical
  have hm' : 0 < m - totalOccupiedSlots n c := Nat.sub_pos_of_lt hjm
  have _ : NeZero (m - totalOccupiedSlots n c) := ⟨Nat.ne_of_gt hm'⟩
  unfold twoRoundCollisionProb twoRoundSlotPMF
  let E := { p : (Fin n → Fin m) × Option (Fin (n - c 1) → Fin (m - totalOccupiedSlots n c)) |
    HasCollisionStructure p.1 c ∧ ∃ g, p.2 = some g ∧ HasCollisionStructure g c' }
  change (((uniformOfFintype (Fin n → Fin m)).bind _).toOuterMeasure E).toReal = _
  rw [PMF.toOuterMeasure_bind_apply]
  have htsum :
      (∑' f₁ : Fin n → Fin m,
        uniformOfFintype (Fin n → Fin m) f₁ *
          (if h : (emptySlots f₁).card = m - totalOccupiedSlots n c ∧
              0 < m - totalOccupiedSlots n c then
            let _ : Nonempty (Fin (m - totalOccupiedSlots n c)) := ⟨⟨0, h.2⟩⟩
            ((uniformOfFintype (Fin (n - c 1) → Fin (m - totalOccupiedSlots n c))).map
              fun g ↦ (f₁, some g)).toOuterMeasure E
          else (PMF.pure (f₁, none)).toOuterMeasure E)) =
      (uniformOfFintype (Fin n → Fin m)).toOuterMeasure { f₁ | HasCollisionStructure f₁ c } *
        (uniformOfFintype (Fin (n - c 1) → Fin (m - totalOccupiedSlots n c))).toOuterMeasure
          { g | HasCollisionStructure g c' } := by
    have hterm : ∀ f₁ : Fin n → Fin m,
        uniformOfFintype (Fin n → Fin m) f₁ *
          (if h : (emptySlots f₁).card = m - totalOccupiedSlots n c ∧
              0 < m - totalOccupiedSlots n c then
            let _ : Nonempty (Fin (m - totalOccupiedSlots n c)) := ⟨⟨0, h.2⟩⟩
            ((uniformOfFintype (Fin (n - c 1) → Fin (m - totalOccupiedSlots n c))).map
              fun g ↦ (f₁, some g)).toOuterMeasure E
          else (PMF.pure (f₁, none)).toOuterMeasure E) =
        Set.indicator { f₁ | HasCollisionStructure f₁ c } (uniformOfFintype (Fin n → Fin m)) f₁ *
          (uniformOfFintype (Fin (n - c 1) → Fin (m - totalOccupiedSlots n c))).toOuterMeasure
            { g | HasCollisionStructure g c' } := by
      intro f₁
      by_cases hf₁ : HasCollisionStructure f₁ c
      · have hemp : (emptySlots f₁).card = m - totalOccupiedSlots n c := by
          have hdisj : Disjoint (occupiedSlots f₁) (emptySlots f₁) := by
            refine Finset.disjoint_left.mpr fun s hs1 hs2 ↦ ?_
            simp only [mem_occupiedSlots_iff, mem_emptySlots_iff] at hs1 hs2
            omega
          have hunion : occupiedSlots f₁ ∪ emptySlots f₁ = Finset.univ := by
            ext s
            simp only [Finset.mem_union, mem_occupiedSlots_iff, mem_emptySlots_iff,
              Finset.mem_univ, iff_true]
            omega
          have hsum : (occupiedSlots f₁).card + (emptySlots f₁).card = m := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
          have hocc : (occupiedSlots f₁).card = totalOccupiedSlots n c := by
            rw [card_occupiedSlots_eq_sum_collisionStructure f₁, totalOccupiedSlots_eq,
              totalOccupiedSlots_eq]
            exact Finset.sum_congr rfl fun k hk ↦ (hasCollisionStructure_iff f₁ c).mp hf₁ k hk
          omega
        have hcond : (emptySlots f₁).card = m - totalOccupiedSlots n c ∧
            0 < m - totalOccupiedSlots n c := ⟨hemp, hm'⟩
        rw [dite_eq_left hcond, Set.indicator_of_mem hf₁]
        congr 1
        rw [PMF.toOuterMeasure_map_apply]
        congr 1
        ext g
        simp [E, hf₁]
      · rw [Set.indicator_of_notMem hf₁, zero_mul]
        split_ifs with hcond
        · have hpre : (fun g ↦ (f₁, some g)) ⁻¹' E = ∅ := by
            ext g
            simp [E, hf₁]
          rw [PMF.toOuterMeasure_map_apply, hpre]
          simp
        · rw [PMF.toOuterMeasure_pure_apply]
          have hnot : (f₁, none) ∉ E := by simp [E]
          simp [hnot]
    simp_rw [hterm, ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply]
  have htsum' :
      (∑' f₁ : Fin n → Fin m,
        uniformOfFintype (Fin n → Fin m) f₁ *
          (if h : (emptySlots f₁).card = m - totalOccupiedSlots n c ∧
              0 < m - totalOccupiedSlots n c then
            let _ : Nonempty (Fin (m - totalOccupiedSlots n c)) := ⟨⟨0, h.2⟩⟩
            ((uniformOfFintype (Fin (n - c 1) → Fin (m - totalOccupiedSlots n c))).map
              fun g ↦ (f₁, some g))
          else PMF.pure (f₁, none)).toOuterMeasure E) =
      (uniformOfFintype (Fin n → Fin m)).toOuterMeasure { f₁ | HasCollisionStructure f₁ c } *
        (uniformOfFintype (Fin (n - c 1) → Fin (m - totalOccupiedSlots n c))).toOuterMeasure
          { g | HasCollisionStructure g c' } := by
    convert htsum using 2
    ext f₁
    split_ifs <;> rfl
  rw [htsum', ENNReal.toReal_mul, prob_collisionStructure m n hc (le_of_lt hjm),
    prob_collisionStructure (m - totalOccupiedSlots n c) (n - c 1) hc' hj']

/-! ### Worked Two-Round Example (`n = 5, m = 10`) and Case-1 Formalization Notes -/

/-- Round-1 collision structure `c⃗ = (3, 1, 0, 0, 0)` (three singles and one colliding pair)
for the worked example `n = 5, m = 10` (`main.tex:401,536`). -/
@[expose] def exampleRound1Structure (k : ℕ) : ℕ :=
  if k = 1 then 3 else if k = 2 then 1 else 0

/-- Round-2 collision structure `c⃗' = (2, 0)` (both colliding participants succeed)
for the worked example (`main.tex:543`). -/
@[expose] def exampleRound2Structure (k : ℕ) : ℕ :=
  if k = 1 then 2 else 0

/-- Validity and occupied-slot count (`j = 4`) of `exampleRound1Structure` for `n = 5`. -/
theorem example_round1_valid :
    IsValidCollisionStructure 5 exampleRound1Structure ∧
      totalOccupiedSlots 5 exampleRound1Structure = 4 := by
  rw [isValidCollisionStructure_iff, totalOccupiedSlots_eq]
  decide

/-- Validity and occupied-slot count (`j' = 2`) of `exampleRound2Structure` for `n' = 2`. -/
theorem example_round2_valid :
    IsValidCollisionStructure 2 exampleRound2Structure ∧
      totalOccupiedSlots 2 exampleRound2Structure = 2 := by
  rw [isValidCollisionStructure_iff, totalOccupiedSlots_eq]
  decide

/-- **Worked Example Round 1 (`main.tex:401,538`)**: for `n = 5, m = 10`, the probability of
observing three singles and one colliding pair is `63 / 125 = 0.504` (50.4%). -/
theorem example_round1_prob :
    collisionStructureProbFormula 10 5 exampleRound1Structure = 63 / 125 := by
  rw [collisionStructureProbFormula_eq, example_round1_valid.2]
  have hprod :
      ∏ k ∈ Finset.Icc 1 5,
          ((k.factorial : ℝ) ^ exampleRound1Structure k *
            ((exampleRound1Structure k).factorial : ℝ)) = 12 := by
    have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
    rw [hIcc]
    norm_num [exampleRound1Structure, Nat.factorial]
  rw [hprod]
  norm_num [Nat.factorial]

/-- **Worked Example Round 2 (`main.tex:543-547`)**: under the paper's `n' = n - c₁ = 2` and
`m' = m - j = 10 - 4 = 6` update rule, the conditional probability that the two colliding
participants secure distinct slots in Round 2 is exactly `5 / 6` (`≈ 0.833`). -/
theorem example_round2_prob :
    collisionStructureProbFormula 6 2 exampleRound2Structure = 5 / 6 := by
  rw [collisionStructureProbFormula_eq, example_round2_valid.2]
  have hprod :
      ∏ k ∈ Finset.Icc 1 2,
          ((k.factorial : ℝ) ^ exampleRound2Structure k *
            ((exampleRound2Structure k).factorial : ℝ)) = 2 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc]
    norm_num [exampleRound2Structure, Nat.factorial]
  rw [hprod]
  norm_num [Nat.factorial]

/-- **Worked Example Joint Two-Round Probability (`main.tex:552`)**: under the two-round protocol
model (`n = 5, m = 10`, `n' = 2, m' = 6`), the exact joint probability is
`(63 / 125) · (5 / 6) = 21 / 50 = 0.42`. -/
theorem example_twoRound_joint_prob :
    twoRoundCollisionProb 10 5 exampleRound1Structure exampleRound2Structure = 21 / 50 := by
  have h1 := example_round1_valid
  have h2 := example_round2_valid
  have hc1 : exampleRound1Structure 1 = 3 := rfl
  have hjm : totalOccupiedSlots 5 exampleRound1Structure < 10 := by omega
  have hsubN : 5 - exampleRound1Structure 1 = 2 := by rw [hc1]
  have hsubM : 10 - totalOccupiedSlots 5 exampleRound1Structure = 6 := by rw [h1.2]
  rw [twoRound_joint_prob_eq 10 5 h1.1 hjm (hsubN.symm ▸ h2.1)
    (by rw [hsubN, hsubM, h2.2]; decide)]
  rw [hsubN, hsubM, example_round1_prob, example_round2_prob]
  norm_num

/-- **Formalization Note Witness 1 (`main.tex:401` vs. `main.tex:399,526,543`)**: under the paper's
stated Round-2 slot rule `m' = m - j` (`main.tex:231,399,526`), for `n = 5, m = 10` and `j = 4`,
the number of remaining empty slots is `6 ≠ 7` (refuting the `m' = 7` value printed in the main
text at `main.tex:401`). -/
theorem formalization_note_round2_slots_ne_seven :
    10 - totalOccupiedSlots 5 exampleRound1Structure = 6 ∧
      10 - totalOccupiedSlots 5 exampleRound1Structure ≠ 7 := by
  rw [example_round1_valid.2]
  decide

/-- **Formalization Note Witness 2 (`main.tex:552`)**: for `m' = 6, n' = 2`, the conditional
success probability is `5 / 6 ≠ 6 / 7`; multiplying `0.504 = 63 / 125` by `6 / 7` (as printed in
Appendix A.4.3, `main.tex:552`) gives `54 / 125 = 0.432 ≠ 21 / 50 = 0.42`, whereas multiplying by
the Appendix A.4.2 value `5 / 6` yields `21 / 50 = 0.42` exactly. -/
theorem formalization_note_round2_prob_discrepancy :
    collisionStructureProbFormula 6 2 exampleRound2Structure ≠ 6 / 7 ∧
      (63 / 125 : ℝ) * (6 / 7) = 54 / 125 ∧
      (54 / 125 : ℝ) ≠ 21 / 50 ∧
      (63 / 125 : ℝ) * (5 / 6) = 21 / 50 := by
  rw [example_round2_prob]
  norm_num

/-- **Formalization Note Comparison (`main.tex:401,552`)**: if the colliding slot from Round 1 were
recycled (`m' = m - c₁ = 7` instead of `m' = m - j = 6`), then the Round-2 success probability
would indeed be `6 / 7` (`≈ 85.7%`) and the joint product would be `54 / 125 = 0.432`, matching the
numbers printed in `main.tex:401` and the `6 / 7` factor in `main.tex:552`. -/
theorem formalization_note_recycled_slot_comparison :
    collisionStructureProbFormula 7 2 exampleRound2Structure = 6 / 7 ∧
      collisionStructureProbFormula 10 5 exampleRound1Structure *
        collisionStructureProbFormula 7 2 exampleRound2Structure = 54 / 125 := by
  have h7 : collisionStructureProbFormula 7 2 exampleRound2Structure = 6 / 7 := by
    rw [collisionStructureProbFormula_eq, example_round2_valid.2]
    have hprod :
        ∏ k ∈ Finset.Icc 1 2,
            ((k.factorial : ℝ) ^ exampleRound2Structure k *
              ((exampleRound2Structure k).factorial : ℝ)) = 2 := by
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc]
      norm_num [exampleRound2Structure, Nat.factorial]
    rw [hprod]
    norm_num [Nat.factorial]
  refine ⟨h7, ?_⟩
  rw [example_round1_prob, h7]
  norm_num

end Papers.arxiv_2511_15272
