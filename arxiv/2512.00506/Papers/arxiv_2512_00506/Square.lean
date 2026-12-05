module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md. Rawha Siddiqi Riad, Md. Tanzeem Rahat,
   Md. Manzurul Hasan, "Expected Cost of Greedy Online Facility Assignment on Regular Polygons
   (v3)", arXiv:2512.00506, https://arxiv.org/abs/2512.00506. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00506.Model
public import Papers.arxiv_2512_00506.Piecewise
public import Papers.arxiv_2512_00506.Process
public import Papers.arxiv_2512_00506.Symmetry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Validation Example: the Square (`n = 4`)

This module formalizes the complete closed-form validation example of Section 7 (`sec:square`) of
Riad, Rahat, and Hasan, *Expected Cost of Greedy Online Facility Assignment on Regular Polygons*
(`arXiv:2512.00506`).

## Main results

- `square_valueFn_three_occupied`: `V(S) = 1` for every 3-vertex occupied state `S ⊆ Fin 4`.
- `square_valueFn_adj`, `square_valueFn_opp`: `V({0, 1}) = 13 / 8` and `V({0, 2}) = 3 / 2`.
- `square_valueFn_singleton`: `V({v}) = 63 / 32` for every singleton state `{v} ⊆ Fin 4`.
- `square_valueFn_empty`: `V(∅) = 71 / 32`.
- `square_valueFn_eq_sum_arrivals`: `V(∅) = ∑_{k=0}^3 𝔼[C_{k+1}]`.
- `square_expected_first_arrival`, `square_expected_second_arrival`,
  `square_expected_third_arrival`, `square_expected_fourth_arrival`:
  `𝔼[C_1] = 1 / 4`, `𝔼[C_2] = 3 / 8`, `𝔼[C_3] = 19 / 32`, `𝔼[C_4] = 1`.
- `square_second_arrival_transition_probs`: from `S = {0}`, the second occupied vertex is `1, 2, 3`
  with exact probabilities `3 / 8`, `1 / 4`, `3 / 8`.
- `square_symmetryReducedDP_empty`: Algorithm 1 returns `71 / 32` on the square.
-/

public section

namespace Papers.arxiv_2512_00506

open Finset MeasureTheory

/-! ### Helper evaluation lemmas on the square (`Fin 4`) -/

private lemma hn4 : 3 ≤ (4 : ℕ) := by omega

private def fin4LeftKey (e v : Fin 4) : ℕ :=
  let d0 := min (Nat.dist e.val v.val) (4 - Nat.dist e.val v.val)
  let d1 := min (Nat.dist ((e.val + 1) % 4) v.val) (4 - Nat.dist ((e.val + 1) % 4) v.val)
  if d0 ≤ d1 then 2 * d0 else 2 * d1 + 1

private def fin4RightKey (e v : Fin 4) : ℕ :=
  let d0 := min (Nat.dist e.val v.val) (4 - Nat.dist e.val v.val)
  let d1 := min (Nat.dist ((e.val + 1) % 4) v.val) (4 - Nat.dist ((e.val + 1) % 4) v.val)
  if d1 ≤ d0 then 2 * d1 else 2 * d0 + 1

private lemma leftWinner_fin4 {S : Finset (Fin 4)} {e v : Fin 4} (hS : S.card < 4)
    (hv : v ∈ Sᶜ ∧ ∀ u ∈ Sᶜ, fin4LeftKey e v ≤ fin4LeftKey e u) :
    leftWinner S e hS = v := by
  rw [leftWinner_eq_iff hn4]
  simpa only [fin4LeftKey, leftKey_eq_ite, cycleDist_eq_min, edgeStart_eq, val_edgeEnd] using hv

private lemma rightWinner_fin4 {S : Finset (Fin 4)} {e v : Fin 4} (hS : S.card < 4)
    (hv : v ∈ Sᶜ ∧ ∀ u ∈ Sᶜ, fin4RightKey e v ≤ fin4RightKey e u) :
    rightWinner S e hS = v := by
  rw [rightWinner_eq_iff hn4]
  simpa only [fin4RightKey, rightKey_eq_ite, cycleDist_eq_min, edgeStart_eq, val_edgeEnd] using hv

private lemma rot4_apply (a : ZMod 4) (v : Fin 4) :
    dihedralActVertex hn4 (.r a) v = ⟨((v.val : ZMod 4) - a).val, ZMod.val_lt _⟩ := by
  apply Fin.ext
  have h := coe_dihedralActVertex_r hn4 a v
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (dihedralActVertex hn4 (.r a) v).isLt] at hv
  exact hv

private lemma square_valueFn_rot (a : ZMod 4) (S : Finset (Fin 4)) :
    valueFn (dihedralActState hn4 (.r a) S) = valueFn S :=
  valueFn_dihedral_invariant hn4 S (.r a)

private lemma square_expected_first_from (k : ℕ) (S : Finset (Fin 4)) (hS : S.card < 4) :
    ∫ ω, arrivalCost S ω 0 ∂(processMeasure 4 (k + 1)) =
      (4 : ℝ)⁻¹ * ∑ e : Fin 4,
        ((1 / 2 : ℝ) * edgeWalkDist e (1 / 4) (leftWinner S e hS) +
         (1 / 2 : ℝ) * edgeWalkDist e (3 / 4) (rightWinner S e hS)) := by
  have hstep : ∫ ω, arrivalCost S ω 0 ∂(processMeasure 4 (k + 1)) =
      ∫ ω, immediateCost S (ω 0).edge (ω 0).pos ∂(processMeasure 4 (k + 1)) := by
    congr 1
    ext ω
    exact arrivalCost_zero S ω
  rw [hstep, integral_immediateCost_first S]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ intervalIntegral_immediateCost hn4 S e hS

/-! ### Exact value function `V(S)` on all square orbits -/

/-- With three facilities occupied on the square (only vertex `0` free), `V({1, 2, 3}) = 1`. -/
theorem square_valueFn_123 : valueFn ({1, 2, 3} : Finset (Fin 4)) = 1 := by
  let S : Finset (Fin 4) := {1, 2, 3}
  have hS : S.card < 4 := by decide
  rw [expected_cost_recurrence_exact hn4 S hS, Fin.sum_univ_four]
  have hL0 : leftWinner S 0 hS = 0 := leftWinner_fin4 hS (by decide)
  have hR0 : rightWinner S 0 hS = 0 := rightWinner_fin4 hS (by decide)
  have hL1 : leftWinner S 1 hS = 0 := leftWinner_fin4 hS (by decide)
  have hR1 : rightWinner S 1 hS = 0 := rightWinner_fin4 hS (by decide)
  have hL2 : leftWinner S 2 hS = 0 := leftWinner_fin4 hS (by decide)
  have hR2 : rightWinner S 2 hS = 0 := rightWinner_fin4 hS (by decide)
  have hL3 : leftWinner S 3 hS = 0 := leftWinner_fin4 hS (by decide)
  have hR3 : rightWinner S 3 hS = 0 := rightWinner_fin4 hS (by decide)
  have hins : insert (0 : Fin 4) S = Finset.univ := by decide
  rw [hL0, hR0, hL1, hR1, hL2, hR2, hL3, hR3, hins, valueFn_univ]
  simp only [edgeWalkDist_eq_min, cycleDist_eq_min, edgeStart_eq, val_edgeEnd, Nat.dist]
  norm_num

/-- Every 3-element occupied state on the square has `V(S) = 1` (`sec:square`, fourth arrival). -/
theorem square_valueFn_three_occupied (S : Finset (Fin 4)) (hS : S.card = 3) :
    valueFn S = 1 := by
  have hcompl : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcompl
  have hSv : S = ({v} : Finset (Fin 4))ᶜ := by rw [← hv, compl_compl]
  have hrot : dihedralActState hn4 (.r (-(v.val : ZMod 4))) ({1, 2, 3} : Finset (Fin 4)) = S := by
    rw [hSv, dihedralActState_eq_image]
    fin_cases v <;> (ext x; fin_cases x <;>
      simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
        rot4_apply] <;> decide)
  rw [← hrot, square_valueFn_rot, square_valueFn_123]

/-- For two adjacent occupied facilities on the square, `V({0, 1}) = 13 / 8`. -/
theorem square_valueFn_adj : valueFn ({0, 1} : Finset (Fin 4)) = 13 / 8 := by
  let S : Finset (Fin 4) := {0, 1}
  have hS : S.card < 4 := by decide
  rw [expected_cost_recurrence_exact hn4 S hS, Fin.sum_univ_four]
  have hL0 : leftWinner S 0 hS = 3 := leftWinner_fin4 hS (by decide)
  have hR0 : rightWinner S 0 hS = 2 := rightWinner_fin4 hS (by decide)
  have hL1 : leftWinner S 1 hS = 2 := leftWinner_fin4 hS (by decide)
  have hR1 : rightWinner S 1 hS = 2 := rightWinner_fin4 hS (by decide)
  have hL2 : leftWinner S 2 hS = 2 := leftWinner_fin4 hS (by decide)
  have hR2 : rightWinner S 2 hS = 3 := rightWinner_fin4 hS (by decide)
  have hL3 : leftWinner S 3 hS = 3 := leftWinner_fin4 hS (by decide)
  have hR3 : rightWinner S 3 hS = 3 := rightWinner_fin4 hS (by decide)
  rw [hL0, hR0, hL1, hR1, hL2, hR2, hL3, hR3]
  have hV2 : valueFn (insert (2 : Fin 4) S) = 1 := square_valueFn_three_occupied _ (by decide)
  have hV3 : valueFn (insert (3 : Fin 4) S) = 1 := square_valueFn_three_occupied _ (by decide)
  rw [hV2, hV3]
  simp only [edgeWalkDist_eq_min, cycleDist_eq_min, edgeStart_eq, val_edgeEnd, Nat.dist]
  norm_num

/-- For two opposite occupied facilities on the square, `V({0, 2}) = 3 / 2`. -/
theorem square_valueFn_opp : valueFn ({0, 2} : Finset (Fin 4)) = 3 / 2 := by
  let S : Finset (Fin 4) := {0, 2}
  have hS : S.card < 4 := by decide
  rw [expected_cost_recurrence_exact hn4 S hS, Fin.sum_univ_four]
  have hL0 : leftWinner S 0 hS = 1 := leftWinner_fin4 hS (by decide)
  have hR0 : rightWinner S 0 hS = 1 := rightWinner_fin4 hS (by decide)
  have hL1 : leftWinner S 1 hS = 1 := leftWinner_fin4 hS (by decide)
  have hR1 : rightWinner S 1 hS = 1 := rightWinner_fin4 hS (by decide)
  have hL2 : leftWinner S 2 hS = 3 := leftWinner_fin4 hS (by decide)
  have hR2 : rightWinner S 2 hS = 3 := rightWinner_fin4 hS (by decide)
  have hL3 : leftWinner S 3 hS = 3 := leftWinner_fin4 hS (by decide)
  have hR3 : rightWinner S 3 hS = 3 := rightWinner_fin4 hS (by decide)
  rw [hL0, hR0, hL1, hR1, hL2, hR2, hL3, hR3]
  have hV1 : valueFn (insert (1 : Fin 4) S) = 1 := square_valueFn_three_occupied _ (by decide)
  have hV3 : valueFn (insert (3 : Fin 4) S) = 1 := square_valueFn_three_occupied _ (by decide)
  rw [hV1, hV3]
  simp only [edgeWalkDist_eq_min, cycleDist_eq_min, edgeStart_eq, val_edgeEnd, Nat.dist]
  norm_num

private lemma winners_zero (hS : ({0} : Finset (Fin 4)).card < 4) :
    leftWinner ({0} : Finset (Fin 4)) 0 hS = 1 ∧
    rightWinner ({0} : Finset (Fin 4)) 0 hS = 1 ∧
    leftWinner ({0} : Finset (Fin 4)) 1 hS = 1 ∧
    rightWinner ({0} : Finset (Fin 4)) 1 hS = 2 ∧
    leftWinner ({0} : Finset (Fin 4)) 2 hS = 2 ∧
    rightWinner ({0} : Finset (Fin 4)) 2 hS = 3 ∧
    leftWinner ({0} : Finset (Fin 4)) 3 hS = 3 ∧
    rightWinner ({0} : Finset (Fin 4)) 3 hS = 3 :=
  ⟨leftWinner_fin4 hS (by decide), rightWinner_fin4 hS (by decide),
   leftWinner_fin4 hS (by decide), rightWinner_fin4 hS (by decide),
   leftWinner_fin4 hS (by decide), rightWinner_fin4 hS (by decide),
   leftWinner_fin4 hS (by decide), rightWinner_fin4 hS (by decide)⟩

private lemma winners_empty (hS : (∅ : Finset (Fin 4)).card < 4) :
    leftWinner (∅ : Finset (Fin 4)) 0 hS = 0 ∧
    rightWinner (∅ : Finset (Fin 4)) 0 hS = 1 ∧
    leftWinner (∅ : Finset (Fin 4)) 1 hS = 1 ∧
    rightWinner (∅ : Finset (Fin 4)) 1 hS = 2 ∧
    leftWinner (∅ : Finset (Fin 4)) 2 hS = 2 ∧
    rightWinner (∅ : Finset (Fin 4)) 2 hS = 3 ∧
    leftWinner (∅ : Finset (Fin 4)) 3 hS = 3 ∧
    rightWinner (∅ : Finset (Fin 4)) 3 hS = 0 :=
  ⟨leftWinner_fin4 hS (by decide), rightWinner_fin4 hS (by decide),
   leftWinner_fin4 hS (by decide), rightWinner_fin4 hS (by decide),
   leftWinner_fin4 hS (by decide), rightWinner_fin4 hS (by decide),
   leftWinner_fin4 hS (by decide), rightWinner_fin4 hS (by decide)⟩

/-- For the single occupied state `{0}` on the square, `V({0}) = 63 / 32`. -/
theorem square_valueFn_zero : valueFn ({0} : Finset (Fin 4)) = 63 / 32 := by
  have hS : ({0} : Finset (Fin 4)).card < 4 := by decide
  rcases winners_zero hS with ⟨hL0, hR0, hL1, hR1, hL2, hR2, hL3, hR3⟩
  rw [expected_cost_recurrence_exact hn4 ({0} : Finset (Fin 4)) hS, Fin.sum_univ_four,
    hL0, hR0, hL1, hR1, hL2, hR2, hL3, hR3]
  have h01 : insert (1 : Fin 4) ({0} : Finset (Fin 4)) = ({0, 1} : Finset (Fin 4)) := by decide
  have h02 : insert (2 : Fin 4) ({0} : Finset (Fin 4)) = ({0, 2} : Finset (Fin 4)) := by decide
  have h03 : insert (3 : Fin 4) ({0} : Finset (Fin 4)) =
      dihedralActState hn4 (.r 1) ({0, 1} : Finset (Fin 4)) := by
    rw [dihedralActState_eq_image]
    ext x; fin_cases x <;>
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, rot4_apply] <;>
      decide
  rw [h01, h02, h03, square_valueFn_rot, square_valueFn_adj, square_valueFn_opp]
  simp only [edgeWalkDist_eq_min, cycleDist_eq_min, edgeStart_eq, val_edgeEnd, Nat.dist]
  norm_num

/-- Every singleton state `{v}` on the square has `V({v}) = 63 / 32`. -/
theorem square_valueFn_singleton (v : Fin 4) : valueFn ({v} : Finset (Fin 4)) = 63 / 32 := by
  have hrot : dihedralActState hn4 (.r (-(v.val : ZMod 4))) ({0} : Finset (Fin 4)) = {v} := by
    rw [dihedralActState_eq_image]
    fin_cases v <;> (ext x; fin_cases x <;>
      simp only [Finset.mem_image, Finset.mem_singleton, rot4_apply] <;> decide)
  rw [← hrot, square_valueFn_rot, square_valueFn_zero]

/-- **Section 7 closed-form validation (`sec:square`)**: on the regular square (`n = 4`),
the expected total greedy online assignment cost is `V(∅) = 71 / 32`. -/
theorem square_valueFn_empty : valueFn (∅ : Finset (Fin 4)) = 71 / 32 := by
  have hS : (∅ : Finset (Fin 4)).card < 4 := by decide
  rcases winners_empty hS with ⟨hL0, hR0, hL1, hR1, hL2, hR2, hL3, hR3⟩
  rw [expected_cost_recurrence_exact hn4 (∅ : Finset (Fin 4)) hS, Fin.sum_univ_four,
    hL0, hR0, hL1, hR1, hL2, hR2, hL3, hR3]
  simp only [insert_empty_eq, square_valueFn_singleton]
  simp only [edgeWalkDist_eq_min, cycleDist_eq_min, edgeStart_eq, val_edgeEnd, Nat.dist]
  norm_num

/-- Algorithm 1 (`symmetryReducedDP`) evaluates `V(∅) = 71 / 32` on the square (`n = 4`). -/
theorem square_symmetryReducedDP_empty :
    symmetryReducedDP (by decide : 3 ≤ 4)
      (canonState (by decide : 3 ≤ 4) (∅ : Finset (Fin 4))) = 71 / 32 := by
  rw [symmetryReducedDP_empty_eq_valueFn, square_valueFn_empty]

/-! ### Individual per-arrival expected costs `𝔼[C_1], 𝔼[C_2], 𝔼[C_3], 𝔼[C_4]` (`sec:square`) -/

/-- Additive decomposition `V(∅) = 𝔼[C_1] + 𝔼[C_2] + 𝔼[C_3] + 𝔼[C_4]` on the square. -/
theorem square_valueFn_eq_sum_arrivals :
    valueFn (∅ : Finset (Fin 4)) =
      ∑ k : Fin 4, ∫ ω, arrivalCost (∅ : Finset (Fin 4)) ω k ∂(processMeasure 4 4) := by
  exact valueFn_eq_sum_expected_arrivalCost (∅ : Finset (Fin 4))

/-- First arrival on the square (`sec:square`): `𝔼[C_1] = 1 / 4`. -/
theorem square_expected_first_arrival :
    ∫ ω, arrivalCost (∅ : Finset (Fin 4)) ω 0 ∂(processMeasure 4 4) = 1 / 4 := by
  have hS : (∅ : Finset (Fin 4)).card < 4 := by decide
  rcases winners_empty hS with ⟨hL0, hR0, hL1, hR1, hL2, hR2, hL3, hR3⟩
  rw [square_expected_first_from 3 (∅ : Finset (Fin 4)) hS, Fin.sum_univ_four,
    hL0, hR0, hL1, hR1, hL2, hR2, hL3, hR3]
  simp only [edgeWalkDist_eq_min, cycleDist_eq_min, edgeStart_eq, val_edgeEnd, Nat.dist]
  norm_num

private lemma square_expected_immediate_singleton (v : Fin 4) :
    ∫ ω, arrivalCost ({v} : Finset (Fin 4)) ω 0 ∂(processMeasure 4 3) = 3 / 8 := by
  have h0 : ∫ ω, arrivalCost ({0} : Finset (Fin 4)) ω 0 ∂(processMeasure 4 3) = 3 / 8 := by
    have hS : ({0} : Finset (Fin 4)).card < 4 := by decide
    rcases winners_zero hS with ⟨hL0, hR0, hL1, hR1, hL2, hR2, hL3, hR3⟩
    rw [square_expected_first_from 2 ({0} : Finset (Fin 4)) hS, Fin.sum_univ_four,
      hL0, hR0, hL1, hR1, hL2, hR2, hL3, hR3]
    simp only [edgeWalkDist_eq_min, cycleDist_eq_min, edgeStart_eq, val_edgeEnd, Nat.dist]
    norm_num
  have himm : ∀ S : Finset (Fin 4),
      ∫ ω, arrivalCost S ω 0 ∂(processMeasure 4 3) =
        (4 : ℝ)⁻¹ * ∑ e : Fin 4, ∫ t in (0 : ℝ)..1, immediateCost S e t := by
    intro S
    have hEq : (fun ω : ArrivalSeq 4 3 ↦ arrivalCost S ω 0) =
        fun ω ↦ immediateCost S (ω 0).edge (ω 0).pos := by ext ω; exact arrivalCost_zero S ω
    rw [hEq]
    exact integral_immediateCost_first S
  have hsymm : ∀ (a : ZMod 4) (S : Finset (Fin 4)),
      ∫ ω, arrivalCost (dihedralActState hn4 (.r a) S) ω 0 ∂(processMeasure 4 3) =
        ∫ ω, arrivalCost S ω 0 ∂(processMeasure 4 3) := by
    intro a S
    rw [himm, himm]
    congr 1
    symm
    refine Fintype.sum_bijective (edgeAction hn4 (.r a)) (edgeAction_bijective hn4 (.r a)) _ _
      fun e ↦ ?_
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simpa [orientPos_r] using (immediateCost_dihedral hn4 (.r a) S e t).symm
  have hrot : dihedralActState hn4 (.r (-(v.val : ZMod 4))) ({0} : Finset (Fin 4)) = {v} := by
    rw [dihedralActState_eq_image]
    fin_cases v <;> (ext x; fin_cases x <;>
      simp only [Finset.mem_image, Finset.mem_singleton, rot4_apply] <;> decide)
  rw [← hrot, hsymm, h0]

/-- Second arrival on the square (`sec:square`): `𝔼[C_2] = 3 / 8`. -/
theorem square_expected_second_arrival :
    ∫ ω, arrivalCost (∅ : Finset (Fin 4)) ω 1 ∂(processMeasure 4 4) = 3 / 8 := by
  have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  rw [h1, integral_arrivalCost_succ (∅ : Finset (Fin 4)) (by decide)]
  simp only [insert_empty_eq, square_expected_immediate_singleton]
  have hconst : ∀ e : Fin 4,
      ∫ t in (0 : ℝ)..1, (∑ v ∈ (∅ : Finset (Fin 4))ᶜ,
          assignProb (∅ : Finset (Fin 4)) e t v * (3 / 8 : ℝ)) = 3 / 8 := by
    intro e
    have hsum : ∀ t : ℝ, ∑ v ∈ (∅ : Finset (Fin 4))ᶜ,
        assignProb (∅ : Finset (Fin 4)) e t v * (3 / 8 : ℝ) = 3 / 8 := by
      intro t
      rw [← Finset.sum_mul, sum_assignProb_compl (by decide), one_mul]
    simp_rw [hsum, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  simp_rw [hconst]
  norm_num

/-- Given `S = {0}` on the square, the second occupied vertex is `1`, `2`, `3` with exact
edge-and-position averaged probabilities `3 / 8`, `1 / 4`, and `3 / 8` (`sec:square`). -/
theorem square_second_arrival_transition_probs :
    let S : Finset (Fin 4) := {0}
    ((4 : ℝ)⁻¹ * ∑ e : Fin 4, ∫ t in (0 : ℝ)..1, assignProb S e t 1) = 3 / 8 ∧
    ((4 : ℝ)⁻¹ * ∑ e : Fin 4, ∫ t in (0 : ℝ)..1, assignProb S e t 2) = 1 / 4 ∧
    ((4 : ℝ)⁻¹ * ∑ e : Fin 4, ∫ t in (0 : ℝ)..1, assignProb S e t 3) = 3 / 8 := by
  intro S
  have hS : S.card < 4 := by decide
  rcases winners_zero hS with ⟨hL0, hR0, hL1, hR1, hL2, hR2, hL3, hR3⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_four]
    simp only [intervalIntegral_assignProb hn4 S _ hS (by decide : (1 : Fin 4) ∈ Sᶜ),
      S, hL0, hR0, hL1, hR1, hL2, hR2, hL3, hR3]
    norm_num
  · rw [Fin.sum_univ_four]
    simp only [intervalIntegral_assignProb hn4 S _ hS (by decide : (2 : Fin 4) ∈ Sᶜ),
      S, hL0, hR0, hL1, hR1, hL2, hR2, hL3, hR3]
    norm_num
  · rw [Fin.sum_univ_four]
    simp only [intervalIntegral_assignProb hn4 S _ hS (by decide : (3 : Fin 4) ∈ Sᶜ),
      S, hL0, hR0, hL1, hR1, hL2, hR2, hL3, hR3]
    norm_num

private lemma square_expected_immediate_three (S : Finset (Fin 4)) (hS : S.card = 3) :
    ∫ ω, arrivalCost S ω 0 ∂(processMeasure 4 1) = 1 := by
  rw [← valueFn_eq_expected_single_arrival S (by omega)]
  exact square_valueFn_three_occupied S hS

/-- Fourth arrival on the square (`sec:square`): `𝔼[C_4] = 1`. -/
theorem square_expected_fourth_arrival :
    ∫ ω, arrivalCost (∅ : Finset (Fin 4)) ω 3 ∂(processMeasure 4 4) = 1 := by
  have hstep : ∀ (k : ℕ) (S : Finset (Fin 4)) (hS : S.card + (k + 1) = 4),
      ∫ ω, arrivalCost S ω (Fin.last k) ∂(processMeasure 4 (k + 1)) = 1 := by
    intro k
    induction k with
    | zero =>
      intro S hS
      exact square_expected_immediate_three S (by omega)
    | succ k ih =>
      intro S hS
      have hSlt : S.card < 4 := by omega
      have hlast : Fin.last (k + 1) = (Fin.last k).succ := rfl
      rw [hlast, integral_arrivalCost_succ S hSlt (Fin.last k)]
      have hterm : ∀ e : Fin 4,
          ∫ t in (0 : ℝ)..1,
            (∑ v ∈ Sᶜ, assignProb S e t v *
              ∫ ω', arrivalCost (insert v S) ω' (Fin.last k) ∂(processMeasure 4 (k + 1))) = 1 := by
        intro e
        have hinner : ∀ t : ℝ,
            ∑ v ∈ Sᶜ, assignProb S e t v *
              ∫ ω', arrivalCost (insert v S) ω' (Fin.last k) ∂(processMeasure 4 (k + 1)) = 1 := by
          intro t
          have h1 : ∀ v ∈ Sᶜ,
              assignProb S e t v *
                ∫ ω', arrivalCost (insert v S) ω' (Fin.last k) ∂(processMeasure 4 (k + 1)) =
                assignProb S e t v := by
            intro v hv
            have hvnot : v ∉ S := Finset.mem_compl.mp hv
            have hcard : (insert v S).card + (k + 1) = 4 := by
              rw [Finset.card_insert_of_notMem hvnot]; omega
            rw [ih (insert v S) hcard, mul_one]
          rw [Finset.sum_congr rfl h1, sum_assignProb_compl hSlt]
        simp_rw [hinner, intervalIntegral.integral_const, smul_eq_mul]
        norm_num
      simp_rw [hterm]
      norm_num
  exact hstep 3 ∅ (by decide)

/-- Third arrival on the square (`sec:square`): `𝔼[C_3] = 19 / 32`. -/
theorem square_expected_third_arrival :
    ∫ ω, arrivalCost (∅ : Finset (Fin 4)) ω 2 ∂(processMeasure 4 4) = 19 / 32 := by
  have hsum := square_valueFn_eq_sum_arrivals
  rw [square_valueFn_empty, Fin.sum_univ_four, square_expected_first_arrival,
    square_expected_second_arrival, square_expected_fourth_arrival] at hsum
  linarith

end Papers.arxiv_2512_00506
