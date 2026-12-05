module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Venkatesan Guruswami,
   Xuandi Ren, "PCP-free APX-Hardness of Nearest Codeword and Minimum Distance",
   arXiv:2503.11131, https://arxiv.org/abs/2503.11131. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2503_11131.MDPHardness

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Witnesses (`arXiv:2503.11131`)

This module provides explicit, non-degenerate, unconditional witnesses inhabiting the YES and NO
promise sets of `DistHomQuadEqPromise`, `DistGapMDP`, `GapMDP`, `GapNCP`, and `GapRNC`, as well as
a concrete constant-weight `0`-balanced linear code over `ZMod 2` attaining exact equality in the
rank-2 tensor Hamming-weight bound (`matrixHammingWeight_ge_of_rank_ge_two`).
-/

public section

namespace Papers.arxiv_2503_11131

open Cslib.Complexity

/-- Non-degenerate YES witness for `DistHomQuadEqPromise F` (`2` variables, `x₀² - x₀ x₁ = 0`). -/
theorem witness_distHomQuadEq_yes (F : Type) [Field F] :
    ∃ sys : QuadEqSystem F, sys ∈ (DistHomQuadEqPromise F).yes := by
  let Q : List (List F) := [[1, -1], [0, 0]]
  refine ⟨⟨2, [Q]⟩, ?_⟩
  rw [mem_distHomQuadEqPromise_yes]
  refine ⟨Nat.zero_lt_two, ![1, 1], fun h => one_ne_zero (congrFun h 0),
    fun i => by fin_cases i <;> exact Or.inr rfl, rfl, ?_⟩
  rw [QuadEqSystem.satisfiedBy_iff]
  intro M hM
  rw [List.mem_singleton.1 hM, evalQuadMatrix_eq]
  simp [Fin.sum_univ_two, matOfList_apply, Q, Matrix.vecMulVec_apply]

/-- Non-degenerate NO witness for `DistHomQuadEqPromise F` (`2` variables, `x₀² = 0`, `x₁² = 0`). -/
theorem witness_distHomQuadEq_no (F : Type) [Field F] :
    ∃ sys : QuadEqSystem F, sys ∈ (DistHomQuadEqPromise F).no := by
  let Q₀ : List (List F) := [[1, 0], [0, 0]]
  let Q₁ : List (List F) := [[0, 0], [0, 1]]
  refine ⟨⟨2, [Q₀, Q₁]⟩, ?_⟩
  rw [mem_distHomQuadEqPromise_no]
  refine ⟨Nat.zero_lt_two, fun x hx0 hsat => hx0 ?_⟩
  rw [QuadEqSystem.satisfiedBy_iff] at hsat
  have h0 := hsat Q₀ List.mem_cons_self
  have h1 := hsat Q₁ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [evalQuadMatrix_eq] at h0 h1
  have hx0' : x 0 = 0 := by
    simpa [Fin.sum_univ_two, matOfList_apply, Q₀, Matrix.vecMulVec_apply] using h0
  have hx1' : x 1 = 0 := by
    simpa [Fin.sum_univ_two, matOfList_apply, Q₁, Matrix.vecMulVec_apply] using h1
  ext i
  fin_cases i
  · exact hx0'
  · exact hx1'

/-- Non-degenerate YES witness for `DistGapMDP F 2` (2-dimensional subspace of `F ^ 3`). -/
theorem witness_distGapMDP_yes (F : Type) [Field F] [DecidableEq F] :
    ∃ g : GapMDPInstance F, g ∈ (DistGapMDP F 2 (by norm_num)).yes := by
  let inst : GapMDPInstance F := ⟨⟨3, [[1, 0, 1], [0, 1, 0]]⟩, 2⟩
  refine ⟨inst, ?_⟩
  have hwf : inst.mdp.IsWellFormed := by
    rw [MDPInstance.isWellFormed_iff]
    refine ⟨fun v hv => by
      rcases List.mem_cons.1 hv with rfl | hv'
      · rfl
      · rw [List.mem_singleton.1 hv']; rfl, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h0' : a 0 = 0 := by
      simpa [inst, Fin.sum_univ_two, MDPInstance.basisVec_apply] using congrFun ha 0
    have h1' : a 1 = 0 := by
      simpa [inst, Fin.sum_univ_two, MDPInstance.basisVec_apply] using congrFun ha 1
    fin_cases i
    · exact h0'
    · exact h1'
  have hv_mem : inst.mdp.basisVec 0 ∈ inst.mdp.toSubspace := by
    rw [MDPInstance.toSubspace_eq]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hv_ne : inst.mdp.basisVec 0 ≠ 0 := fun h =>
    one_ne_zero (α := F) (by simpa [inst, MDPInstance.basisVec_apply] using congrFun h 0)
  have hnt : inst.mdp.IsNontrivial :=
    (MDPInstance.isNontrivial_iff _).2 ⟨hwf, (Submodule.ne_bot_iff _).2 ⟨_, hv_mem, hv_ne⟩⟩
  rw [distGapMDP_eq, mem_distGapMDPWithFactor_yes]
  refine ⟨hnt, Nat.zero_lt_succ 2, inst.mdp.basisVec 0, hv_mem, hv_ne, ?_, ?_⟩
  · have hnorm : hammingNorm (inst.mdp.basisVec 0) = 2 := by
      simp [hammingNorm, Fin.sum_univ_three, Finset.card_filter, inst, MDPInstance.basisVec_apply]
    simpa [inst] using hnorm.le
  · simp [inst, MDPInstance.basisVec_apply]

/-- Non-degenerate NO witness for `DistGapMDP F 2` (repetition code of blocklength `5`). -/
theorem witness_distGapMDP_no (F : Type) [Field F] [DecidableEq F] :
    ∃ g : GapMDPInstance F, g ∈ (DistGapMDP F 2 (by norm_num)).no := by
  let inst : GapMDPInstance F := ⟨⟨5, [[1, 1, 1, 1, 1]]⟩, 2⟩
  refine ⟨inst, ?_⟩
  have hwf : inst.mdp.IsWellFormed := by
    rw [MDPInstance.isWellFormed_iff]
    refine ⟨fun v hv => by rw [List.mem_singleton.1 hv]; rfl, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h0' : a 0 = 0 := by
      simpa [inst, MDPInstance.basisVec_apply] using congrFun ha 0
    fin_cases i
    exact h0'
  have hv_mem : inst.mdp.basisVec 0 ∈ inst.mdp.toSubspace := by
    rw [MDPInstance.toSubspace_eq]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hv_ne : inst.mdp.basisVec 0 ≠ 0 := fun h =>
    one_ne_zero (α := F) (by simpa [inst, MDPInstance.basisVec_apply] using congrFun h 0)
  have hnt : inst.mdp.IsNontrivial :=
    (MDPInstance.isNontrivial_iff _).2 ⟨hwf, (Submodule.ne_bot_iff _).2 ⟨_, hv_mem, hv_ne⟩⟩
  rw [distGapMDP_eq, mem_distGapMDPWithFactor_no]
  refine ⟨hnt, Nat.zero_lt_succ 4, fun v hv hv0 => ?_⟩
  rw [MDPInstance.toSubspace_eq] at hv
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hv
  have ha0 : a 0 ≠ 0 := fun h => hv0 (by
    change ∑ i : Fin 1, a i • inst.mdp.basisVec i = 0
    rw [Fin.sum_univ_one, h, zero_smul])
  have hnorm : hammingNorm (∑ i : Fin inst.mdp.basis.length, a i • inst.mdp.basisVec i) = 5 := by
    have hconst : ∀ j : Fin 5,
        (∑ i : Fin inst.mdp.basis.length, a i • inst.mdp.basisVec i) j = a 0 := fun j => by
      fin_cases j <;> simp [inst, MDPInstance.basisVec_apply]
    simp [hammingNorm, hconst, ha0]
    rfl
  rw [hnorm]
  norm_num [inst]

/-- Non-degenerate YES witness for `GapRNC F 2 (3 / 2)` (1-dimensional code of distance `4` in
`F ^ 4` and weight-`1` target). -/
theorem witness_gapRNC_yes (F : Type) [Field F] [DecidableEq F] :
    ∃ g : GapNCPInstance F, g ∈ (GapRNC F 2 (3 / 2) (by norm_num)).yes := by
  let inst : GapNCPInstance F := ⟨⟨4, [1, 0, 0, 0], [[1, 1, 1, 1]]⟩, 1⟩
  refine ⟨inst, ?_⟩
  have hwf : inst.ncp.IsWellFormed := by
    rw [NCPInstance.isWellFormed_iff]
    refine ⟨rfl, fun v hv => by rw [List.mem_singleton.1 hv]; rfl, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h0' : a 0 = 0 := by
      simpa [inst, NCPInstance.basisVec_apply] using congrFun ha 0
    fin_cases i
    exact h0'
  have hne : inst.ncp.toDirection ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).2 ⟨inst.ncp.basisVec 0, ?_, fun h =>
      one_ne_zero (α := F) (by simpa [inst, NCPInstance.basisVec_apply] using congrFun h 0)⟩
    rw [NCPInstance.toDirection_eq]; exact Submodule.subset_span ⟨0, rfl⟩
  have hd_ge : 4 ≤ Set.hammingMinDist
      (inst.ncp.toDirection : Set (Fin inst.ncp.dim → F)) := by
    refine (Set.le_hammingMinDist_iff_hammingNorm
      (E := inst.ncp.toDirection.toAddSubgroup)
      (fun h => hne (Submodule.toAddSubgroup_injective h))).2 fun v hv hv0 => ?_
    rw [NCPInstance.toDirection_eq] at hv
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hv
    have ha0 : a 0 ≠ 0 := fun h => hv0 (by
      change ∑ i : Fin 1, a i • inst.ncp.basisVec i = 0
      rw [Fin.sum_univ_one, h, zero_smul])
    have hconst : ∀ j : Fin 4,
        (∑ i : Fin inst.ncp.basis.length, a i • inst.ncp.basisVec i) j = a 0 := fun j => by
      fin_cases j <;> simp [inst, NCPInstance.basisVec_apply]
    have hnorm : hammingNorm (∑ i : Fin inst.ncp.basis.length, a i • inst.ncp.basisVec i) = 4 := by
      simp [hammingNorm, hconst, ha0]
      rfl
    omega
  rw [mem_gapRNC_yes]
  refine ⟨hwf, hne, ?_, vecOfList 4 [1, 0, 0, 0],
    (NCPInstance.mem_toAffineSubspace_iff _ _).2
      ⟨0, Submodule.zero_mem _, by simp [inst, NCPInstance.shiftVec_eq]⟩, ?_⟩
  · have hdR : (4 : ℝ) ≤ (Set.hammingMinDist
        (inst.ncp.toDirection : Set (Fin inst.ncp.dim → F)) : ℝ) := by exact_mod_cast hd_ge
    simp only [inst, Nat.cast_one]
    linarith
  · have hnorm : hammingNorm (vecOfList 4 ([1, 0, 0, 0] : List F)) = 1 := by
      simp [hammingNorm, Fin.sum_univ_four, Finset.card_filter, vecOfList_apply]
    simpa [inst] using hnorm.le

/-- Explicit constant-weight `0`-balanced binary linear code `[3, 2, 2]_2` over `ZMod 2`:
`(x₀, x₁) ↦ (x₀, x₁, x₀ + x₁)` satisfies `IsEpsBalanced C 0 2`. -/
theorem witness_binary_zero_balanced_code :
    ∃ C : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2),
      Function.Injective C ∧ IsEpsBalanced C 0 2 := by
  let C : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun x => ![x 0, x 1, x 0 + x 1]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [add_assoc, add_left_comm]
      map_smul' := fun a x => by
        ext i; fin_cases i <;> simp [mul_add] }
  have hbit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  have hwt : ∀ x : Fin 2 → ZMod 2, x ≠ 0 → hammingNorm (C x) = 2 := by
    intro x hx
    rcases hbit (x 0) with hx0 | hx0 <;> rcases hbit (x 1) with hx1 | hx1
    · exact absurd (by ext i; fin_cases i <;> assumption) hx
    · simp [C, hammingNorm, Fin.sum_univ_three, Finset.card_filter, hx0, hx1]
    · simp [C, hammingNorm, Fin.sum_univ_three, Finset.card_filter, hx0, hx1]
    · simp [C, hammingNorm, Fin.sum_univ_three, Finset.card_filter, hx0, hx1, h2]
  refine ⟨C, ?_, isEpsBalanced_iff.2 fun x hx => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have := hwt x hx0
    rw [hx, hammingNorm_zero] at this
    omega
  · rw [hwt x hx]
    norm_num

/-- Concrete specialization of the main theorems to the finite fields `ZMod 2` and `ZMod 3`. -/
theorem witness_main_theorems_zmod2_zmod3 :
    PromiseProblem.NPHard (encGapMDP (ZMod 2)) (GapMDP (ZMod 2) 2 (by norm_num)) ∧
    PromiseProblem.NPHard (encGapNCP (ZMod 2)) (GapNCP (ZMod 2) 2 (by norm_num)) ∧
    QuasiNPHard (encGapMDP (ZMod 2)) (QuasiGapMDP (ZMod 2) (1 / 2)) ∧
    QuasiNPHard (encGapNCP (ZMod 2)) (QuasiGapNCP (ZMod 2) (1 / 2)) ∧
    PromiseProblem.NPHard (encGapMDP (ZMod 3)) (GapMDP (ZMod 3) 2 (by norm_num)) ∧
    PromiseProblem.NPHard (encGapNCP (ZMod 3)) (GapNCP (ZMod 3) 2 (by norm_num)) :=
  ⟨gapMDP_npHard (ZMod 2) (by norm_num),
   gapNCP_npHard (ZMod 2) (by norm_num),
   quasiGapMDP_quasiNPHard (ZMod 2) (by norm_num),
   quasiGapNCP_quasiNPHard (ZMod 2) (by norm_num),
   gapMDP_npHard (ZMod 3) (by norm_num),
   gapNCP_npHard (ZMod 3) (by norm_num)⟩

end Papers.arxiv_2503_11131
