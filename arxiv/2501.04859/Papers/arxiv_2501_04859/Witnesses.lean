/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, "ETH-Tight FPT Algorithm
   for Makespan Minimization on Uniform Machines", arXiv:2501.04859,
   https://arxiv.org/abs/2501.04859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_04859/README.md.
-/

public import Papers.arxiv_2501_04859.Defs
public import Papers.arxiv_2501_04859.Steinitz
public import Papers.arxiv_2501_04859.ModIP
public import Papers.arxiv_2501_04859.MultiChoiceILP
public import Papers.arxiv_2501_04859.MultiChoiceILPSlack
public import Papers.arxiv_2501_04859.ConfigILP
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses (`arXiv:2501.04859`)

This module provides unconditional, non-degenerate joint-hypothesis witnesses inhabiting every
principal mathematical structure and theorem hypothesis bundle of the formalization:

* `Papers.arxiv_2501_04859.witness_uniform_optimal`: a non-identical-speed uniform-machine
  instance (`n = 5`, `m = 3`, `d = 3`, `pMax = 4`) with an explicit optimal schedule achieving
  makespan `3`.
* `Papers.arxiv_2501_04859.witness_multiway_modIP`: a Multiway Partitioning instance with
  nonempty small AND nonempty big machine sets (`n = 11`, `m = 2`, `pMax = 2`, `d = 2`) jointly
  inhabiting `IsModIPSolution`, `IsFeasiblePartition`, and `lemma_exists_pivot_modIP`.
* `Papers.arxiv_2501_04859.witness_multichoice_ilp`: a 2-constraint, 2-part, 4-variable
  `MultiChoiceILP` (`Δ = 2`, `totalTarget = 4`) jointly inhabiting `IsFeasibleEq`, `IsFeasibleLe`,
  and `lemma_steinitz_path`.
* `Papers.arxiv_2501_04859.witness_high_mult_optimal`: a high-multiplicity uniform-machine
  instance (`d = 3`, `m = 3`, `pMax = 4`) with an explicit optimal multiplicity schedule.
* `Papers.arxiv_2501_04859.witness_hm_partition_relax`: a high-multiplicity partition instance
  jointly inhabiting `IsFeasibleMatrix`, `IsHMModIPRelax`, and `IsModIPMatrix`.
* `Papers.arxiv_2501_04859.witness_steinitz_2d`: a 4-vector zero-sum family in `ℝ²` inhabiting
  `steinitz_lemma_pi_inf`.
-/

public section

namespace Papers.arxiv_2501_04859

/-- Non-degenerate witness for `UniformMachineInstance` (`n = 5`, `m = 3`, distinct speeds
`![1, 2, 2]`, distinct processing times `![2, 2, 3, 4, 4]`, optimal makespan `3`). -/
theorem witness_uniform_optimal :
    ∃ (I : UniformMachineInstance) (σ : Fin I.n → Fin I.m),
      I.n = 5 ∧ I.m = 3 ∧ I.numDistinct = 3 ∧ I.pMax = 4 ∧
      I.IsOptimalSchedule σ ∧ I.makespan σ = 3 := by
  let I : UniformMachineInstance :=
    { n := 5
      m := 3
      p := ![2, 2, 3, 4, 4]
      s := ![1, 2, 2]
      hm := by decide
      hmn := by decide
      hp := fun j => by fin_cases j <;> decide
      hs := fun i => by fin_cases i <;> decide }
  let σ : Fin 5 → Fin 3 := ![1, 2, 0, 1, 2]
  have hpMax : I.pMax = 4 := by
    rw [I.pMax_eq]; decide
  have hdist : I.distinctSizes = {2, 3, 4} := by
    ext v
    rw [I.mem_distinctSizes]
    simp [I, Fin.exists_fin_succ, eq_comm]
  have hnum : I.numDistinct = 3 := by
    rw [← I.card_distinctSizes, hdist]; decide
  have hload_σ : ∀ i : Fin 3, I.intLoad σ i = 3 * I.s i := by
    intro i
    rw [I.intLoad_eq]
    fin_cases i <;> decide
  have hmk_le : I.makespan σ ≤ 3 := by
    rw [I.makespan_le_iff]
    intro i
    rw [hload_σ i]
    have hs : (0 : ℝ) < (I.s i : ℝ) := Nat.cast_pos.mpr (I.hs i)
    push_cast
    rw [div_le_iff₀ hs]
  have hmk_ge : ∀ τ : Fin 5 → Fin 3, (3 : ℝ) ≤ I.makespan τ := by
    intro τ
    have hbound : ∀ i : Fin 3, (I.intLoad τ i : ℝ) ≤ I.makespan τ * (I.s i : ℝ) := fun i => by
      have h1 := (I.makespan_le_iff τ).mp le_rfl i
      exact (div_le_iff₀ (Nat.cast_pos.mpr (I.hs i))).mp h1
    have hsum_le :
        (∑ i : Fin 3, (I.intLoad τ i : ℝ)) ≤ I.makespan τ * ∑ i : Fin 3, (I.s i : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hbound i
    have hsum_load : ∑ i : Fin 3, (I.intLoad τ i : ℝ) = 15 := by
      have hnat : ∑ i : Fin 3, I.intLoad τ i = 15 := by
        rw [I.sum_intLoad τ, I.totalProcTime_eq]; decide
      exact_mod_cast hnat
    have hsum_s : ∑ i : Fin 3, (I.s i : ℝ) = 5 := by
      have hnat : ∑ i : Fin 3, I.s i = 5 := by decide
      exact_mod_cast hnat
    rw [hsum_load, hsum_s] at hsum_le
    linarith
  have hmk_eq : I.makespan σ = 3 := le_antisymm hmk_le (hmk_ge σ)
  refine ⟨I, σ, rfl, rfl, hnum, hpMax, (I.isOptimalSchedule_iff σ).mpr fun τ => ?_, hmk_eq⟩
  rw [hmk_eq]
  exact hmk_ge τ

/-- Non-degenerate witness for `MultiwayPartitionInstance` with both small and big machines
(`n = 11`, `m = 2`, `pMax = 2`, `d = 2`, `T = ![3, 16]`) jointly inhabiting `IsModIPSolution`
and `IsFeasiblePartition`. -/
theorem witness_multiway_modIP :
    ∃ (I : MultiwayPartitionInstance) (a : ℕ) (σ : Fin I.n → Fin I.m),
      I.n = 11 ∧ I.m = 2 ∧ I.pMax = 2 ∧ I.numDistinct = 2 ∧
      I.smallMachines.Nonempty ∧ I.bigMachines.Nonempty ∧
      I.IsModIPSolution a σ ∧ I.IsFeasiblePartition σ := by
  let pF : Fin 11 → ℕ := fun j => if j.val < 3 then 1 else 2
  let TF : Fin 2 → ℕ := ![3, 16]
  let I : MultiwayPartitionInstance :=
    { n := 11
      m := 2
      p := pF
      T := TF
      hm := by decide
      hmn := by decide
      hp := fun j => by dsimp [pF]; split_ifs <;> omega
      hsum := by decide }
  let σ : Fin 11 → Fin 2 := fun j => if j.val = 0 ∨ j.val = 3 then 0 else 1
  have hpMax : I.pMax = 2 := by rw [I.pMax_eq]; decide
  have hdist : I.distinctSizes = {1, 2} := by
    ext v
    rw [I.mem_distinctSizes]
    constructor
    · rintro ⟨j, rfl⟩
      dsimp [I, pF]
      split_ifs <;> simp
    · intro hv
      rcases Finset.mem_insert.mp hv with rfl | h2
      · exact ⟨⟨0, by decide⟩, by decide⟩
      · rw [Finset.mem_singleton.mp h2]
        exact ⟨⟨3, by decide⟩, by decide⟩
  have hnum : I.numDistinct = 2 := by rw [← I.card_distinctSizes, hdist]; decide
  have hS : (⟨0, by decide⟩ : Fin 2) ∈ I.smallMachines := by
    rw [I.mem_smallMachines, hpMax]; decide
  have hB : (⟨1, by decide⟩ : Fin 2) ∈ I.bigMachines := by
    rw [I.mem_bigMachines, hpMax]; decide
  have hpart : I.IsFeasiblePartition σ := (I.isFeasiblePartition_iff σ).mpr fun i => by
    rw [I.load_eq_sum]
    fin_cases i <;> decide
  have hmodIP : I.IsModIPSolution 2 σ := by
    refine ⟨fun i _ => (I.isFeasiblePartition_iff σ).mp hpart i,
      fun i _ => by rw [(I.isFeasiblePartition_iff σ).mp hpart i], ?_⟩
    rw [I.bigPivotCount_eq_card, I.bigMachines_eq_filter, hpMax]
    decide
  exact ⟨I, 2, σ, rfl, rfl, hpMax, hnum, ⟨_, hS⟩, ⟨_, hB⟩, hmodIP, hpart⟩

/-- Non-degenerate witness for `MultiChoiceILP` (`d = 2`, `n = 4`, `Δ = 2`, `numParts = 2`,
`totalTarget = 4`) jointly inhabiting `IsFeasibleEq` and `IsFeasibleLe`. -/
theorem witness_multichoice_ilp :
    ∃ (I : MultiChoiceILP) (x : Fin I.n → ℕ),
      I.d = 2 ∧ I.n = 4 ∧ I.Δ = 2 ∧ I.numParts = 2 ∧ I.totalTarget = 4 ∧
      I.IsFeasibleEq x ∧ I.IsFeasibleLe x := by
  let I : MultiChoiceILP :=
    { d := 2
      n := 4
      Δ := 2
      numParts := 2
      A := Matrix.of ![![1, 2, 0, -1], ![0, 1, 2, 1]]
      b := ![2, 4]
      c := ![1, 2, 1, 3]
      part := ![0, 0, 1, 1]
      target := ![2, 2]
      hA := fun r j => by fin_cases r <;> fin_cases j <;> decide }
  let x : Fin 4 → ℕ := ![1, 1, 1, 1]
  have htot : I.totalTarget = 4 := by rw [I.totalTarget_eq]; decide
  have hparts : I.SatisfiesParts x := (I.satisfiesParts_iff x).mpr fun q => by
    fin_cases q <;> decide
  have hAx : ∀ r : Fin 2, I.evalA x r = I.b r := fun r => by
    rw [I.evalA_eq]
    fin_cases r <;> decide
  refine ⟨I, x, rfl, rfl, rfl, rfl, htot,
    (I.isFeasibleEq_iff x).mpr ⟨hAx, hparts⟩,
    (I.isFeasibleLe_iff x).mpr ⟨fun r => (hAx r).le, hparts⟩⟩

/-- Non-degenerate witness for `HighMultInstance` (`d = 3`, `m = 3`, `pMax = 4`, distinct speeds
`![1, 2, 2]`) with an explicit optimal high-multiplicity schedule achieving makespan `3`. -/
theorem witness_high_mult_optimal :
    ∃ (I : HighMultInstance) (x : Fin I.m → Fin I.d → ℕ),
      I.d = 3 ∧ I.m = 3 ∧ I.pMax = 4 ∧
      I.IsOptimalSchedule x ∧ I.makespan x = 3 := by
  let I : HighMultInstance :=
    { d := 3
      m := 3
      p := ![2, 3, 4]
      mult := ![2, 1, 2]
      s := ![1, 2, 2]
      hd := by decide
      hm := by decide
      hp := fun k => by fin_cases k <;> decide
      hs := fun i => by fin_cases i <;> decide
      hinj := fun k₁ k₂ h => by fin_cases k₁ <;> fin_cases k₂ <;> simp_all }
  let x : Fin 3 → Fin 3 → ℕ := ![![0, 1, 0], ![1, 0, 1], ![1, 0, 1]]
  have hpMax : I.pMax = 4 := by rw [I.pMax_eq]; decide
  have hx_feas : I.IsFeasibleAssignment x := (I.isFeasibleAssignment_iff x).mpr fun k => by
    fin_cases k <;> decide
  have hload_x : ∀ i : Fin 3, I.intLoad x i = 3 * I.s i := fun i => by
    rw [I.intLoad_eq]; fin_cases i <;> decide
  have hmk_le : I.makespan x ≤ 3 := by
    rw [I.makespan_le_iff]
    intro i
    rw [hload_x i]
    have hs : (0 : ℝ) < (I.s i : ℝ) := Nat.cast_pos.mpr (I.hs i)
    push_cast
    rw [div_le_iff₀ hs]
  have hmk_ge : ∀ y : Fin 3 → Fin 3 → ℕ, I.IsFeasibleAssignment y → (3 : ℝ) ≤ I.makespan y := by
    intro y hy
    have hbound : ∀ i : Fin 3, (I.intLoad y i : ℝ) ≤ I.makespan y * (I.s i : ℝ) := fun i => by
      have h1 := (I.makespan_le_iff y).mp le_rfl i
      exact (div_le_iff₀ (Nat.cast_pos.mpr (I.hs i))).mp h1
    have hsum_le :
        (∑ i : Fin 3, (I.intLoad y i : ℝ)) ≤ I.makespan y * ∑ i : Fin 3, (I.s i : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hbound i
    have hsum_load : ∑ i : Fin 3, (I.intLoad y i : ℝ) = 15 := by
      have hnat : ∑ i : Fin 3, I.intLoad y i = 15 := by
        rw [I.sum_intLoad hy, I.totalProcTime_eq]; decide
      exact_mod_cast hnat
    have hsum_s : ∑ i : Fin 3, (I.s i : ℝ) = 5 := by
      have hnat : ∑ i : Fin 3, I.s i = 5 := by decide
      exact_mod_cast hnat
    rw [hsum_load, hsum_s] at hsum_le
    linarith
  have hmk_eq : I.makespan x = 3 := le_antisymm hmk_le (hmk_ge x hx_feas)
  refine ⟨I, x, rfl, rfl, hpMax, (I.isOptimalSchedule_iff x).mpr ⟨hx_feas, fun y hy => ?_⟩, hmk_eq⟩
  rw [hmk_eq]
  exact hmk_ge y hy

/-- Non-degenerate witness for `HMPartitionInstance` (`d = 2`, `m = 2`, `pMax = 2`, `T = ![3, 16]`)
jointly inhabiting `IsFeasibleMatrix`, `IsHMModIPRelax`, and `IsModIPMatrix`. -/
theorem witness_hm_partition_relax :
    ∃ (I : HMPartitionInstance) (ka : Fin I.d) (x : Fin I.m → Fin I.d → ℕ),
      I.d = 2 ∧ I.m = 2 ∧ I.pMax = 2 ∧
      I.IsFeasibleMatrix x ∧ I.IsHMModIPRelax ka x ∧ IsModIPMatrix I.p I.pMax I.T ka x := by
  let I : HMPartitionInstance :=
    { d := 2
      m := 2
      p := ![1, 2]
      mult := ![3, 8]
      T := ![3, 16]
      hd := by decide
      hm := by decide
      hp := fun k => by fin_cases k <;> decide
      hinj := fun k₁ k₂ h => by fin_cases k₁ <;> fin_cases k₂ <;> simp_all
      hsum := by decide }
  let ka : Fin 2 := 1
  let x : Fin 2 → Fin 2 → ℕ := ![![1, 1], ![2, 7]]
  have hpMax : I.pMax = 2 := by rw [I.pMax_eq]; decide
  have hfeas : I.IsFeasibleMatrix x := (I.isFeasibleMatrix_iff x).mpr
    ⟨fun k => by fin_cases k <;> decide, fun i => by rw [matLoad_eq]; fin_cases i <;> decide⟩
  obtain ⟨hfeas1, hfeas2⟩ := (I.isFeasibleMatrix_iff x).mp hfeas
  have hrelax : I.IsHMModIPRelax ka x := by
    refine ⟨fun i _ => hfeas2 i, fun i _ => by rw [hfeas2 i], ?_, fun k => (hfeas1 k).le⟩
    rw [hpMax]; decide
  have hmodIP : IsModIPMatrix I.p I.pMax I.T ka x := by
    refine ⟨by decide, fun i _ => hfeas2 i, fun i _ => by rw [hfeas2 i], ?_⟩
    rw [hpMax]; decide
  exact ⟨I, ka, x, rfl, rfl, hpMax, hfeas, hrelax, hmodIP⟩

/-- Non-degenerate 2-dimensional witness inhabiting `steinitz_lemma_pi_inf` (`d = 2`, `n = 4`). -/
theorem witness_steinitz_2d :
    ∃ (v : Fin 4 → Fin 2 → ℝ),
      (∑ i : Fin 4, v i = 0) ∧
      (∀ i r, |v i r| ≤ 1) ∧
      ∃ σ : Equiv.Perm (Fin 4), ∀ k : ℕ, k ≤ 4 → ∀ r : Fin 2,
        |∑ i : Fin 4 with i.val < k, v (σ i) r| ≤ 2 := by
  let v : Fin 4 → Fin 2 → ℝ := ![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]]
  have hsum : ∑ i : Fin 4, v i = 0 := by
    funext r
    fin_cases r <;> simp [v, Fin.sum_univ_four]
  have hnorm : ∀ i r, |v i r| ≤ 1 := by
    intro i r
    fin_cases i <;> fin_cases r <;> norm_num [v]
  refine ⟨v, hsum, hnorm, ?_⟩
  simpa using steinitz_lemma_pi_inf v hsum hnorm

end Papers.arxiv_2501_04859
