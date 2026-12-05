module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Samir Khuller, Emilie Rivkin,
   "Capacitated Partition Vertex Cover and Partition Edge Cover", arXiv:2512.17844,
   https://arxiv.org/abs/2512.17844. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17844.BudgetedMatching
public import Papers.arxiv_2512_17844.SoftCPVCCounterexamples

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses

This module constructs concrete, non-degenerate finite instances inhabiting all standing and local
hypotheses of the three headline theorems of Dabas–Khuller–Rivkin (`arXiv:2512.17844`):

## Main results

- `witness_thm_CVC1`: joint non-vacuity witness for **Theorem `thm:CVC1`** on a 4-vertex,
  2-group, rank-3 weighted hypergraph with heterogeneous weights and capacities (showing genuine
  non-uniformity, strictly positive optimum, and instantiation of `thm_CVC1`).
- `witness_thm_CVC2`: joint non-vacuity witness for **Theorem `thm:CVC2`** on a 4-vertex,
  2-group, rank-2 unweighted hard-capacitated graph with `ε = 1 / 2` and heterogeneous capacities.
- `witness_thm_EC`: joint non-vacuity witness for **Theorem `thm:EC`** (`thm_EC_exact_reduction`
  and `thm_EC_runtime_composition`) on a 4-vertex, 4-edge, 2-group weighted cycle `C_4`.
-/

public section

namespace Papers.arxiv_2512_17844

open Finset

section Witnesses

/-- Joint non-vacuity witness for **Theorem `thm:CVC1`** on a non-degenerate 4-vertex, 2-group,
rank-3 weighted hypergraph with non-uniform weights `[5, 3, 2, 7]` and capacities `[2, 1, 2, 1]`. -/
theorem witness_thm_CVC1 :
    ∃ (I : CPVCInstance (Fin 4) 2),
      I.rank = 3 ∧
      ¬ I.IsUnweighted ∧
      I.IsSoftFeasible ∧
      (0 : ℝ) < I.softOpt ∧
      ∃ (iters : ℕ) (sol : CPVCSolution (Fin 4)),
        iters ≤ Fintype.card (Fin 4) + I.edgeFinset.card ∧
        I.IsSoftFeasibleSol sol ∧
        I.cost sol.x ≤ ((I.rank : ℝ) + 1) * I.softOpt := by
  classical
  let e0 : Set (Fin 4) := {0, 1, 2}
  let e1 : Set (Fin 4) := {0, 2, 3}
  let e2 : Set (Fin 4) := {1, 3}
  have he0_ne1 : e0 ≠ e1 := fun h ↦ by
    have : (1 : Fin 4) ∈ e1 := h ▸ Or.inr (Or.inl rfl)
    simp [e1] at this
  have he0_ne2 : e0 ≠ e2 := fun h ↦ by
    have : (0 : Fin 4) ∈ e2 := h ▸ Or.inl rfl
    simp [e2] at this
  have he1_ne2 : e1 ≠ e2 := fun h ↦ by
    have : (0 : Fin 4) ∈ e2 := h ▸ Or.inl rfl
    simp [e2] at this
  let H : Hypergraph (Fin 4) :=
    { vertexSet := Set.univ
      edgeSet := {e0, e1, e2}
      subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _ }
  have hne : H.HasNonemptyEdges := by
    rintro e (rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨1, Or.inl rfl⟩
  let wt : Fin 4 → ℝ
    | 0 => 5 | 1 => 3 | 2 => 2 | 3 => 7
  let cp : Fin 4 → ℕ
    | 0 => 2 | 1 => 1 | 2 => 2 | 3 => 1
  let I : CPVCInstance (Fin 4) 2 :=
    { H := H
      vertexSet_eq := rfl
      nonempty_edges := hne
      weight := wt
      weight_nonneg v := by fin_cases v <;> norm_num [wt]
      cap := cp
      cap_pos v := by fin_cases v <;> decide
      group e := if e = e2 then 1 else 0
      req g := if g = 0 then 2 else 1 }
  have hc0 : e0.ncard = 3 := by
    have hcoe : e0 = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by ext v; simp [e0]
    rw [hcoe, Set.ncard_coe_finset]; decide
  have hc1 : e1.ncard = 3 := by
    have hcoe : e1 = (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by ext v; simp [e1]
    rw [hcoe, Set.ncard_coe_finset]; decide
  have hc2 : e2.ncard = 2 := by
    have hcoe : e2 = (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by ext v; simp [e2]
    rw [hcoe, Set.ncard_coe_finset]; decide
  have hrank : I.rank = 3 := by
    refine le_antisymm ?_ ?_
    · refine I.rank_le_of_forall_card_le ⟨e0, Or.inl rfl⟩ ?_
      rintro e (rfl | rfl | rfl) <;> omega
    · calc (3 : ℕ) = e0.ncard := hc0.symm
        _ ≤ I.rank := I.card_le_rank (Or.inl rfl)
  have hnot_unw : ¬ I.IsUnweighted := by
    intro h; have := h 0; norm_num [I, wt] at this
  let sol0 : CPVCSolution (Fin 4) :=
    { x := fun v ↦ if v = 0 ∨ v = 1 then 1 else 0
      covered := {e0, e1, e2}
      assign := fun e ↦ if e = e2 then some 1 else some 0 }
  have hsol0 : I.IsSoftFeasibleSol sol0 := by
    refine ⟨Set.Subset.rfl, ?_, ?_, ?_⟩
    · rintro e (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, by simp [sol0, he0_ne2]⟩
      · exact ⟨0, Or.inl rfl, by simp [sol0, he1_ne2]⟩
      · exact ⟨1, Or.inl rfl, by simp [sol0]⟩
    · intro v
      fin_cases v
      · have hsub : {e ∈ sol0.covered | sol0.assign e = some 0} ⊆
            (({e0, e1} : Finset (Set (Fin 4))) : Set (Set (Fin 4))) := by
          rintro e ⟨rfl | rfl | rfl, ha⟩
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · simp [sol0] at ha
        calc {e ∈ sol0.covered | sol0.assign e = some 0}.ncard
            ≤ (({e0, e1} : Finset (Set (Fin 4))) : Set (Set (Fin 4))).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = ({e0, e1} : Finset (Set (Fin 4))).card := Set.ncard_coe_finset _
          _ ≤ 2 := by rw [Finset.card_pair he0_ne1]
          _ = sol0.x 0 * I.cap 0 := by simp [sol0, I, cp]
      · have hsub : {e ∈ sol0.covered | sol0.assign e = some 1} ⊆ {e2} := by
          rintro e ⟨rfl | rfl | rfl, ha⟩
          · simp [sol0, he0_ne2] at ha
          · simp [sol0, he1_ne2] at ha
          · rfl
        calc {e ∈ sol0.covered | sol0.assign e = some 1}.ncard
            ≤ ({e2} : Set (Set (Fin 4))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = 1 := Set.ncard_singleton _
          _ = sol0.x 1 * I.cap 1 := by simp [sol0, I, cp]
      · have hemp : {e ∈ sol0.covered | sol0.assign e = some 2} = ∅ := by
          ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ ha; dsimp only [sol0] at ha; split_ifs at ha <;> cases ha
        change {e ∈ sol0.covered | sol0.assign e = some 2}.ncard ≤ _
        rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
      · have hemp : {e ∈ sol0.covered | sol0.assign e = some 3} = ∅ := by
          ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ ha; dsimp only [sol0] at ha; split_ifs at ha <;> cases ha
        change {e ∈ sol0.covered | sol0.assign e = some 3}.ncard ≤ _
        rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
    · intro g; fin_cases g
      · have heq : {e ∈ sol0.covered | I.group e = 0} =
            (({e0, e1} : Finset (Set (Fin 4))) : Set (Set (Fin 4))) := by
          ext e; simp only [Set.mem_ofPred_eq, sol0, I, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hg⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · simp at hg
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, by simp [he0_ne2]⟩
            · exact ⟨Or.inr (Or.inl rfl), by simp [he1_ne2]⟩
        change I.req 0 ≤ {e ∈ sol0.covered | I.group e = 0}.ncard
        rw [heq, Set.ncard_coe_finset, Finset.card_pair he0_ne1]; simp [I]
      · have heq : {e ∈ sol0.covered | I.group e = 1} = {e2} := by
          ext e; simp only [Set.mem_ofPred_eq, sol0, I, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hg⟩
            · simp [he0_ne2] at hg
            · simp [he1_ne2] at hg
            · rfl
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by simp⟩
        change I.req 1 ≤ {e ∈ sol0.covered | I.group e = 1}.ncard
        rw [heq, Set.ncard_singleton]; simp [I]
  have hfeas : I.IsSoftFeasible := ⟨sol0, hsol0⟩
  have hopt_pos : 0 < I.softOpt := by
    obtain ⟨solOpt, hOptF, hOptC⟩ := I.exists_softOpt_attained hfeas
    rw [← hOptC]
    have hcov_ne : {e ∈ solOpt.covered | I.group e = 1}.Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).1 (lt_of_lt_of_le (by simp [I] : 0 < I.req 1)
        (hOptF.partition_bound 1))
    obtain ⟨e, heC, _⟩ := hcov_ne
    obtain ⟨v, _, ha⟩ := hOptF.valid_assign e heC
    have hv_pos : 1 ≤ solOpt.x v := by
      have hcap := hOptF.cap_bound v
      have h1 : 1 ≤ {e' ∈ solOpt.covered | solOpt.assign e' = some v}.ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 ⟨e, heC, ha⟩
      by_contra hlt; have hx0 : solOpt.x v = 0 := by omega
      rw [hx0, zero_mul] at hcap; omega
    have hw_pos : 0 < I.weight v := by fin_cases v <;> norm_num [I, wt]
    have hterm : 0 < I.weight v * (solOpt.x v : ℝ) :=
      mul_pos hw_pos (by exact_mod_cast (by omega : 0 < solOpt.x v))
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun u _ ↦ mul_nonneg (I.weight_nonneg u) (Nat.cast_nonneg _)) (Finset.mem_univ v))
  obtain ⟨_, iters, sol, hiters, hsol, hcost⟩ := thm_CVC1 I (by omega) hfeas
  exact ⟨I, hrank, hnot_unw, hfeas, hopt_pos, iters, sol, hiters, hsol, hcost⟩

/-- Joint non-vacuity witness for **Theorem `thm:CVC2`** on a non-degenerate 4-vertex, 2-group,
rank-2 unweighted hard-capacitated cycle `C_4` with capacities `[2, 1, 2, 1]` and `ε = 1 / 2`. -/
theorem witness_thm_CVC2 :
    ∃ (I : CPVCInstance (Fin 4) 2),
      I.rank = 2 ∧
      I.IsUnweighted ∧
      I.IsHardFeasible ∧
      (0 : ℝ) < I.hardOpt ∧
      ∃ (iters : ℕ) (sol : CPVCSolution (Fin 4)),
        iters ≤ Fintype.card (Fin 4) + I.edgeFinset.card ∧
        I.IsHardFeasibleSol sol ∧
        I.cost sol.x ≤ ((I.rank : ℝ) + (1 / 2 : ℝ)) * I.hardOpt := by
  classical
  let e0 : Set (Fin 4) := {0, 1}
  let e1 : Set (Fin 4) := {1, 2}
  let e2 : Set (Fin 4) := {2, 3}
  let e3 : Set (Fin 4) := {0, 3}
  have h01 : e0 ≠ e1 := fun h ↦ by have : (0 : Fin 4) ∈ e1 := h ▸ Or.inl rfl; simp [e1] at this
  have h02 : e0 ≠ e2 := fun h ↦ by have : (0 : Fin 4) ∈ e2 := h ▸ Or.inl rfl; simp [e2] at this
  have h03 : e0 ≠ e3 := fun h ↦ by have : (1 : Fin 4) ∈ e3 := h ▸ Or.inr rfl; simp [e3] at this
  have h12 : e1 ≠ e2 := fun h ↦ by have : (1 : Fin 4) ∈ e2 := h ▸ Or.inl rfl; simp [e2] at this
  have h13 : e1 ≠ e3 := fun h ↦ by have : (1 : Fin 4) ∈ e3 := h ▸ Or.inl rfl; simp [e3] at this
  have h23 : e2 ≠ e3 := fun h ↦ by have : (2 : Fin 4) ∈ e3 := h ▸ Or.inl rfl; simp [e3] at this
  let H : Hypergraph (Fin 4) :=
    { vertexSet := Set.univ
      edgeSet := {e0, e1, e2, e3}
      subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _ }
  have hne : H.HasNonemptyEdges := by
    rintro e (rfl | rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨1, Or.inl rfl⟩
    · exact ⟨2, Or.inl rfl⟩
    · exact ⟨0, Or.inl rfl⟩
  let cp : Fin 4 → ℕ
    | 0 => 2 | 1 => 1 | 2 => 2 | 3 => 1
  let I : CPVCInstance (Fin 4) 2 :=
    { H := H
      vertexSet_eq := rfl
      nonempty_edges := hne
      weight _ := 1
      weight_nonneg _ := zero_le_one
      cap := cp
      cap_pos v := by fin_cases v <;> decide
      group e := if e = e0 ∨ e = e1 then 0 else 1
      req g := if g = 0 then 2 else 1 }
  have hc0 : e0.ncard = 2 := by
    have : e0 = (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by ext v; simp [e0]
    rw [this, Set.ncard_coe_finset]; decide
  have hc1 : e1.ncard = 2 := by
    have : e1 = (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by ext v; simp [e1]
    rw [this, Set.ncard_coe_finset]; decide
  have hc2 : e2.ncard = 2 := by
    have : e2 = (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by ext v; simp [e2]
    rw [this, Set.ncard_coe_finset]; decide
  have hc3 : e3.ncard = 2 := by
    have : e3 = (({0, 3} : Finset (Fin 4)) : Set (Fin 4)) := by ext v; simp [e3]
    rw [this, Set.ncard_coe_finset]; decide
  have hrank : I.rank = 2 := by
    refine le_antisymm ?_ ?_
    · refine I.rank_le_of_forall_card_le ⟨e0, Or.inl rfl⟩ ?_
      rintro e (rfl | rfl | rfl | rfl) <;> omega
    · calc (2 : ℕ) = e0.ncard := hc0.symm
        _ ≤ I.rank := I.card_le_rank (Or.inl rfl)
  let sol0 : CPVCSolution (Fin 4) :=
    { x := fun v ↦ if v = 0 ∨ v = 2 then 1 else 0
      covered := {e0, e1, e2, e3}
      assign := fun e ↦ if e = e0 ∨ e = e3 then some 0 else some 2 }
  have hsol0 : I.IsHardFeasibleSol sol0 := by
    refine ⟨⟨Set.Subset.rfl, ?_, ?_, ?_⟩, fun v ↦ by dsimp only [sol0]; split_ifs <;> omega⟩
    · rintro e (rfl | rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, by simp [sol0]⟩
      · exact ⟨2, Or.inr rfl, by simp [sol0, h01.symm, h13]⟩
      · exact ⟨2, Or.inl rfl, by simp [sol0, h02.symm, h23]⟩
      · exact ⟨0, Or.inl rfl, by simp [sol0]⟩
    · intro v; fin_cases v
      · have hsub : {e ∈ sol0.covered | sol0.assign e = some 0} ⊆
            (({e0, e3} : Finset (Set (Fin 4))) : Set (Set (Fin 4))) := by
          rintro e ⟨rfl | rfl | rfl | rfl, ha⟩
          · exact Finset.mem_insert_self _ _
          · simp [sol0, h01.symm, h13] at ha
          · simp [sol0, h02.symm, h23] at ha
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        calc {e ∈ sol0.covered | sol0.assign e = some 0}.ncard
            ≤ (({e0, e3} : Finset (Set (Fin 4))) : Set (Set (Fin 4))).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = ({e0, e3} : Finset (Set (Fin 4))).card := Set.ncard_coe_finset _
          _ ≤ 2 := by rw [Finset.card_pair h03]
          _ = sol0.x 0 * I.cap 0 := by simp [sol0, I, cp]
      · have hemp : {e ∈ sol0.covered | sol0.assign e = some 1} = ∅ := by
          ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ ha; dsimp only [sol0] at ha; split_ifs at ha <;> cases ha
        change {e ∈ sol0.covered | sol0.assign e = some 1}.ncard ≤ _
        rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
      · have hsub : {e ∈ sol0.covered | sol0.assign e = some 2} ⊆
            (({e1, e2} : Finset (Set (Fin 4))) : Set (Set (Fin 4))) := by
          rintro e ⟨rfl | rfl | rfl | rfl, ha⟩
          · simp [sol0] at ha
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · simp [sol0] at ha
        calc {e ∈ sol0.covered | sol0.assign e = some 2}.ncard
            ≤ (({e1, e2} : Finset (Set (Fin 4))) : Set (Set (Fin 4))).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = ({e1, e2} : Finset (Set (Fin 4))).card := Set.ncard_coe_finset _
          _ ≤ 2 := by rw [Finset.card_pair h12]
          _ = sol0.x 2 * I.cap 2 := by simp [sol0, I, cp]
      · have hemp : {e ∈ sol0.covered | sol0.assign e = some 3} = ∅ := by
          ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ ha; dsimp only [sol0] at ha; split_ifs at ha <;> cases ha
        change {e ∈ sol0.covered | sol0.assign e = some 3}.ncard ≤ _
        rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
    · intro g; fin_cases g
      · have heq : {e ∈ sol0.covered | I.group e = 0} =
            (({e0, e1} : Finset (Set (Fin 4))) : Set (Set (Fin 4))) := by
          ext e; simp only [Set.mem_ofPred_eq, sol0, I, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hg⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · simp [h02.symm, h12.symm] at hg
            · simp [h03.symm, h13.symm] at hg
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, by simp⟩
            · exact ⟨Or.inr (Or.inl rfl), by simp⟩
        change I.req 0 ≤ {e ∈ sol0.covered | I.group e = 0}.ncard
        rw [heq, Set.ncard_coe_finset, Finset.card_pair h01]; simp [I]
      · have heq : {e ∈ sol0.covered | I.group e = 1} =
            (({e2, e3} : Finset (Set (Fin 4))) : Set (Set (Fin 4))) := by
          ext e; simp only [Set.mem_ofPred_eq, sol0, I, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hg⟩
            · simp at hg
            · simp at hg
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [h02.symm, h12.symm]⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [h03.symm, h13.symm]⟩
        change I.req 1 ≤ {e ∈ sol0.covered | I.group e = 1}.ncard
        rw [heq, Set.ncard_coe_finset, Finset.card_pair h23]; simp [I]
  have hfeas : I.IsHardFeasible := ⟨sol0, hsol0⟩
  have hopt_pos : 0 < I.hardOpt := by
    obtain ⟨solOpt, hOptF, hOptC⟩ := I.exists_hardOpt_attained hfeas
    rw [← hOptC]
    have hcov_ne : {e ∈ solOpt.covered | I.group e = 1}.Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).1 (lt_of_lt_of_le (by simp [I] : 0 < I.req 1)
        (hOptF.soft.partition_bound 1))
    obtain ⟨e, heC, _⟩ := hcov_ne
    obtain ⟨v, _, ha⟩ := hOptF.soft.valid_assign e heC
    have hv_pos : 1 ≤ solOpt.x v := by
      have hcap := hOptF.soft.cap_bound v
      have h1 : 1 ≤ {e' ∈ solOpt.covered | solOpt.assign e' = some v}.ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 ⟨e, heC, ha⟩
      by_contra hlt; have hx0 : solOpt.x v = 0 := by omega
      rw [hx0, zero_mul] at hcap; omega
    have hterm : 0 < I.weight v * (solOpt.x v : ℝ) := by
      simp only [I, one_mul]; exact_mod_cast (by omega : 0 < solOpt.x v)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun u _ ↦ mul_nonneg (I.weight_nonneg u) (Nat.cast_nonneg _)) (Finset.mem_univ v))
  obtain ⟨_, iters, sol, hiters, hsol, hcost⟩ :=
    thm_CVC2 I (by norm_num : (0 : ℝ) < 1 / 2) (by omega) (fun _ ↦ rfl) hfeas
  exact ⟨I, hrank, fun _ ↦ rfl, hfeas, hopt_pos, iters, sol, hiters, hsol, hcost⟩

/-- Joint non-vacuity witness for **Theorem `thm:EC`** (`thm_EC_exact_reduction` and
`thm_EC_runtime_composition`) on a 4-vertex, 4-edge, 2-group weighted cycle `C_4` with
heterogeneous positive weights `[3, 2, 5, 4]` and group requirements `ρ = [2, 2]`. -/
theorem witness_thm_EC :
    ∃ (I : WPECInstance (Fin 4) 2) (M : ℝ),
      I.IsFeasible ∧
      (∑ e ∈ edgeFinsetOf (wpecToWBM I).G, (wpecToWBM I).weight e < M) ∧
      ∃ F_opt, I.IsOptimal F_opt := by
  classical
  let G : SimpleGraph (Fin 4) :=
    { Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
        (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)
      symm := ⟨fun u v h ↦ by rcases h with h | h | h | h | h | h | h | h <;> tauto⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩ }
  let wt : Sym2 (Fin 4) → ℝ := fun e ↦
    if e = s(0, 1) then 3 else if e = s(1, 2) then 2
    else if e = s(2, 3) then 5 else if e = s(0, 3) then 4 else 0
  let I : WPECInstance (Fin 4) 2 :=
    { G := G
      weight := wt
      weight_nonneg e := by dsimp only [wt]; split_ifs <;> norm_num
      group v := if v.1 < 2 then 0 else 1
      req _ := 2 }
  let F0 : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
  have hF0 : I.IsFeasibleCover F0 := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.1 he with rfl | h2
      · simp [I, G]
      · rw [Finset.mem_singleton.1 h2]; simp [I, G]
    · intro g
      have hcov : coveredVertices F0 = Finset.univ := by
        ext v; simp only [mem_coveredVertices, Finset.mem_univ, iff_true]
        fin_cases v
        · exact ⟨s(0, 1), Finset.mem_insert_self _ _, Sym2.mem_mk_left _ _⟩
        · exact ⟨s(0, 1), Finset.mem_insert_self _ _, Sym2.mem_mk_right _ _⟩
        · exact ⟨s(2, 3), Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            Sym2.mem_mk_left _ _⟩
        · exact ⟨s(2, 3), Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            Sym2.mem_mk_right _ _⟩
      rw [hcov]
      have hcard : ∀ g' : Fin 2, 2 ≤ (Finset.univ.filter fun v : Fin 4 ↦
          (if v.1 < 2 then (0 : Fin 2) else 1) = g').card := by decide
      exact hcard g
  have hfeas : I.IsFeasible := ⟨F0, hF0⟩
  let M : ℝ := (∑ e ∈ edgeFinsetOf (wpecToWBM I).G, (wpecToWBM I).weight e) + 1
  have hM : ∑ e ∈ edgeFinsetOf (wpecToWBM I).G, (wpecToWBM I).weight e < M := by
    dsimp only [M]; linarith
  have hred := thm_EC_exact_reduction I hM
  obtain ⟨F_opt, hOpt⟩ := hred.2.2.2.2 hfeas
  exact ⟨I, M, hfeas, hM, F_opt, hOpt⟩

end Witnesses

end Papers.arxiv_2512_17844
