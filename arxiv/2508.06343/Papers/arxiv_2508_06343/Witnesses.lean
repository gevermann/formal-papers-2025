module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Václav Blažej, Michał Dębski, Zbigniew
   Lonc, Marta Piecyk, Paweł Rzążewski, "On Approximate MMS Allocations on Restricted Graph
   Classes", arXiv:2508.06343, https://arxiv.org/abs/2508.06343. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Papers.arxiv_2508_06343.BlockCactus
public import Papers.arxiv_2508_06343.CompleteMultipartite
public import Papers.arxiv_2508_06343.Defs
public import Papers.arxiv_2508_06343.SplitGraphs

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

/-!
# Benchmark Examples and Joint Non-Vacuity Witnesses

This module verifies:
1. **Section 2 disconnected benchmark example (`main.tex:276`)**: on the 3-vertex graph with a
   single edge `{0, 1}`, isolated vertex `2`, and utility `u = ![2, 2, 1]`, we have
   `mms^{(2)}(G, u) = 1` and `pmms^{(2)}(G, u) = 2` (`disconnected_mms_ne_pmms_example`).
2. **Intended-domain joint-hypothesis non-vacuity witnesses** for the main theorems:
   - `witness_blockCactus_theorem2` (Theorem 2 on the non-complete cycle `C_4` with 2 distinct
     agents).
   - `witness_completeMultipartite_theorem3` (Theorem 3 on `K_{2,2} ≅ C_4` with 2 distinct agents).
   - `witness_split_theorem4_and_corollary1` (Theorem 4 and Corollary 1 on the 4-vertex connected
     split graph `P_4` with 3 agents of 2 distinct types).
-/

public section

namespace Papers.arxiv_2508_06343

open Finset

section Section2Benchmark

/-- The 3-vertex disconnected graph from Section 2 (`main.tex:276`): vertices `0, 1, 2` with a
single edge between `0` and `1` and isolated vertex `2`. -/
def disconnectedExampleGraph : SimpleGraph (Fin 3) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩

/-- The utility function `u(x) = u(y) = 2`, `u(z) = 1` from Section 2 (`main.tex:276`). -/
def disconnectedExampleUtility : Fin 3 → ℝ := ![2, 2, 1]

/-- Verification of the Section 2 example (`main.tex:276`): for the 3-vertex graph with one edge
`{0, 1}` and utility `![2, 2, 1]`, `mms^{(2)}(G, u) = 1` while `pmms^{(2)}(G, u) = 2`. -/
theorem disconnected_mms_ne_pmms_example :
    mms disconnectedExampleGraph (by omega : 0 < 2) disconnectedExampleUtility = 1 ∧
      pmms disconnectedExampleGraph (by omega : 0 < 2) disconnectedExampleUtility = 2 := by
  have hn : 0 < 2 := by omega
  have h01 : disconnectedExampleGraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have hb01 : IsBundle disconnectedExampleGraph ({0, 1} : Finset (Fin 3)) := by
    have h1 := (isBundle_singleton (G := disconnectedExampleGraph) (0 : Fin 3)).insert_of_adj
      (Finset.mem_singleton_self 0) h01
    have hEq : insert (1 : Fin 3) {0} = ({0, 1} : Finset (Fin 3)) := by
      ext x; fin_cases x <;> simp
    exact hEq ▸ h1
  have h2_iso : ∀ y : Fin 3, ¬ disconnectedExampleGraph.Adj 2 y := by
    intro y h; fin_cases y <;> simp [disconnectedExampleGraph] at h
  have hbundle_mem2 : ∀ S : Finset (Fin 3), IsBundle disconnectedExampleGraph S →
      (2 : Fin 3) ∈ S → S = {2} := by
    intro S hS h2S
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hxS
      obtain ⟨p⟩ := ((isBundle_iff S).mp hS) ⟨2, h2S⟩ ⟨x, hxS⟩
      cases p with
      | nil => rfl
      | @cons _ z _ hadj _ => exact absurd hadj (h2_iso z.1)
    · rintro rfl; exact h2S
  -- Part 1: `mms = 1`.
  have hmms_eq : mms disconnectedExampleGraph hn disconnectedExampleUtility = 1 := by
    apply le_antisymm
    · let P₀ : GraphPartition disconnectedExampleGraph 2 :=
        { bundle := fun j ↦ if j = 0 then {0, 1} else {2}
          isBundle := fun j ↦ by
            fin_cases j
            · exact hb01
            · exact isBundle_singleton 2
          pairwiseDisjoint := fun a b hab ↦ by
            fin_cases a <;> fin_cases b <;> simp_all [Finset.disjoint_left]
          covers := fun x ↦ by
            fin_cases x
            · exact ⟨0, by simp⟩
            · exact ⟨0, by simp⟩
            · exact ⟨1, by simp⟩ }
      obtain ⟨P, hP⟩ := exists_mmsPartition disconnectedExampleGraph hn disconnectedExampleUtility
        ⟨P₀⟩
      rw [← hP]
      obtain ⟨j, hj⟩ := P.covers 2
      have hsing : P.bundle j = {2} := hbundle_mem2 (P.bundle j) (P.isBundle j) hj
      calc minBundleUtility hn P.toGraphPacking disconnectedExampleUtility
          ≤ bundleUtility disconnectedExampleUtility (P.bundle j) :=
            minBundleUtility_le hn P.toGraphPacking _ j
        _ = 1 := by rw [hsing, bundleUtility_singleton]; simp [disconnectedExampleUtility]
    · let P₀ : GraphPartition disconnectedExampleGraph 2 :=
        { bundle := fun j ↦ if j = 0 then {0, 1} else {2}
          isBundle := fun j ↦ by
            fin_cases j
            · exact hb01
            · exact isBundle_singleton 2
          pairwiseDisjoint := fun a b hab ↦ by
            fin_cases a <;> fin_cases b <;> simp_all [Finset.disjoint_left]
          covers := fun x ↦ by
            fin_cases x
            · exact ⟨0, by simp⟩
            · exact ⟨0, by simp⟩
            · exact ⟨1, by simp⟩ }
      refine ((le_minBundleUtility_iff hn P₀.toGraphPacking _ 1).mpr fun j ↦ ?_).trans
        (le_mms_of_partition hn _ P₀)
      fin_cases j
      · change (1 : ℝ) ≤ bundleUtility disconnectedExampleUtility ({0, 1} : Finset (Fin 3))
        rw [bundleUtility_eq_sum, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
        simp [disconnectedExampleUtility]
        norm_num
      · change (1 : ℝ) ≤ bundleUtility disconnectedExampleUtility ({2} : Finset (Fin 3))
        rw [bundleUtility_singleton]
        simp [disconnectedExampleUtility]
  -- Part 2: `pmms = 2`.
  have hpmms_eq : pmms disconnectedExampleGraph hn disconnectedExampleUtility = 2 := by
    apply le_antisymm
    · obtain ⟨P, hP⟩ := exists_mmsPacking disconnectedExampleGraph hn disconnectedExampleUtility
      rw [← hP]
      have hsub_le2 : ∀ S : Finset (Fin 3), IsBundle disconnectedExampleGraph S →
          ¬ ((0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S) →
          bundleUtility disconnectedExampleUtility S ≤ 2 := by
        intro S hS hnot
        by_cases h2 : (2 : Fin 3) ∈ S
        · rw [hbundle_mem2 S hS h2, bundleUtility_singleton]
          simp [disconnectedExampleUtility]
        · by_cases h0 : (0 : Fin 3) ∈ S
          · have h1 : (1 : Fin 3) ∉ S := fun h1 ↦ hnot ⟨h0, h1⟩
            have hEq : S = {0} := by
              ext x; fin_cases x <;> simp [h0, h1, h2]
            rw [hEq, bundleUtility_singleton]
            simp [disconnectedExampleUtility]
          · by_cases h1 : (1 : Fin 3) ∈ S
            · have hEq : S = {1} := by
                ext x; fin_cases x <;> simp [h0, h1, h2]
              rw [hEq, bundleUtility_singleton]
              simp [disconnectedExampleUtility]
            · have hEq : S = ∅ := by
                ext x; fin_cases x <;> simp [h0, h1, h2]
              rw [hEq, bundleUtility_empty]
              norm_num
      by_cases h00 : (0 : Fin 3) ∈ P.bundle 0 ∧ (1 : Fin 3) ∈ P.bundle 0
      · have hnot1 : ¬ ((0 : Fin 3) ∈ P.bundle 1 ∧ (1 : Fin 3) ∈ P.bundle 1) := fun h ↦
          Finset.disjoint_left.mp (P.pairwiseDisjoint (by decide : (0 : Fin 2) ≠ 1)) h00.1 h.1
        exact (minBundleUtility_le hn P _ 1).trans (hsub_le2 _ (P.isBundle 1) hnot1)
      · exact (minBundleUtility_le hn P _ 0).trans (hsub_le2 _ (P.isBundle 0) h00)
    · let P₁ : GraphPacking disconnectedExampleGraph 2 :=
        { bundle := fun j ↦ if j = 0 then {0} else {1}
          isBundle := fun j ↦ by
            fin_cases j <;> simp [isBundle_singleton]
          pairwiseDisjoint := fun a b hab ↦ by
            fin_cases a <;> fin_cases b <;> simp_all }
      refine ((le_minBundleUtility_iff hn P₁ _ 2).mpr fun j ↦ ?_).trans
        (le_pmms_of_packing hn _ P₁)
      fin_cases j
      · change (2 : ℝ) ≤ bundleUtility disconnectedExampleUtility ({0} : Finset (Fin 3))
        rw [bundleUtility_singleton]; simp [disconnectedExampleUtility]
      · change (2 : ℝ) ≤ bundleUtility disconnectedExampleUtility ({1} : Finset (Fin 3))
        rw [bundleUtility_singleton]; simp [disconnectedExampleUtility]
  exact ⟨hmms_eq, hpmms_eq⟩

end Section2Benchmark

section NonVacuityWitnesses

/-- The 4-cycle `cycleGraph 4` is a non-complete connected block-cactus graph. -/
private lemma isBlockCactus_cycleGraph_four : IsBlockCactus (SimpleGraph.cycleGraph 4) := by
  rw [isBlockCactus_iff]
  intro B hB
  have hconn4 : (SimpleGraph.cycleGraph 4).Connected := SimpleGraph.connected_cycleGraph_add_one
  have hnocut : ∀ v : Fin 4, ¬ (SimpleGraph.cycleGraph 4).IsCutVertex v := by
    intro v hv
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hv
    obtain ⟨a, b, hav, hbv, _, hwalk⟩ := hv
    have hadj01 : (SimpleGraph.cycleGraph 4).Adj 0 1 := by decide
    have hadj12 : (SimpleGraph.cycleGraph 4).Adj 1 2 := by decide
    have hadj23 : (SimpleGraph.cycleGraph 4).Adj 2 3 := by decide
    have hadj30 : (SimpleGraph.cycleGraph 4).Adj 3 0 := by decide
    have hreach_del : ∀ u w : Fin 4, u ≠ v → w ≠ v →
        ∃ p : (SimpleGraph.cycleGraph 4).Walk u w, v ∉ p.support := by
      intro u w huv hwv
      fin_cases v <;> fin_cases u <;> fin_cases w
      all_goals solve
        | exact absurd rfl huv
        | exact absurd rfl hwv
        | (refine ⟨.nil, ?_⟩; simp)
        | (refine ⟨.cons hadj01 .nil, ?_⟩; simp)
        | (refine ⟨.cons hadj01.symm .nil, ?_⟩; simp)
        | (refine ⟨.cons hadj12 .nil, ?_⟩; simp)
        | (refine ⟨.cons hadj12.symm .nil, ?_⟩; simp)
        | (refine ⟨.cons hadj23 .nil, ?_⟩; simp)
        | (refine ⟨.cons hadj23.symm .nil, ?_⟩; simp)
        | (refine ⟨.cons hadj30 .nil, ?_⟩; simp)
        | (refine ⟨.cons hadj30.symm .nil, ?_⟩; simp)
        | (refine ⟨.cons hadj01 (.cons hadj12 .nil), ?_⟩; simp)
        | (refine ⟨.cons hadj12.symm (.cons hadj01.symm .nil), ?_⟩; simp)
        | (refine ⟨.cons hadj12 (.cons hadj23 .nil), ?_⟩; simp)
        | (refine ⟨.cons hadj23.symm (.cons hadj12.symm .nil), ?_⟩; simp)
        | (refine ⟨.cons hadj23 (.cons hadj30 .nil), ?_⟩; simp)
        | (refine ⟨.cons hadj30.symm (.cons hadj23.symm .nil), ?_⟩; simp)
        | (refine ⟨.cons hadj30 (.cons hadj01 .nil), ?_⟩; simp)
        | (refine ⟨.cons hadj01.symm (.cons hadj30.symm .nil), ?_⟩; simp)
    obtain ⟨p, hp⟩ := hreach_del a b hav hbv
    exact hp (hwalk p)
  let eUniv : SimpleGraph.cycleGraph 4 ≃g (SimpleGraph.cycleGraph 4).induce Set.univ :=
    { toFun := fun x ↦ ⟨x, Set.mem_univ x⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hB_univ : B = Set.univ :=
    hB.eq_of_subset (hconn4.map eUniv.toHom eUniv.surjective)
      (fun x hx ↦ hnocut x.1 ((eUniv.isCutVertex_iff (v := x.1)).mp hx)) (Set.subset_univ B)
  right
  refine ⟨4, by omega, ⟨?_⟩⟩
  subst hB_univ
  exact eUniv.symm

/-- Non-degenerate joint-hypothesis witness for **Theorem 2** (`BlockCactus.lean`): the 4-cycle
`cycleGraph 4` (connected, non-complete block-cactus graph) with 2 distinct agents admits a
`(1 / 2)`-mms-allocation. -/
theorem witness_blockCactus_theorem2 :
    let G := SimpleGraph.cycleGraph 4
    let u : Fin 2 → Fin 4 → ℝ := ![![3, 1, 4, 2], ![1, 4, 2, 3]]
    G.Connected ∧ IsBlockCactus G ∧ ¬ G.IsClique Set.univ ∧
      (∀ i v, 0 ≤ u i v) ∧
      ∃ A : GraphPartition G 2, IsApproxMMSAllocation G (by omega : 0 < 2) u (1 / 2) A := by
  have hconn : (SimpleGraph.cycleGraph 4).Connected := SimpleGraph.connected_cycleGraph_add_one
  have hBC : IsBlockCactus (SimpleGraph.cycleGraph 4) := isBlockCactus_cycleGraph_four
  have hnotcl : ¬ (SimpleGraph.cycleGraph 4).IsClique Set.univ := by
    intro hcl
    have h02 : (SimpleGraph.cycleGraph 4).Adj 0 2 :=
      hcl (Set.mem_univ _) (Set.mem_univ _) (by decide)
    exact (by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 0 2) h02
  let u : Fin 2 → Fin 4 → ℝ := ![![3, 1, 4, 2], ![1, 4, 2, 3]]
  have hu : ∀ i v, 0 ≤ u i v := by
    intro i v; fin_cases i <;> fin_cases v <;> norm_num [u]
  exact ⟨hconn, hBC, hnotcl, hu,
    exists_half_mmsAllocation_of_isBlockCactus hconn hBC (by omega) hu⟩

/-- Non-degenerate joint-hypothesis witness for **Theorem 3** (`CompleteMultipartite.lean`):
`cycleGraph 4 ≅ K_{2, 2}` is a non-complete complete multipartite graph with 2 parts, and with 2
distinct agents admits a `(1 / 4)`-mms-allocation. -/
theorem witness_completeMultipartite_theorem3 :
    let G := SimpleGraph.cycleGraph 4
    let u : Fin 2 → Fin 4 → ℝ := ![![3, 1, 4, 2], ![1, 4, 2, 3]]
    ∃ hG : G.IsCompleteMultipartite,
      2 ≤ Nat.card (Quotient hG.setoid) ∧ ¬ G.IsClique Set.univ ∧
      (∀ i v, 0 ≤ u i v) ∧
      ∃ A : GraphPartition G 2, IsApproxMMSAllocation G (by omega : 0 < 2) u (1 / 4) A := by
  have hG : (SimpleGraph.cycleGraph 4).IsCompleteMultipartite :=
    ⟨fun a b c hab hbc ↦ by revert hab hbc; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide⟩
  have hparts : 2 ≤ Nat.card (Quotient hG.setoid) :=
    (two_le_natCard_quotient_iff_exists_adj hG).mpr ⟨0, 1, by decide⟩
  have hnotcl : ¬ (SimpleGraph.cycleGraph 4).IsClique Set.univ := by
    intro hcl
    exact (by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 0 2)
      (hcl (Set.mem_univ _) (Set.mem_univ _) (by decide))
  let u : Fin 2 → Fin 4 → ℝ := ![![3, 1, 4, 2], ![1, 4, 2, 3]]
  have hu : ∀ i v, 0 ≤ u i v := by
    intro i v; fin_cases i <;> fin_cases v <;> norm_num [u]
  exact ⟨hG, hparts, hnotcl, hu,
    exists_quarter_mmsAllocation_of_isCompleteMultipartite hG hparts (by omega) hu⟩

/-- Non-degenerate joint-hypothesis witness for **Theorem 4** and **Corollary 1**
(`SplitGraphs.lean`): the 4-vertex connected non-complete split graph `pathGraph 4` with 3 agents
of 2 distinct types admits both the Theorem 4 (`k = 1`) and Corollary 1 (`p = 2`) allocations. -/
theorem witness_split_theorem4_and_corollary1 :
    let G := SimpleGraph.pathGraph 4
    let u : Fin 3 → Fin 4 → ℝ := ![![2, 1, 3, 2], ![2, 1, 3, 2], ![1, 3, 2, 4]]
    G.IsSplit ∧ G.Connected ∧ ¬ G.IsClique Set.univ ∧
      (∀ i v, 0 ≤ u i v) ∧ HasAtMostTypes u 2 ∧
      (∃ A : GraphPartition G 3,
        IsApproxMMSAllocation G (by omega : 0 < 3) u (3 / (7 * (2 : ℝ) ^ 1 - 3)) A) ∧
      (∃ A : GraphPartition G 3,
        IsApproxMMSAllocation G (by omega : 0 < 3) u (3 / (14 * (2 : ℝ) - 17)) A) := by
  have hSplit : (SimpleGraph.pathGraph 4).IsSplit := SimpleGraph.isSplit_pathGraph_four
  have hconn : (SimpleGraph.pathGraph 4).Connected :=
    (SimpleGraph.isTree_pathGraph.mpr (by decide : 4 ≠ 0)).connected
  have hnotcl : ¬ (SimpleGraph.pathGraph 4).IsClique Set.univ := by
    intro hcl
    have h02 := hcl (Set.mem_univ (0 : Fin 4)) (Set.mem_univ (2 : Fin 4)) (by decide)
    rw [SimpleGraph.pathGraph_adj] at h02
    omega
  let u : Fin 3 → Fin 4 → ℝ := ![![2, 1, 3, 2], ![2, 1, 3, 2], ![1, 3, 2, 4]]
  have hu : ∀ i v, 0 ≤ u i v := by
    intro i v; fin_cases i <;> fin_cases v <;> norm_num [u]
  have ht2 : HasAtMostTypes u 2 := by
    rw [hasAtMostTypes_iff]
    have hsub : Set.range u ⊆ {u 0, u 2} := by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    calc (Set.range u).ncard ≤ ({u 0, u 2} : Set (Fin 4 → ℝ)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := by
          have := Set.ncard_insert_le (u 0) ({u 2} : Set (Fin 4 → ℝ))
          rw [Set.ncard_singleton] at this
          omega
  exact ⟨hSplit, hconn, hnotcl, hu, ht2,
    exists_mmsAllocation_of_isSplit hSplit hconn (by omega) 1 hu (by simpa using ht2),
    exists_mmsAllocation_of_isSplit_types hSplit hconn (by omega) (by omega : 1 < 2) hu ht2⟩

end NonVacuityWitnesses

end Papers.arxiv_2508_06343
