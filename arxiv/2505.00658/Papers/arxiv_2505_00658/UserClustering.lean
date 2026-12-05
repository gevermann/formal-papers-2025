module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Saif, Shahrokh Valaee, "RIS
   Partitioning and User Clustering for Resilient Non-Orthogonal Multiple Access UAV Networks",
   arXiv:2505.00658 (v1), https://arxiv.org/abs/2505.00658v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2505_00658.ProblemFormulation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# RIS-Aided Link Selection: UE-RIS-UAV Clustering and Complexity (`arXiv:2505.00658v1`)

This module formalizes the two-stage UE-RIS-UAV clustering procedure and computational complexity
analysis for solving the clustering subproblem $\mathcal{P}^{\mathrm{sum}}_1$ from Section IV of
Mohammed Saif and Shahrokh Valaee, *"RIS Partitioning and User Clustering for Resilient
Non-Orthogonal Multiple Access UAV Networks"* (`arXiv:2505.00658v1`), in Lean under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2505_00658.candidateUAVSet`, `Papers.arxiv_2505_00658.candidateUAVSetAny`,
  `Papers.arxiv_2505_00658.IsAscendingSelection`,
  `Papers.arxiv_2505_00658.IsDescendingSelection`,
  `Papers.arxiv_2505_00658.IsReliabilityTopSelection`,
  `Papers.arxiv_2505_00658.IsMostReliableUAVSelection`: communication-radius UAV filtering,
  monotone and antitone top-$N$ selection predicates, and UAV reliability selections.
* `Papers.arxiv_2505_00658.IsClosestRIS`, `Papers.arxiv_2505_00658.uavRISMatrix`,
  `Papers.arxiv_2505_00658.closestUAVRISMatrix`,
  `Papers.arxiv_2505_00658.exists_closestAvailableRIS_matching`,
  `Papers.arxiv_2505_00658.exists_step1_uav_ris_clustering`: greedy closest-available-RIS
  matching, binary RIS-UAV association matrices, and `ConstraintC4`–`ConstraintC6` satisfaction.
* `Papers.arxiv_2505_00658.candidateUESet`, `Papers.arxiv_2505_00658.candidateUESetAny`,
  `Papers.arxiv_2505_00658.directLinkRSS`, `Papers.arxiv_2505_00658.ueRoundSlice`,
  `Papers.arxiv_2505_00658.tempAdmitCluster`, `Papers.arxiv_2505_00658.nomaAdmissionUtility`,
  `Papers.arxiv_2505_00658.nomaApproxSINRUtility`: UE range filtering, direct-link RSS sorting,
  disjoint $R$-element round slicing, and sum-SINR admission utilities wired to `approxSINR`.
* `Papers.arxiv_2505_00658.exists_optimal_round_lsa_admission`,
  `Papers.arxiv_2505_00658.multiRoundCluster`, `Papers.arxiv_2505_00658.partialCluster`,
  `Papers.arxiv_2505_00658.exists_algorithm2_noma_clustering`,
  `Papers.arxiv_2505_00658.algorithm2_joint_clustering_constraints`: per-round optimal LSA
  admission, multi-round NOMA cluster families, inductive multi-round optimal LSA clustering, and
  joint satisfaction of binary integrality and `ConstraintC1`–`ConstraintC6`.
* `Papers.arxiv_2505_00658.utilityEvalCount`, `Papers.arxiv_2505_00658.lsaRoundComplexity`,
  `Papers.arxiv_2505_00658.algorithm2SingleLSABound`,
  `Papers.arxiv_2505_00658.algorithm2ComplexityBound`,
  `Papers.arxiv_2505_00658.isBigO_algorithm2SingleLSABound_uniform`,
  `Papers.arxiv_2505_00658.isBigO_algorithm2ComplexityBound_uniform`: exact operation counts,
  uniform-slice closed forms, and asymptotic $\mathcal{O}(R^3)$ bounds.

## Source correspondence

* Section IV, UAV-RIS clustering (, line 626, Algorithm 2
  lines 664–673): `candidateUAVSet`, `candidateUAVSetAny`, `IsAscendingSelection`,
  `IsDescendingSelection`, `IsReliabilityTopSelection`, `IsMostReliableUAVSelection`,
  `IsClosestRIS`, `uavRISMatrix`, `closestUAVRISMatrix`, `exists_closestAvailableRIS_matching`,
  `exists_step1_uav_ris_clustering`.
* Section IV, UE NOMA clustering with size $U_r$ (lines 628–648, Equation (21) ,
  Algorithm 2 lines 675–718): `candidateUESet`, `candidateUESetAny`, `directLinkRSS`,
  `ueRoundIndex`, `ueRoundSlice`, `card_ueRoundSlice`, `disjoint_ueRoundSlice`,
  `ueRoundSlice_metric_le_of_lt`, `tempAdmitCluster`, `nomaAdmissionUtility`,
  `nomaApproxSINRUtility`, `exists_optimal_round_lsa_admission`, `multiRoundCluster`,
  `card_multiRoundCluster`, `disjoint_multiRoundCluster`, `multiRoundNOMA_Z_eq_ite_mem_cluster`,
  `partialCluster`, `exists_algorithm2_noma_clustering`, `algorithm2_joint_clustering_constraints`,
  `algorithm2_isFeasibleClusteringSubproblem`.
* Section IV, Computational complexity (lines 650–654): `utilityEvalCount`, `lsaRoundComplexity`,
  `algorithm2SingleLSABound`, `algorithm2ComplexityBound`, `utilityEvalCount_uniform`,
  `algorithm2SingleLSABound_uniform`, `algorithm2ComplexityBound_uniform`,
  `isBigO_utilityEvalCount_uniform`, `isBigO_algorithm2SingleLSABound_uniform`,
  `isBigO_algorithm2ComplexityBound_uniform`, `isBigO_algorithm2ComplexityBound_of_linear_slice`.

## Statement Discrepancies and Repairs

1. Section III-B (line 503) defines higher $C_a$ as higher node reliability and Section IV
   (line 626) assigns the most reliable UAVs to RISs, whereas lines 626 and 667 write
   `SortAscend(C_a)`; similarly, line 628 sorts UEs in ascending order of direct-link RSS to
   prioritize weak links, whereas line 678 writes `SortDescend(RSS)`. Both ascending and
   descending selection predicates and existence theorems are formalized.
2. In Algorithm 2, line 706 writes `r = 1 : r` for `r = 1 : R`, line 713 writes $\gamma^{(r)}_u$
   for summand $\gamma^{(r)}_j$ over $j \in \mathcal{Q}_r$, and line 717 writes $\mathbf{O}_u$ for
   $\mathbf{O}_i$. In line 653, $\mathcal{O}(\sum_{i=1}^{U_r-1} R I_i + R + (\max(R, I_i))^3)$
   leaves $i$ unquantified in the cubic term; both `algorithm2SingleLSABound` and
   `algorithm2ComplexityBound` are formalized and proved $\mathcal{O}(R^3)$ for $I_i = R$.
-/

public section

namespace Papers.arxiv_2505_00658

open scoped BigOperators

/-! ### Section IV, Step 1: Range Filtering, Reliability Selection, and UAV-RIS Clustering -/

/-- Range-filtered candidate UAV set within communication radius `R_RA` of all RISs in `R_set`. -/
noncomputable def candidateUAVSet {ρ V : Type*} (R_set : Finset ρ) (A_set : Finset V)
    (d_ra : ρ → V → ℝ) (R_RA : ℝ) : Finset V :=
  @Finset.filter V (fun a ↦ ∀ r ∈ R_set, d_ra r a ≤ R_RA) (Classical.decPred _) A_set
/-- Definitional unfolding of `candidateUAVSet`. -/
theorem candidateUAVSet_def {ρ V : Type*} (R_set : Finset ρ) (A_set : Finset V)
    (d_ra : ρ → V → ℝ) (R_RA : ℝ) : candidateUAVSet R_set A_set d_ra R_RA =
      @Finset.filter V (fun a ↦ ∀ r ∈ R_set, d_ra r a ≤ R_RA) (Classical.decPred _) A_set := by rfl
/-- Membership characterization for `candidateUAVSet`. -/
@[simp] theorem mem_candidateUAVSet_iff {ρ V : Type*} {R_set : Finset ρ} {A_set : Finset V}
    {d_ra : ρ → V → ℝ} {R_RA : ℝ} {a : V} :
    a ∈ candidateUAVSet R_set A_set d_ra R_RA ↔ a ∈ A_set ∧ ∀ r ∈ R_set, d_ra r a ≤ R_RA := by
  simp [candidateUAVSet]
/-- Every candidate UAV in `candidateUAVSet` belongs to `A_set`. -/
theorem candidateUAVSet_subset {ρ V : Type*} (R_set : Finset ρ) (A_set : Finset V)
    (d_ra : ρ → V → ℝ) (R_RA : ℝ) : candidateUAVSet R_set A_set d_ra R_RA ⊆ A_set := by
  exact fun _ ha ↦ (mem_candidateUAVSet_iff.mp ha).1

/-- Existential range-filtered candidate UAV set within radius `R_RA` of at least one RIS. -/
noncomputable def candidateUAVSetAny {ρ V : Type*} (R_set : Finset ρ) (A_set : Finset V)
    (d_ra : ρ → V → ℝ) (R_RA : ℝ) : Finset V :=
  @Finset.filter V (fun a ↦ ∃ r ∈ R_set, d_ra r a ≤ R_RA) (Classical.decPred _) A_set
/-- Definitional unfolding of `candidateUAVSetAny`. -/
theorem candidateUAVSetAny_def {ρ V : Type*} (R_set : Finset ρ) (A_set : Finset V)
    (d_ra : ρ → V → ℝ) (R_RA : ℝ) : candidateUAVSetAny R_set A_set d_ra R_RA =
      @Finset.filter V (fun a ↦ ∃ r ∈ R_set, d_ra r a ≤ R_RA) (Classical.decPred _) A_set := by rfl
/-- Membership characterization for `candidateUAVSetAny`. -/
@[simp] theorem mem_candidateUAVSetAny_iff {ρ V : Type*} {R_set : Finset ρ} {A_set : Finset V}
    {d_ra : ρ → V → ℝ} {R_RA : ℝ} {a : V} :
    a ∈ candidateUAVSetAny R_set A_set d_ra R_RA ↔ a ∈ A_set ∧ ∃ r ∈ R_set, d_ra r a ≤ R_RA := by
  simp [candidateUAVSetAny]
/-- When `R_set` is nonempty, `candidateUAVSet` is contained in `candidateUAVSetAny`. -/
theorem candidateUAVSet_subset_candidateUAVSetAny {ρ V : Type*} {R_set : Finset ρ}
    (hne : R_set.Nonempty) (A_set : Finset V) (d_ra : ρ → V → ℝ) (R_RA : ℝ) :
    candidateUAVSet R_set A_set d_ra R_RA ⊆ candidateUAVSetAny R_set A_set d_ra R_RA := by
  intro a ha; rcases mem_candidateUAVSet_iff.mp ha with ⟨haA, hall⟩
  rcases hne with ⟨r₀, hr₀⟩; exact mem_candidateUAVSetAny_iff.mpr ⟨haA, r₀, hr₀, hall r₀ hr₀⟩

/-- Ascending-order top-$N$ selection predicate on `pool` with respect to `metric : V → ℝ`. -/
def IsAscendingSelection {V : Type*} [DecidableEq V] (metric : V → ℝ) (pool : Finset V)
    {N : ℕ} (seq : Fin N → V) : Prop :=
  (∀ k : Fin N, seq k ∈ pool) ∧ Function.Injective seq ∧
    Monotone (fun k : Fin N ↦ metric (seq k)) ∧
    (∀ k : Fin N, ∀ v ∈ pool, v ∉ Finset.univ.image seq → metric (seq k) ≤ metric v)
/-- Definitional unfolding of `IsAscendingSelection`. -/
theorem isAscendingSelection_def {V : Type*} [DecidableEq V] (metric : V → ℝ) (pool : Finset V)
    {N : ℕ} (seq : Fin N → V) : IsAscendingSelection metric pool seq =
      ((∀ k : Fin N, seq k ∈ pool) ∧ Function.Injective seq ∧
        Monotone (fun k : Fin N ↦ metric (seq k)) ∧
        (∀ k : Fin N, ∀ v ∈ pool, v ∉ Finset.univ.image seq → metric (seq k) ≤ metric v)) := by rfl
/-- Equivalence characterization of `IsAscendingSelection`. -/
@[simp] theorem isAscendingSelection_iff {V : Type*} [DecidableEq V] (metric : V → ℝ)
    (pool : Finset V) {N : ℕ} (seq : Fin N → V) : IsAscendingSelection metric pool seq ↔
      (∀ k : Fin N, seq k ∈ pool) ∧ Function.Injective seq ∧
        Monotone (fun k : Fin N ↦ metric (seq k)) ∧
        (∀ k : Fin N, ∀ v ∈ pool, v ∉ Finset.univ.image seq → metric (seq k) ≤ metric v) := by rfl

/-- Existence of an ascending-order top-$N$ selection from any pool of cardinality at least $N$. -/
theorem exists_isAscendingSelection {V : Type*} [DecidableEq V] (metric : V → ℝ)
    (pool : Finset V) {N : ℕ} (hN : N ≤ pool.card) :
    ∃ seq : Fin N → V, IsAscendingSelection metric pool seq := by
  induction N with
  | zero =>
    exact ⟨Fin.elim0, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
      fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨seq₀, hmem₀, hinj₀, hmono₀, hdom₀⟩ := ih (Nat.le_of_succ_le hN)
    let S : Finset V := Finset.univ.image seq₀
    have hS_card : S.card = n := by rw [Finset.card_image_of_injective _ hinj₀, Finset.card_fin]
    have hne : (pool \ S).Nonempty := by
      rw [Finset.sdiff_nonempty]; intro hsub; have := Finset.card_le_card hsub; omega
    obtain ⟨v_min, hv_mem, hv_min⟩ := Finset.exists_min_image (pool \ S) metric hne
    obtain ⟨hv_pool, hv_not_S⟩ := Finset.mem_sdiff.mp hv_mem
    let seq : Fin (n + 1) → V := Fin.snoc seq₀ v_min
    have himg : Finset.univ.image seq = insert v_min S := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, S, seq]
      constructor
      · rintro ⟨k, rfl⟩
        induction k using Fin.lastCases with
        | last => left; simp [Fin.snoc_last]
        | cast j => right; exact ⟨j, by simp [Fin.snoc_castSucc]⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨Fin.last n, by simp [Fin.snoc_last]⟩
        · exact ⟨j.castSucc, by simp [Fin.snoc_castSucc]⟩
    refine ⟨seq, fun k ↦ ?_, fun k₁ k₂ heq ↦ ?_, fun k₁ k₂ hle ↦ ?_, fun k v hv_p hv_not_img ↦ ?_⟩
    · induction k using Fin.lastCases with
      | last => simp only [seq, Fin.snoc_last]; exact hv_pool
      | cast j => simp only [seq, Fin.snoc_castSucc]; exact hmem₀ j
    · induction k₁ using Fin.lastCases with
      | last =>
        induction k₂ using Fin.lastCases with
        | last => rfl
        | cast j₂ =>
          simp only [seq, Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact False.elim (hv_not_S (Finset.mem_image.mpr ⟨j₂, Finset.mem_univ j₂, heq.symm⟩))
      | cast j₁ =>
        induction k₂ using Fin.lastCases with
        | last =>
          simp only [seq, Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact False.elim (hv_not_S (Finset.mem_image.mpr ⟨j₁, Finset.mem_univ j₁, heq⟩))
        | cast j₂ =>
          simp only [seq, Fin.snoc_castSucc] at heq; exact congrArg Fin.castSucc (hinj₀ heq)
    · induction k₁ using Fin.lastCases with
      | last =>
        have hk₂ : k₂ = Fin.last n := le_antisymm (Fin.le_last k₂) hle
        subst hk₂; exact le_rfl
      | cast j₁ =>
        induction k₂ using Fin.lastCases with
        | last =>
          simp only [seq, Fin.snoc_castSucc, Fin.snoc_last]; exact hdom₀ j₁ v_min hv_pool hv_not_S
        | cast j₂ =>
          simp only [seq, Fin.snoc_castSucc]; exact hmono₀ (Fin.castSucc_le_castSucc_iff.mp hle)
    · rw [himg, Finset.mem_insert, not_or] at hv_not_img
      induction k using Fin.lastCases with
      | last =>
        simp only [seq, Fin.snoc_last]; exact hv_min v (Finset.mem_sdiff.mpr ⟨hv_p, hv_not_img.2⟩)
      | cast j => simp only [seq, Fin.snoc_castSucc]; exact hdom₀ j v hv_p hv_not_img.2

/-- Descending-order top-$N$ selection predicate on `pool` with respect to `metric : V → ℝ`. -/
def IsDescendingSelection {V : Type*} [DecidableEq V] (metric : V → ℝ) (pool : Finset V)
    {N : ℕ} (seq : Fin N → V) : Prop :=
  (∀ k : Fin N, seq k ∈ pool) ∧ Function.Injective seq ∧
    Antitone (fun k : Fin N ↦ metric (seq k)) ∧
    (∀ k : Fin N, ∀ v ∈ pool, v ∉ Finset.univ.image seq → metric v ≤ metric (seq k))
/-- Definitional unfolding of `IsDescendingSelection`. -/
theorem isDescendingSelection_def {V : Type*} [DecidableEq V] (metric : V → ℝ) (pool : Finset V)
    {N : ℕ} (seq : Fin N → V) : IsDescendingSelection metric pool seq =
      ((∀ k : Fin N, seq k ∈ pool) ∧ Function.Injective seq ∧
        Antitone (fun k : Fin N ↦ metric (seq k)) ∧
        (∀ k : Fin N, ∀ v ∈ pool, v ∉ Finset.univ.image seq → metric v ≤ metric (seq k))) := by rfl
/-- Equivalence characterization of `IsDescendingSelection`. -/
@[simp] theorem isDescendingSelection_iff {V : Type*} [DecidableEq V] (metric : V → ℝ)
    (pool : Finset V) {N : ℕ} (seq : Fin N → V) : IsDescendingSelection metric pool seq ↔
      (∀ k : Fin N, seq k ∈ pool) ∧ Function.Injective seq ∧
        Antitone (fun k : Fin N ↦ metric (seq k)) ∧
        (∀ k : Fin N, ∀ v ∈ pool, v ∉ Finset.univ.image seq → metric v ≤ metric (seq k)) := by rfl
/-- Duality between descending selection with `metric` and ascending selection with `-metric`. -/
theorem isDescendingSelection_iff_neg {V : Type*} [DecidableEq V] (metric : V → ℝ)
    (pool : Finset V) {N : ℕ} (seq : Fin N → V) :
    IsDescendingSelection metric pool seq ↔ IsAscendingSelection (fun v ↦ -metric v) pool seq := by
  simp only [isDescendingSelection_iff, isAscendingSelection_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact ⟨fun h _ _ hle ↦ neg_le_neg (h hle), fun h _ _ hle ↦ neg_le_neg_iff.mp (h hle)⟩
  · exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ neg_le_neg_iff.symm
/-- Existence of a descending-order top-$N$ selection from any pool of cardinality at least $N$. -/
theorem exists_isDescendingSelection {V : Type*} [DecidableEq V] (metric : V → ℝ)
    (pool : Finset V) {N : ℕ} (hN : N ≤ pool.card) :
    ∃ seq : Fin N → V, IsDescendingSelection metric pool seq := by
  obtain ⟨seq, hseq⟩ := exists_isAscendingSelection (fun v ↦ -metric v) pool hN
  exact ⟨seq, (isDescendingSelection_iff_neg metric pool seq).mpr hseq⟩

/-- UAV reliability-ascending selection of $R$ distinct candidate UAVs in `A₀`. -/
def IsReliabilityTopSelection {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (A₀ : Finset V) (R : ℕ) (A_sel : Finset V) : Prop :=
  A_sel ⊆ A₀ ∧ A_sel.card = R ∧
    ∀ a ∈ A_sel, ∀ a' ∈ A₀, a' ∉ A_sel → nodeReliability W a ≤ nodeReliability W a'
/-- Definitional unfolding of `IsReliabilityTopSelection`. -/
theorem isReliabilityTopSelection_def {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (A₀ : Finset V) (R : ℕ) (A_sel : Finset V) :
    IsReliabilityTopSelection W A₀ R A_sel = (A_sel ⊆ A₀ ∧ A_sel.card = R ∧
      ∀ a ∈ A_sel, ∀ a' ∈ A₀, a' ∉ A_sel → nodeReliability W a ≤ nodeReliability W a') := by rfl
/-- Equivalence characterization of `IsReliabilityTopSelection`. -/
@[simp] theorem isReliabilityTopSelection_iff {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (A₀ : Finset V) (R : ℕ) (A_sel : Finset V) :
    IsReliabilityTopSelection W A₀ R A_sel ↔ A_sel ⊆ A₀ ∧ A_sel.card = R ∧
      ∀ a ∈ A_sel, ∀ a' ∈ A₀, a' ∉ A_sel → nodeReliability W a ≤ nodeReliability W a' := by rfl
/-- Existence of `A_sel` satisfying `IsReliabilityTopSelection` when $R \le |\mathcal{A}_0|$. -/
theorem exists_isReliabilityTopSelection {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (A₀ : Finset V) {R : ℕ} (hR : R ≤ A₀.card) :
    ∃ A_sel : Finset V, IsReliabilityTopSelection W A₀ R A_sel := by
  obtain ⟨seq, hmem, hinj, _, hdom⟩ := exists_isAscendingSelection (nodeReliability W) A₀ hR
  refine ⟨Finset.univ.image seq, fun a ha ↦ ?_, ?_, fun a ha a' ha' hnot ↦ ?_⟩
  · rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩; exact hmem k
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩; exact hdom k a' ha' hnot

/-- Most-reliable UAV selection predicate: `A_sel` consists of $R$ distinct candidate UAVs in `A₀`
whose node reliability $C_a$ is at least that of every unselected candidate UAV in `A₀`. -/
def IsMostReliableUAVSelection {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (A₀ : Finset V) (R : ℕ) (A_sel : Finset V) : Prop :=
  A_sel ⊆ A₀ ∧ A_sel.card = R ∧
    ∀ a ∈ A_sel, ∀ a' ∈ A₀, a' ∉ A_sel → nodeReliability W a' ≤ nodeReliability W a
/-- Definitional unfolding of `IsMostReliableUAVSelection`. -/
theorem isMostReliableUAVSelection_def {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (A₀ : Finset V) (R : ℕ) (A_sel : Finset V) :
    IsMostReliableUAVSelection W A₀ R A_sel = (A_sel ⊆ A₀ ∧ A_sel.card = R ∧
      ∀ a ∈ A_sel, ∀ a' ∈ A₀, a' ∉ A_sel → nodeReliability W a' ≤ nodeReliability W a) := by rfl
/-- Equivalence characterization of `IsMostReliableUAVSelection`. -/
@[simp] theorem isMostReliableUAVSelection_iff {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (A₀ : Finset V) (R : ℕ) (A_sel : Finset V) :
    IsMostReliableUAVSelection W A₀ R A_sel ↔ A_sel ⊆ A₀ ∧ A_sel.card = R ∧
      ∀ a ∈ A_sel, ∀ a' ∈ A₀, a' ∉ A_sel → nodeReliability W a' ≤ nodeReliability W a := by rfl
/-- Under `IsMostReliableUAVSelection`, no unselected UAV in `A₀` is strictly more reliable than
any selected UAV in `A_sel`. -/
theorem not_isMoreReliable_of_isMostReliableUAVSelection {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {A₀ : Finset V} {R : ℕ} {A_sel : Finset V}
    (h : IsMostReliableUAVSelection W A₀ R A_sel)
    {a a' : V} (ha : a ∈ A_sel) (ha' : a' ∈ A₀) (hnot : a' ∉ A_sel) :
    ¬ IsMoreReliable W a' a := by
  rw [isMoreReliable_iff, not_lt]; exact h.2.2 a ha a' ha' hnot
/-- Existence of `A_sel` satisfying `IsMostReliableUAVSelection` when $R \le |\mathcal{A}_0|$. -/
theorem exists_isMostReliableUAVSelection {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (A₀ : Finset V) {R : ℕ} (hR : R ≤ A₀.card) :
    ∃ A_sel : Finset V, IsMostReliableUAVSelection W A₀ R A_sel := by
  obtain ⟨seq, hmem, hinj, _, hdom⟩ := exists_isDescendingSelection (nodeReliability W) A₀ hR
  refine ⟨Finset.univ.image seq, fun a ha ↦ ?_, ?_, fun a ha a' ha' hnot ↦ ?_⟩
  · rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩; exact hmem k
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩; exact hdom k a' ha' hnot

/-- Closest-RIS predicate minimizing $d_{r,a}$ to UAV $a$ over candidate RIS pool `R_cand`. -/
def IsClosestRIS {ρ V : Type*} (R_cand : Finset ρ) (d_ra : ρ → V → ℝ) (a : V) (r : ρ) : Prop :=
  r ∈ R_cand ∧ ∀ r' ∈ R_cand, d_ra r a ≤ d_ra r' a
/-- Definitional unfolding of `IsClosestRIS`. -/
theorem isClosestRIS_def {ρ V : Type*} (R_cand : Finset ρ) (d_ra : ρ → V → ℝ) (a : V) (r : ρ) :
    IsClosestRIS R_cand d_ra a r = (r ∈ R_cand ∧ ∀ r' ∈ R_cand, d_ra r a ≤ d_ra r' a) := by rfl
/-- Equivalence characterization of `IsClosestRIS`. -/
@[simp] theorem isClosestRIS_iff {ρ V : Type*} (R_cand : Finset ρ) (d_ra : ρ → V → ℝ) (a : V)
    (r : ρ) : IsClosestRIS R_cand d_ra a r ↔ r ∈ R_cand ∧ ∀ r' ∈ R_cand, d_ra r a ≤ d_ra r' a := by
  rfl
/-- Every nonempty finite RIS pool contains a closest RIS to any UAV $a$. -/
theorem exists_isClosestRIS {ρ V : Type*} {R_cand : Finset ρ} (hne : R_cand.Nonempty)
    (d_ra : ρ → V → ℝ) (a : V) : ∃ r : ρ, IsClosestRIS R_cand d_ra a r := by
  exact Finset.exists_min_image R_cand (fun r ↦ d_ra r a) hne

/-- Binary RIS-UAV association matrix $x^{(r)}_a$ induced by RIS-to-UAV map `uavOfRIS`. -/
def uavRISMatrix {ρ V : Type*} [DecidableEq ρ] [DecidableEq V]
    (R_set : Finset ρ) (uavOfRIS : ρ → V) (r : ρ) (a : V) : ℝ :=
  if r ∈ R_set ∧ a = uavOfRIS r then 1 else 0
/-- Definitional unfolding of `uavRISMatrix`. -/
theorem uavRISMatrix_def {ρ V : Type*} [DecidableEq ρ] [DecidableEq V]
    (R_set : Finset ρ) (uavOfRIS : ρ → V) :
    uavRISMatrix R_set uavOfRIS = fun r a ↦ if r ∈ R_set ∧ a = uavOfRIS r then 1 else 0 := by rfl
/-- Entrywise evaluation of `uavRISMatrix`. -/
@[simp] theorem uavRISMatrix_apply {ρ V : Type*} [DecidableEq ρ] [DecidableEq V]
    (R_set : Finset ρ) (uavOfRIS : ρ → V) (r : ρ) (a : V) :
    uavRISMatrix R_set uavOfRIS r a = if r ∈ R_set ∧ a = uavOfRIS r then 1 else 0 := by rfl
/-- Binary integrality ($x^{(r)}_a \in \{0, 1\}$) of `uavRISMatrix`. -/
theorem uavRISMatrix_binary {ρ V : Type*} [DecidableEq ρ] [DecidableEq V]
    (R_set : Finset ρ) (uavOfRIS : ρ → V) (r : ρ) (a : V) :
    uavRISMatrix R_set uavOfRIS r a = 0 ∨ uavRISMatrix R_set uavOfRIS r a = 1 := by
  rw [uavRISMatrix_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
/-- Nonnegativity of `uavRISMatrix`. -/
theorem uavRISMatrix_nonneg {ρ V : Type*} [DecidableEq ρ] [DecidableEq V]
    (R_set : Finset ρ) (uavOfRIS : ρ → V) (r : ρ) (a : V) :
    0 ≤ uavRISMatrix R_set uavOfRIS r a := by
  rcases uavRISMatrix_binary R_set uavOfRIS r a with h0 | h1 <;> linarith

/-- Each RIS $r \in \mathcal{R}$ is associated with at most one UAV in `A_set`. -/
theorem sum_uav_uavRISMatrix_le_one {ρ V : Type*} [DecidableEq ρ] [DecidableEq V]
    (R_set : Finset ρ) (A_set : Finset V) (uavOfRIS : ρ → V) (r : ρ) :
    ∑ a ∈ A_set, uavRISMatrix R_set uavOfRIS r a ≤ 1 := by
  by_cases hr : r ∈ R_set
  · by_cases ha : uavOfRIS r ∈ A_set
    · rw [← Finset.add_sum_erase A_set _ ha]
      simp only [uavRISMatrix_apply, hr, true_and, ↓reduceIte]
      have hrest : ∑ a ∈ A_set.erase (uavOfRIS r), (if a = uavOfRIS r then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun a ha' ↦ by simp [Finset.ne_of_mem_erase ha']
      linarith
    · have hzero : ∑ a ∈ A_set, uavRISMatrix R_set uavOfRIS r a = 0 :=
        Finset.sum_eq_zero fun a ha' ↦ by
          have hne : a ≠ uavOfRIS r := fun h ↦ ha (h ▸ ha'); simp [uavRISMatrix_apply, hne]
      linarith
  · have hzero : ∑ a ∈ A_set, uavRISMatrix R_set uavOfRIS r a = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [uavRISMatrix_apply, hr]
    linarith

/-- When `uavOfRIS` maps `R_set` into `A_set`, each RIS in `R_set` matches exactly one UAV. -/
theorem sum_uav_uavRISMatrix_eq_one {ρ V : Type*} [DecidableEq ρ] [DecidableEq V]
    {R_set : Finset ρ} {A_set : Finset V} {uavOfRIS : ρ → V}
    (hmem : ∀ r ∈ R_set, uavOfRIS r ∈ A_set) {r : ρ} (hr : r ∈ R_set) :
    ∑ a ∈ A_set, uavRISMatrix R_set uavOfRIS r a = 1 := by
  rw [← Finset.add_sum_erase A_set _ (hmem r hr)]
  simp only [uavRISMatrix_apply, hr, true_and, ↓reduceIte]
  have hrest : ∑ a ∈ A_set.erase (uavOfRIS r), (if a = uavOfRIS r then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun a ha' ↦ by simp [Finset.ne_of_mem_erase ha']
  linarith

/-- An injective RIS-to-UAV matching `uavOfRIS` on `R_set` satisfies `ConstraintC4`. -/
theorem uavRISMatrix_satisfies_constraintC4 {ρ V : Type*} [DecidableEq ρ] [DecidableEq V]
    (R_set : Finset ρ) (A_set : Finset V) {uavOfRIS : ρ → V}
    (hInj : Set.InjOn uavOfRIS (R_set : Set ρ)) :
    ConstraintC4 R_set A_set (uavRISMatrix R_set uavOfRIS) := by
  rw [constraintC4_iff]; intro a _
  by_cases hex : ∃ r₀ ∈ R_set, a = uavOfRIS r₀
  · rcases hex with ⟨r₀, hr₀, rfl⟩
    rw [← Finset.add_sum_erase R_set _ hr₀]
    simp only [uavRISMatrix_apply, hr₀, and_self, ↓reduceIte]
    have hrest : ∑ r ∈ R_set.erase r₀,
        (if r ∈ R_set ∧ uavOfRIS r₀ = uavOfRIS r then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hval_ne : uavOfRIS r₀ ≠ uavOfRIS r := fun h ↦
          Finset.ne_of_mem_erase hr (hInj (Finset.mem_of_mem_erase hr) hr₀ h.symm)
        simp [hval_ne]
    linarith
  · push Not at hex
    have hzero : ∑ r ∈ R_set, uavRISMatrix R_set uavOfRIS r a = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by simp [uavRISMatrix_apply, hr, hex r hr]
    linarith

/-- `uavRISMatrix` satisfies `ConstraintC5` unconditionally. -/
theorem uavRISMatrix_satisfies_constraintC5 {ρ V : Type*} [DecidableEq ρ] [DecidableEq V]
    (R_set : Finset ρ) (A_set : Finset V) (uavOfRIS : ρ → V) :
    ConstraintC5 R_set A_set (uavRISMatrix R_set uavOfRIS) := by
  exact constraintC5_of_sum_uav_le_one fun r _ ↦ sum_uav_uavRISMatrix_le_one R_set A_set uavOfRIS r

/-- Combined with any UE-RIS assignment $Z \le 1$, `uavRISMatrix` satisfies `ConstraintC6`. -/
theorem uavRISMatrix_satisfies_constraintC6 {ρ V : Type*} [DecidableEq ρ] [DecidableEq V]
    (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    (uavOfRIS : ρ → V) {Z : ρ → V → ℝ} (hZ_le : ∀ r ∈ R_set, ∀ u ∈ U_set r, Z r u ≤ 1) :
    ConstraintC6 R_set U_set A_set Z (uavRISMatrix R_set uavOfRIS) := by
  exact constraintC6_of_sum_uav_le_one
    (fun r _ ↦ sum_uav_uavRISMatrix_le_one R_set A_set uavOfRIS r)
    (fun r _ a _ ↦ uavRISMatrix_nonneg R_set uavOfRIS r a) hZ_le

/-- Dual UAV-indexed closest-RIS association matrix for `risOfUAV : V → ρ` on `A_sel`. -/
def closestUAVRISMatrix {ρ V : Type*} [DecidableEq ρ] [DecidableEq V]
    (A_sel : Finset V) (risOfUAV : V → ρ) (r : ρ) (a : V) : ℝ :=
  if a ∈ A_sel ∧ r = risOfUAV a then 1 else 0
/-- Definitional unfolding of `closestUAVRISMatrix`. -/
theorem closestUAVRISMatrix_def {ρ V : Type*} [DecidableEq ρ] [DecidableEq V]
    (A_sel : Finset V) (risOfUAV : V → ρ) : closestUAVRISMatrix A_sel risOfUAV =
      fun r a ↦ if a ∈ A_sel ∧ r = risOfUAV a then 1 else 0 := by rfl
/-- Entrywise evaluation of `closestUAVRISMatrix`. -/
@[simp] theorem closestUAVRISMatrix_apply {ρ V : Type*} [DecidableEq ρ] [DecidableEq V]
    (A_sel : Finset V) (risOfUAV : V → ρ) (r : ρ) (a : V) :
    closestUAVRISMatrix A_sel risOfUAV r a = if a ∈ A_sel ∧ r = risOfUAV a then 1 else 0 := by rfl
/-- `closestUAVRISMatrix` satisfies `ConstraintC4` unconditionally. -/
theorem closestUAVRISMatrix_satisfies_constraintC4 {ρ V : Type*} [DecidableEq ρ] [DecidableEq V]
    (R_set : Finset ρ) (A_set A_sel : Finset V) (risOfUAV : V → ρ) :
    ConstraintC4 R_set A_set (closestUAVRISMatrix A_sel risOfUAV) := by
  rw [constraintC4_iff]; intro a _
  by_cases ha : a ∈ A_sel
  · by_cases hr : risOfUAV a ∈ R_set
    · rw [← Finset.add_sum_erase R_set _ hr]
      simp only [closestUAVRISMatrix_apply, ha, true_and, ↓reduceIte]
      have hrest : ∑ r ∈ R_set.erase (risOfUAV a), (if r = risOfUAV a then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun r hr' ↦ by simp [Finset.ne_of_mem_erase hr']
      linarith
    · have hzero : ∑ r ∈ R_set, closestUAVRISMatrix A_sel risOfUAV r a = 0 :=
        Finset.sum_eq_zero fun r hr' ↦ by
          have hne : r ≠ risOfUAV a := fun h ↦ hr (h ▸ hr'); simp [closestUAVRISMatrix_apply, hne]
      linarith
  · have hzero : ∑ r ∈ R_set, closestUAVRISMatrix A_sel risOfUAV r a = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [closestUAVRISMatrix_apply, ha]
    linarith

/-- Helper construction for greedy closest-available-RIS matching avoiding `Fin 0` dummy values. -/
private theorem exists_closestAvailableRIS_seq {ρ V : Type*}
    {n : ℕ} (R_rem : Finset ρ) (hcard : R_rem.card = n) (a_sub : Fin n → V) (d_ra : ρ → V → ℝ) :
    ∃ r_seq : Fin n → ρ, (∀ k : Fin n, r_seq k ∈ R_rem) ∧ Function.Injective r_seq ∧
      (∀ (k : Fin n), ∀ r' ∈ R_rem, (∀ j : Fin n, j < k → r' ≠ r_seq j) →
        d_ra (r_seq k) (a_sub k) ≤ d_ra r' (a_sub k)) := by
  classical
  induction n generalizing R_rem with
  | zero => exact ⟨Fin.elim0, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  | succ m ih =>
    have hne : R_rem.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := exists_isClosestRIS hne d_ra (a_sub 0)
    have hcard_erase : (R_rem.erase r₀).card = m := by
      rw [Finset.card_erase_of_mem hr₀_mem, hcard]; rfl
    obtain ⟨r_tail, htail_mem, htail_inj, htail_min⟩ :=
      ih (R_rem.erase r₀) hcard_erase (fun j : Fin m ↦ a_sub j.succ)
    let r_seq : Fin (m + 1) → ρ := Fin.cons r₀ r_tail
    refine ⟨r_seq, fun k ↦ ?_, fun k₁ k₂ heq ↦ ?_, fun k r' hr' hunused ↦ ?_⟩
    · refine Fin.cases ?_ ?_ k
      · simp only [r_seq, Fin.cons_zero]; exact hr₀_mem
      · intro j; simp only [r_seq, Fin.cons_succ]; exact Finset.mem_of_mem_erase (htail_mem j)
    · induction k₁ using Fin.cases with
      | zero =>
        induction k₂ using Fin.cases with
        | zero => rfl
        | succ j₂ =>
          simp only [r_seq, Fin.cons_zero, Fin.cons_succ] at heq
          exact False.elim ((Finset.ne_of_mem_erase (htail_mem j₂)) heq.symm)
      | succ j₁ =>
        induction k₂ using Fin.cases with
        | zero =>
          simp only [r_seq, Fin.cons_zero, Fin.cons_succ] at heq
          exact False.elim ((Finset.ne_of_mem_erase (htail_mem j₁)) heq)
        | succ j₂ =>
          simp only [r_seq, Fin.cons_succ] at heq; exact congrArg Fin.succ (htail_inj heq)
    · induction k using Fin.cases with
      | zero => simp only [r_seq, Fin.cons_zero]; exact hr₀_min r' hr'
      | succ j =>
        have hr'_ne_r₀ : r' ≠ r₀ := by simpa [r_seq] using hunused 0 (Fin.succ_pos j)
        simp only [r_seq, Fin.cons_succ]
        refine htail_min j r' (Finset.mem_erase.mpr ⟨hr'_ne_r₀, hr'⟩) fun j' hj' ↦ ?_
        simpa [r_seq] using hunused j'.succ (Fin.succ_lt_succ_iff.mpr hj')

/-- Constructive greedy closest-available-RIS one-to-one matching for $R = |\mathcal{R}|$ distinct
selected UAVs `a_seq : Fin R → V` in `A_set`. -/
theorem exists_closestAvailableRIS_matching {ρ V : Type*} [DecidableEq ρ] [DecidableEq V]
    [Nonempty V] (R_set : Finset ρ) (A_set : Finset V) {R : ℕ} (hR : R_set.card = R)
    (a_seq : Fin R → V) (ha_mem : ∀ k : Fin R, a_seq k ∈ A_set)
    (ha_inj : Function.Injective a_seq) (d_ra : ρ → V → ℝ) :
    ∃ (r_seq : Fin R → ρ) (uavOfRIS : ρ → V),
      (∀ k : Fin R, r_seq k ∈ R_set) ∧ Function.Injective r_seq ∧
      Finset.univ.image r_seq = R_set ∧
      (∀ (k : Fin R), ∀ r' ∈ R_set, (∀ j : Fin R, j < k → r' ≠ r_seq j) →
        d_ra (r_seq k) (a_seq k) ≤ d_ra r' (a_seq k)) ∧
      (∀ k : Fin R, uavOfRIS (r_seq k) = a_seq k) ∧
      (∀ r ∈ R_set, uavOfRIS r ∈ A_set) ∧ Set.InjOn uavOfRIS (R_set : Set ρ) ∧
      ConstraintC4 R_set A_set (uavRISMatrix R_set uavOfRIS) ∧
      ConstraintC5 R_set A_set (uavRISMatrix R_set uavOfRIS) ∧
      (∀ (U_set : ρ → Finset V) (Z : ρ → V → ℝ),
        (∀ r ∈ R_set, ∀ u ∈ U_set r, Z r u ≤ 1) →
          ConstraintC6 R_set U_set A_set Z (uavRISMatrix R_set uavOfRIS)) := by
  classical
  obtain ⟨r_seq, hr_mem, hr_inj, hr_min⟩ := exists_closestAvailableRIS_seq R_set hR a_seq d_ra
  have himg_sub : Finset.univ.image r_seq ⊆ R_set := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩; exact hr_mem k
  have himg_card : (Finset.univ.image r_seq).card = R_set.card := by
    rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin, hR]
  have himg_eq : Finset.univ.image r_seq = R_set :=
    Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
  let v₀ : V := Classical.choice ‹Nonempty V›
  let uavOfRIS : ρ → V := fun r ↦
    if hr : ∃ k : Fin R, r_seq k = r then a_seq (Classical.choose hr) else v₀
  have huav_eq : ∀ k : Fin R, uavOfRIS (r_seq k) = a_seq k := fun k ↦ by
    dsimp only [uavOfRIS]; split_ifs with hex
    · exact congrArg a_seq (hr_inj (Classical.choose_spec hex))
    · exact False.elim (hex ⟨k, rfl⟩)
  have huav_mem : ∀ r ∈ R_set, uavOfRIS r ∈ A_set := fun r hr ↦ by
    rw [← himg_eq, Finset.mem_image] at hr; rcases hr with ⟨k, _, rfl⟩
    rw [huav_eq k]; exact ha_mem k
  have huav_inj : Set.InjOn uavOfRIS (R_set : Set ρ) := fun r₁ hr₁ r₂ hr₂ heq ↦ by
    rcases Finset.mem_image.mp (himg_eq.symm ▸ hr₁) with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp (himg_eq.symm ▸ hr₂) with ⟨k₂, _, rfl⟩
    rw [huav_eq k₁, huav_eq k₂] at heq; exact congrArg r_seq (ha_inj heq)
  exact ⟨r_seq, uavOfRIS, hr_mem, hr_inj, himg_eq, hr_min, huav_eq, huav_mem, huav_inj,
    uavRISMatrix_satisfies_constraintC4 R_set A_set huav_inj,
    uavRISMatrix_satisfies_constraintC5 R_set A_set uavOfRIS,
    fun U_set Z hZ ↦ uavRISMatrix_satisfies_constraintC6 R_set U_set A_set uavOfRIS hZ⟩

/-- End-to-end UAV-RIS clustering combining range filtering, most-reliable UAV selection, and
greedy closest-available-RIS matching. -/
theorem exists_step1_uav_ris_clustering {ρ V : Type*} [DecidableEq ρ] [Fintype V]
    [DecidableEq V] [Nonempty V] (W : V → V → ℝ) (R_set : Finset ρ) (A_set : Finset V)
    {R : ℕ} (hR : R_set.card = R) (d_ra : ρ → V → ℝ) (R_RA : ℝ)
    (hcard_cand : R ≤ (candidateUAVSet R_set A_set d_ra R_RA).card) :
    ∃ (a_seq : Fin R → V) (r_seq : Fin R → ρ) (uavOfRIS : ρ → V),
      IsMostReliableUAVSelection W (candidateUAVSet R_set A_set d_ra R_RA) R
        (Finset.univ.image a_seq) ∧
      Finset.univ.image r_seq = R_set ∧ (∀ k : Fin R, uavOfRIS (r_seq k) = a_seq k) ∧
      (∀ r ∈ R_set, uavOfRIS r ∈ A_set ∧ d_ra r (uavOfRIS r) ≤ R_RA) ∧
      Set.InjOn uavOfRIS (R_set : Set ρ) ∧
      ConstraintC4 R_set A_set (uavRISMatrix R_set uavOfRIS) ∧
      ConstraintC5 R_set A_set (uavRISMatrix R_set uavOfRIS) := by
  set A₀ := candidateUAVSet R_set A_set d_ra R_RA
  obtain ⟨a_seq, ha_mem₀, ha_inj, _, ha_dom⟩ :=
    exists_isDescendingSelection (nodeReliability W) A₀ hcard_cand
  have ha_most : IsMostReliableUAVSelection W A₀ R (Finset.univ.image a_seq) := by
    refine ⟨fun a ha ↦ ?_, ?_, fun a ha a' ha' hnot ↦ ?_⟩
    · rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩; exact ha_mem₀ k
    · rw [Finset.card_image_of_injective _ ha_inj, Finset.card_fin]
    · rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩; exact ha_dom k a' ha' hnot
  have ha_memA : ∀ k : Fin R, a_seq k ∈ A_set :=
    fun k ↦ candidateUAVSet_subset R_set A_set d_ra R_RA (ha_mem₀ k)
  obtain ⟨r_seq, uavOfRIS, _, _, himg, _, huav_eq, _, huav_inj, hC4, hC5, _⟩ :=
    exists_closestAvailableRIS_matching R_set A_set hR a_seq ha_memA ha_inj d_ra
  refine ⟨a_seq, r_seq, uavOfRIS, ha_most, himg, huav_eq, fun r hr ↦ ?_, huav_inj, hC4, hC5⟩
  rcases Finset.mem_image.mp (himg.symm ▸ hr) with ⟨k, _, rfl⟩
  rw [huav_eq k]; rcases mem_candidateUAVSet_iff.mp (ha_mem₀ k) with ⟨hkA, hk_dist⟩
  exact ⟨hkA, hk_dist (r_seq k) hr⟩

/-! ### Section IV, Step 2: UE NOMA Clustering with Size $U_r$ and Multi-Round LSA -/

/-- Range-filtered candidate UE set within communication radius `R_UR` of all RISs in `R_set`. -/
noncomputable def candidateUESet {ρ V : Type*} (R_set : Finset ρ) (U_all : Finset V)
    (d_ur : V → ρ → ℝ) (R_UR : ℝ) : Finset V :=
  @Finset.filter V (fun u ↦ ∀ r ∈ R_set, d_ur u r ≤ R_UR) (Classical.decPred _) U_all
/-- Definitional unfolding of `candidateUESet`. -/
theorem candidateUESet_def {ρ V : Type*} (R_set : Finset ρ) (U_all : Finset V)
    (d_ur : V → ρ → ℝ) (R_UR : ℝ) : candidateUESet R_set U_all d_ur R_UR =
      @Finset.filter V (fun u ↦ ∀ r ∈ R_set, d_ur u r ≤ R_UR) (Classical.decPred _) U_all := by rfl
/-- Membership characterization for `candidateUESet`. -/
@[simp] theorem mem_candidateUESet_iff {ρ V : Type*} {R_set : Finset ρ} {U_all : Finset V}
    {d_ur : V → ρ → ℝ} {R_UR : ℝ} {u : V} :
    u ∈ candidateUESet R_set U_all d_ur R_UR ↔ u ∈ U_all ∧ ∀ r ∈ R_set, d_ur u r ≤ R_UR := by
  simp [candidateUESet]
/-- Every candidate UE in `candidateUESet` belongs to `U_all`. -/
theorem candidateUESet_subset {ρ V : Type*} (R_set : Finset ρ) (U_all : Finset V)
    (d_ur : V → ρ → ℝ) (R_UR : ℝ) : candidateUESet R_set U_all d_ur R_UR ⊆ U_all := by
  exact fun _ hu ↦ (mem_candidateUESet_iff.mp hu).1

/-- Existential range-filtered candidate UE set within radius `R_UR` of at least one RIS. -/
noncomputable def candidateUESetAny {ρ V : Type*} (R_set : Finset ρ) (U_all : Finset V)
    (d_ur : V → ρ → ℝ) (R_UR : ℝ) : Finset V :=
  @Finset.filter V (fun u ↦ ∃ r ∈ R_set, d_ur u r ≤ R_UR) (Classical.decPred _) U_all
/-- Definitional unfolding of `candidateUESetAny`. -/
theorem candidateUESetAny_def {ρ V : Type*} (R_set : Finset ρ) (U_all : Finset V)
    (d_ur : V → ρ → ℝ) (R_UR : ℝ) : candidateUESetAny R_set U_all d_ur R_UR =
      @Finset.filter V (fun u ↦ ∃ r ∈ R_set, d_ur u r ≤ R_UR) (Classical.decPred _) U_all := by rfl
/-- Membership characterization for `candidateUESetAny`. -/
@[simp] theorem mem_candidateUESetAny_iff {ρ V : Type*} {R_set : Finset ρ} {U_all : Finset V}
    {d_ur : V → ρ → ℝ} {R_UR : ℝ} {u : V} :
    u ∈ candidateUESetAny R_set U_all d_ur R_UR ↔ u ∈ U_all ∧ ∃ r ∈ R_set, d_ur u r ≤ R_UR := by
  simp [candidateUESetAny]
/-- When `R_set` is nonempty, `candidateUESet` is contained in `candidateUESetAny`. -/
theorem candidateUESet_subset_candidateUESetAny {ρ V : Type*} {R_set : Finset ρ}
    (hne : R_set.Nonempty) (U_all : Finset V) (d_ur : V → ρ → ℝ) (R_UR : ℝ) :
    candidateUESet R_set U_all d_ur R_UR ⊆ candidateUESetAny R_set U_all d_ur R_UR := by
  intro u hu; rcases mem_candidateUESet_iff.mp hu with ⟨huU, hall⟩
  rcases hne with ⟨r₀, hr₀⟩; exact mem_candidateUESetAny_iff.mpr ⟨huU, r₀, hr₀, hall r₀ hr₀⟩

/-- Aggregate direct-link received signal strength (RSS) from UE $u$ across UAV set `A_set`. -/
def directLinkRSS {V : Type*} (A_set : Finset V) (rss : V → V → ℝ) (u : V) : ℝ :=
  ∑ a ∈ A_set, rss u a
/-- Definitional unfolding of `directLinkRSS`. -/
theorem directLinkRSS_def {V : Type*} (A_set : Finset V) (rss : V → V → ℝ) :
    directLinkRSS A_set rss = fun u ↦ ∑ a ∈ A_set, rss u a := by rfl
/-- Evaluation of `directLinkRSS`. -/
@[simp] theorem directLinkRSS_apply {V : Type*} (A_set : Finset V) (rss : V → V → ℝ) (u : V) :
    directLinkRSS A_set rss u = ∑ a ∈ A_set, rss u a := by rfl
/-- Weakest-first (ascending direct-link RSS) selection of $U_r R$ UEs from `U_pool`. -/
theorem exists_weakestFirstUESorting {V : Type*} [DecidableEq V]
    (A_set U_pool : Finset V) (rss : V → V → ℝ) {U_r R : ℕ} (hcard : U_r * R ≤ U_pool.card) :
    ∃ u_sorted : Fin (U_r * R) → V,
      IsAscendingSelection (directLinkRSS A_set rss) U_pool u_sorted := by
  exact exists_isAscendingSelection (directLinkRSS A_set rss) U_pool hcard
/-- Strongest-first (descending direct-link RSS) selection of $U_r R$ UEs from `U_pool`. -/
theorem exists_strongestFirstUESorting {V : Type*} [DecidableEq V]
    (A_set U_pool : Finset V) (rss : V → V → ℝ) {U_r R : ℕ} (hcard : U_r * R ≤ U_pool.card) :
    ∃ u_sorted : Fin (U_r * R) → V,
      IsDescendingSelection (directLinkRSS A_set rss) U_pool u_sorted := by
  exact exists_isDescendingSelection (directLinkRSS A_set rss) U_pool hcard

/-- Flat index $i R + j \in \{0, \ldots, U_r R - 1\}$ of the $j$-th UE in round slice $i$. -/
def ueRoundIndex {U_r R : ℕ} (i : Fin U_r) (j : Fin R) : Fin (U_r * R) :=
  ⟨i.val * R + j.val,
    calc i.val * R + j.val < i.val * R + R := Nat.add_lt_add_left j.isLt (i.val * R)
      _ = (i.val + 1) * R := (Nat.succ_mul i.val R).symm
      _ ≤ U_r * R := Nat.mul_le_mul_right R (Nat.succ_le_of_lt i.isLt)⟩
/-- Value of `ueRoundIndex`. -/
@[simp] theorem val_ueRoundIndex {U_r R : ℕ} (i : Fin U_r) (j : Fin R) :
    (ueRoundIndex i j).val = i.val * R + j.val := by rfl

/-- Joint injectivity of `ueRoundIndex` in `(i, j) : Fin U_r × Fin R`. -/
theorem ueRoundIndex_injective {U_r R : ℕ} {i₁ i₂ : Fin U_r} {j₁ j₂ : Fin R}
    (heq : ueRoundIndex i₁ j₁ = ueRoundIndex i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hval : i₁.val * R + j₁.val = i₂.val * R + j₂.val := by
    simpa [val_ueRoundIndex] using congrArg Fin.val heq
  have hi : i₁.val = i₂.val := by
    rcases lt_trichotomy i₁.val i₂.val with hlt | heq_i | hgt
    · exfalso
      have hbound : i₁.val * R + j₁.val < i₂.val * R + j₂.val :=
        calc i₁.val * R + j₁.val < i₁.val * R + R := Nat.add_lt_add_left j₁.isLt _
          _ = (i₁.val + 1) * R := (Nat.succ_mul i₁.val R).symm
          _ ≤ i₂.val * R := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hlt)
          _ ≤ i₂.val * R + j₂.val := Nat.le_add_right _ _
      omega
    · exact heq_i
    · exfalso
      have hbound : i₂.val * R + j₂.val < i₁.val * R + j₁.val :=
        calc i₂.val * R + j₂.val < i₂.val * R + R := Nat.add_lt_add_left j₂.isLt _
          _ = (i₂.val + 1) * R := (Nat.succ_mul i₂.val R).symm
          _ ≤ i₁.val * R := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hgt)
          _ ≤ i₁.val * R + j₁.val := Nat.le_add_right _ _
      omega
  rw [hi] at hval; exact ⟨Fin.ext hi, Fin.ext (Nat.add_left_cancel hval)⟩

/-- Strict index ordering across rounds: if `i₁ < i₂`, round `i₁` indices precede round `i₂`. -/
theorem ueRoundIndex_lt_of_lt {U_r R : ℕ} {i₁ i₂ : Fin U_r} (hlt : i₁ < i₂) (j₁ j₂ : Fin R) :
    ueRoundIndex i₁ j₁ < ueRoundIndex i₂ j₂ := by
  rw [Fin.lt_def, val_ueRoundIndex, val_ueRoundIndex]
  calc i₁.val * R + j₁.val < i₁.val * R + R := Nat.add_lt_add_left j₁.isLt _
    _ = (i₁.val + 1) * R := (Nat.succ_mul i₁.val R).symm
    _ ≤ i₂.val * R := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hlt)
    _ ≤ i₂.val * R + j₂.val := Nat.le_add_right _ _

/-- The $i$-th round UE slice $\mathtt{U}_i = \tilde{\mathcal{U}}\{i R, \ldots, (i+1)R - 1\}$. -/
def ueRoundSlice {V : Type*} [DecidableEq V] {U_r R : ℕ}
    (u_sorted : Fin (U_r * R) → V) (i : Fin U_r) : Finset V :=
  Finset.univ.image (fun j : Fin R ↦ u_sorted (ueRoundIndex i j))
/-- Definitional unfolding of `ueRoundSlice`. -/
theorem ueRoundSlice_def {V : Type*} [DecidableEq V] {U_r R : ℕ}
    (u_sorted : Fin (U_r * R) → V) (i : Fin U_r) : ueRoundSlice u_sorted i =
      Finset.univ.image (fun j : Fin R ↦ u_sorted (ueRoundIndex i j)) := by rfl
/-- Membership characterization for `ueRoundSlice`. -/
@[simp] theorem mem_ueRoundSlice_iff {V : Type*} [DecidableEq V] {U_r R : ℕ}
    {u_sorted : Fin (U_r * R) → V} {i : Fin U_r} {u : V} :
    u ∈ ueRoundSlice u_sorted i ↔ ∃ j : Fin R, u_sorted (ueRoundIndex i j) = u := by
  simp [ueRoundSlice]
/-- For injective `u_sorted`, each round slice `ueRoundSlice u_sorted i` has cardinality $R$. -/
theorem card_ueRoundSlice {V : Type*} [DecidableEq V] {U_r R : ℕ}
    {u_sorted : Fin (U_r * R) → V} (hinj : Function.Injective u_sorted) (i : Fin U_r) :
    (ueRoundSlice u_sorted i).card = R := by
  rw [ueRoundSlice_def, Finset.card_image_of_injective]
  · exact Finset.card_fin R
  · intro j₁ j₂ heq; exact (ueRoundIndex_injective (hinj heq)).2
/-- For injective `u_sorted`, distinct round slices ($i_1 \ne i_2$) are disjoint. -/
theorem disjoint_ueRoundSlice {V : Type*} [DecidableEq V] {U_r R : ℕ}
    {u_sorted : Fin (U_r * R) → V} (hinj : Function.Injective u_sorted)
    {i₁ i₂ : Fin U_r} (hne : i₁ ≠ i₂) :
    Disjoint (ueRoundSlice u_sorted i₁) (ueRoundSlice u_sorted i₂) := by
  rw [Finset.disjoint_left]; intro u hu₁ hu₂
  rcases mem_ueRoundSlice_iff.mp hu₁ with ⟨j₁, rfl⟩
  rcases mem_ueRoundSlice_iff.mp hu₂ with ⟨j₂, heq⟩
  exact hne (ueRoundIndex_injective (hinj heq.symm)).1
/-- Under `IsAscendingSelection`, UEs in earlier round slices $i_1 < i_2$ have metric at most that
of UEs in later slices, prioritizing weak-channel UEs first. -/
theorem ueRoundSlice_metric_le_of_lt {V : Type*} [DecidableEq V] {U_r R : ℕ}
    {metric : V → ℝ} {U_pool : Finset V} {u_sorted : Fin (U_r * R) → V}
    (hasc : IsAscendingSelection metric U_pool u_sorted)
    {i₁ i₂ : Fin U_r} (hlt : i₁ < i₂) {u₁ u₂ : V}
    (hu₁ : u₁ ∈ ueRoundSlice u_sorted i₁) (hu₂ : u₂ ∈ ueRoundSlice u_sorted i₂) :
    metric u₁ ≤ metric u₂ := by
  rcases mem_ueRoundSlice_iff.mp hu₁ with ⟨j₁, rfl⟩
  rcases mem_ueRoundSlice_iff.mp hu₂ with ⟨j₂, rfl⟩
  exact hasc.2.2.1 (le_of_lt (ueRoundIndex_lt_of_lt hlt j₁ j₂))

/-- Temporary cluster $\mathcal{Q}_r = \mathcal{C}_r \cup \{u\}$ admitting UE $u$ into `C_r`. -/
def tempAdmitCluster {V : Type*} [DecidableEq V] (C_r : Finset V) (u : V) : Finset V :=
  insert u C_r
/-- Definitional unfolding of `tempAdmitCluster`. -/
theorem tempAdmitCluster_def {V : Type*} [DecidableEq V] (C_r : Finset V) (u : V) :
    tempAdmitCluster C_r u = insert u C_r := by rfl
/-- Membership characterization for `tempAdmitCluster`. -/
@[simp] theorem mem_tempAdmitCluster_iff {V : Type*} [DecidableEq V] {C_r : Finset V} {u v : V} :
    v ∈ tempAdmitCluster C_r u ↔ v = u ∨ v ∈ C_r := by exact Finset.mem_insert

/-- Cluster sum-SINR admission utility $O^{(r)}_u = \sum_{j \in \mathcal{Q}_r} \gamma^{(r)}_j$. -/
def nomaAdmissionUtility {ρ V : Type*} [DecidableEq V]
    (sinrEval : ρ → Finset V → V → ℝ) (C_r : Finset V) (r : ρ) (u : V) : ℝ :=
  ∑ j ∈ tempAdmitCluster C_r u, sinrEval r (tempAdmitCluster C_r u) j
/-- Definitional unfolding of `nomaAdmissionUtility`. -/
theorem nomaAdmissionUtility_def {ρ V : Type*} [DecidableEq V]
    (sinrEval : ρ → Finset V → V → ℝ) (C_r : Finset V) : nomaAdmissionUtility sinrEval C_r =
      fun r u ↦ ∑ j ∈ tempAdmitCluster C_r u, sinrEval r (tempAdmitCluster C_r u) j := by rfl
/-- Entrywise evaluation of `nomaAdmissionUtility`. -/
@[simp] theorem nomaAdmissionUtility_apply {ρ V : Type*} [DecidableEq V]
    (sinrEval : ρ → Finset V → V → ℝ) (C_r : Finset V) (r : ρ) (u : V) :
    nomaAdmissionUtility sinrEval C_r r u =
      ∑ j ∈ tempAdmitCluster C_r u, sinrEval r (tempAdmitCluster C_r u) j := by rfl

/-- Concrete NOMA cluster admission utility wired directly to `approxSINR`. -/
noncomputable def nomaApproxSINRUtility {ρ V : Type*} [DecidableEq V]
    (γ_tilde γ_hat : ρ → V → ℝ) (K : ℕ) (m : ℝ) (α₀ : ρ → V → ℝ)
    (C_r : Finset V) (r : ρ) (u : V) : ℝ :=
  nomaAdmissionUtility
    (fun r' Q j ↦ approxSINR Q (γ_tilde r') (γ_hat r') K m (α₀ r') j) C_r r u
/-- Definitional unfolding of `nomaApproxSINRUtility`. -/
theorem nomaApproxSINRUtility_def {ρ V : Type*} [DecidableEq V]
    (γ_tilde γ_hat : ρ → V → ℝ) (K : ℕ) (m : ℝ) (α₀ : ρ → V → ℝ) (C_r : Finset V) :
    nomaApproxSINRUtility γ_tilde γ_hat K m α₀ C_r = fun r u ↦ ∑ j ∈ tempAdmitCluster C_r u,
      approxSINR (tempAdmitCluster C_r u) (γ_tilde r) (γ_hat r) K m (α₀ r) j := by rfl
/-- Entrywise evaluation of `nomaApproxSINRUtility`. -/
@[simp] theorem nomaApproxSINRUtility_apply {ρ V : Type*} [DecidableEq V]
    (γ_tilde γ_hat : ρ → V → ℝ) (K : ℕ) (m : ℝ) (α₀ : ρ → V → ℝ)
    (C_r : Finset V) (r : ρ) (u : V) :
    nomaApproxSINRUtility γ_tilde γ_hat K m α₀ C_r r u = ∑ j ∈ tempAdmitCluster C_r u,
      approxSINR (tempAdmitCluster C_r u) (γ_tilde r) (γ_hat r) K m (α₀ r) j := by rfl
/-- Nonnegativity of `nomaApproxSINRUtility` under nonnegative SNR and moment parameters. -/
theorem nomaApproxSINRUtility_nonneg {ρ V : Type*} [DecidableEq V]
    {γ_tilde γ_hat : ρ → V → ℝ} (K : ℕ) {m : ℝ} (α₀ : ρ → V → ℝ)
    {C_r : Finset V} {r : ρ} {u : V} (hm : 0 ≤ m)
    (hγt : ∀ j ∈ tempAdmitCluster C_r u, 0 ≤ γ_tilde r j)
    (hγh : ∀ j ∈ tempAdmitCluster C_r u, 0 ≤ γ_hat r j) :
    0 ≤ nomaApproxSINRUtility γ_tilde γ_hat K m α₀ C_r r u := by
  rw [nomaApproxSINRUtility_apply]; refine Finset.sum_nonneg fun j hj ↦ ?_
  exact approxSINR_nonneg (tempAdmitCluster C_r u) K (α₀ r) j (hγt j hj) (hγh j hj)
    (fun j' hj' ↦ hγt j' (Finset.mem_of_mem_erase hj'))
    (fun j' hj' ↦ hγh j' (Finset.mem_of_mem_erase hj')) hm

/-- Per-round optimal Linear Sum Assignment (LSA) admission maximizing `lsaObjective B O_i` over
all feasible binary LSA matrices `B` when `Fintype.card ρ = I_i.card`. -/
theorem exists_optimal_round_lsa_admission {ρ V : Type*} [Fintype ρ] [DecidableEq V]
    (I_i : Finset V) (hcard : Fintype.card ρ = I_i.card) (O_i : ρ → I_i → ℝ) :
    ∃ σ_i : ρ ≃ I_i, IsFeasibleLSAMatrix (permLSAMatrix σ_i) ∧
      ∀ B : ρ → I_i → ℝ, IsFeasibleLSAMatrix B →
        lsaObjective B O_i ≤ lsaObjective (permLSAMatrix σ_i) O_i := by
  have hcard_coe : Fintype.card ρ = Fintype.card I_i := by rw [Fintype.card_coe, hcard]
  obtain ⟨σ_i, hmax⟩ := exists_optimal_permLSAMatrix ⟨Fintype.equivOfCardEq hcard_coe⟩ O_i
  exact ⟨σ_i, isFeasibleLSAMatrix_permLSAMatrix σ_i, hmax⟩

/-- Multi-round NOMA UE cluster $\mathcal{C}_r = \{\sigma_i(r) \mid i \in \mathrm{Fin}\ U_r\}$. -/
def multiRoundCluster {ρ V : Type*} [DecidableEq V] {U_r : ℕ}
    (I : Fin U_r → Finset V) (σ : (i : Fin U_r) → (ρ ≃ I i)) (r : ρ) : Finset V :=
  Finset.univ.image (fun i : Fin U_r ↦ (σ i r).val)
/-- Definitional unfolding of `multiRoundCluster`. -/
theorem multiRoundCluster_def {ρ V : Type*} [DecidableEq V] {U_r : ℕ}
    (I : Fin U_r → Finset V) (σ : (i : Fin U_r) → (ρ ≃ I i)) (r : ρ) :
    multiRoundCluster I σ r = Finset.univ.image (fun i : Fin U_r ↦ (σ i r).val) := by rfl
/-- Membership characterization for `multiRoundCluster`. -/
@[simp] theorem mem_multiRoundCluster_iff {ρ V : Type*} [DecidableEq V] {U_r : ℕ}
    {I : Fin U_r → Finset V} {σ : (i : Fin U_r) → (ρ ≃ I i)} {r : ρ} {u : V} :
    u ∈ multiRoundCluster I σ r ↔ ∃ i : Fin U_r, (σ i r).val = u := by simp [multiRoundCluster]

/-- Under pairwise disjoint per-round UE pools, `multiRoundCluster I σ r` has size $U_r$. -/
theorem card_multiRoundCluster {ρ V : Type*} [DecidableEq V] {U_r : ℕ}
    (I : Fin U_r → Finset V) (hDisj : ∀ i j : Fin U_r, i ≠ j → Disjoint (I i) (I j))
    (σ : (i : Fin U_r) → (ρ ≃ I i)) (r : ρ) : (multiRoundCluster I σ r).card = U_r := by
  rw [multiRoundCluster_def, Finset.card_image_of_injective]
  · exact Finset.card_fin U_r
  · intro i₁ i₂ heq; dsimp only at heq; by_contra hne
    exact Finset.disjoint_left.mp (hDisj i₁ i₂ hne) (σ i₁ r).property
      (by rw [heq]; exact (σ i₂ r).property)

/-- Under pairwise disjoint per-round UE pools, distinct RISs have disjoint NOMA UE clusters. -/
theorem disjoint_multiRoundCluster {ρ V : Type*} [DecidableEq V] {U_r : ℕ}
    (I : Fin U_r → Finset V) (hDisj : ∀ i j : Fin U_r, i ≠ j → Disjoint (I i) (I j))
    (σ : (i : Fin U_r) → (ρ ≃ I i)) {r₁ r₂ : ρ} (hr : r₁ ≠ r₂) :
    Disjoint (multiRoundCluster I σ r₁) (multiRoundCluster I σ r₂) := by
  rw [Finset.disjoint_left]; intro u hu₁ hu₂
  rcases mem_multiRoundCluster_iff.mp hu₁ with ⟨i₁, rfl⟩
  rcases mem_multiRoundCluster_iff.mp hu₂ with ⟨i₂, heq⟩
  by_cases hi : i₁ = i₂
  · subst hi; exact hr ((σ i₁).injective (Subtype.ext heq.symm))
  · exact Finset.disjoint_left.mp (hDisj i₁ i₂ hi) (σ i₁ r₁).property
      (by rw [← heq]; exact (σ i₂ r₂).property)

/-- Under pairwise disjoint per-round UE pools, `multiRoundNOMA_Z` equals the indicator of
`multiRoundCluster I σ r`. -/
theorem multiRoundNOMA_Z_eq_ite_mem_cluster {ρ V : Type*} [DecidableEq V] {U_r : ℕ}
    (I : Fin U_r → Finset V) (hDisj : ∀ i j : Fin U_r, i ≠ j → Disjoint (I i) (I j))
    (σ : (i : Fin U_r) → (ρ ≃ I i)) (r : ρ) (u : V) :
    multiRoundNOMA_Z I σ r u = if u ∈ multiRoundCluster I σ r then 1 else 0 := by
  rw [multiRoundNOMA_Z_def]; split_ifs with hu
  · rcases mem_multiRoundCluster_iff.mp hu with ⟨i₀, hi₀⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [hi₀.symm, ↓reduceIte]
    have hrest :
        ∑ i ∈ Finset.univ.erase i₀, (if (σ i₀ r).val = (σ i r).val then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hval_ne : (σ i₀ r).val ≠ (σ i r).val := fun hval ↦
          Finset.disjoint_left.mp (hDisj i₀ i (Finset.ne_of_mem_erase hi).symm)
            (σ i₀ r).property (by rw [hval]; exact (σ i r).property)
        simp [hval_ne]
    rw [hrest, add_zero]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : u ≠ (σ i r).val := fun h ↦ hu (mem_multiRoundCluster_iff.mpr ⟨i, h.symm⟩)
    simp [hne]

/-- Partial NOMA cluster $\mathcal{C}^{(i)}_r = \{\sigma_k(r) \mid k < i\}$ before round $i$. -/
def partialCluster {ρ V : Type*} [DecidableEq V] {U_r : ℕ}
    (I : Fin U_r → Finset V) (σ : (k : Fin U_r) → (ρ ≃ I k)) (i : Fin U_r) (r : ρ) : Finset V :=
  (Finset.univ.filter (· < i)).image (fun k : Fin U_r ↦ (σ k r).val)
/-- Definitional unfolding of `partialCluster`. -/
theorem partialCluster_def {ρ V : Type*} [DecidableEq V] {U_r : ℕ}
    (I : Fin U_r → Finset V) (σ : (k : Fin U_r) → (ρ ≃ I k)) (i : Fin U_r) (r : ρ) :
    partialCluster I σ i r =
      (Finset.univ.filter (· < i)).image (fun k : Fin U_r ↦ (σ k r).val) := by rfl
/-- Membership characterization for `partialCluster`. -/
@[simp] theorem mem_partialCluster_iff {ρ V : Type*} [DecidableEq V] {U_r : ℕ}
    {I : Fin U_r → Finset V} {σ : (k : Fin U_r) → (ρ ≃ I k)} {i : Fin U_r} {r : ρ} {u : V} :
    u ∈ partialCluster I σ i r ↔ ∃ k : Fin U_r, k < i ∧ (σ k r).val = u := by simp [partialCluster]
/-- Prior to round $0$, `partialCluster` is empty. -/
theorem partialCluster_zero {ρ V : Type*} [DecidableEq V] {U_r : ℕ} (hUr : 0 < U_r)
    (I : Fin U_r → Finset V) (σ : (k : Fin U_r) → (ρ ≃ I k)) (r : ρ) :
    partialCluster I σ ⟨0, hUr⟩ r = ∅ := by ext u; simp [Fin.lt_def]
/-- After round $0$ initialization, `partialCluster` prior to round $1$ is $\{\sigma_0(r)\}$. -/
theorem partialCluster_one {ρ V : Type*} [DecidableEq V] {U_r : ℕ} (hUr : 1 < U_r)
    (I : Fin U_r → Finset V) (σ : (k : Fin U_r) → (ρ ≃ I k)) (r : ρ) :
    partialCluster I σ ⟨1, hUr⟩ r = {(σ ⟨0, Nat.zero_lt_of_lt hUr⟩ r).val} := by
  ext u; simp only [mem_partialCluster_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk0 : k = ⟨0, Nat.zero_lt_of_lt hUr⟩ := Fin.ext (Nat.lt_one_iff.mp hk)
    rw [hk0]
  · rintro rfl; exact ⟨⟨0, Nat.zero_lt_of_lt hUr⟩, by simp [Fin.lt_def], rfl⟩
/-- Updating from round $i$ to round $i + 1$ admits $\sigma_i(r)$ into `partialCluster I σ i r`. -/
theorem partialCluster_succ {ρ V : Type*} [DecidableEq V] {U_r : ℕ}
    (I : Fin U_r → Finset V) (σ : (k : Fin U_r) → (ρ ≃ I k))
    (i : Fin U_r) (hi : i.val + 1 < U_r) (r : ρ) :
    partialCluster I σ ⟨i.val + 1, hi⟩ r =
      tempAdmitCluster (partialCluster I σ i r) (σ i r).val := by
  ext u; simp only [mem_partialCluster_iff, mem_tempAdmitCluster_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with heq | hlt
    · left; rw [Fin.ext heq]
    · right; exact ⟨k, hlt, rfl⟩
  · rintro (hu_eq | ⟨k, hk, rfl⟩)
    · exact ⟨i, Nat.lt_succ_self i.val, hu_eq.symm⟩
    · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩

/-- Inductive helper constructing round-by-round optimal LSA bijections across `n ≤ U_r` slices. -/
private theorem exists_algorithm2_noma_prefix {ρ V : Type*} [Fintype ρ] [DecidableEq V]
    {U_r R : ℕ} (hcard_ρ : Fintype.card ρ = R)
    (u_sorted : Fin (U_r * R) → V) (hu_inj : Function.Injective u_sorted)
    (γ_tilde γ_hat : ρ → V → ℝ) (K : ℕ) (m : ℝ) (α₀ : ρ → V → ℝ) (n : ℕ) (hn : n ≤ U_r) :
    ∃ σ_pre : (k : Fin n) → (ρ ≃ ueRoundSlice u_sorted ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩),
      ∀ (k : Fin n), 0 < k.val →
        ∀ B : ρ → ueRoundSlice u_sorted ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩ → ℝ,
          IsFeasibleLSAMatrix B →
          lsaObjective B (fun r u ↦ nomaApproxSINRUtility γ_tilde γ_hat K m α₀
            (partialCluster
              (fun j : Fin n ↦ ueRoundSlice u_sorted ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩)
              σ_pre k r) r u.val) ≤
          lsaObjective (permLSAMatrix (σ_pre k)) (fun r u ↦
            nomaApproxSINRUtility γ_tilde γ_hat K m α₀
              (partialCluster
                (fun j : Fin n ↦ ueRoundSlice u_sorted ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩)
                σ_pre k r) r u.val) := by
  induction n with
  | zero => exact ⟨fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  | succ d ih =>
    have hd : d ≤ U_r := Nat.le_of_succ_le hn
    obtain ⟨σ_d, hopt_d⟩ := ih hd
    let I_succ : Fin (d + 1) → Finset V :=
      fun j ↦ ueRoundSlice u_sorted ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩
    let C_curr : ρ → Finset V := fun r ↦ Finset.univ.image (fun j : Fin d ↦ (σ_d j r).val)
    have hcard_last : Fintype.card ρ = (I_succ (Fin.last d)).card := by
      rw [card_ueRoundSlice hu_inj]; exact hcard_ρ
    obtain ⟨σ_last, _, hmax_last⟩ :=
      exists_optimal_round_lsa_admission (I_succ (Fin.last d)) hcard_last
        (fun r u ↦ nomaApproxSINRUtility γ_tilde γ_hat K m α₀ (C_curr r) r u.val)
    let σ_succ : (k : Fin (d + 1)) → (ρ ≃ I_succ k) :=
      Fin.lastCases σ_last (fun j : Fin d ↦ σ_d j)
    have hpart_last : ∀ r : ρ, partialCluster I_succ σ_succ (Fin.last d) r = C_curr r := by
      intro r; ext u
      simp only [mem_partialCluster_iff, C_curr, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        induction k using Fin.lastCases with
        | last => exact False.elim (lt_irrefl _ hk)
        | cast j => refine ⟨j, ?_⟩; simp [σ_succ, Fin.lastCases_castSucc]
      · rintro ⟨j, rfl⟩
        refine ⟨j.castSucc, Fin.castSucc_lt_last j, ?_⟩; simp [σ_succ, Fin.lastCases_castSucc]
    have hpart_cast : ∀ (j : Fin d) (r : ρ),
        partialCluster I_succ σ_succ j.castSucc r = partialCluster
          (fun j' : Fin d ↦ ueRoundSlice u_sorted ⟨j'.val, Nat.lt_of_lt_of_le j'.isLt hd⟩)
          σ_d j r := by
      intro j r; ext u; simp only [mem_partialCluster_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        induction k using Fin.lastCases with
        | last => exact False.elim (not_lt_of_ge (Fin.le_last j.castSucc) hk)
        | cast j' =>
          refine ⟨j', Fin.castSucc_lt_castSucc_iff.mp hk, ?_⟩; simp [σ_succ, Fin.lastCases_castSucc]
      · rintro ⟨j', hj', rfl⟩
        refine ⟨j'.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj', ?_⟩
        simp [σ_succ, Fin.lastCases_castSucc]
    refine ⟨σ_succ, fun k hk_pos B hB ↦ ?_⟩
    induction k using Fin.lastCases with
    | last =>
      have hperm : σ_succ (Fin.last d) = σ_last := by simp [σ_succ, Fin.lastCases_last]
      have hobj : (fun r (u : I_succ (Fin.last d)) ↦ nomaApproxSINRUtility γ_tilde γ_hat K m α₀
          (partialCluster I_succ σ_succ (Fin.last d) r) r u.val) =
          (fun r u ↦ nomaApproxSINRUtility γ_tilde γ_hat K m α₀ (C_curr r) r u.val) := by
        ext r u; rw [hpart_last r]
      change lsaObjective B (fun r u ↦ nomaApproxSINRUtility γ_tilde γ_hat K m α₀
          (partialCluster I_succ σ_succ (Fin.last d) r) r u.val) ≤
        lsaObjective (permLSAMatrix (σ_succ (Fin.last d))) (fun r u ↦
          nomaApproxSINRUtility γ_tilde γ_hat K m α₀
            (partialCluster I_succ σ_succ (Fin.last d) r) r u.val)
      rw [hobj, hperm]; exact hmax_last B hB
    | cast j =>
      have hperm : σ_succ j.castSucc = σ_d j := by simp [σ_succ, Fin.lastCases_castSucc]
      have hobj : (fun r (u : I_succ j.castSucc) ↦ nomaApproxSINRUtility γ_tilde γ_hat K m α₀
          (partialCluster I_succ σ_succ j.castSucc r) r u.val) =
          (fun r u ↦ nomaApproxSINRUtility γ_tilde γ_hat K m α₀
            (partialCluster (fun j' : Fin d ↦
              ueRoundSlice u_sorted ⟨j'.val, Nat.lt_of_lt_of_le j'.isLt hd⟩) σ_d j r) r u.val) := by
        ext r u; rw [hpart_cast j r]
      change lsaObjective B (fun r u ↦ nomaApproxSINRUtility γ_tilde γ_hat K m α₀
          (partialCluster I_succ σ_succ j.castSucc r) r u.val) ≤
        lsaObjective (permLSAMatrix (σ_succ j.castSucc)) (fun r u ↦
          nomaApproxSINRUtility γ_tilde γ_hat K m α₀
            (partialCluster I_succ σ_succ j.castSucc r) r u.val)
      rw [hobj, hperm]; exact hopt_d j hk_pos B hB

/-- Constructive multi-round NOMA UE clustering theorem building round-by-round LSA bijections
maximizing `nomaApproxSINRUtility` at every iterative admission round $i > 0$. -/
theorem exists_algorithm2_noma_clustering {ρ V : Type*} [Fintype ρ] [DecidableEq V]
    {U_r R : ℕ} (hcard_ρ : Fintype.card ρ = R)
    (u_sorted : Fin (U_r * R) → V) (hu_inj : Function.Injective u_sorted)
    (γ_tilde γ_hat : ρ → V → ℝ) (K : ℕ) (m : ℝ) (α₀ : ρ → V → ℝ) :
    ∃ σ : (i : Fin U_r) → (ρ ≃ ueRoundSlice u_sorted i),
      ∀ (i : Fin U_r), 0 < i.val →
        ∀ B : ρ → ueRoundSlice u_sorted i → ℝ, IsFeasibleLSAMatrix B →
          lsaObjective B (fun r u ↦ nomaApproxSINRUtility γ_tilde γ_hat K m α₀
            (partialCluster (ueRoundSlice u_sorted) σ i r) r u.val) ≤
          lsaObjective (permLSAMatrix (σ i)) (fun r u ↦ nomaApproxSINRUtility γ_tilde γ_hat K m α₀
            (partialCluster (ueRoundSlice u_sorted) σ i r) r u.val) := by
  exact exists_algorithm2_noma_prefix hcard_ρ u_sorted hu_inj γ_tilde γ_hat K m α₀ U_r le_rfl

/-- Helper bound: summing `multiRoundNOMA_Z` over any RIS subset `R_set` gives at most $1$. -/
private theorem sum_ris_subset_multiRoundNOMA_Z_le_one {ρ V : Type*} [DecidableEq V] {U_r : ℕ}
    (R_set : Finset ρ) (I : Fin U_r → Finset V)
    (hDisj : ∀ i j : Fin U_r, i ≠ j → Disjoint (I i) (I j))
    (σ : (i : Fin U_r) → (ρ ≃ I i)) (u : V) :
    ∑ r ∈ R_set, multiRoundNOMA_Z I σ r u ≤ 1 := by
  classical
  simp_rw [multiRoundNOMA_Z_eq_ite_mem_cluster I hDisj σ]
  by_cases hex : ∃ r₀ ∈ R_set, u ∈ multiRoundCluster I σ r₀
  · rcases hex with ⟨r₀, hr₀, hu₀⟩
    rw [← Finset.add_sum_erase R_set _ hr₀]; simp only [hu₀, ↓reduceIte]
    have hrest : ∑ r ∈ R_set.erase r₀, (if u ∈ multiRoundCluster I σ r then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hnot : u ∉ multiRoundCluster I σ r :=
          Finset.disjoint_left.mp
            (disjoint_multiRoundCluster I hDisj σ (Finset.ne_of_mem_erase hr).symm) hu₀
        simp [hnot]
    linarith
  · push Not at hex
    have hzero : ∑ r ∈ R_set, (if u ∈ multiRoundCluster I σ r then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by simp [hex r hr]
    linarith

/-- Helper bound: summing `multiRoundNOMA_Z` over any UE subset `U_t` gives at most $U_r$. -/
private theorem sum_subset_multiRoundNOMA_Z_le {ρ V : Type*} [DecidableEq V] {U_r : ℕ}
    (U_t : Finset V) (I : Fin U_r → Finset V) (σ : (i : Fin U_r) → (ρ ≃ I i)) (r : ρ) :
    ∑ u ∈ U_t, multiRoundNOMA_Z I σ r u ≤ (U_r : ℝ) := by
  simp_rw [multiRoundNOMA_Z_def]; rw [Finset.sum_comm]
  calc ∑ i : Fin U_r, ∑ u ∈ U_t, (if u = (σ i r).val then (1 : ℝ) else 0)
      = ∑ i : Fin U_r, (if (σ i r).val ∈ U_t then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ by simp
    _ ≤ ∑ _i : Fin U_r, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = (U_r : ℝ) := by simp

/-- Joint clustering constraint theorem proving binary integrality and `ConstraintC1`–`ConstraintC6`
for `multiRoundNOMA_Z (ueRoundSlice u_sorted) σ` and `uavRISMatrix R_set uavOfRIS`. -/
theorem algorithm2_joint_clustering_constraints {ρ V : Type*} [DecidableEq ρ] [DecidableEq V]
    {U_r R : ℕ} (R_set : Finset ρ) (U_t : Finset V) (U_set : ρ → Finset V) (A_set : Finset V)
    {uavOfRIS : ρ → V} (hInj_uav : Set.InjOn uavOfRIS (R_set : Set ρ))
    {u_sorted : Fin (U_r * R) → V} (hu_inj : Function.Injective u_sorted)
    (σ : (i : Fin U_r) → (ρ ≃ ueRoundSlice u_sorted i)) :
    let Z := multiRoundNOMA_Z (ueRoundSlice u_sorted) σ
    let X := uavRISMatrix R_set uavOfRIS
    (∀ r u, Z r u = 0 ∨ Z r u = 1) ∧ (∀ r a, X r a = 0 ∨ X r a = 1) ∧
    ConstraintC1 R_set U_t Z ∧ ConstraintC2 R_set U_t U_r Z ∧ ConstraintC3 R_set U_t U_r Z ∧
    ConstraintC4 R_set A_set X ∧ ConstraintC5 R_set A_set X ∧
    ConstraintC6 R_set U_set A_set Z X := by
  have hDisj : ∀ i j : Fin U_r, i ≠ j →
      Disjoint (ueRoundSlice u_sorted i) (ueRoundSlice u_sorted j) :=
    fun _ _ hne ↦ disjoint_ueRoundSlice hu_inj hne
  have hC1 : ConstraintC1 R_set U_t (multiRoundNOMA_Z (ueRoundSlice u_sorted) σ) := by
    rw [constraintC1_iff]; intro u _
    exact sum_ris_subset_multiRoundNOMA_Z_le_one R_set (ueRoundSlice u_sorted) hDisj σ u
  have hC2 : ConstraintC2 R_set U_t U_r (multiRoundNOMA_Z (ueRoundSlice u_sorted) σ) := by
    rw [constraintC2_iff]; intro r _
    exact sum_subset_multiRoundNOMA_Z_le U_t (ueRoundSlice u_sorted) σ r
  have hZ_le : ∀ r ∈ R_set, ∀ u ∈ U_set r,
      multiRoundNOMA_Z (ueRoundSlice u_sorted) σ r u ≤ 1 := fun r _ u _ ↦ by
    rcases multiRoundNOMA_Z_binary (ueRoundSlice u_sorted) hDisj σ r u with h0 | h1 <;> linarith
  exact ⟨multiRoundNOMA_Z_binary (ueRoundSlice u_sorted) hDisj σ,
    uavRISMatrix_binary R_set uavOfRIS, hC1, hC2, constraintC2_implies_constraintC3 hC2,
    uavRISMatrix_satisfies_constraintC4 R_set A_set hInj_uav,
    uavRISMatrix_satisfies_constraintC5 R_set A_set uavOfRIS,
    uavRISMatrix_satisfies_constraintC6 R_set U_set A_set uavOfRIS hZ_le⟩

/-- When active UE-RIS-UAV links meet QoS threshold `ConstraintC7`, the clustering solution
satisfies `IsFeasibleClusteringSubproblem`. -/
theorem algorithm2_isFeasibleClusteringSubproblem {ρ V : Type*} [DecidableEq ρ]
    [Fintype V] [DecidableEq V] {U_r R : ℕ}
    (W : V → V → ℝ) (R_set : Finset ρ) (U_t : Finset V) (A_set : Finset V)
    {uavOfRIS : ρ → V} (hInj_uav : Set.InjOn uavOfRIS (R_set : Set ρ))
    {u_sorted : Fin (U_r * R) → V} (hu_inj : Function.Injective u_sorted)
    (σ : (i : Fin U_r) → (ρ ≃ ueRoundSlice u_sorted i)) (γ : ρ → V → V → ℝ) (γ_th : ℝ)
    (hQoS : ∀ r ∈ R_set, uavOfRIS r ∈ A_set →
      ∀ u ∈ multiRoundCluster (ueRoundSlice u_sorted) σ r,
        nodeReliability W (uavOfRIS r) * γ_th ≤ γ r u (uavOfRIS r)) :
    IsFeasibleClusteringSubproblem W R_set U_t
      (multiRoundCluster (ueRoundSlice u_sorted) σ) A_set U_r
      (multiRoundNOMA_Z (ueRoundSlice u_sorted) σ) (uavRISMatrix R_set uavOfRIS) γ γ_th := by
  have hDisj : ∀ i j : Fin U_r, i ≠ j →
      Disjoint (ueRoundSlice u_sorted i) (ueRoundSlice u_sorted j) :=
    fun _ _ hne ↦ disjoint_ueRoundSlice hu_inj hne
  obtain ⟨_, _, hC1, hC2, hC3, hC4, hC5, hC6⟩ :=
    algorithm2_joint_clustering_constraints R_set U_t
      (multiRoundCluster (ueRoundSlice u_sorted) σ) A_set hInj_uav hu_inj σ
  rw [isFeasibleClusteringSubproblem_iff]; refine ⟨hC1, hC2, hC3, hC4, hC5, hC6, ?_⟩
  rw [constraintC7_iff]; intro r hr a ha u hu hprod
  rw [multiRoundNOMA_Z_eq_ite_mem_cluster (ueRoundSlice u_sorted) hDisj σ r u,
    uavRISMatrix_apply] at hprod
  simp only [hu, hr, true_and, ↓reduceIte, one_mul] at hprod
  split_ifs at hprod with ha_eq
  · subst ha_eq; exact hQoS r hr ha u hu
  · norm_num at hprod

/-! ### Section IV: Computational Complexity of UE NOMA Clustering -/

/-- Total number of utility matrix entries $\sum_{i=0}^{n-1} R \cdot I_i$ across $n$ rounds. -/
def utilityEvalCount {nRounds : ℕ} (R : ℕ) (I_card : Fin nRounds → ℕ) : ℕ :=
  ∑ i : Fin nRounds, R * I_card i
/-- Definitional unfolding of `utilityEvalCount`. -/
theorem utilityEvalCount_def {nRounds : ℕ} (R : ℕ) (I_card : Fin nRounds → ℕ) :
    utilityEvalCount R I_card = ∑ i : Fin nRounds, R * I_card i := by rfl
/-- Under uniform slice sizes $I_i = R$ across $n$ rounds, `utilityEvalCount` equals $n R^2$. -/
theorem utilityEvalCount_uniform (nRounds R : ℕ) :
    utilityEvalCount R (fun _ : Fin nRounds ↦ R) = nRounds * R ^ 2 := by
  rw [utilityEvalCount_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]

/-- Cubic complexity $(\max(R, I_i))^3$ of a single round of Linear Sum Assignment. -/
def lsaRoundComplexity (R I_i : ℕ) : ℕ := (max R I_i) ^ 3
/-- Definitional unfolding of `lsaRoundComplexity`. -/
theorem lsaRoundComplexity_def (R I_i : ℕ) : lsaRoundComplexity R I_i = (max R I_i) ^ 3 := by rfl
/-- When the candidate slice size equals $R$, `lsaRoundComplexity R R = R ^ 3`. -/
@[simp] theorem lsaRoundComplexity_self (R : ℕ) : lsaRoundComplexity R R = R ^ 3 := by
  simp [lsaRoundComplexity]
/-- Monotonicity of `lsaRoundComplexity` in the candidate UE slice cardinality. -/
theorem lsaRoundComplexity_mono_right (R : ℕ) {I₁ I₂ : ℕ} (h : I₁ ≤ I₂) :
    lsaRoundComplexity R I₁ ≤ lsaRoundComplexity R I₂ := by
  rw [lsaRoundComplexity_def, lsaRoundComplexity_def]
  exact Nat.pow_le_pow_left (max_le_max_left R h) 3

/-- Complexity bound $\sum_{i=1}^{U_r-1} R I_i + R + (\max(R, I_{\max}))^3$ with $I_{\max} =
\sup_i I_i$. -/
def algorithm2SingleLSABound {U_r : ℕ} (R : ℕ) (I_card : Fin (U_r - 1) → ℕ) : ℕ :=
  utilityEvalCount R I_card + R + lsaRoundComplexity R (Finset.univ.sup I_card)
/-- Definitional unfolding of `algorithm2SingleLSABound`. -/
theorem algorithm2SingleLSABound_def {U_r : ℕ} (R : ℕ) (I_card : Fin (U_r - 1) → ℕ) :
    algorithm2SingleLSABound R I_card =
      utilityEvalCount R I_card + R + lsaRoundComplexity R (Finset.univ.sup I_card) := by rfl
/-- For uniform slices $I_i = R$, `algorithm2SingleLSABound` equals $(U_r - 1) R^2 + R + R^3$. -/
theorem algorithm2SingleLSABound_uniform (U_r R : ℕ) :
    algorithm2SingleLSABound (U_r := U_r) R (fun _ ↦ R) = (U_r - 1) * R ^ 2 + R + R ^ 3 := by
  have hsup : Finset.univ.sup (fun _ : Fin (U_r - 1) ↦ R) ≤ R := Finset.sup_le fun _ _ ↦ le_rfl
  rw [algorithm2SingleLSABound_def, utilityEvalCount_uniform, lsaRoundComplexity_def,
    max_eq_left hsup]

/-- Cumulative complexity bound $\sum_{i=1}^{U_r-1} R I_i + R + \sum_{i=1}^{U_r-1} (\max(R,
I_i))^3$ summing the cubic LSA cost across all $U_r - 1$ rounds. -/
def algorithm2ComplexityBound {U_r : ℕ} (R : ℕ) (I_card : Fin (U_r - 1) → ℕ) : ℕ :=
  utilityEvalCount R I_card + R + ∑ i : Fin (U_r - 1), lsaRoundComplexity R (I_card i)
/-- Definitional unfolding of `algorithm2ComplexityBound`. -/
theorem algorithm2ComplexityBound_def {U_r : ℕ} (R : ℕ) (I_card : Fin (U_r - 1) → ℕ) :
    algorithm2ComplexityBound R I_card =
      utilityEvalCount R I_card + R + ∑ i : Fin (U_r - 1), lsaRoundComplexity R (I_card i) := by rfl
/-- Under uniform slice sizes $I_i = R$, `algorithm2ComplexityBound` equals
$(U_r - 1) R^2 + R + (U_r - 1) R^3$. -/
theorem algorithm2ComplexityBound_uniform (U_r R : ℕ) :
    algorithm2ComplexityBound (U_r := U_r) R (fun _ ↦ R) =
      (U_r - 1) * R ^ 2 + R + (U_r - 1) * R ^ 3 := by
  rw [algorithm2ComplexityBound_def, utilityEvalCount_uniform]; simp [Finset.sum_const, smul_eq_mul]

/-- Sandwich bounds relating `algorithm2SingleLSABound` and `algorithm2ComplexityBound` for
$U_r \ge 2$. -/
theorem algorithm2SingleLSABound_le_complexityBound {U_r : ℕ} (hUr : 2 ≤ U_r)
    (R : ℕ) (I_card : Fin (U_r - 1) → ℕ) :
    algorithm2SingleLSABound R I_card ≤ algorithm2ComplexityBound R I_card ∧
      algorithm2ComplexityBound R I_card ≤
        utilityEvalCount R I_card + R +
          (U_r - 1) * lsaRoundComplexity R (Finset.univ.sup I_card) := by
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup Finset.univ
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) I_card
  constructor
  · rw [algorithm2SingleLSABound_def, algorithm2ComplexityBound_def, hi_max]
    have hle := Finset.single_le_sum (f := fun i ↦ lsaRoundComplexity R (I_card i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i_max)
    omega
  · rw [algorithm2ComplexityBound_def]
    have hsum : ∑ i : Fin (U_r - 1), lsaRoundComplexity R (I_card i) ≤
        ∑ _i : Fin (U_r - 1), lsaRoundComplexity R (Finset.univ.sup I_card) :=
      Finset.sum_le_sum fun i _ ↦
        lsaRoundComplexity_mono_right R (Finset.le_sup (Finset.mem_univ i))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum; omega

/-- Uniform-slice utility matrix evaluation count is $\mathcal{O}(R^2)$ as $R \to \infty$. -/
theorem isBigO_utilityEvalCount_uniform (nRounds : ℕ) :
    (fun R : ℕ ↦ (utilityEvalCount R (fun _ : Fin nRounds ↦ R) : ℝ)) =O[Filter.atTop]
      (fun R : ℕ ↦ (R : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (nRounds : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with R _
  rw [utilityEvalCount_uniform]; push_cast
  have hR2 : (0 : ℝ) ≤ (R : ℝ) ^ 2 := sq_nonneg (R : ℝ)
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg nRounds) hR2), Real.norm_of_nonneg hR2]

/-- Under uniform slice sizes $I_i = R$, `algorithm2SingleLSABound` is $\mathcal{O}(R^3)$. -/
theorem isBigO_algorithm2SingleLSABound_uniform (U_r : ℕ) :
    (fun R : ℕ ↦ (algorithm2SingleLSABound (U_r := U_r) R (fun _ ↦ R) : ℝ)) =O[Filter.atTop]
      (fun R : ℕ ↦ (R : ℝ) ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (((U_r - 1 : ℕ) : ℝ) + 2) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with R hR
  rw [algorithm2SingleLSABound_uniform]; push_cast
  have hR_one : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
  have hR2_le : (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 3 := by nlinarith
  have hR1_le : (R : ℝ) ≤ (R : ℝ) ^ 3 := by nlinarith
  have hUr_nn : (0 : ℝ) ≤ ((U_r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hR2_le hUr_nn]

/-- Under uniform slice sizes $I_i = R$, `algorithm2ComplexityBound` is $\mathcal{O}(R^3)$. -/
theorem isBigO_algorithm2ComplexityBound_uniform (U_r : ℕ) :
    (fun R : ℕ ↦ (algorithm2ComplexityBound (U_r := U_r) R (fun _ ↦ R) : ℝ)) =O[Filter.atTop]
      (fun R : ℕ ↦ (R : ℝ) ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (2 * ((U_r - 1 : ℕ) : ℝ) + 1) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with R hR
  rw [algorithm2ComplexityBound_uniform]; push_cast
  have hR_one : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
  have hR2_le : (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 3 := by nlinarith
  have hR1_le : (R : ℝ) ≤ (R : ℝ) ^ 3 := by nlinarith
  have hUr_nn : (0 : ℝ) ≤ ((U_r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hR2_le hUr_nn]

/-- Whenever $I_i(R) \le c R$ for $c \ge 1$, `algorithm2ComplexityBound` is $\mathcal{O}(R^3)$. -/
theorem isBigO_algorithm2ComplexityBound_of_linear_slice (U_r : ℕ) {c : ℕ} (hc : 1 ≤ c)
    (I_card : ℕ → Fin (U_r - 1) → ℕ) (hI : ∀ R i, I_card R i ≤ c * R) :
    (fun R : ℕ ↦ (algorithm2ComplexityBound (U_r := U_r) R (I_card R) : ℝ)) =O[Filter.atTop]
      (fun R : ℕ ↦ (R : ℝ) ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (((U_r - 1 : ℕ) : ℝ) * ((c : ℝ) + (c : ℝ) ^ 3) + 1) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with R hR
  have hutil : utilityEvalCount R (I_card R) ≤ (U_r - 1) * (c * R ^ 2) := by
    rw [utilityEvalCount_def]
    calc ∑ i : Fin (U_r - 1), R * I_card R i
        ≤ ∑ _i : Fin (U_r - 1), R * (c * R) :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left R (hI R i)
      _ = (U_r - 1) * (c * R ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hlsa : ∑ i : Fin (U_r - 1), lsaRoundComplexity R (I_card R i) ≤
      (U_r - 1) * (c ^ 3 * R ^ 3) := by
    have hmax_cR : max R (c * R) = c * R :=
      max_eq_right (by simpa using Nat.mul_le_mul_right R hc)
    calc ∑ i : Fin (U_r - 1), lsaRoundComplexity R (I_card R i)
        ≤ ∑ _i : Fin (U_r - 1), lsaRoundComplexity R (c * R) :=
          Finset.sum_le_sum fun i _ ↦ lsaRoundComplexity_mono_right R (hI R i)
      _ = (U_r - 1) * (c ^ 3 * R ^ 3) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            lsaRoundComplexity_def, hmax_cR]; ring
  have hnat : algorithm2ComplexityBound R (I_card R) ≤
      (U_r - 1) * (c * R ^ 2) + R + (U_r - 1) * (c ^ 3 * R ^ 3) := by
    rw [algorithm2ComplexityBound_def]; omega
  have hreal : (algorithm2ComplexityBound R (I_card R) : ℝ) ≤
      ((U_r - 1 : ℕ) : ℝ) * ((c : ℝ) * (R : ℝ) ^ 2) + (R : ℝ) +
        ((U_r - 1 : ℕ) : ℝ) * ((c : ℝ) ^ 3 * (R : ℝ) ^ 3) := by exact_mod_cast hnat
  have hR_one : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
  have hR2_le : (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 3 := by nlinarith
  have hR1_le : (R : ℝ) ≤ (R : ℝ) ^ 3 := by nlinarith
  have hUr_c_nn : (0 : ℝ) ≤ ((U_r - 1 : ℕ) : ℝ) * (c : ℝ) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hR2_le hUr_c_nn]

end Papers.arxiv_2505_00658
