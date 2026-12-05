module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Siyue Liu, Roshan Raj,
   László A. Végh, "Matroids are Equitable", arXiv:2507.12100, https://arxiv.org/abs/2507.12100.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.FairDivision
public import Papers.arxiv_2507_12100.Equitability

import Mathlib.Data.List.Lex
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Matroid-Constrained EF1 Allocations (`arXiv:2507.12100`, Sections 1.1, 5, and Appendix A)

This module formalizes the envy-freeness up to one good (EF1) results for matroid-constrained
discrete fair division in *Matroids are Equitable* (`arXiv:2507.12100`) under standard Lean axioms:

1. **Feasible Allocations (`\label{def:alloc}`, `prelim-journal.tex:67-73`)**:
   `IsFeasibleAllocation`, `feasibleAllocations`, equivalence with `IsBasePartition`, finiteness,
   and uniform bundle cardinality `M.rank`.
2. **Shift Invariance (`\label{lem:shift-vals}`, `main-journal.tex:256-263`)**:
   `isEF1On_of_shifted_feasibleAllocation` (part (i)) and `isMMS_of_shifted_feasibleAllocation`
   (part (ii)).
3. **Identical Binary & Two-Agent One-Binary EF1 (`prelim-journal.tex:88-90, 205`)**:
   `exists_feasible_isEF1On_of_identical_binary` and
   `exists_feasible_isEF1On_two_agents_one_binary`.
4. **Identical Tri-Valued EF1 (`\label{thm:tri-val-ef1}`, `prelim-journal.tex:95-98`,
   `main-journal.tex:286-317`)** and **Two-Agent Heterogeneous Tri-Valued Cut-and-Choose
   (`\label{cor:EF1-two-agents}`, `main-journal.tex:321-323`)**:
   `exists_feasible_isEF1On_of_identical_triValued`,
   `exists_feasible_isEF1On_fin2_triValued`, and
   `exists_feasible_isEF1On_two_agents_triValued`.
5. **Gabow's Conjecture Implies Identical-Additive EF1 (`\label{lem:GabowImpliesEF1}`,
   `Appendix.tex:5-30`)**:
   `lexProfile`, `IsLexMaxFeasibleAllocation`, `exists_isLexMaxFeasibleAllocation`,
   `IsLexMaxFeasibleAllocation.isEF1On_of_gabowBasisConjectureOn`, and
   `IsLexMaxFeasibleAllocation.isEF1On_of_gabowBasisConjecture`.
-/

public section

open Finset Function GameTheory Matroid Set
open scoped BigOperators

namespace Papers.arxiv_2507_12100

/-! ### 1. Matroid-Constrained Feasible Allocations (`def:alloc`) -/

section FeasibleAllocations

variable {ι α : Type*} {M : Matroid α} {A : ι → Set α}

/-- **Definition (`def:alloc`, `prelim-journal.tex:67-73`)**: in a matroid-constrained fair division
instance on `M`, `A : ι → Set α` is a feasible allocation if `A` partitions `M.E` into pairwise
disjoint bundles and every bundle `A i` is a basis of `M`. -/
def IsFeasibleAllocation (M : Matroid α) (A : ι → Set α) : Prop :=
  IsAllocationOn M.E A ∧ ∀ i, M.IsBase (A i)

/-- Unfolded definition of `IsFeasibleAllocation`. -/
theorem isFeasibleAllocation_def (M : Matroid α) (A : ι → Set α) :
    IsFeasibleAllocation M A = (IsAllocationOn M.E A ∧ ∀ i, M.IsBase (A i)) := by rfl

/-- Logical characterization of `IsFeasibleAllocation`. -/
@[simp, grind =]
theorem isFeasibleAllocation_iff :
    IsFeasibleAllocation M A ↔ IsAllocationOn M.E A ∧ ∀ i, M.IsBase (A i) := Iff.rfl

/-- Set of all feasible allocations `𝒜 = {A : ι → Set α | IsFeasibleAllocation M A}`. -/
def feasibleAllocations (M : Matroid α) : Set (ι → Set α) :=
  {A : ι → Set α | IsFeasibleAllocation M A}

/-- Membership characterization for `feasibleAllocations`. -/
@[simp, grind =]
theorem mem_feasibleAllocations_iff :
    A ∈ feasibleAllocations (ι := ι) M ↔ IsFeasibleAllocation M A := Iff.rfl

/-- `IsFeasibleAllocation M A` is equivalent to `IsBasePartition M A`. -/
theorem isFeasibleAllocation_iff_isBasePartition :
    IsFeasibleAllocation M A ↔ IsBasePartition M A := by
  rw [isFeasibleAllocation_iff, isAllocationOn_iff, isBasePartition_iff]
  exact ⟨fun ⟨⟨_, hu, hd⟩, hb⟩ ↦ ⟨hb, hd, hu⟩,
    fun ⟨hb, hd, hu⟩ ↦ ⟨⟨fun i ↦ (hb i).subset_ground, hu, hd⟩, hb⟩⟩

/-- Convert a feasible allocation into a base partition. -/
theorem IsFeasibleAllocation.isBasePartition (hA : IsFeasibleAllocation M A) :
    IsBasePartition M A :=
  isFeasibleAllocation_iff_isBasePartition.mp hA

/-- Convert a base partition into a feasible allocation. -/
theorem IsBasePartition.isFeasibleAllocation (hB : IsBasePartition M A) :
    IsFeasibleAllocation M A :=
  isFeasibleAllocation_iff_isBasePartition.mpr hB

/-- Extract the underlying partition property `IsAllocationOn M.E A`. -/
theorem IsFeasibleAllocation.isAllocationOn (hA : IsFeasibleAllocation M A) :
    IsAllocationOn M.E A :=
  hA.1

/-- Every bundle of a feasible allocation is a basis of `M`. -/
theorem IsFeasibleAllocation.isBase (hA : IsFeasibleAllocation M A) (i : ι) :
    M.IsBase (A i) :=
  hA.2 i

/-- Every bundle of a feasible allocation is contained in `M.E`. -/
theorem IsFeasibleAllocation.subset_ground (hA : IsFeasibleAllocation M A) (i : ι) :
    A i ⊆ M.E :=
  (hA.isBase i).subset_ground

/-- Distinct agents receive disjoint bundles in a feasible allocation. -/
theorem IsFeasibleAllocation.disjoint (hA : IsFeasibleAllocation M A) {i j : ι} (hij : i ≠ j) :
    Disjoint (A i) (A j) :=
  hA.1.disjoint hij

/-- The bundles of a feasible allocation union to `M.E`. -/
theorem IsFeasibleAllocation.iUnion_eq (hA : IsFeasibleAllocation M A) :
    (⋃ i, A i) = M.E :=
  hA.1.iUnion_eq

/-- On a finite-rank matroid, every bundle of a feasible allocation is finite. -/
theorem IsFeasibleAllocation.finite [M.RankFinite] (hA : IsFeasibleAllocation M A) (i : ι) :
    (A i).Finite :=
  (hA.isBase i).finite

/-- Every bundle of a feasible allocation has `ncard` equal to `M.rank`. -/
theorem IsFeasibleAllocation.ncard_eq_rank (hA : IsFeasibleAllocation M A) (i : ι) :
    (A i).ncard = M.rank :=
  (hA.isBase i).ncard_eq_rank

/-- On a finite-rank matroid and finite agent set `ι`, any feasible allocation witnesses finiteness
of `M.E`. -/
theorem IsFeasibleAllocation.ground_finite [Finite ι] [M.RankFinite]
    (hA : IsFeasibleAllocation M A) :
    M.E.Finite :=
  hA.isBasePartition.ground_finite

/-- On a finite-rank matroid and finite agent set `ι`, `feasibleAllocations M` is finite. -/
theorem feasibleAllocations_finite [Finite ι] [M.RankFinite] :
    (feasibleAllocations (ι := ι) M).Finite := by
  have heq : feasibleAllocations (ι := ι) M = {B : ι → Set α | IsBasePartition M B} := by
    ext B; exact isFeasibleAllocation_iff_isBasePartition
  rw [heq]
  exact isBasePartition_finite

end FeasibleAllocations

/-! ### 2. Shift Invariance (`lem:shift-vals`, `main-journal.tex:256-263`) -/

section ShiftLemma

variable {ι α : Type*} {M : Matroid α}

/-- **Lemma (`lem:shift-vals` (i), `main-journal.tex:256-260`)**: for a feasible allocation `A` of
a finite-rank matroid `M`, shifting additive valuations by `v' i {g} = v i {g} - c i` with
`0 ≤ c i` and `∀ g ∈ M.E, c i ≤ v i {g}` preserves nonnegativity on `M.E` and transfers `IsEF1On`
from `v'` back to `v`. -/
theorem isEF1On_of_shifted_feasibleAllocation [M.RankFinite]
    {v v' : ι → Set α → ℝ} {c : ι → ℝ} {A : ι → Set α}
    (hA : IsFeasibleAllocation M A)
    (hv : ∀ i, IsAdditiveOn M.E (v i)) (hv' : ∀ i, IsAdditiveOn M.E (v' i))
    (hshift : ∀ i, ∀ g ∈ M.E, v' i {g} = v i {g} - c i)
    (hc_nonneg : ∀ i, 0 ≤ c i) (hc_le : ∀ i, ∀ g ∈ M.E, c i ≤ v i {g})
    (hef1 : IsEF1On v' A) :
    (∀ i, IsNonnegOn M.E (v' i)) ∧ IsEF1On v A := by
  refine ⟨fun i ↦ isNonnegOn_iff.mpr fun g hg ↦ ?_,
    isEF1On_of_shift_const hA.subset_ground hA.finite hA.ncard_eq_rank hv hv' hshift
      hc_nonneg hef1⟩
  linarith [hshift i g hg, hc_le i g hg]

/-- **Lemma (`lem:shift-vals` (ii), `main-journal.tex:256-262`)**: for a feasible allocation `A` of
a finite-rank matroid `M` over `[Fintype ι] [Nonempty ι]`, shifting additive valuations by
`v' i {g} = v i {g} - c i` (for arbitrary `c : ι → ℝ`, with no sign restriction) transfers `IsMMS`
over `feasibleAllocations M` from `v'` back to `v`. -/
theorem isMMS_of_shifted_feasibleAllocation [Fintype ι] [Nonempty ι] [M.RankFinite]
    {v v' : ι → Set α → ℝ} {c : ι → ℝ} {A : ι → Set α}
    (hA : A ∈ feasibleAllocations (ι := ι) M)
    (hv : ∀ i, IsAdditiveOn M.E (v i)) (hv' : ∀ i, IsAdditiveOn M.E (v' i))
    (hshift : ∀ i, ∀ g ∈ M.E, v' i {g} = v i {g} - c i)
    (hmms : IsMMS (feasibleAllocations (ι := ι) M) v' A) :
    IsMMS (feasibleAllocations (ι := ι) M) v A :=
  isMMS_of_shift_const_of_mem feasibleAllocations_finite ⟨A, hA⟩
    (fun _ hB j ↦ ⟨hB.subset_ground j, hB.finite j, hB.ncard_eq_rank j⟩)
    hA hv hv' hshift hmms

end ShiftLemma

/-! ### 3. Identical Binary and Cut-and-Choose Two-Agent EF1 -/

section BinaryAndCutChoose

variable {ι α : Type*} {M : Matroid α}

/-- For a binary valuation `v` on `E` and any finite subset `T ⊆ E`, `v T` equals the cardinality of
`T ∩ {g ∈ E | v {g} = 1}`. -/
theorem binary_val_eq_ncard_inter {E : Set α} {v : Set α → ℝ} (hbin : IsBinaryValuationOn E v)
    {T : Set α} (hTE : T ⊆ E) (hT : T.Finite) :
    v T = ((T ∩ {g ∈ E | v {g} = 1}).ncard : ℝ) := by
  classical
  obtain ⟨hadd, h01⟩ := isBinaryValuationOn_iff.mp hbin
  let ones : Set α := {g ∈ E | v {g} = 1}
  have hfin1 : (T ∩ ones).Finite := hT.inter_of_left ones
  rw [isAdditiveOn_iff.mp hadd hTE hT, Set.ncard_eq_toFinset_card _ hfin1]
  have hfilt : hfin1.toFinset = hT.toFinset.filter (fun g ↦ v {g} = 1) := by
    ext g
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_inter_iff, ones,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hgT, _, hv1⟩ ↦ ⟨hgT, hv1⟩, fun ⟨hgT, hv1⟩ ↦ ⟨hgT, hTE hgT, hv1⟩⟩
  rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  rcases h01 g (hTE (hT.mem_toFinset.mp hg)) with hv0 | hv1
  · simp [hv0]
  · simp [hv1]

/-- **Corollary of `thm:main-equitable` (`prelim-journal.tex:88-90`)**: if `M.E` can be partitioned
into `|ι|` disjoint bases of a finite-rank matroid `M` (`[Finite ι] [Nonempty ι]`), then for any
identical binary additive valuation `v`, there exists a feasible EF1 allocation. -/
theorem exists_feasible_isEF1On_of_identical_binary [Finite ι] [Nonempty ι] [M.RankFinite]
    (hpart : (feasibleAllocations (ι := ι) M).Nonempty)
    {v : Set α → ℝ} (hbin : IsBinaryValuationOn M.E v) :
    ∃ A ∈ feasibleAllocations (ι := ι) M, IsEF1On (fun _ ↦ v) A := by
  let _ := Fintype.ofFinite ι
  obtain ⟨A₀, hA₀⟩ := hpart
  let S : Set α := {g ∈ M.E | v {g} = 1}
  have hSE : S ⊆ M.E := fun _ hg ↦ hg.1
  obtain ⟨B, hB, hbal, _⟩ := exists_equitable_isBasePartition ⟨A₀, hA₀.isBasePartition⟩ hSE
  have hBf : IsFeasibleAllocation M B := hB.isFeasibleAllocation
  refine ⟨B, hBf, isEF1On_iff.mpr fun i j hjne ↦ ?_⟩
  have hvi := binary_val_eq_ncard_inter hbin (hBf.subset_ground i) (hBf.finite i)
  have hvj := binary_val_eq_ncard_inter hbin (hBf.subset_ground j) (hBf.finite j)
  by_cases hne1 : (B j ∩ S).Nonempty
  · obtain ⟨g, hgB, hgS⟩ := hne1
    refine ⟨g, hgB, ?_⟩
    rw [hbin.isAdditiveOn.sdiff_singleton (hBf.subset_ground j) (hBf.finite j) hgB,
      hgS.2, hvi, hvj]
    have hb : ((B j ∩ S).ncard : ℝ) ≤ ((B i ∩ S).ncard : ℝ) + 1 := by exact_mod_cast hbal j i
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne1
    obtain ⟨g, hgB⟩ := hjne
    refine ⟨g, hgB, ?_⟩
    have hvj0 : v (B j) = 0 := by rw [hvj]; change ((B j ∩ S).ncard : ℝ) = 0; simp [hne1]
    have hle : v (B j \ {g}) ≤ v (B j) :=
      hbin.isAdditiveOn.mono_of_isNonnegOn hbin.isNonnegOn Set.sdiff_subset
        (hBf.subset_ground j) (hBf.finite j)
    have hnonneg : 0 ≤ v (B i) :=
      hbin.isAdditiveOn.nonneg_of_isNonnegOn hbin.isNonnegOn (hBf.subset_ground i) (hBf.finite i)
    linarith

/-- Cut-and-choose helper on `Fin 2`: if `A` is a feasible EF1 allocation when both agents share
agent `0`'s valuation `v 0` (assumed additive and nonnegative on `M.E`), and agent `1` has any
additive nonnegative valuation `v 1` on `M.E`, then assigning agent `1` her preferred bundle from
`{A 0, A 1}` and agent `0` the remaining bundle yields a feasible EF1 allocation for `v`. -/
private lemma cut_and_choose_fin2 [M.RankFinite]
    {A : Fin 2 → Set α} (hA : IsFeasibleAllocation M A)
    {v : Fin 2 → Set α → ℝ}
    (hadd : ∀ i, IsAdditiveOn M.E (v i)) (hnn : ∀ i, IsNonnegOn M.E (v i))
    (hef1_0 : IsEF1On (fun _ : Fin 2 ↦ v 0) A) :
    ∃ B ∈ feasibleAllocations (ι := Fin 2) M, IsEF1On v B := by
  by_cases hpref : v 1 (A 0) ≤ v 1 (A 1)
  · refine ⟨A, hA, isEF1On_iff.mpr fun i j hjne ↦ ?_⟩
    fin_cases i
    · exact isEF1On_iff.mp hef1_0 0 j hjne
    · obtain ⟨g, hg⟩ := hjne
      refine ⟨g, hg, ?_⟩
      have hmono := (hadd 1).mono_of_isNonnegOn (hnn 1) (Set.sdiff_subset : A j \ {g} ⊆ A j)
        (hA.subset_ground j) (hA.finite j)
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hmono ⊢ <;> linarith
  · let B : Fin 2 → Set α := ![A 1, A 0]
    have hB : IsFeasibleAllocation M B := by
      refine isFeasibleAllocation_iff_isBasePartition.mpr (isBasePartition_iff.mpr
        ⟨fun i ↦ by fin_cases i <;> exact hA.isBase _, fun i j hij ↦ ?_, ?_⟩)
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hA.disjoint (by decide : (1 : Fin 2) ≠ 0)
        · exact hA.disjoint (by decide : (0 : Fin 2) ≠ 1)
        · exact absurd rfl hij
      · rw [← hA.iUnion_eq]; ext e; simp [B, Fin.exists_fin_two]; tauto
    refine ⟨B, hB, isEF1On_iff.mpr fun i j hjne ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, B, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hjne ⊢
    · obtain ⟨g, hg⟩ := hjne
      exact ⟨g, hg, (hadd 0).mono_of_isNonnegOn (hnn 0) (Set.sdiff_subset : A 1 \ {g} ⊆ A 1)
        (hA.subset_ground 1) (hA.finite 1)⟩
    · exact isEF1On_iff.mp hef1_0 1 0 hjne
    · obtain ⟨g, hg⟩ := hjne
      have hmono := (hadd 1).mono_of_isNonnegOn (hnn 1) (Set.sdiff_subset : A 1 \ {g} ⊆ A 1)
        (hA.subset_ground 1) (hA.finite 1)
      exact ⟨g, hg, by linarith⟩
    · obtain ⟨g, hg⟩ := hjne
      exact ⟨g, hg, (hadd 1).mono_of_isNonnegOn (hnn 1) (Set.sdiff_subset : A 0 \ {g} ⊆ A 0)
        (hA.subset_ground 0) (hA.finite 0)⟩

/-- **Cut-and-choose EF1 with one binary agent (`prelim-journal.tex:205`)**: for two agents on `M`
where `M.E` partitions into two disjoint bases, if one agent has a binary additive valuation and the
other has an arbitrary nonnegative additive valuation, there exists a feasible EF1 allocation. -/
theorem exists_feasible_isEF1On_two_agents_one_binary [M.RankFinite]
    (hpart : (feasibleAllocations (ι := Fin 2) M).Nonempty)
    {v : Fin 2 → Set α → ℝ} (hbin0 : IsBinaryValuationOn M.E (v 0))
    (hadd1 : IsAdditiveOn M.E (v 1)) (hnn1 : IsNonnegOn M.E (v 1)) :
    ∃ B ∈ feasibleAllocations (ι := Fin 2) M, IsEF1On v B := by
  obtain ⟨A, hA, hef1⟩ := exists_feasible_isEF1On_of_identical_binary hpart hbin0
  exact cut_and_choose_fin2 hA
    (fun i ↦ by fin_cases i <;> [exact hbin0.isAdditiveOn; exact hadd1])
    (fun i ↦ by fin_cases i <;> [exact hbin0.isNonnegOn; exact hnn1])
    hef1

end BinaryAndCutChoose

/-! ### 4. Identical and Two-Agent Tri-Valued EF1 (`thm:tri-val-ef1`, `cor:EF1-two-agents`) -/

section TriValuedEF1

variable {ι α : Type*} {M : Matroid α}

/-- Value expansion on `{0, a, b}` (`0 < a < b`): for an additive valuation `v` on `E` whose
singleton values lie in `{0, a, b}`, any finite subset `T ⊆ E` has value
`b * |(T ∩ H)| + a * |(T ∩ L)|`, where `H = {g ∈ E | v {g} = b}` and `L = {g ∈ E | v {g} = a}`. -/
private lemma val_eq_high_low_counts {E : Set α} {v : Set α → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hadd : IsAdditiveOn E v)
    (hvals : ∀ g ∈ E, v {g} = 0 ∨ v {g} = a ∨ v {g} = b)
    {T : Set α} (hTE : T ⊆ E) (hT : T.Finite) :
    let H := {g ∈ E | v {g} = b}
    let L := {g ∈ E | v {g} = a}
    v T = b * ((T ∩ H).ncard : ℝ) + a * ((T ∩ L).ncard : ℝ) := by
  classical
  intro H L
  have hHfin : (T ∩ H).Finite := hT.inter_of_left H
  have hLfin : (T ∩ L).Finite := hT.inter_of_left L
  rw [isAdditiveOn_iff.mp hadd hTE hT, Set.ncard_eq_toFinset_card _ hHfin,
    Set.ncard_eq_toFinset_card _ hLfin]
  have hH_eq : hHfin.toFinset = hT.toFinset.filter (fun g ↦ v {g} = b) := by
    ext g; simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_inter_iff, H,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hgT, _, hvb⟩ ↦ ⟨hgT, hvb⟩, fun ⟨hgT, hvb⟩ ↦ ⟨hgT, hTE hgT, hvb⟩⟩
  have hL_eq : hLfin.toFinset = hT.toFinset.filter (fun g ↦ v {g} = a) := by
    ext g; simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_inter_iff, L,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hgT, _, hva⟩ ↦ ⟨hgT, hva⟩, fun ⟨hgT, hva⟩ ↦ ⟨hgT, hTE hgT, hva⟩⟩
  rw [hH_eq, hL_eq, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_sum,
    Nat.cast_one, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hgE : g ∈ E := hTE (hT.mem_toFinset.mp hg)
  rcases hvals g hgE with hv0 | hva | hvb
  · have h0b : ¬ ((0 : ℝ) = b) := by linarith
    have h0a : ¬ ((0 : ℝ) = a) := by linarith
    simp [hv0, h0b, h0a]
  · have hab' : ¬ (a = b) := by linarith
    simp [hva, hab']
  · have hba' : ¬ (b = a) := by linarith
    simp [hvb, hba']

/-- Checking EF1 for the 4-point configuration
`{(h, ℓ), (h, ℓ + 1), (h + 1, ℓ - 1), (h + 1, ℓ)}` of `thm:two-equitable`. -/
private lemma isEF1On_of_four_point_config [M.RankFinite]
    {v : Set α → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hadd : IsAdditiveOn M.E v) (hnn : IsNonnegOn M.E v)
    (hvals : ∀ g ∈ M.E, v {g} = 0 ∨ v {g} = a ∨ v {g} = b)
    {A : ι → Set α} (hA : IsFeasibleAllocation M A) {h ℓ : ℤ}
    (hcfg : ∀ i, (((A i ∩ {g ∈ M.E | v {g} = b}).ncard : ℤ),
      ((A i ∩ {g ∈ M.E | v {g} = a}).ncard : ℤ)) ∈
      ({(h, ℓ), (h, ℓ + 1), (h + 1, ℓ - 1), (h + 1, ℓ)} : Set (ℤ × ℤ))) :
    IsEF1On (fun _ ↦ v) A := by
  set H := {g ∈ M.E | v {g} = b}
  set L := {g ∈ M.E | v {g} = a}
  refine isEF1On_iff.mpr fun i j hjne ↦ ?_
  have hvi := val_eq_high_low_counts ha hab hadd hvals (hA.subset_ground i) (hA.finite i)
  have hvj := val_eq_high_low_counts ha hab hadd hvals (hA.subset_ground j) (hA.finite j)
  change v (A i) = b * ((A i ∩ H).ncard : ℝ) + a * ((A i ∩ L).ncard : ℝ) at hvi
  change v (A j) = b * ((A j ∩ H).ncard : ℝ) + a * ((A j ∩ L).ncard : ℝ) at hvj
  by_cases hle_val : v (A j) ≤ v (A i)
  · obtain ⟨g, hg⟩ := hjne
    have hm := hadd.mono_of_isNonnegOn hnn (Set.sdiff_subset : A j \ {g} ⊆ A j)
      (hA.subset_ground j) (hA.finite j)
    exact ⟨g, hg, hm.trans hle_val⟩
  · push Not at hle_val
    set hiNat := (A i ∩ H).ncard
    set liNat := (A i ∩ L).ncard
    set hjNat := (A j ∩ H).ncard
    set ljNat := (A j ∩ L).ncard
    have hi_cfg := hcfg i; have hj_cfg := hcfg j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hi_cfg hj_cfg
    by_cases hhj_pos : 1 ≤ hjNat
    · obtain ⟨g, hgB, hgH⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (A j ∩ H).ncard ≠ 0)
      refine ⟨g, hgB, ?_⟩
      rw [hadd.sdiff_singleton (hA.subset_ground j) (hA.finite j) hgB, hgH.2, hvi, hvj]
      have hcast_i : ((hiNat : ℝ) = ((hiNat : ℤ) : ℝ)) ∧ ((liNat : ℝ) = ((liNat : ℤ) : ℝ)) :=
        ⟨by simp, by simp⟩
      have hcast_j : ((hjNat : ℝ) = ((hjNat : ℤ) : ℝ)) ∧ ((ljNat : ℝ) = ((ljNat : ℤ) : ℝ)) :=
        ⟨by simp, by simp⟩
      rw [hcast_i.1, hcast_i.2, hcast_j.1, hcast_j.2]
      rcases hi_cfg with ⟨ehi, eli⟩ | ⟨ehi, eli⟩ | ⟨ehi, eli⟩ | ⟨ehi, eli⟩ <;>
        rcases hj_cfg with ⟨ehj, elj⟩ | ⟨ehj, elj⟩ | ⟨ehj, elj⟩ | ⟨ehj, elj⟩ <;>
        rw [ehi, eli, ehj, elj] <;> push_cast <;> linarith
    · have hhj0 : hjNat = 0 := by omega
      have hlj_pos : 1 ≤ ljNat := by
        by_contra hlj0
        have hlj0' : ljNat = 0 := by omega
        have hvj0 : v (A j) = 0 := by rw [hvj, hhj0, hlj0']; simp
        have hvi_nn : 0 ≤ v (A i) :=
          hadd.nonneg_of_isNonnegOn hnn (hA.subset_ground i) (hA.finite i)
        linarith
      obtain ⟨g, hgB, hgL⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (A j ∩ L).ncard ≠ 0)
      refine ⟨g, hgB, ?_⟩
      rw [hadd.sdiff_singleton (hA.subset_ground j) (hA.finite j) hgB, hgL.2, hvi, hvj]
      have hhi_nn : (0 : ℤ) ≤ (hiNat : ℤ) := Nat.cast_nonneg _
      have hli_nn : (0 : ℤ) ≤ (liNat : ℤ) := Nat.cast_nonneg _
      have hhj_z : (hjNat : ℤ) = 0 := by exact_mod_cast hhj0
      have hcast_i : ((hiNat : ℝ) = ((hiNat : ℤ) : ℝ)) ∧ ((liNat : ℝ) = ((liNat : ℤ) : ℝ)) :=
        ⟨by simp, by simp⟩
      have hcast_j : ((hjNat : ℝ) = ((hjNat : ℤ) : ℝ)) ∧ ((ljNat : ℝ) = ((ljNat : ℤ) : ℝ)) :=
        ⟨by simp, by simp⟩
      rw [hcast_i.1, hcast_i.2, hcast_j.1, hcast_j.2]
      rcases hj_cfg with ⟨ehj, elj⟩ | ⟨ehj, elj⟩ | ⟨ehj, elj⟩ | ⟨ehj, elj⟩
      · exfalso
        have hh0 : h = 0 := by omega
        rcases hi_cfg with ⟨ehi, eli⟩ | ⟨ehi, eli⟩ | ⟨ehi, eli⟩ | ⟨ehi, eli⟩
        · have h1 : hiNat = 0 := by omega
          have h2 : liNat = ljNat := by omega
          rw [hvi, hvj, h1, hhj0, h2] at hle_val; linarith
        · have h1 : hiNat = 0 := by omega
          have h2 : liNat = ljNat + 1 := by omega
          rw [hvi, hvj, h1, hhj0, h2] at hle_val; push_cast at hle_val; linarith
        · have h1 : hiNat = 1 := by omega
          have h2 : ljNat ≤ liNat + 1 := by omega
          have h2r : (ljNat : ℝ) ≤ (liNat : ℝ) + 1 := by exact_mod_cast h2
          have hmul : a * (ljNat : ℝ) ≤ a * ((liNat : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left h2r ha.le
          rw [hvi, hvj, h1, hhj0] at hle_val; push_cast at hle_val; linarith
        · have h1 : hiNat = 1 := by omega
          have h2 : liNat = ljNat := by omega
          rw [hvi, hvj, h1, hhj0, h2] at hle_val; push_cast at hle_val; linarith
      · have hh0 : h = 0 := by omega
        rcases hi_cfg with ⟨ehi, eli⟩ | ⟨ehi, eli⟩ | ⟨ehi, eli⟩ | ⟨ehi, eli⟩ <;>
          rw [ehi, eli, ehj, elj] <;> push_cast <;> linarith
      · exfalso
        have hhm1 : h = -1 := by omega
        rcases hi_cfg with ⟨ehi, eli⟩ | ⟨ehi, eli⟩ | ⟨ehi, eli⟩ | ⟨ehi, eli⟩
        · omega
        · omega
        · have h1 : hiNat = 0 := by omega
          have h2 : liNat = ljNat := by omega
          rw [hvi, hvj, h1, hhj0, h2] at hle_val; linarith
        · have h1 : hiNat = 0 := by omega
          have h2 : liNat = ljNat + 1 := by omega
          rw [hvi, hvj, h1, hhj0, h2] at hle_val; push_cast at hle_val; linarith
      · have hhm1 : h = -1 := by omega
        rcases hi_cfg with ⟨ehi, eli⟩ | ⟨ehi, eli⟩ | ⟨ehi, eli⟩ | ⟨ehi, eli⟩
        · omega
        · omega
        · rw [ehi, eli, ehj, elj]; push_cast; linarith
        · rw [ehi, eli, ehj, elj]; push_cast; linarith

/-- Checking EF1 for the 5-point rebalancing invariant set
`{(h - 1, ℓ + 2), (h, ℓ), (h, ℓ + 1), (h, ℓ + 2), (h + 1, ℓ)}` when `0 < a < b < 2 * a`,
`1 ≤ h`, `0 ≤ ℓ`, and no simultaneously coexisting `(h, ℓ)` and `(h, ℓ + 2)` bundles remain. -/
private lemma isEF1On_of_five_point_no_conflict [M.RankFinite]
    {v : Set α → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb2a : b < 2 * a)
    (hadd : IsAdditiveOn M.E v) (hnn : IsNonnegOn M.E v)
    (hvals : ∀ g ∈ M.E, v {g} = 0 ∨ v {g} = a ∨ v {g} = b)
    {A : ι → Set α} (hA : IsFeasibleAllocation M A) {h ℓ : ℤ} (hh1 : 1 ≤ h) (hℓ0 : 0 ≤ ℓ)
    (hcfg : ∀ k, (((A k ∩ {g ∈ M.E | v {g} = b}).ncard : ℤ),
      ((A k ∩ {g ∈ M.E | v {g} = a}).ncard : ℤ)) ∈
      ({(h - 1, ℓ + 2), (h, ℓ), (h, ℓ + 1), (h, ℓ + 2), (h + 1, ℓ)} : Set (ℤ × ℤ)))
    (hnoconf : ¬ (∃ i j,
      (((A i ∩ {g ∈ M.E | v {g} = b}).ncard : ℤ),
        ((A i ∩ {g ∈ M.E | v {g} = a}).ncard : ℤ)) = (h, ℓ) ∧
      (((A j ∩ {g ∈ M.E | v {g} = b}).ncard : ℤ),
        ((A j ∩ {g ∈ M.E | v {g} = a}).ncard : ℤ)) = (h, ℓ + 2))) :
    IsEF1On (fun _ ↦ v) A := by
  set H := {g ∈ M.E | v {g} = b}
  set L := {g ∈ M.E | v {g} = a}
  refine isEF1On_iff.mpr fun i j hjne ↦ ?_
  have hvi := val_eq_high_low_counts ha hab hadd hvals (hA.subset_ground i) (hA.finite i)
  have hvj := val_eq_high_low_counts ha hab hadd hvals (hA.subset_ground j) (hA.finite j)
  change v (A i) = b * ((A i ∩ H).ncard : ℝ) + a * ((A i ∩ L).ncard : ℝ) at hvi
  change v (A j) = b * ((A j ∩ H).ncard : ℝ) + a * ((A j ∩ L).ncard : ℝ) at hvj
  by_cases hle_val : v (A j) ≤ v (A i)
  · obtain ⟨g, hg⟩ := hjne
    have hm := hadd.mono_of_isNonnegOn hnn (Set.sdiff_subset : A j \ {g} ⊆ A j)
      (hA.subset_ground j) (hA.finite j)
    exact ⟨g, hg, hm.trans hle_val⟩
  · push Not at hle_val
    have hi_cfg := hcfg i; have hj_cfg := hcfg j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi_cfg hj_cfg
    have hvi_ge : b * (h : ℝ) + a * (ℓ : ℝ) ≤ v (A i) := by
      rw [hvi, show ((A i ∩ H).ncard : ℝ) = (((A i ∩ H).ncard : ℤ) : ℝ) by simp,
        show ((A i ∩ L).ncard : ℝ) = (((A i ∩ L).ncard : ℤ) : ℝ) by simp]
      rcases hi_cfg with hi | hi | hi | hi | hi <;>
        obtain ⟨ehi, eli⟩ := Prod.mk.inj hi <;> rw [ehi, eli] <;> push_cast <;> linarith
    rcases hj_cfg with hj | hj | hj | hj | hj
    · -- `j` has `(h - 1, ℓ + 2)`: remove a good in `A j ∩ L`.
      obtain ⟨ehj, elj⟩ := Prod.mk.inj hj
      have hlj_pos : (A j ∩ L).ncard ≠ 0 := by omega
      obtain ⟨g, hgB, hgL⟩ := Set.nonempty_of_ncard_ne_zero hlj_pos
      refine ⟨g, hgB, ?_⟩
      rw [hadd.sdiff_singleton (hA.subset_ground j) (hA.finite j) hgB, hgL.2, hvj,
        show ((A j ∩ H).ncard : ℝ) = (((A j ∩ H).ncard : ℤ) : ℝ) by simp,
        show ((A j ∩ L).ncard : ℝ) = (((A j ∩ L).ncard : ℤ) : ℝ) by simp, ehj, elj]
      push_cast; linarith
    · -- `j` has `(h, ℓ)`: impossible since `v (A j) = b*h + a*ℓ ≤ v (A i) < v (A j)`.
      exfalso
      obtain ⟨ehj, elj⟩ := Prod.mk.inj hj
      rw [hvj, show ((A j ∩ H).ncard : ℝ) = (((A j ∩ H).ncard : ℤ) : ℝ) by simp,
        show ((A j ∩ L).ncard : ℝ) = (((A j ∩ L).ncard : ℤ) : ℝ) by simp, ehj, elj] at hle_val
      linarith
    · -- `j` has `(h, ℓ + 1)`: remove a good in `A j ∩ H`.
      obtain ⟨ehj, elj⟩ := Prod.mk.inj hj
      obtain ⟨g, hgB, hgH⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (A j ∩ H).ncard ≠ 0)
      refine ⟨g, hgB, ?_⟩
      rw [hadd.sdiff_singleton (hA.subset_ground j) (hA.finite j) hgB, hgH.2, hvj,
        show ((A j ∩ H).ncard : ℝ) = (((A j ∩ H).ncard : ℤ) : ℝ) by simp,
        show ((A j ∩ L).ncard : ℝ) = (((A j ∩ L).ncard : ℤ) : ℝ) by simp, ehj, elj]
      push_cast; linarith
    · -- `j` has `(h, ℓ + 2)`: by `hnoconf`, `i` cannot have `(h, ℓ)`.
      obtain ⟨ehj, elj⟩ := Prod.mk.inj hj
      have hi_not_hl : ¬ ((((A i ∩ H).ncard : ℤ), ((A i ∩ L).ncard : ℤ)) = (h, ℓ)) :=
        fun hi_eq ↦ hnoconf ⟨i, j, hi_eq, hj⟩
      have hvi_ge' : b * ((h : ℝ) - 1) + a * ((ℓ : ℝ) + 2) ≤ v (A i) := by
        rw [hvi, show ((A i ∩ H).ncard : ℝ) = (((A i ∩ H).ncard : ℤ) : ℝ) by simp,
          show ((A i ∩ L).ncard : ℝ) = (((A i ∩ L).ncard : ℤ) : ℝ) by simp]
        rcases hi_cfg with hi | hi | hi | hi | hi
        · obtain ⟨ehi, eli⟩ := Prod.mk.inj hi; rw [ehi, eli]; push_cast; linarith
        · exact absurd hi hi_not_hl
        · obtain ⟨ehi, eli⟩ := Prod.mk.inj hi; rw [ehi, eli]; push_cast; linarith
        · obtain ⟨ehi, eli⟩ := Prod.mk.inj hi; rw [ehi, eli]; push_cast; linarith
        · obtain ⟨ehi, eli⟩ := Prod.mk.inj hi; rw [ehi, eli]; push_cast; linarith
      obtain ⟨g, hgB, hgH⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (A j ∩ H).ncard ≠ 0)
      refine ⟨g, hgB, ?_⟩
      rw [hadd.sdiff_singleton (hA.subset_ground j) (hA.finite j) hgB, hgH.2, hvj,
        show ((A j ∩ H).ncard : ℝ) = (((A j ∩ H).ncard : ℤ) : ℝ) by simp,
        show ((A j ∩ L).ncard : ℝ) = (((A j ∩ L).ncard : ℤ) : ℝ) by simp, ehj, elj]
      push_cast; linarith
    · -- `j` has `(h + 1, ℓ)`: remove a good in `A j ∩ H`.
      obtain ⟨ehj, elj⟩ := Prod.mk.inj hj
      obtain ⟨g, hgB, hgH⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (A j ∩ H).ncard ≠ 0)
      refine ⟨g, hgB, ?_⟩
      rw [hadd.sdiff_singleton (hA.subset_ground j) (hA.finite j) hgB, hgH.2, hvj,
        show ((A j ∩ H).ncard : ℝ) = (((A j ∩ H).ncard : ℤ) : ℝ) by simp,
        show ((A j ∩ L).ncard : ℝ) = (((A j ∩ L).ncard : ℤ) : ℝ) by simp, ehj, elj]
      push_cast; linarith

/-- Iterative `(t, S)`-exchange rebalancing loop (`main-journal.tex:294-317`) eliminating all
coexisting `(h, ℓ)` and `(h, ℓ + 2)` pairs inside the 5-point configuration set. -/
private lemma rebalance_five_point_loop [Fintype ι] [M.RankFinite]
    {v : Set α → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb2a : b < 2 * a)
    (hadd : IsAdditiveOn M.E v) (hnn : IsNonnegOn M.E v)
    (hvals : ∀ g ∈ M.E, v {g} = 0 ∨ v {g} = a ∨ v {g} = b)
    {h ℓ : ℤ} (hh1 : 1 ≤ h) (hℓ0 : 0 ≤ ℓ) :
    ∀ n : ℕ, ∀ A : ι → Set α, IsFeasibleAllocation M A →
      (∀ k, (((A k ∩ {g ∈ M.E | v {g} = b}).ncard : ℤ),
        ((A k ∩ {g ∈ M.E | v {g} = a}).ncard : ℤ)) ∈
        ({(h - 1, ℓ + 2), (h, ℓ), (h, ℓ + 1), (h, ℓ + 2), (h + 1, ℓ)} : Set (ℤ × ℤ))) →
      (Finset.univ.filter fun k : ι ↦
        (((A k ∩ {g ∈ M.E | v {g} = b}).ncard : ℤ),
          ((A k ∩ {g ∈ M.E | v {g} = a}).ncard : ℤ)) = (h, ℓ + 2)).card ≤ n →
      ∃ B ∈ feasibleAllocations (ι := ι) M, IsEF1On (fun _ ↦ v) B := by
  classical
  set H := {g ∈ M.E | v {g} = b}
  set L := {g ∈ M.E | v {g} = a}
  have hHL_disj : Disjoint H L := Set.disjoint_left.mpr fun g hgH hgL ↦ by
    have h1 : v {g} = b := hgH.2; have h2 : v {g} = a := hgL.2; linarith
  intro n; induction n with
  | zero =>
    intro A hA hcfg hcard0
    have hempty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
    refine ⟨A, hA, isEF1On_of_five_point_no_conflict ha hab hb2a hadd hnn hvals hA hh1 hℓ0 hcfg ?_⟩
    rintro ⟨i, j, -, hj⟩
    have hjmem : j ∈ Finset.univ.filter (fun k : ι ↦
        (((A k ∩ H).ncard : ℤ), ((A k ∩ L).ncard : ℤ)) = (h, ℓ + 2)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hempty] at hjmem
    exact Finset.notMem_empty j hjmem
  | succ n ih =>
    intro A hA hcfg hcard_le
    by_cases hconf : ∃ i j : ι,
        (((A i ∩ H).ncard : ℤ), ((A i ∩ L).ncard : ℤ)) = (h, ℓ) ∧
        (((A j ∩ H).ncard : ℤ), ((A j ∩ L).ncard : ℤ)) = (h, ℓ + 2)
    · obtain ⟨i, j, hi_eq, hj_eq⟩ := hconf
      obtain ⟨ehi, eli⟩ := Prod.mk.inj hi_eq
      obtain ⟨ehj, elj⟩ := Prod.mk.inj hj_eq
      have hji : j ≠ i := fun heq ↦ by subst heq; omega
      let S : Set α := (A i ∪ A j) \ (H ∪ L)
      have hcard_S : ∀ {k : ι}, A k ⊆ A i ∪ A j →
          (A k ∩ S).ncard + (A k ∩ H).ncard + (A k ∩ L).ncard = M.rank := fun {k} hsub ↦ by
        have heq : A k ∩ S = A k \ (A k ∩ (H ∪ L)) := by
          ext e; simp only [S, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union]
          exact ⟨fun ⟨hek, _, hn⟩ ↦ ⟨hek, fun ⟨_, h12⟩ ↦ hn h12⟩,
            fun ⟨hek, hn⟩ ↦ ⟨hek, hsub hek, fun h12 ↦ hn ⟨hek, h12⟩⟩⟩
        have hs := Set.ncard_sdiff_add_ncard_of_subset
          (Set.inter_subset_left : A k ∩ (H ∪ L) ⊆ A k) (hA.finite k)
        have hun : (A k ∩ (H ∪ L)).ncard = (A k ∩ H).ncard + (A k ∩ L).ncard := by
          rw [Set.inter_union_distrib_left,
            Set.ncard_union_eq (hHL_disj.mono inter_subset_right inter_subset_right)
              ((hA.finite k).inter_of_left H) ((hA.finite k).inter_of_left L)]
        rw [← heq, hA.ncard_eq_rank k, hun] at hs
        omega
      have hSi := hcard_S (k := i) Set.subset_union_left
      have hSj := hcard_S (k := j) Set.subset_union_right
      have hS_lt : (A j ∩ S).ncard < (A i ∩ S).ncard := by omega
      obtain ⟨t, ht, X, hX⟩ := exists_isTExchangeableSet (hA.isBase j) (hA.isBase i)
        (hA.disjoint hji) hS_lt
      let A' : ι → Set α := fun m ↦
        if m = j then symmDiff (A j) X else if m = i then symmDiff (A i) X else A m
      have hA' : IsFeasibleAllocation M A' :=
        (hA.isBasePartition.update_pair hji hX.isExchangeableSet).isFeasibleAllocation
      have ht_HL : t ∈ H ∪ L := by
        by_contra hn; exact ht.2 ⟨Or.inr ht.1, hn⟩
      have hdisj_SH : Disjoint S H := Set.disjoint_left.mpr fun _ hs hh ↦ hs.2 (Or.inl hh)
      have hdisj_SL : Disjoint S L := Set.disjoint_left.mpr fun _ hs hl ↦ hs.2 (Or.inr hl)
      have hnew_ji :
          ((((A' j ∩ H).ncard : ℤ), ((A' j ∩ L).ncard : ℤ)) = (h - 1, ℓ + 2) ∧
            (((A' i ∩ H).ncard : ℤ), ((A' i ∩ L).ncard : ℤ)) = (h + 1, ℓ)) ∨
          ((((A' j ∩ H).ncard : ℤ), ((A' j ∩ L).ncard : ℤ)) = (h, ℓ + 1) ∧
            (((A' i ∩ H).ncard : ℤ), ((A' i ∩ L).ncard : ℤ)) = (h, ℓ + 1)) := by
        have hAj : A' j = symmDiff (A j) X := by simp [A']
        have hAi : A' i = symmDiff (A i) X := by simp [A', hji.symm]
        rw [hAj, hAi]
        rcases ht_HL with htH | htL
        · have htL' : t ∉ L := Set.disjoint_left.mp hHL_disj htH
          have hcH := hX.ncard_symmDiff_disjoint_of_mem (hA.isBase j) (hA.isBase i)
            (hA.disjoint hji) ht hdisj_SH htH
          have hcL := hX.ncard_symmDiff_disjoint_of_notMem hdisj_SL htL'
          exact Or.inl ⟨Prod.ext (by omega) (by rw [hcL.1]; exact elj),
            Prod.ext (by rw [hcH.2]; omega) (by rw [hcL.2]; exact eli)⟩
        · have htH' : t ∉ H := Set.disjoint_right.mp hHL_disj htL
          have hcH := hX.ncard_symmDiff_disjoint_of_notMem hdisj_SH htH'
          have hcL := hX.ncard_symmDiff_disjoint_of_mem (hA.isBase j) (hA.isBase i)
            (hA.disjoint hji) ht hdisj_SL htL
          exact Or.inr ⟨Prod.ext (by rw [hcH.1]; exact ehj) (by omega),
            Prod.ext (by rw [hcH.2]; exact ehi) (by rw [hcL.2]; omega)⟩
      have hcfg' : ∀ k, (((A' k ∩ H).ncard : ℤ), ((A' k ∩ L).ncard : ℤ)) ∈
          ({(h - 1, ℓ + 2), (h, ℓ), (h, ℓ + 1), (h, ℓ + 2), (h + 1, ℓ)} : Set (ℤ × ℤ)) := by
        intro k
        by_cases hkj : k = j
        · subst hkj
          rcases hnew_ji with ⟨hj', -⟩ | ⟨hj', -⟩ <;> simp [hj']
        · by_cases hki : k = i
          · subst hki
            rcases hnew_ji with ⟨-, hi'⟩ | ⟨-, hi'⟩ <;> simp [hi']
          · simpa [A', hkj, hki] using hcfg k
      let badF := fun B : ι → Set α ↦ Finset.univ.filter fun k : ι ↦
        (((B k ∩ H).ncard : ℤ), ((B k ∩ L).ncard : ℤ)) = (h, ℓ + 2)
      have hsub_erase : badF A' ⊆ (badF A).erase j := by
        intro k hk
        have hk_eq : (((A' k ∩ H).ncard : ℤ), ((A' k ∩ L).ncard : ℤ)) = (h, ℓ + 2) :=
          (Finset.mem_filter.mp hk).2
        have hkj : k ≠ j := fun heq ↦ by
          subst heq
          rcases hnew_ji with ⟨hj', -⟩ | ⟨hj', -⟩ <;>
            have := Prod.mk.inj (hj'.symm.trans hk_eq) <;> omega
        have hki : k ≠ i := fun heq ↦ by
          subst heq
          rcases hnew_ji with ⟨-, hi'⟩ | ⟨-, hi'⟩ <;>
            have := Prod.mk.inj (hi'.symm.trans hk_eq) <;> omega
        rw [Finset.mem_erase]
        refine ⟨hkj, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩⟩
        simpa [A', hkj, hki] using hk_eq
      have hj_in_bad : j ∈ badF A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_eq⟩
      have hcard_lt : (badF A').card ≤ n := by
        have h1 := Finset.card_le_card hsub_erase
        rw [Finset.card_erase_of_mem hj_in_bad] at h1
        have hpos : 1 ≤ (badF A).card := Finset.card_pos.mpr ⟨j, hj_in_bad⟩
        dsimp only [badF] at h1 hpos ⊢
        omega
      exact ih A' hA' hcfg' hcard_lt
    · exact ⟨A, hA,
        isEF1On_of_five_point_no_conflict ha hab hb2a hadd hnn hvals hA hh1 hℓ0 hcfg hconf⟩

/-- Core `{0, a, b}` case (`0 < a < b`) of `thm:tri-val-ef1`. -/
private lemma exists_feasible_isEF1On_of_zero_a_b [Finite ι] [Nonempty ι] [M.RankFinite]
    (hpart : (feasibleAllocations (ι := ι) M).Nonempty)
    {v : Set α → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hadd : IsAdditiveOn M.E v)
    (hvals : ∀ g ∈ M.E, v {g} = 0 ∨ v {g} = a ∨ v {g} = b) :
    ∃ A ∈ feasibleAllocations (ι := ι) M, IsEF1On (fun _ ↦ v) A := by
  classical
  let _ := Fintype.ofFinite ι
  have hnn : IsNonnegOn M.E v := isNonnegOn_iff.mpr fun g hg ↦ by
    rcases hvals g hg with h0 | ha' | hb' <;> linarith
  obtain ⟨A₀, hA₀⟩ := hpart
  let H := {g ∈ M.E | v {g} = b}
  let L := {g ∈ M.E | v {g} = a}
  have hHL_disj : Disjoint H L := Set.disjoint_left.mpr fun g hgH hgL ↦ by
    have h1 : v {g} = b := hgH.2; have h2 : v {g} = a := hgL.2; linarith
  obtain ⟨A₁, hA₁_part, -, -, -, h, ℓ, hcfg⟩ :=
    exists_two_equitable_isBasePartition ⟨A₀, hA₀.isBasePartition⟩ hHL_disj
  have hA₁ : IsFeasibleAllocation M A₁ := hA₁_part.isFeasibleAllocation
  rcases hcfg with hcfg3 | hcfg4
  · -- 3-point configuration `{(h, ℓ), (h, ℓ + 1), (h, ℓ + 2)}`
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hi₀ := hcfg3 i₀
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hi₀
    have hh_eq : ((A₁ i₀ ∩ H).ncard : ℤ) = h := by
      rcases hi₀ with ⟨eh, _⟩ | ⟨eh, _⟩ | ⟨eh, _⟩ <;> exact eh
    have hh_nn : 0 ≤ h := by omega
    by_cases hh0 : h = 0
    · -- `h = 0`: every `A₁ i ∩ H` is empty, so `v {g} ∈ {0, a}` on `M.E`; scale to binary!
      have hH_empty : ∀ g ∈ M.E, v {g} ≠ b := fun g hgE hvb ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hA₁.iUnion_eq ▸ hgE)
        have hicfg := hcfg3 i
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hicfg
        have hnc0 : (A₁ i ∩ H).ncard = 0 := by
          rcases hicfg with ⟨eh, _⟩ | ⟨eh, _⟩ | ⟨eh, _⟩ <;> omega
        have hem : A₁ i ∩ H = ∅ := (Set.ncard_eq_zero ((hA₁.finite i).inter_of_left H)).mp hnc0
        exact Set.notMem_empty g (hem ▸ ⟨hi, hgE, hvb⟩)
      let vBin : Set α → ℝ := fun S ↦ a⁻¹ * v S
      have hbin : IsBinaryValuationOn M.E vBin := isBinaryValuationOn_iff.mpr
        ⟨hadd.smul a⁻¹, fun g hg ↦ by
          rcases hvals g hg with hv0 | hva | hvb
          · exact Or.inl (by simp [vBin, hv0])
          · exact Or.inr (by simp [vBin, hva, inv_mul_cancel₀ ha.ne'])
          · exact absurd hvb (hH_empty g hg)⟩
      obtain ⟨B, hB, hef1_bin⟩ := exists_feasible_isEF1On_of_identical_binary ⟨A₀, hA₀⟩ hbin
      refine ⟨B, hB, isEF1On_of_nonneg_scale (s := fun _ ↦ a) (fun _ ↦ ha.le) (fun _ S ↦ ?_)
        hef1_bin⟩
      dsimp only [vBin]; rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    · have hh1 : 1 ≤ h := by omega
      by_cases hb2a : 2 * a ≤ b
      · -- When `2 * a ≤ b`, removing one `b`-valued good already eliminates envy.
        refine ⟨A₁, hA₁, isEF1On_iff.mpr fun i j _ ↦ ?_⟩
        have hvi := val_eq_high_low_counts ha hab hadd hvals (hA₁.subset_ground i) (hA₁.finite i)
        have hvj := val_eq_high_low_counts ha hab hadd hvals (hA₁.subset_ground j) (hA₁.finite j)
        change v (A₁ i) = b * ((A₁ i ∩ H).ncard : ℝ) + a * ((A₁ i ∩ L).ncard : ℝ) at hvi
        change v (A₁ j) = b * ((A₁ j ∩ H).ncard : ℝ) + a * ((A₁ j ∩ L).ncard : ℝ) at hvj
        have hi_c := hcfg3 i; have hj_c := hcfg3 j
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hi_c hj_c
        have hhj_eq : ((A₁ j ∩ H).ncard : ℤ) = h := by
          rcases hj_c with ⟨eh, _⟩ | ⟨eh, _⟩ | ⟨eh, _⟩ <;> exact eh
        obtain ⟨g, hgB, hgH⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (A₁ j ∩ H).ncard ≠ 0)
        refine ⟨g, hgB, ?_⟩
        rw [hadd.sdiff_singleton (hA₁.subset_ground j) (hA₁.finite j) hgB, hgH.2, hvi, hvj,
          show ((A₁ i ∩ H).ncard : ℝ) = (((A₁ i ∩ H).ncard : ℤ) : ℝ) by simp,
          show ((A₁ i ∩ L).ncard : ℝ) = (((A₁ i ∩ L).ncard : ℤ) : ℝ) by simp,
          show ((A₁ j ∩ H).ncard : ℝ) = (((A₁ j ∩ H).ncard : ℤ) : ℝ) by simp,
          show ((A₁ j ∩ L).ncard : ℝ) = (((A₁ j ∩ L).ncard : ℤ) : ℝ) by simp]
        rcases hi_c with ⟨ehi, eli⟩ | ⟨ehi, eli⟩ | ⟨ehi, eli⟩ <;>
          rcases hj_c with ⟨ehj, elj⟩ | ⟨ehj, elj⟩ | ⟨ehj, elj⟩ <;>
          rw [ehi, eli, ehj, elj] <;> push_cast <;> linarith
      · -- `b < 2 * a` and `1 ≤ h`: normalize `ℓ` to `min_k |A₁ k ∩ L| ≥ 0` if needed, then loop!
        push Not at hb2a
        obtain ⟨kmin, -, hkmin⟩ :=
          Finset.exists_min_image Finset.univ (fun k ↦ ((A₁ k ∩ L).ncard : ℤ)) Finset.univ_nonempty
        let ℓ' : ℤ := ((A₁ kmin ∩ L).ncard : ℤ)
        have hℓ'0 : 0 ≤ ℓ' := Nat.cast_nonneg _
        have hcfg5 : ∀ k, (((A₁ k ∩ H).ncard : ℤ), ((A₁ k ∩ L).ncard : ℤ)) ∈
            ({(h - 1, ℓ' + 2), (h, ℓ'), (h, ℓ' + 1), (h, ℓ' + 2), (h + 1, ℓ')} :
              Set (ℤ × ℤ)) := by
          intro k
          have hk_lo : ℓ' ≤ ((A₁ k ∩ L).ncard : ℤ) := hkmin k (Finset.mem_univ k)
          have hk_c := hcfg3 k; have hm_c := hcfg3 kmin
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hk_c hm_c ⊢
          have ehk : ((A₁ k ∩ H).ncard : ℤ) = h := by
            rcases hk_c with ⟨eh, _⟩ | ⟨eh, _⟩ | ⟨eh, _⟩ <;> exact eh
          have hdiff_le : ((A₁ k ∩ L).ncard : ℤ) ≤ ℓ' + 2 := by
            dsimp [ℓ'] at hk_lo ⊢
            rcases hk_c with ⟨_, el1⟩ | ⟨_, el1⟩ | ⟨_, el1⟩ <;>
              rcases hm_c with ⟨_, el2⟩ | ⟨_, el2⟩ | ⟨_, el2⟩ <;> omega
          have hcases : ((A₁ k ∩ L).ncard : ℤ) = ℓ' ∨
              ((A₁ k ∩ L).ncard : ℤ) = ℓ' + 1 ∨
              ((A₁ k ∩ L).ncard : ℤ) = ℓ' + 2 := by omega
          rcases hcases with h0 | h1 | h2
          · exact Or.inr (Or.inl ⟨ehk, h0⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨ehk, h1⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ehk, h2⟩)))
        exact rebalance_five_point_loop ha hab hb2a hadd hnn hvals hh1 hℓ'0
          (Fintype.card ι) A₁ hA₁ hcfg5 (Finset.card_filter_le _ _)
  · exact ⟨A₁, hA₁, isEF1On_of_four_point_config ha hab hadd hnn hvals hA₁ hcfg4⟩

/-- **Theorem (`thm:tri-val-ef1`, `prelim-journal.tex:95-98`, `main-journal.tex:286-317`)**: given
a finite-rank matroid `M` whose ground set partitions into `|ι|` disjoint bases
(`[Finite ι] [Nonempty ι]`), if all agents share an identical nonnegative tri-valued additive
valuation `v` on `M.E`, then there exists a feasible EF1 allocation. -/
theorem exists_feasible_isEF1On_of_identical_triValued [Finite ι] [Nonempty ι] [M.RankFinite]
    (hpart : (feasibleAllocations (ι := ι) M).Nonempty)
    {v : Set α → ℝ} (hnn : IsNonnegOn M.E v) (htri : IsTriValuedValuationOn M.E v) :
    ∃ A ∈ feasibleAllocations (ι := ι) M, IsEF1On (fun _ ↦ v) A := by
  classical
  obtain ⟨A₀, hA₀⟩ := hpart
  obtain ⟨hadd, x₀, y₀, z₀, hxyz⟩ := isTriValuedValuationOn_iff.mp htri
  by_cases hEne : M.E.Nonempty
  · have hEfin : M.E.Finite := hA₀.ground_finite
    let V : Finset ℝ := hEfin.toFinset.image (fun g ↦ v {g})
    have hVne : V.Nonempty := (hEfin.toFinset_nonempty.mpr hEne).image _
    have hVcard : V.card ≤ 3 := by
      have hsub : V ⊆ {x₀, y₀, z₀} := fun r hr ↦ by
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hr
        rcases hxyz g (hEfin.mem_toFinset.mp hg) with h | h | h <;> simp [h]
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans
        (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
    let c : ℝ := V.min' hVne
    have hc_mem : c ∈ V := Finset.min'_mem V hVne
    have hc_le : ∀ g ∈ M.E, c ≤ v {g} := fun g hg ↦
      Finset.min'_le V (v {g}) (Finset.mem_image_of_mem _ (hEfin.mem_toFinset.mpr hg))
    have hc_nn : 0 ≤ c := by
      obtain ⟨g, hg, hcg⟩ := Finset.mem_image.mp hc_mem
      exact hcg ▸ isNonnegOn_iff.mp hnn g (hEfin.mem_toFinset.mp hg)
    let v' : Set α → ℝ := shiftedVal M.E v c
    have hv'_add : IsAdditiveOn M.E v' := isAdditiveOn_shiftedVal hadd c
    let V' : Finset ℝ := V.image (fun r ↦ r - c)
    let P : Finset ℝ := V'.erase 0
    have h0_mem : (0 : ℝ) ∈ V' := by
      rw [Finset.mem_image]; exact ⟨c, hc_mem, sub_self c⟩
    have hPcard : P.card ≤ 2 := by
      have h1 : V'.card ≤ V.card := Finset.card_image_le
      have h2 : P.card = V'.card - 1 := Finset.card_erase_of_mem h0_mem
      omega
    have hP_pos : ∀ r ∈ P, 0 < r := fun r hr ↦ by
      obtain ⟨hne0, hrV'⟩ := Finset.mem_erase.mp hr
      obtain ⟨u, huV, rfl⟩ := Finset.mem_image.mp hrV'
      have hle : c ≤ u := Finset.min'_le V u huV
      exact lt_of_le_of_ne (sub_nonneg.mpr hle) (Ne.symm hne0)
    have hv'_mem : ∀ g ∈ M.E, v' {g} = 0 ∨ v' {g} ∈ P := fun g hg ↦ by
      dsimp [v']; rw [shiftedVal_singleton hg]
      by_cases h0 : v {g} - c = 0
      · exact Or.inl h0
      · refine Or.inr (Finset.mem_erase.mpr ⟨h0, Finset.mem_image.mpr ⟨v {g}, ?_, rfl⟩⟩)
        exact Finset.mem_image_of_mem _ (hEfin.mem_toFinset.mpr hg)
    suffices hex' : ∃ A ∈ feasibleAllocations (ι := ι) M, IsEF1On (fun _ ↦ v') A by
      obtain ⟨A, hA, hef1'⟩ := hex'
      exact ⟨A, hA, (isEF1On_of_shifted_feasibleAllocation hA (fun _ ↦ hadd) (fun _ ↦ hv'_add)
        (fun _ g hg ↦ shiftedVal_singleton hg) (fun _ ↦ hc_nn) (fun _ ↦ hc_le) hef1').2⟩
    rcases Nat.lt_or_ge P.card 2 with hPlt2 | hPge2
    · rcases Nat.eq_zero_or_pos P.card with hP0 | hPpos
      · -- `P` is empty: `v' {g} = 0` for all `g ∈ M.E`.
        have hv'0 : ∀ T ⊆ M.E, T.Finite → v' T = 0 := fun T hTE hTf ↦ by
          rw [isAdditiveOn_iff.mp hv'_add hTE hTf]
          refine Finset.sum_eq_zero fun g hg ↦ ?_
          rcases hv'_mem g (hTE (hTf.mem_toFinset.mp hg)) with h0 | hmem
          · exact h0
          · rw [Finset.card_eq_zero.mp hP0] at hmem; exact absurd hmem (Finset.notMem_empty _)
        refine ⟨A₀, hA₀, IsEF1On.of_not_enviesOn hA₀.subset_ground hA₀.finite
          (fun _ ↦ hv'_add) (fun _ ↦ isNonnegOn_iff.mpr fun g hg ↦ by
            rcases hv'_mem g hg with h0 | hp
            · simp [h0]
            · rw [Finset.card_eq_zero.mp hP0] at hp; exact absurd hp (Finset.notMem_empty _))
          fun i j ↦ not_enviesOn_iff.mpr ?_⟩
        rw [hv'0 _ (hA₀.subset_ground i) (hA₀.finite i),
          hv'0 _ (hA₀.subset_ground j) (hA₀.finite j)]
      · -- `P.card = 1`: `P = {a}` with `0 < a`, reduce to binary.
        have hP1 : P.card = 1 := by omega
        obtain ⟨a, haP⟩ := Finset.card_eq_one.mp hP1
        have ha : 0 < a := hP_pos a (haP ▸ Finset.mem_singleton_self a)
        let vBin : Set α → ℝ := fun S ↦ a⁻¹ * v' S
        have hbin : IsBinaryValuationOn M.E vBin := isBinaryValuationOn_iff.mpr
          ⟨hv'_add.smul a⁻¹, fun g hg ↦ by
            rcases hv'_mem g hg with h0 | hp
            · exact Or.inl (by simp [vBin, h0])
            · rw [haP, Finset.mem_singleton] at hp
              exact Or.inr (by simp [vBin, hp, inv_mul_cancel₀ ha.ne'])⟩
        obtain ⟨A, hA, hef1_bin⟩ := exists_feasible_isEF1On_of_identical_binary ⟨A₀, hA₀⟩ hbin
        refine ⟨A, hA, isEF1On_of_nonneg_scale (s := fun _ ↦ a) (fun _ ↦ ha.le) (fun _ S ↦ ?_)
          hef1_bin⟩
        dsimp only [vBin]; rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    · -- `P.card = 2`: `P = {a, b}` with `0 < a < b`.
      have hP2 : P.card = 2 := by omega
      obtain ⟨a, b, hab_ne, hPeq⟩ := Finset.card_eq_two.mp hP2
      have ha_pos : 0 < a := hP_pos a (hPeq ▸ Finset.mem_insert_self a {b})
      have hb_pos : 0 < b :=
        hP_pos b (hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      rcases lt_or_gt_of_ne hab_ne with hab | hba
      · refine exists_feasible_isEF1On_of_zero_a_b ⟨A₀, hA₀⟩ ha_pos hab hv'_add fun g hg ↦ ?_
        rcases hv'_mem g hg with h0 | hp
        · exact Or.inl h0
        · rw [hPeq] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          exact Or.inr hp
      · refine exists_feasible_isEF1On_of_zero_a_b ⟨A₀, hA₀⟩ hb_pos hba hv'_add fun g hg ↦ ?_
        rcases hv'_mem g hg with h0 | hp
        · exact Or.inl h0
        · rw [hPeq] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          exact Or.inr hp.symm
  · -- `M.E = ∅`: every feasible bundle is empty, so `A₀` is vacuously EF1.
    rw [Set.not_nonempty_iff_eq_empty] at hEne
    refine ⟨A₀, hA₀, isEF1On_iff.mpr fun i j hjne ↦ ?_⟩
    exact absurd (Set.subset_empty_iff.mp (hEne ▸ hA₀.subset_ground j) ▸ hjne)
      Set.not_nonempty_empty

/-- **Corollary (`cor:EF1-two-agents` on `Fin 2`, `main-journal.tex:321-323`)**: for two agents
with (not necessarily identical) nonnegative tri-valued additive valuations on `M.E`, if `M.E`
partitions into two disjoint bases, there exists a feasible EF1 allocation. -/
theorem exists_feasible_isEF1On_fin2_triValued [M.RankFinite]
    (hpart : (feasibleAllocations (ι := Fin 2) M).Nonempty)
    {v : Fin 2 → Set α → ℝ}
    (hnn : ∀ i, IsNonnegOn M.E (v i)) (htri : ∀ i, IsTriValuedValuationOn M.E (v i)) :
    ∃ A ∈ feasibleAllocations (ι := Fin 2) M, IsEF1On v A := by
  obtain ⟨A, hA, hef1_0⟩ := exists_feasible_isEF1On_of_identical_triValued hpart (hnn 0) (htri 0)
  exact cut_and_choose_fin2 hA (fun i ↦ (htri i).isAdditiveOn) hnn hef1_0

/-- **Corollary (`cor:EF1-two-agents` for general 2-element agent types,
`main-journal.tex:321-323`)**: for any agent type `[Fintype ι]` with `Fintype.card ι = 2` and
heterogeneous nonnegative tri-valued additive valuations on `M.E`, if `M.E` partitions into two
disjoint bases, there exists a feasible EF1 allocation. -/
theorem exists_feasible_isEF1On_two_agents_triValued [Fintype ι] [M.RankFinite]
    (hcard : Fintype.card ι = 2)
    (hpart : (feasibleAllocations (ι := ι) M).Nonempty)
    {v : ι → Set α → ℝ}
    (hnn : ∀ i, IsNonnegOn M.E (v i)) (htri : ∀ i, IsTriValuedValuationOn M.E (v i)) :
    ∃ A ∈ feasibleAllocations (ι := ι) M, IsEF1On v A := by
  let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨A₀, hA₀⟩ := hpart
  have hpart2 : (feasibleAllocations (ι := Fin 2) M).Nonempty := by
    refine ⟨A₀ ∘ e, isFeasibleAllocation_iff_isBasePartition.mpr (isBasePartition_iff.mpr
      ⟨fun i ↦ hA₀.isBase (e i), fun i j hij ↦ hA₀.disjoint (e.injective.ne hij), ?_⟩)⟩
    rw [← hA₀.iUnion_eq]
    ext g; simp only [Set.mem_iUnion, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨k, hk⟩ ↦ ⟨e.symm k, by simpa using hk⟩⟩
  obtain ⟨B, hB, hef1⟩ := exists_feasible_isEF1On_fin2_triValued hpart2
    (v := fun i ↦ v (e i)) (fun i ↦ hnn (e i)) (fun i ↦ htri (e i))
  let A : ι → Set α := B ∘ e.symm
  have hA : IsFeasibleAllocation M A := by
    refine isFeasibleAllocation_iff_isBasePartition.mpr (isBasePartition_iff.mpr
      ⟨fun k ↦ hB.isBase (e.symm k), fun k₁ k₂ hne ↦ hB.disjoint (e.symm.injective.ne hne), ?_⟩)
    rw [← hB.iUnion_eq]
    ext g; simp only [Set.mem_iUnion, A, Function.comp_apply]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e.symm k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨e i, by simpa using hi⟩⟩
  refine ⟨A, hA, isEF1On_iff.mpr fun k₁ k₂ hk₂ ↦ ?_⟩
  have hef := isEF1On_iff.mp hef1 (e.symm k₁) (e.symm k₂) hk₂
  simpa [A] using hef

end TriValuedEF1

/-! ### 5. Appendix A: Gabow's Conjecture Implies EF1 (`lem:GabowImpliesEF1`) -/

section GabowImpliesEF1

variable {ι α : Type*} {M : Matroid α}

/-- Sorted nondecreasing valuation vector `Lex(A) = (v(A_{σ(1)}), …, v(A_{σ(n)}))` of an
allocation `A : ι → Set α` (`Appendix.tex:6-7`). -/
noncomputable def lexProfile [Fintype ι] (v : Set α → ℝ) (A : ι → Set α) : List ℝ := by
  classical
  exact ((Finset.univ : Finset ι).val.map fun i ↦ v (A i)).sort (· ≤ ·)

/-- An allocation `A` maximizes `lexProfile v` lexicographically among all feasible allocations of
`M` (`Appendix.tex:9`). -/
def IsLexMaxFeasibleAllocation [Fintype ι] (M : Matroid α) (v : Set α → ℝ) (A : ι → Set α) :
    Prop :=
  A ∈ feasibleAllocations (ι := ι) M ∧
    ∀ B ∈ feasibleAllocations (ι := ι) M, ¬ List.Lex (· < ·) (lexProfile v A) (lexProfile v B)

/-- Unfolded definition of `IsLexMaxFeasibleAllocation`. -/
theorem isLexMaxFeasibleAllocation_def [Fintype ι] (M : Matroid α) (v : Set α → ℝ)
    (A : ι → Set α) :
    IsLexMaxFeasibleAllocation M v A =
      (A ∈ feasibleAllocations (ι := ι) M ∧
        ∀ B ∈ feasibleAllocations (ι := ι) M,
          ¬ List.Lex (· < ·) (lexProfile v A) (lexProfile v B)) := by rfl

/-- Logical characterization of `IsLexMaxFeasibleAllocation`. -/
@[simp, grind =]
theorem isLexMaxFeasibleAllocation_iff [Fintype ι] {v : Set α → ℝ} {A : ι → Set α} :
    IsLexMaxFeasibleAllocation M v A ↔
      A ∈ feasibleAllocations (ι := ι) M ∧
        ∀ B ∈ feasibleAllocations (ι := ι) M,
          ¬ List.Lex (· < ·) (lexProfile v A) (lexProfile v B) := Iff.rfl

/-- Every nonempty finite-rank matroid fair division instance admits a feasible allocation
maximizing `lexProfile v` lexicographically. -/
theorem exists_isLexMaxFeasibleAllocation [Fintype ι] [M.RankFinite]
    (hpart : (feasibleAllocations (ι := ι) M).Nonempty) (v : Set α → ℝ) :
    ∃ A : ι → Set α, IsLexMaxFeasibleAllocation M v A := by
  classical
  have hfin := feasibleAllocations_finite (ι := ι) (M := M)
  obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_max_image hfin.toFinset
    (fun B ↦ lexProfile v B) (hfin.toFinset_nonempty.mpr hpart)
  refine ⟨A, hfin.mem_toFinset.mp hAmem, fun B hB hlt ↦ ?_⟩
  have hle : lexProfile v B ≤ lexProfile v A := hAmax B (hfin.mem_toFinset.mpr hB)
  exact not_lt_of_ge hle ((List.lt_iff_lex_lt _ _).mpr hlt)

/-- Strict lexicographic dominance of sorted lists when the minimum element `μ` of `l₁` occurs
strictly fewer times in `l₂` while all elements of `l₂` remain `≥ μ`. -/
private lemma list_lex_of_min_count_lt [DecidableEq ℝ] {l₁ l₂ : List ℝ} {μ : ℝ}
    (hlen : l₁.length = l₂.length) (hs₁ : l₁.Pairwise (· ≤ ·))
    (hlo₁ : ∀ x ∈ l₁, μ ≤ x) (hlo₂ : ∀ y ∈ l₂, μ ≤ y)
    (hcnt : l₂.count μ < l₁.count μ) :
    List.Lex (· < ·) l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp at hcnt
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b t₂ =>
      have hμ_mem : μ ∈ a :: t₁ := List.count_pos_iff.mp (by omega)
      obtain ⟨ha_le, ht₁_pw⟩ := List.pairwise_cons.mp hs₁
      have ha_eq : a = μ := by
        refine le_antisymm ?_ (hlo₁ a List.mem_cons_self)
        rcases List.mem_cons.mp hμ_mem with rfl | hmem
        · exact le_rfl
        · exact ha_le μ hmem
      subst ha_eq
      have hb_ge : a ≤ b := hlo₂ b List.mem_cons_self
      rcases lt_or_eq_of_le hb_ge with hlt | rfl
      · exact List.Lex.rel hlt
      · refine List.Lex.cons (ih (by simpa using hlen) ht₁_pw
          (fun x hx ↦ hlo₁ x (List.mem_cons_of_mem _ hx))
          (fun y hy ↦ hlo₂ y (List.mem_cons_of_mem _ hy)) ?_)
        simp only [List.count_cons_self] at hcnt
        omega

private lemma injective_fin_of_range_eq {r : ℕ} {B : Set α} (hB : B.Finite) (hcard : B.ncard = r)
    {f : Fin r → α} (hrng : Set.range f = B) : Injective f := by
  let f' : Fin r → B := fun j ↦ ⟨f j, hrng ▸ Set.mem_range_self j⟩
  have hsurj : Surjective f' := fun ⟨y, hy⟩ ↦ by
    obtain ⟨j, hj⟩ := hrng ▸ hy; exact ⟨j, Subtype.ext hj⟩
  let _ : Fintype B := hB.fintype
  have hc : Fintype.card (Fin r) = Fintype.card B := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]
  exact fun a b hab ↦ ((Fintype.bijective_iff_surjective_and_card f').mpr ⟨hsurj, hc⟩).injective
    (Subtype.ext hab)

/-- **Lemma (`lem:GabowImpliesEF1`, `Appendix.tex:8-30`)**: in any matroid-constrained fair
division instance on a finite-rank matroid `M` over `[Fintype ι]` where all agents share an
identical nonnegative additive valuation `v` on `M.E`, if `M.GabowBasisConjectureOn` holds, then
every feasible allocation `A` maximizing `lexProfile v` lexicographically is an EF1 allocation. -/
theorem IsLexMaxFeasibleAllocation.isEF1On_of_gabowBasisConjectureOn [Fintype ι] [M.RankFinite]
    {v : Set α → ℝ} {A : ι → Set α}
    (hadd : IsAdditiveOn M.E v) (hnn : IsNonnegOn M.E v)
    (hGabow : M.GabowBasisConjectureOn) (hmax : IsLexMaxFeasibleAllocation M v A) :
    IsEF1On (fun _ ↦ v) A := by
  classical
  obtain ⟨hA, hlex_max⟩ := isLexMaxFeasibleAllocation_iff.mp hmax
  by_contra hnot_ef1
  have hne_ι : Nonempty ι := by
    by_contra hem; rw [not_nonempty_iff] at hem
    exact hnot_ef1 (isEF1On_iff.mpr fun i ↦ hem.elim i)
  obtain ⟨i₀, -, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i ↦ v (A i))
    Finset.univ_nonempty
  have hi₀_le : ∀ i, v (A i₀) ≤ v (A i) := fun i ↦ hi₀_min i (Finset.mem_univ i)
  -- Since `A` is not EF1 and `v (A i₀) ≤ v (A i)` for all `i`, agent `i₀` EF1-envies some `k`.
  have hex_k : ∃ k : ι, (A k).Nonempty ∧ ∀ g ∈ A k, v (A i₀) < v (A k \ {g}) := by
    by_contra hall; push Not at hall
    refine hnot_ef1 (isEF1On_iff.mpr fun i j hjne ↦ ?_)
    obtain ⟨g, hg, hle⟩ := hall j hjne
    exact ⟨g, hg, hle.trans (hi₀_le i)⟩
  obtain ⟨k, hAk_ne, hk_ef1⟩ := hex_k
  have ⟨g₀, hg₀⟩ := hAk_ne
  have hlt_ik : v (A i₀) < v (A k) := (hk_ef1 g₀ hg₀).trans_le
    (hadd.mono_of_isNonnegOn hnn (Set.sdiff_subset : A k \ {g₀} ⊆ A k)
      (hA.subset_ground k) (hA.finite k))
  have hik : i₀ ≠ k := fun heq ↦ by subst heq; linarith
  have hdisj_ik : Disjoint (A i₀) (A k) := hA.disjoint hik
  set r := M.rank
  have hr_pos : 0 < r := by
    have hnc := hA.ncard_eq_rank k
    have hpos := (Set.ncard_pos (hA.finite k)).mpr hAk_ne
    omega
  obtain ⟨seq, hcyc, hfirst, hsecond⟩ :=
    (Matroid.gabowBasisConjectureOn_iff.mp hGabow) r M.cast_rank_eq.symm (A i₀) (A k)
      (hA.isBase i₀) (hA.isBase k)
  have hcyc_win := (Matroid.isCyclicBasisSequence_iff.mp hcyc).1
  have hinj₁ : Injective (fun j : Fin r ↦ seq ⟨j.val, by omega⟩) :=
    injective_fin_of_range_eq (hA.finite i₀) (hA.ncard_eq_rank i₀) hfirst
  have hinj₂ : Injective (fun j : Fin r ↦ seq ⟨r + j.val, by omega⟩) :=
    injective_fin_of_range_eq (hA.finite k) (hA.ncard_eq_rank k) hsecond
  have hmem₁ : ∀ a : Fin (2 * r), a.val < r → seq a ∈ A i₀ := fun a ha ↦ by
    rw [← hfirst]; exact ⟨⟨a.val, ha⟩, rfl⟩
  have hmem₂ : ∀ a : Fin (2 * r), r ≤ a.val → seq a ∈ A k := fun a ha ↦ by
    rw [← hsecond]; exact ⟨⟨a.val - r, by omega⟩, congr_arg seq (Fin.ext (by dsimp; omega))⟩
  have hseq_inj : Injective seq := fun a b hab ↦ by
    by_cases ha : a.val < r <;> by_cases hb : b.val < r
    · exact Fin.ext (Fin.mk.inj (@hinj₁ ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab))
    · exact (Set.disjoint_left.mp hdisj_ik (hmem₁ a ha) (hab ▸ hmem₂ b (by omega))).elim
    · exact (Set.disjoint_left.mp hdisj_ik (hmem₁ b hb) (hab.symm ▸ hmem₂ a (by omega))).elim
    · have ha_eq : (⟨r + (a.val - r), by omega⟩ : Fin (2 * r)) = a := Fin.ext (by dsimp; omega)
      have hb_eq : (⟨r + (b.val - r), by omega⟩ : Fin (2 * r)) = b := Fin.ext (by dsimp; omega)
      have h := Fin.mk.inj (@hinj₂ ⟨a.val - r, by omega⟩ ⟨b.val - r, by omega⟩
        (by simpa [ha_eq, hb_eq] using hab))
      exact Fin.ext (by omega)
  have hseq_range : Set.range seq = A i₀ ∪ A k := by
    ext x; simp only [Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨a, rfl⟩
      exact (lt_or_ge a.val r).elim (Or.inl ∘ hmem₁ a) (Or.inr ∘ hmem₂ a)
    · rintro (h1 | h2)
      · obtain ⟨j, hj⟩ := hfirst ▸ h1; exact ⟨⟨j.val, by omega⟩, hj⟩
      · obtain ⟨j, hj⟩ := hsecond ▸ h2; exact ⟨⟨r + j.val, by omega⟩, hj⟩
  let W : ℕ → Set α := fun m ↦
    Set.range fun j : Fin r ↦ seq ⟨(m + j.val) % (2 * r), Nat.mod_lt _ (by omega)⟩
  have hW_base : ∀ m, M.IsBase (W m) := fun m ↦ by
    have hmod : W m = Set.range fun j : Fin r ↦
        seq ⟨((m % (2 * r)) + j.val) % (2 * r), Nat.mod_lt _ (by omega)⟩ := by
      ext x; simp only [W, Set.mem_range, Nat.mod_add_mod]
    rw [hmod]; exact hcyc_win ⟨m % (2 * r), Nat.mod_lt _ (by omega)⟩
  have hW0 : W 0 = A i₀ := by
    rw [← hfirst]; ext x; simp only [W, zero_add, Set.mem_range]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, by simpa [Nat.mod_eq_of_lt (by omega : j.val < 2 * r)] using hj⟩,
      fun ⟨j, hj⟩ ↦ ⟨j, by simpa [Nat.mod_eq_of_lt (by omega : j.val < 2 * r)] using hj⟩⟩
  have hWr : W r = A k := by
    rw [← hsecond]; ext x; simp only [W, Set.mem_range]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, by simpa [Nat.mod_eq_of_lt (by omega : r + j.val < 2 * r)] using hj⟩,
      fun ⟨j, hj⟩ ↦ ⟨j, by simpa [Nat.mod_eq_of_lt (by omega : r + j.val < 2 * r)] using hj⟩⟩
  have hW_disj : ∀ m, Disjoint (W m) (W (m + r)) := fun m ↦ by
    rw [Set.disjoint_left]; rintro x ⟨j₁, rfl⟩ ⟨j₂, hj₂⟩
    have hidx := congr_arg Fin.val (hseq_inj hj₂); dsimp only at hidx
    have hcancel := congr_arg (fun t ↦ (t + (2 * r - m % (2 * r))) % (2 * r)) hidx.symm
    have hdiv := Nat.div_add_mod m (2 * r)
    have hm_lt : m % (2 * r) < 2 * r := Nat.mod_lt _ (by omega)
    have h1 : ((m + j₁.val) % (2 * r) + (2 * r - m % (2 * r))) % (2 * r) = j₁.val := by
      rw [Nat.mod_add_mod, show m + j₁.val + (2 * r - m % (2 * r)) =
        2 * r * (m / (2 * r)) + (2 * r + j₁.val) by omega,
        Nat.mul_add_mod, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j₁.val < 2 * r)]
    have h2 : ((m + r + j₂.val) % (2 * r) + (2 * r - m % (2 * r))) % (2 * r) = r + j₂.val := by
      rw [Nat.mod_add_mod, show m + r + j₂.val + (2 * r - m % (2 * r)) =
        2 * r * (m / (2 * r)) + (2 * r + (r + j₂.val)) by omega,
        Nat.mul_add_mod, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : r + j₂.val < 2 * r)]
    rw [h1, h2] at hcancel; omega
  have hW_un : ∀ m, W m ∪ W (m + r) = A i₀ ∪ A k := fun m ↦ by
    rw [← hseq_range]
    dsimp only [W]
    ext x; simp only [Set.mem_union, Set.mem_range]
    constructor
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> exact ⟨_, rfl⟩
    · rintro ⟨a, rfl⟩
      let d := (a.val + 2 * r - m % (2 * r)) % (2 * r)
      have hm_lt : m % (2 * r) < 2 * r := Nat.mod_lt _ (by omega)
      have hd_lt : d < 2 * r := Nat.mod_lt _ (by omega)
      have had : (m + d) % (2 * r) = a.val := by
        dsimp [d]; rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
          show m % (2 * r) + (a.val + 2 * r - m % (2 * r)) = 2 * r + a.val by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]
      by_cases hdr : d < r
      · exact Or.inl ⟨⟨d, hdr⟩, congr_arg seq (Fin.ext had)⟩
      · exact Or.inr ⟨⟨d - r, by omega⟩, congr_arg seq (Fin.ext (by
          dsimp; rw [show m + r + (d - r) = m + d by omega, had]))⟩
  -- Splicing `(W m, W (m + r))` into `A` at `(i₀, k)` stays in `feasibleAllocations M`, so by
  -- lexicographic maximality, `min (v (W m)) (v (W (m + r))) ≤ v (A i₀)` for every `m`!
  have hmin_le : ∀ m, v (W m) ≤ v (A i₀) ∨ v (W (m + r)) ≤ v (A i₀) := fun m ↦ by
    by_contra hboth; push Not at hboth
    let B : ι → Set α := fun j ↦ if j = i₀ then W m else if j = k then W (m + r) else A j
    have hBf : B ∈ feasibleAllocations (ι := ι) M := by
      refine isFeasibleAllocation_iff_isBasePartition.mpr (isBasePartition_iff.mpr
        ⟨fun j ↦ ?_, fun j₁ j₂ hj12 ↦ ?_, ?_⟩)
      · by_cases h1 : j = i₀
        · rw [h1]; simp [B, hW_base m]
        · by_cases h2 : j = k
          · simp [B, h2, hik.symm, hW_base]
          · simp [B, h1, h2, hA.isBase]
      · dsimp only [Function.onFun]
        have hout : ∀ j, j ≠ i₀ → j ≠ k → Disjoint (A j) (A i₀ ∪ A k) := fun j h1 h2 ↦
          (hA.disjoint h1).union_right (hA.disjoint h2)
        have hWl : W m ⊆ A i₀ ∪ A k := (hW_un m) ▸ Set.subset_union_left
        have hWr_sub : W (m + r) ⊆ A i₀ ∪ A k := (hW_un m) ▸ Set.subset_union_right
        by_cases hj1i : j₁ = i₀ <;> by_cases hj2i : j₂ = i₀
        · exact absurd (hj1i.trans hj2i.symm) hj12
        · simp only [B, hj1i, ↓reduceIte, hj2i]
          split_ifs with hj2k
          · exact hW_disj m
          · exact (hout j₂ hj2i hj2k).symm.mono_left hWl
        · simp only [B, hj1i, hj2i, ↓reduceIte]
          split_ifs with hj1k
          · exact (hW_disj m).symm
          · exact (hout j₁ hj1i hj1k).mono_right hWl
        · simp only [B, hj1i, hj2i, ↓reduceIte]
          by_cases hj1k : j₁ = k <;> by_cases hj2k : j₂ = k
          · exact absurd (hj1k.trans hj2k.symm) hj12
          · simp only [hj1k, ↓reduceIte, hj2k]
            exact (hout j₂ hj2i hj2k).symm.mono_left hWr_sub
          · simp only [hj1k, hj2k, ↓reduceIte]
            exact (hout j₁ hj1i hj1k).mono_right hWr_sub
          · simp only [hj1k, hj2k, ↓reduceIte]; exact hA.disjoint hj12
      · rw [← hA.iUnion_eq]; ext e; simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨j, hj⟩
          by_cases h1 : j = i₀
          · simp only [B, h1, ↓reduceIte] at hj
            have hu : e ∈ A i₀ ∪ A k := (hW_un m) ▸ Set.mem_union_left _ hj
            exact hu.elim (fun h ↦ ⟨i₀, h⟩) (fun h ↦ ⟨k, h⟩)
          · by_cases h2 : j = k
            · simp only [B, h2, hik.symm, ↓reduceIte] at hj
              have hu : e ∈ A i₀ ∪ A k := (hW_un m) ▸ Set.mem_union_right _ hj
              exact hu.elim (fun h ↦ ⟨i₀, h⟩) (fun h ↦ ⟨k, h⟩)
            · simp only [B, h1, h2, ↓reduceIte] at hj; exact ⟨j, hj⟩
        · rintro ⟨j, hj⟩
          by_cases h1 : j = i₀
          · rw [h1] at hj
            have hu : e ∈ W m ∪ W (m + r) := (hW_un m).symm ▸ Set.mem_union_left _ hj
            exact hu.elim (fun h ↦ ⟨i₀, by simp [B, h]⟩) (fun h ↦ ⟨k, by simp [B, hik.symm, h]⟩)
          · by_cases h2 : j = k
            · rw [h2] at hj
              have hu : e ∈ W m ∪ W (m + r) := (hW_un m).symm ▸ Set.mem_union_right _ hj
              exact hu.elim (fun h ↦ ⟨i₀, by simp [B, h]⟩) (fun h ↦ ⟨k, by simp [B, hik.symm, h]⟩)
            · exact ⟨j, by simp [B, h1, h2, hj]⟩
    -- Compare `lexProfile v A` vs `lexProfile v B` via the multiplicity of `μ = v (A i₀)`.
    let μ := v (A i₀)
    have hlex_lt : List.Lex (· < ·) (lexProfile v A) (lexProfile v B) := by
      have hmA_eq : (lexProfile v A : Multiset ℝ) = Finset.univ.val.map (fun j ↦ v (A j)) := by
        dsimp [lexProfile]; exact Multiset.sort_eq _ _
      have hmB_eq : (lexProfile v B : Multiset ℝ) = Finset.univ.val.map (fun j ↦ v (B j)) := by
        dsimp [lexProfile]; exact Multiset.sort_eq _ _
      have hlen : (lexProfile v A).length = (lexProfile v B).length := by
        simp [lexProfile]
      have hs₁ : (lexProfile v A).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
      have hlo₁ : ∀ x ∈ lexProfile v A, μ ≤ x := fun x hx ↦ by
        have hx' : x ∈ (Finset.univ.val.map fun j ↦ v (A j)) := by
          rw [← hmA_eq]; exact Multiset.mem_coe.mpr hx
        obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx'
        exact hi₀_le j
      have hlo₂ : ∀ y ∈ lexProfile v B, μ ≤ y := fun y hy ↦ by
        have hy' : y ∈ (Finset.univ.val.map fun j ↦ v (B j)) := by
          rw [← hmB_eq]; exact Multiset.mem_coe.mpr hy
        obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hy'
        by_cases h1 : j = i₀
        · simp only [B, h1, ↓reduceIte]; exact hboth.1.le
        · by_cases h2 : j = k
          · simp only [B, h2, hik.symm, ↓reduceIte]; exact hboth.2.le
          · simp only [B, h1, h2, ↓reduceIte]; exact hi₀_le j
      have hcnt_eq : ∀ C : ι → Set α,
          (lexProfile v C).count μ = (Finset.univ.filter fun j : ι ↦ v (C j) = μ).card := fun C ↦ by
        have hcoe : (lexProfile v C : Multiset ℝ) = Finset.univ.val.map (fun j ↦ v (C j)) :=
          Multiset.sort_eq _ _
        rw [← Multiset.coe_count, hcoe, Multiset.count_map]
        simp only [Finset.card_def, Finset.filter_val, eq_comm]
      have hsub_ss : (Finset.univ.filter fun j : ι ↦ v (B j) = μ) ⊂
          (Finset.univ.filter fun j : ι ↦ v (A j) = μ) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩, fun hmem ↦ ?_⟩
          have hBi₀ := (Finset.mem_filter.mp hmem).2
          simp only [B, ↓reduceIte] at hBi₀
          linarith [hboth.1]
        · intro j hj
          have hBj := (Finset.mem_filter.mp hj).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
          by_cases h1 : j = i₀
          · simp only [B, h1, ↓reduceIte] at hBj; linarith [hboth.1]
          · by_cases h2 : j = k
            · simp only [B, h2, hik.symm, ↓reduceIte] at hBj; linarith [hboth.2]
            · simpa [B, h1, h2] using hBj
      refine list_lex_of_min_count_lt hlen hs₁ hlo₁ hlo₂ ?_
      rw [hcnt_eq B, hcnt_eq A]
      exact Finset.card_lt_card hsub_ss
    exact hlex_max B hBf hlex_lt
  -- Find the smallest `1 ≤ m ≤ r` with `v (W (m + r)) ≤ v (W m)` (`Appendix.tex:13-15`).
  have hr_ge : v (W (r + r)) ≤ v (W r) := by
    have hW2r : W (r + r) = W 0 := by
      ext x; simp only [W, Set.mem_range, show r + r = 2 * r by omega, Nat.add_mod_left, zero_add]
    rw [hW2r, hW0, hWr]; exact hlt_ik.le
  let P_nat : ℕ → Prop := fun m ↦ 1 ≤ m ∧ m ≤ r ∧ v (W (m + r)) ≤ v (W m)
  have hex_m : ∃ m, P_nat m := ⟨r, hr_pos, le_rfl, hr_ge⟩
  set m := Nat.find hex_m
  obtain ⟨hm1, hmr, hm_ge⟩ := Nat.find_spec hex_m
  have hm_prev_lt : v (W (m - 1)) < v (W ((m - 1) + r)) := by
    by_cases hm_eq1 : m = 1
    · rw [hm_eq1, Nat.sub_self, zero_add, hW0, hWr]; exact hlt_ik
    · have hnot := Nat.find_min hex_m (by omega : m - 1 < m)
      dsimp [P_nat] at hnot; push Not at hnot
      exact hnot (by omega) (by omega)
  have hprev_le : v (W (m - 1)) ≤ v (A i₀) := by
    rcases hmin_le (m - 1) with h1 | h2
    · exact h1
    · linarith
  have hcurr_le : v (W (m + r)) ≤ v (A i₀) := by
    rcases hmin_le m with h1 | h2
    · linarith
    · exact h2
  -- Window step relation: `v(W m) + v(W(m+r)) = v(A i₀) + v(A k)` and
  -- `W m = insert y_m (W (m - 1) \ {x_m})` where `x_m ∈ W (m - 1)` and `y_m ∈ A k`.
  let xm := seq ⟨(m - 1) % (2 * r), Nat.mod_lt _ (by omega)⟩
  let ym := seq ⟨(m - 1 + r) % (2 * r), Nat.mod_lt _ (by omega)⟩
  have hym_Ak : ym ∈ A k := by
    have heq_idx : (m - 1 + r) % (2 * r) = m - 1 + r :=
      Nat.mod_eq_of_lt (by omega : m - 1 + r < 2 * r)
    exact hmem₂ _ (by dsimp [ym]; rw [heq_idx]; omega)
  have hxm_E : xm ∈ M.E := (hW_base (m - 1)).subset_ground ⟨⟨0, hr_pos⟩, by simp [xm]⟩
  have hym_E : ym ∈ M.E := (hA.subset_ground k) hym_Ak
  have hxm_mem : xm ∈ W (m - 1) := ⟨⟨0, hr_pos⟩, by simp [xm]⟩
  have hym_not_prev : ym ∉ W (m - 1) :=
    Set.disjoint_right.mp (hW_disj (m - 1)) ⟨⟨0, hr_pos⟩, by simp [ym]⟩
  have hWm_eq : W m = insert ym (W (m - 1) \ {xm}) := by
    ext z; simp only [W, Set.mem_range, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j.val + 1 < r
      · refine Or.inr ⟨⟨⟨j.val + 1, hj⟩, congr_arg seq (Fin.ext (by
          dsimp; congr 1; omega))⟩, fun heq ↦ ?_⟩
        have hidx := congr_arg Fin.val (hseq_inj heq); dsimp [xm] at hidx
        rw [Nat.mod_eq_of_lt (by omega : m + j.val < 2 * r),
          Nat.mod_eq_of_lt (by omega : m - 1 < 2 * r)] at hidx
        omega
      · exact Or.inl (congr_arg seq (Fin.ext (by dsimp [ym]; congr 1; omega)).symm)
    · rintro (rfl | ⟨⟨j, rfl⟩, hne⟩)
      · exact ⟨⟨r - 1, by omega⟩, congr_arg seq (Fin.ext (by dsimp [ym]; congr 1; omega))⟩
      · have hj0 : j.val ≠ 0 := fun h0 ↦
          hne (congr_arg seq (Fin.ext (by dsimp [xm]; rw [h0, add_zero])))
        exact ⟨⟨j.val - 1, by omega⟩, congr_arg seq (Fin.ext (by dsimp; congr 1; omega))⟩
  have hsum_m : v (W m) + v (W (m + r)) = v (A i₀) + v (A k) := by
    have hu1 := hadd.union (hW_base m).subset_ground (hW_base (m + r)).subset_ground
      (hW_base m).finite (hW_base (m + r)).finite (hW_disj m)
    have hu2 := hadd.union (hA.subset_ground i₀) (hA.subset_ground k)
      (hA.finite i₀) (hA.finite k) hdisj_ik
    rw [hW_un m, hu2] at hu1
    exact hu1.symm
  have hstep_val : v (W m) = v (W (m - 1)) - v {xm} + v {ym} := by
    rw [hWm_eq, hadd.insert_of_notMem
      ((Set.sdiff_subset : W (m - 1) \ {xm} ⊆ W (m - 1)).trans (hW_base (m - 1)).subset_ground)
      (hW_base (m - 1)).finite.sdiff hym_E (fun h ↦ hym_not_prev h.1),
      hadd.sdiff_singleton (hW_base (m - 1)).subset_ground (hW_base (m - 1)).finite hxm_mem]
    ring
  have hxm_nn : 0 ≤ v {xm} := isNonnegOn_iff.mp hnn xm hxm_E
  have hsdiff_ym := hadd.sdiff_singleton (hA.subset_ground k) (hA.finite k) hym_Ak
  have hef1_ym := hk_ef1 ym hym_Ak
  linarith

/-- Universe-polymorphic corollary of `lem:GabowImpliesEF1` under the global
`Matroid.GabowBasisConjecture` on a finite matroid `M`. -/
theorem IsLexMaxFeasibleAllocation.isEF1On_of_gabowBasisConjecture.{u}
    {α : Type u} {M : Matroid α} [M.Finite] [Fintype ι]
    {v : Set α → ℝ} {A : ι → Set α}
    (hadd : IsAdditiveOn M.E v) (hnn : IsNonnegOn M.E v)
    (hGabow : Matroid.GabowBasisConjecture.{u})
    (hmax : IsLexMaxFeasibleAllocation M v A) :
    IsEF1On (fun _ ↦ v) A :=
  hmax.isEF1On_of_gabowBasisConjectureOn hadd hnn
    ((Matroid.gabowBasisConjecture_iff.mp hGabow) M)

end GabowImpliesEF1

end Papers.arxiv_2507_12100
