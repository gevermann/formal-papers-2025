module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yasuyuki Ihara, "A Unified Column Generation and Elimination Method for Solving Large-Scale Set
Partitioning Problems", arXiv:2503.16652 (v1), https://arxiv.org/abs/2503.16652v1. Original paper
copyright (c) 2025 Yasuyuki Ihara, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Optimization.IntegerProgramming.ReducedCostFixing
public import PaperLib.Optimization.LinearProgramming.StrongDuality

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Set Partitioning Formulations, Restricted Master Problems, and Reduced Costs

Foundational formalization under standard Lean axioms for Yasuyuki Ihara, *A Unified Column
Generation and Elimination Method for Solving Large-Scale Set Partitioning Problems*
(`arXiv:2503.16652v1`), covering Subsection 2.1 and the shared
Restricted Master Problem (RMP), reduced-cost, unconstrained dual, and restricted
0-1 integer programming primitives used in Column Generation and Column
Generation and Elimination.

## Main declarations

- **Set-family cover, packing, and partition predicates**:
  `IsSetCover`, `IsSetPacking`, `IsSetPartition`,
  `isSetCover_iff_forall_exists_mem`,
  `isSetPartition_iff_forall_existsUnique`,
  `isSetPartition_preimage_equiv_iff`,
  `nonempty_of_isSetPartition`, `IsSetPacking.sum_ncard_eq`,
  `IsSetPacking.sum_ncard_le_card`, `IsSetPacking.card_le_card`,
  `IsSetPacking.isSetPartition_iff_sum_ncard_eq`.
- **Binary indicator vectors, binary support, and `{0, 1}`-incidence matrices**:
  `indicatorVec`, `dotProduct_indicatorVec`,
  `indicatorVec_dotProduct`, `binarySupport`,
  `indicatorVec_binarySupport_of_isBinaryVec`,
  `dotProduct_eq_sum_binarySupport_of_isBinaryVec`,
  `finsetEquivBinaryVec`, `incidenceMatrix`,
  `incidenceMatrix_mulVec_indicatorVec`,
  `incidenceMatrix_mulVec_indicatorVec_eq_card_filter`,
  `incidenceMatrix_transpose_mulVec`.
- **0-1 Set Partitioning Problem, set-family equivalence, and finite attainment**:
  `IsSPPFeasible`, `IsSPPOptimal`,
  `isSetPacking_iff_incidenceMatrix_mulVec_le_one`,
  `isSetCover_iff_one_le_incidenceMatrix_mulVec`,
  `isSetPartition_iff_incidenceMatrix_mulVec_eq_one`,
  `isSetPartition_iff_isSPPFeasible_indicatorVec`,
  `isSPPFeasible_incidenceMatrix_iff_isSetPartition`,
  `isSPPOptimal_indicatorVec_iff`,
  `le_one_of_isPrimalFeasible_incidenceMatrix`,
  `exists_isSPPOptimal_of_feasible`, `sppOptVal`,
  `IsSPPOptimal.dotProduct_eq_sppOptVal`,
  `sppOptVal_le_of_isSPPFeasible`,
  `exists_isSPPOptimal_eq_sppOptVal`,
  `binarySupport_nonempty_of_isSPPFeasible`,
  `dotProduct_pos_of_isSPPFeasible`,
  `sppOptVal_pos_of_feasible`.
- **Column-restricted submatrices, reduced costs, `DRMP1`, and restricted 0-1 IP**:
  `submatrixCols`, `restrictVec`, `extendByZero`,
  `submatrixCols_mulVec`, `dotProduct_extendByZero`,
  `isBinaryVec_extendByZero_iff`, `isPrimalFeasible_submatrixCols_iff`,
  `isSPPFeasible_submatrixCols_iff`, `reducedCost`,
  `reducedCost_eq_sub_sum`, `reducedCost_submatrixCols`,
  `IsRMPPrimalFeasible`, `IsRMPPrimalOptimal`,
  `IsDRMP1Feasible`, `IsDRMP1Optimal`, `rmpLPOptVal`,
  `bddBelow_rmpLP_of_nonneg`,
  `exists_isRMPPrimalOptimal_and_isDRMP1Optimal`,
  `IsRMPPrimalOptimal.dotProduct_eq_rmpLPOptVal`,
  `IsDRMP1Optimal.sum_eq_rmpLPOptVal`, `rmpLPOptVal_anti_cols`,
  `IsRestrictedSPPFeasible`, `IsRestrictedSPPOptimal`,
  `restrictedSPPOptVal`, `rmpLPOptVal_le_restrictedSPPOptVal`,
  `sppOptVal_le_restrictedSPPOptVal`, `restrictedSPPOptVal_anti_cols`,
  `restrictedSPPOptVal_univ`,
  `exists_isRestrictedSPPOptimal_of_binarySupport_subset`.
- **`Fin 3` positive and negative benchmark witnesses**:
  `exists_isSetPartition_fin3`, `exists_not_isSetPartition_fin3`,
  `exists_isSPPFeasible_fin3`, `exists_not_isSPPFeasible_fin3`,
  `exists_isSPPOptimal_fin3`, `exists_not_isSPPOptimal_fin3`,
  `exists_isDRMP1Optimal_fin3`, `exists_not_isDRMP1Optimal_fin3`.

## Source correspondence

Corresponds to `arXiv:2503.16652v1` (`CGD_SPP_main.tex`):
- `\label{sec:RelatedWorks}`, `\label{subsec:setpartition}`: set-family Set Partitioning Problem
  formulation (`IsSetCover`, `IsSetPacking`, `IsSetPartition`, `isSetPartition_preimage_equiv_iff`),
  binary selection indicator (`indicatorVec`, `binarySupport`, `finsetEquivBinaryVec`), `{0, 1}`
  incidence matrix (`incidenceMatrix`), and exact equivalence with the 0-1 integer linear program
  (`IsSPPFeasible`, `IsSPPOptimal`, `sppOptVal`, `isSPPOptimal_indicatorVec_iff`).
- `\label{alg:ColGen}` and `\label{DRMP1}`: column-restricted submatrix `A[:, K]` and vectors
  `c_K`, `x_K` (`submatrixCols`, `restrictVec`, `extendByZero`), reduced cost
  `c_j - \sum_{i} a_{i, j} y_i` (`reducedCost`), linear relaxation of the Restricted Master Problem
  and its unconstrained dual (`IsRMPPrimalFeasible`, `IsRMPPrimalOptimal`, `IsDRMP1Feasible`,
  `IsDRMP1Optimal`, `rmpLPOptVal`), and restricted 0-1 Set Partitioning Problem on `K`
  (`IsRestrictedSPPFeasible`, `IsRestrictedSPPOptimal`, `restrictedSPPOptVal`).

## Formalization Notes

- In Subsection 2.1 and Step 3 of `\label{alg:ColGen}`, the
  displayed optimization problems write `\min c^\top x` subject to `A x = 1_M` (and
  `\mathrm{argmin}_{x_K} c_K^\top x_K` subject to `A[:, K] x_K = 1_M`), leaving the binary domain
  constraint `x_j \in \{0, 1\}` introduced in the preceding prose implicit. Here `IsSPPFeasible`
  and `IsRestrictedSPPFeasible` include `IsBinaryVec` explicitly, while the continuous LP
  relaxation `A[:, K] x_K = 1_M, x_K \ge 0` dualized by `\label{DRMP1}` is modeled separately via
  `IsRMPPrimalFeasible` (with automatic upper bound `x_j \le 1` for nonempty columns proved in
  `le_one_of_isPrimalFeasible_incidenceMatrix`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2503_16652

open Optimization

/-! ### Set-family cover, packing, and partition predicates -/

section SetFamily

variable {I J V : Type*}

/-- A finite index subset `K : Finset J` forms a *set cover* of `I` with respect to `U : J → Set I`
if `⋃ j ∈ K, U j = Set.univ`. -/
def IsSetCover (U : J → Set I) (K : Finset J) : Prop :=
  (⋃ j ∈ K, U j) = Set.univ

lemma isSetCover_def (U : J → Set I) (K : Finset J) :
    IsSetCover U K = ((⋃ j ∈ K, U j) = Set.univ) := rfl

@[simp, grind =]
lemma isSetCover_iff {U : J → Set I} {K : Finset J} :
    IsSetCover U K ↔ (⋃ j ∈ K, U j) = Set.univ := Iff.rfl

/-- Elementwise characterization of `IsSetCover`: every `i : I` belongs to `U j` for some `j ∈ K`.
-/
theorem isSetCover_iff_forall_exists_mem {U : J → Set I} {K : Finset J} :
    IsSetCover U K ↔ ∀ i : I, ∃ j ∈ K, i ∈ U j := by
  simp [IsSetCover, Set.eq_univ_iff_forall]

/-- A finite index subset `K : Finset J` forms a *set packing* with respect to `U : J → Set I` if
the sets `{U j}_{j ∈ K}` are pairwise disjoint. -/
def IsSetPacking (U : J → Set I) (K : Finset J) : Prop :=
  (K : Set J).PairwiseDisjoint U

lemma isSetPacking_def (U : J → Set I) (K : Finset J) :
    IsSetPacking U K = (K : Set J).PairwiseDisjoint U := rfl

@[simp, grind =]
lemma isSetPacking_iff {U : J → Set I} {K : Finset J} :
    IsSetPacking U K ↔ (K : Set J).PairwiseDisjoint U := Iff.rfl

/-- Distinct indices in a set packing correspond to disjoint subsets. -/
theorem IsSetPacking.disjoint {U : J → Set I} {K : Finset J} (h : IsSetPacking U K)
    {j₁ j₂ : J} (hj₁ : j₁ ∈ K) (hj₂ : j₂ ∈ K) (hne : j₁ ≠ j₂) :
    Disjoint (U j₁) (U j₂) :=
  h hj₁ hj₂ hne

/-- The empty index subset is a set packing for any family `U`. -/
theorem isSetPacking_empty (U : J → Set I) : IsSetPacking U ∅ := by
  simp [IsSetPacking]

/-- Any subset of a set packing is a set packing. -/
theorem IsSetPacking.subset {U : J → Set I} {K₁ K₂ : Finset J} (h : IsSetPacking U K₂)
    (hSub : K₁ ⊆ K₂) : IsSetPacking U K₁ :=
  Set.PairwiseDisjoint.subset h (Finset.coe_subset.mpr hSub)

/-- A finite index subset `K : Finset J` forms a *set partition* of `I` with respect to
`U : J → Set I` if it is simultaneously a set cover and a set packing. -/
def IsSetPartition (U : J → Set I) (K : Finset J) : Prop :=
  IsSetCover U K ∧ IsSetPacking U K

lemma isSetPartition_def (U : J → Set I) (K : Finset J) :
    IsSetPartition U K = (IsSetCover U K ∧ IsSetPacking U K) := rfl

@[simp, grind =]
lemma isSetPartition_iff {U : J → Set I} {K : Finset J} :
    IsSetPartition U K ↔ IsSetCover U K ∧ IsSetPacking U K := Iff.rfl

/-- Every set partition is a set cover. -/
theorem IsSetPartition.isSetCover {U : J → Set I} {K : Finset J} (h : IsSetPartition U K) :
    IsSetCover U K := h.1

/-- Every set partition is a set packing. -/
theorem IsSetPartition.isSetPacking {U : J → Set I} {K : Finset J} (h : IsSetPartition U K) :
    IsSetPacking U K := h.2

/-- Unique-coverage characterization of `IsSetPartition`: `K` partitions `I` via `U` if and only if
every element `i : I` belongs to `U j` for a unique `j ∈ K`. -/
theorem isSetPartition_iff_forall_existsUnique {U : J → Set I} {K : Finset J} :
    IsSetPartition U K ↔ ∀ i : I, ∃! j, j ∈ K ∧ i ∈ U j := by
  rw [isSetPartition_iff, isSetCover_iff_forall_exists_mem, isSetPacking_iff]
  refine ⟨fun ⟨hCov, hPack⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun j₁ hj₁ j₂ hj₂ hne ↦ ?_⟩⟩
  · obtain ⟨j, hjK, hiU⟩ := hCov i
    refine ⟨j, ⟨hjK, hiU⟩, fun j' ⟨hj'K, hiU'⟩ ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hPack hj'K hjK hne) hiU' hiU
  · obtain ⟨j, ⟨hjK, hiU⟩, -⟩ := h i
    exact ⟨j, hjK, hiU⟩
  · exact Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ hne ((h i).unique ⟨hj₁, hi₁⟩ ⟨hj₂, hi₂⟩)

/-- Ground-set indexing bridge for $V = \{v_i\}_{i \in I}$: for any bijection `v : I ≃ V` and
subset family `U_V : J → Set V`, `{U_V j}_{j ∈ K}` covers `V` and is pairwise disjoint if and only
if `K` forms a set partition of `I` with respect to the pulled-back family `j ↦ v ⁻¹' U_V j`. -/
theorem isSetPartition_preimage_equiv_iff (v : I ≃ V) (U_V : J → Set V) (K : Finset J) :
    ((⋃ j ∈ K, U_V j) = Set.univ ∧ (K : Set J).PairwiseDisjoint U_V) ↔
      IsSetPartition (fun j ↦ v ⁻¹' U_V j) K := by
  rw [isSetPartition_iff, isSetCover_iff_forall_exists_mem, isSetPacking_iff]
  refine and_congr ?_ ?_
  · rw [Set.eq_univ_iff_forall]
    refine ⟨fun h i ↦ ?_, fun h x ↦ ?_⟩
    · obtain ⟨j, hjK, hv⟩ := Set.mem_iUnion₂.mp (h (v i))
      exact ⟨j, hjK, hv⟩
    · obtain ⟨j, hjK, hv⟩ := h (v.symm x)
      exact Set.mem_iUnion₂.mpr ⟨j, hjK, by simpa using hv⟩
  · refine ⟨fun h j₁ hj₁ j₂ hj₂ hne ↦ (h hj₁ hj₂ hne).preimage v,
      fun h j₁ hj₁ j₂ hj₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
    exact Set.disjoint_left.mp (h hj₁ hj₂ hne)
      (show v.symm x ∈ v ⁻¹' U_V j₁ by simpa using hx₁)
      (show v.symm x ∈ v ⁻¹' U_V j₂ by simpa using hx₂)

/-- On a nonempty ground type `I`, any set partition `K` is nonempty. -/
theorem nonempty_of_isSetPartition [Nonempty I] {U : J → Set I} {K : Finset J}
    (h : IsSetPartition U K) : K.Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j, hjK, -⟩ := isSetCover_iff_forall_exists_mem.mp h.isSetCover i
  exact ⟨j, hjK⟩

/-- For a set packing `K` on a finite ground type `I`, the sum of cardinalities `(U j).ncard` over
`j ∈ K` equals `(⋃ j ∈ K, U j).ncard`. -/
theorem IsSetPacking.sum_ncard_eq [Finite I] {U : J → Set I} {K : Finset J}
    (h : IsSetPacking U K) : ∑ j ∈ K, (U j).ncard = (⋃ j ∈ K, U j).ncard := by
  have hEq := Set.Finite.ncard_biUnion K.finite_toSet (fun j _ ↦ Set.toFinite (U j)) h
  rw [finsum_mem_coe_finset] at hEq
  exact hEq.symm

section FiniteGround

variable [Fintype I]

/-- For a set packing `K` on a finite ground type `I`, `∑ j ∈ K, (U j).ncard ≤ Fintype.card I`. -/
theorem IsSetPacking.sum_ncard_le_card {U : J → Set I} {K : Finset J} (h : IsSetPacking U K) :
    ∑ j ∈ K, (U j).ncard ≤ Fintype.card I := by
  rw [h.sum_ncard_eq, ← Nat.card_eq_fintype_card, ← Set.ncard_univ I]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- If `K` is a set packing of nonempty subsets of a finite ground type `I`, then
`K.card ≤ Fintype.card I`. -/
theorem IsSetPacking.card_le_card {U : J → Set I} {K : Finset J} (h : IsSetPacking U K)
    (hNe : ∀ j ∈ K, (U j).Nonempty) : K.card ≤ Fintype.card I := by
  calc K.card
      = ∑ _j ∈ K, 1 := by simp
    _ ≤ ∑ j ∈ K, (U j).ncard :=
        Finset.sum_le_sum fun j hj ↦ (Set.ncard_pos (Set.toFinite (U j))).mpr (hNe j hj)
    _ ≤ Fintype.card I := h.sum_ncard_le_card

/-- A set packing `K` on a finite ground type `I` is a set partition if and only if
`∑ j ∈ K, (U j).ncard = Fintype.card I`. -/
theorem IsSetPacking.isSetPartition_iff_sum_ncard_eq {U : J → Set I} {K : Finset J}
    (h : IsSetPacking U K) :
    IsSetPartition U K ↔ ∑ j ∈ K, (U j).ncard = Fintype.card I := by
  rw [isSetPartition_iff, and_iff_left h, isSetCover_iff, h.sum_ncard_eq]
  refine ⟨fun hCov ↦ by rw [hCov, Set.ncard_univ, Nat.card_eq_fintype_card], fun hCard ↦ ?_⟩
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, hCard]) (Set.toFinite _)

end FiniteGround
end SetFamily

/-! ### Binary indicator vectors, binary support, and `{0, 1}`-incidence matrices -/

section IndicatorAndIncidence

variable {I J : Type*}

/-- Real `{0, 1}` indicator vector of a finite subset `K : Finset J`, taking value `1` on `K` and
`0` outside `K`. -/
noncomputable def indicatorVec (K : Finset J) : J → ℝ :=
  (K : Set J).indicator 1

lemma indicatorVec_def (K : Finset J) :
    indicatorVec K = (K : Set J).indicator 1 := rfl

@[simp, grind =]
lemma indicatorVec_of_mem {K : Finset J} {j : J} (hj : j ∈ K) :
    indicatorVec K j = 1 :=
  Set.indicator_of_mem hj 1

@[simp, grind =]
lemma indicatorVec_of_notMem {K : Finset J} {j : J} (hj : j ∉ K) :
    indicatorVec K j = 0 :=
  Set.indicator_of_notMem hj 1

/-- Pointwise `ite` formula for `indicatorVec K j` given any decidable instance on `j ∈ K`. -/
theorem indicatorVec_apply_ite (K : Finset J) (j : J) [Decidable (j ∈ K)] :
    indicatorVec K j = if j ∈ K then 1 else 0 := by
  split_ifs with hj
  · exact indicatorVec_of_mem hj
  · exact indicatorVec_of_notMem hj

/-- The indicator vector of the empty `Finset` is the zero vector. -/
@[simp]
theorem indicatorVec_empty : indicatorVec (∅ : Finset J) = 0 := by
  ext j; simp

/-- The indicator vector of `Finset.univ` is the constant-one vector. -/
@[simp]
theorem indicatorVec_univ [Fintype J] : indicatorVec (Finset.univ : Finset J) = 1 := by
  ext j; simp

/-- Every coordinate of `indicatorVec K` is binary. -/
theorem isBinary_indicatorVec_apply (K : Finset J) (j : J) : IsBinary (indicatorVec K j) := by
  by_cases hj : j ∈ K
  · rw [indicatorVec_of_mem hj]; exact isBinary_one
  · rw [indicatorVec_of_notMem hj]; exact isBinary_zero

/-- `indicatorVec K` is a binary vector. -/
theorem isBinaryVec_indicatorVec (K : Finset J) : IsBinaryVec (indicatorVec K) :=
  isBinary_indicatorVec_apply K

/-- Every coordinate of `indicatorVec K` is nonnegative. -/
theorem indicatorVec_nonneg (K : Finset J) (j : J) : 0 ≤ indicatorVec K j :=
  (isBinary_indicatorVec_apply K j).nonneg

/-- Every coordinate of `indicatorVec K` is at most `1`. -/
theorem indicatorVec_le_one (K : Finset J) (j : J) : indicatorVec K j ≤ 1 :=
  (isBinary_indicatorVec_apply K j).le_one

section FiniteCols

variable [Fintype J]

/-- Taking the dot product of `c : J → ℝ` with `indicatorVec K` sums `c` over `K`. -/
@[simp]
theorem dotProduct_indicatorVec (c : J → ℝ) (K : Finset J) :
    c ⬝ᵥ indicatorVec K = ∑ j ∈ K, c j := by
  classical
  simp only [dotProduct, indicatorVec_apply_ite, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_mem, Finset.univ_inter]

/-- Taking the dot product of `indicatorVec K` with `c : J → ℝ` sums `c` over `K`. -/
@[simp]
theorem indicatorVec_dotProduct (K : Finset J) (c : J → ℝ) :
    indicatorVec K ⬝ᵥ c = ∑ j ∈ K, c j := by
  rw [dotProduct_comm, dotProduct_indicatorVec]

/-- Classical finite support `{j ∈ Finset.univ | x j = 1}` of `1`-valued coordinates of `x`. -/
noncomputable def binarySupport (x : J → ℝ) : Finset J :=
  @Finset.filter J (fun j ↦ x j = 1) (Classical.decPred _) Finset.univ

lemma binarySupport_def (x : J → ℝ) :
    binarySupport x = @Finset.filter J (fun j ↦ x j = 1) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_binarySupport_iff {x : J → ℝ} {j : J} :
    j ∈ binarySupport x ↔ x j = 1 := by
  simp [binarySupport]

@[simp, grind =]
lemma binarySupport_indicatorVec (K : Finset J) :
    binarySupport (indicatorVec K) = K := by
  ext j
  rw [mem_binarySupport_iff]
  by_cases hj : j ∈ K <;> simp [hj]

/-- Every binary vector is the indicator vector of its `binarySupport`. -/
theorem indicatorVec_binarySupport_of_isBinaryVec {x : J → ℝ} (hx : IsBinaryVec x) :
    indicatorVec (binarySupport x) = x := by
  ext j
  rcases hx j with h0 | h1
  · have hj : j ∉ binarySupport x := by simp [h0]
    rw [indicatorVec_of_notMem hj, h0]
  · have hj : j ∈ binarySupport x := by simp [h1]
    rw [indicatorVec_of_mem hj, h1]

/-- For a binary vector `x : J → ℝ`, `c ⬝ᵥ x` equals `∑ j ∈ binarySupport x, c j`. -/
theorem dotProduct_eq_sum_binarySupport_of_isBinaryVec (c : J → ℝ) {x : J → ℝ}
    (hx : IsBinaryVec x) : c ⬝ᵥ x = ∑ j ∈ binarySupport x, c j := by
  conv_lhs => rw [← indicatorVec_binarySupport_of_isBinaryVec hx]
  exact dotProduct_indicatorVec c (binarySupport x)

end FiniteCols

/-- Canonical bijection between `Finset J` and the subtype `{x : J → ℝ // IsBinaryVec x}` of
binary vectors on a finite index type `J`. -/
noncomputable def finsetEquivBinaryVec (J : Type*) [Fintype J] :
    Finset J ≃ {x : J → ℝ // IsBinaryVec x} where
  toFun K := ⟨indicatorVec K, isBinaryVec_indicatorVec K⟩
  invFun x := binarySupport x.1
  left_inv K := binarySupport_indicatorVec K
  right_inv x := Subtype.ext (indicatorVec_binarySupport_of_isBinaryVec x.2)

@[simp]
lemma finsetEquivBinaryVec_apply [Fintype J] (K : Finset J) :
    (finsetEquivBinaryVec J K).1 = indicatorVec K := rfl

@[simp]
lemma finsetEquivBinaryVec_symm_apply [Fintype J] (x : {x : J → ℝ // IsBinaryVec x}) :
    (finsetEquivBinaryVec J).symm x = binarySupport x.1 := rfl

/-- Real `{0, 1}` incidence matrix of a subset family `U : J → Set I`, with `(i, j)`-entry `1`
if `i ∈ U j` and `0` otherwise. -/
noncomputable def incidenceMatrix (U : J → Set I) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ (U j).indicator 1 i

lemma incidenceMatrix_def (U : J → Set I) :
    incidenceMatrix U = Matrix.of fun i j ↦ (U j).indicator 1 i := rfl

lemma incidenceMatrix_apply (U : J → Set I) (i : I) (j : J) :
    incidenceMatrix U i j = (U j).indicator 1 i := rfl

@[simp, grind =]
lemma incidenceMatrix_apply_of_mem {U : J → Set I} {i : I} {j : J} (h : i ∈ U j) :
    incidenceMatrix U i j = 1 :=
  Set.indicator_of_mem h 1

@[simp, grind =]
lemma incidenceMatrix_apply_of_notMem {U : J → Set I} {i : I} {j : J} (h : i ∉ U j) :
    incidenceMatrix U i j = 0 :=
  Set.indicator_of_notMem h 1

/-- Every entry of `incidenceMatrix U` is binary. -/
theorem isBinary_incidenceMatrix_apply (U : J → Set I) (i : I) (j : J) :
    IsBinary (incidenceMatrix U i j) := by
  by_cases h : i ∈ U j
  · rw [incidenceMatrix_apply_of_mem h]; exact isBinary_one
  · rw [incidenceMatrix_apply_of_notMem h]; exact isBinary_zero

/-- Every entry of `incidenceMatrix U` is nonnegative. -/
theorem incidenceMatrix_apply_nonneg (U : J → Set I) (i : I) (j : J) :
    0 ≤ incidenceMatrix U i j :=
  (isBinary_incidenceMatrix_apply U i j).nonneg

/-- Every entry of `incidenceMatrix U` is at most `1`. -/
theorem incidenceMatrix_apply_le_one (U : J → Set I) (i : I) (j : J) :
    incidenceMatrix U i j ≤ 1 :=
  (isBinary_incidenceMatrix_apply U i j).le_one

/-- Multiplying `incidenceMatrix U` by `indicatorVec K` sums `(U j).indicator 1 i` over `j ∈ K`. -/
theorem incidenceMatrix_mulVec_indicatorVec [Fintype J] (U : J → Set I) (K : Finset J) (i : I) :
    (incidenceMatrix U *ᵥ indicatorVec K) i = ∑ j ∈ K, (U j).indicator 1 i := by
  change incidenceMatrix U i ⬝ᵥ indicatorVec K = _
  rw [dotProduct_indicatorVec]
  rfl

/-- Coordinate `(incidenceMatrix U *ᵥ indicatorVec K) i` counts how many indices `j ∈ K` satisfy
`i ∈ U j`. -/
theorem incidenceMatrix_mulVec_indicatorVec_eq_card_filter [Fintype J] (U : J → Set I)
    (K : Finset J) (i : I) :
    (incidenceMatrix U *ᵥ indicatorVec K) i =
      ((@Finset.filter J (fun j ↦ i ∈ U j) (Classical.decPred _) K).card : ℝ) := by
  let p : J → Prop := fun j ↦ i ∈ U j
  let _ : DecidablePred p := Classical.decPred p
  rw [incidenceMatrix_mulVec_indicatorVec]
  have hSum : (∑ j ∈ K, (U j).indicator (1 : I → ℝ) i) =
      ∑ j ∈ K, if p j then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : p j
    · simp [p, hj]
    · simp [p, hj]
  rw [hSum, Finset.sum_boole]

/-- Multiplying `(incidenceMatrix U)ᵀ` by a dual vector `y : I → ℝ` sums `(U j).indicator y i` over
`i : I`. -/
theorem incidenceMatrix_transpose_mulVec [Fintype I] (U : J → Set I) (y : I → ℝ) (j : J) :
    ((incidenceMatrix U)ᵀ *ᵥ y) j = ∑ i : I, (U j).indicator y i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i ∈ U j <;> simp [h]

end IndicatorAndIncidence

/-! ### 0-1 Set Partitioning Problem, set-family equivalence, and finite attainment -/

section SetPartitioningProblem

section Defs

variable {I J : Type*} [Fintype J]

/-- Feasibility for the 0-1 Set Partitioning Problem: `A *ᵥ x = 1` and `x` is a binary vector. -/
def IsSPPFeasible (A : Matrix I J ℝ) (x : J → ℝ) : Prop :=
  A *ᵥ x = 1 ∧ IsBinaryVec x

lemma isSPPFeasible_def (A : Matrix I J ℝ) (x : J → ℝ) :
    IsSPPFeasible A x = (A *ᵥ x = 1 ∧ IsBinaryVec x) := rfl

@[simp, grind =]
lemma isSPPFeasible_iff {A : Matrix I J ℝ} {x : J → ℝ} :
    IsSPPFeasible A x ↔ A *ᵥ x = 1 ∧ IsBinaryVec x := Iff.rfl

/-- A feasible 0-1 Set Partitioning solution satisfies `A *ᵥ x = 1`. -/
theorem IsSPPFeasible.mulVec_eq {A : Matrix I J ℝ} {x : J → ℝ} (h : IsSPPFeasible A x) :
    A *ᵥ x = 1 := h.1

/-- A feasible 0-1 Set Partitioning solution is a binary vector. -/
theorem IsSPPFeasible.isBinaryVec {A : Matrix I J ℝ} {x : J → ℝ} (h : IsSPPFeasible A x) :
    IsBinaryVec x := h.2

/-- Every feasible 0-1 Set Partitioning solution is primal feasible for the standard-form LP
relaxation `A *ᵥ x = 1, x ≥ 0`. -/
theorem IsSPPFeasible.isPrimalFeasible {A : Matrix I J ℝ} {x : J → ℝ} (h : IsSPPFeasible A x) :
    LinearProgramming.IsPrimalFeasible A 1 x :=
  ⟨h.mulVec_eq, fun j ↦ (h.isBinaryVec j).nonneg⟩

/-- Optimality for the 0-1 Set Partitioning Problem: `x` is feasible and minimizes `c ⬝ᵥ x` over
all feasible binary vectors. -/
def IsSPPOptimal (A : Matrix I J ℝ) (c x : J → ℝ) : Prop :=
  IsSPPFeasible A x ∧ ∀ x', IsSPPFeasible A x' → c ⬝ᵥ x ≤ c ⬝ᵥ x'

lemma isSPPOptimal_def (A : Matrix I J ℝ) (c x : J → ℝ) :
    IsSPPOptimal A c x = (IsSPPFeasible A x ∧ ∀ x', IsSPPFeasible A x' → c ⬝ᵥ x ≤ c ⬝ᵥ x') := rfl

@[simp, grind =]
lemma isSPPOptimal_iff {A : Matrix I J ℝ} {c x : J → ℝ} :
    IsSPPOptimal A c x ↔ IsSPPFeasible A x ∧ ∀ x', IsSPPFeasible A x' → c ⬝ᵥ x ≤ c ⬝ᵥ x' :=
  Iff.rfl

/-- An optimal 0-1 Set Partitioning solution is feasible. -/
theorem IsSPPOptimal.isSPPFeasible {A : Matrix I J ℝ} {c x : J → ℝ} (h : IsSPPOptimal A c x) :
    IsSPPFeasible A x := h.1

/-- An optimal 0-1 Set Partitioning solution minimizes `c ⬝ᵥ x` over all feasible solutions. -/
theorem IsSPPOptimal.le_dotProduct {A : Matrix I J ℝ} {c x x' : J → ℝ}
    (h : IsSPPOptimal A c x) (hx' : IsSPPFeasible A x') : c ⬝ᵥ x ≤ c ⬝ᵥ x' :=
  h.2 x' hx'

end Defs

section IncidenceEquivalence

variable {I J : Type*} [Fintype J]

/-- `K` is a set packing for `U` if and only if `(incidenceMatrix U *ᵥ indicatorVec K) i ≤ 1` for
every `i : I`. -/
theorem isSetPacking_iff_incidenceMatrix_mulVec_le_one {U : J → Set I} {K : Finset J} :
    IsSetPacking U K ↔ ∀ i : I, (incidenceMatrix U *ᵥ indicatorVec K) i ≤ 1 := by
  rw [isSetPacking_iff]
  refine ⟨fun h i ↦ ?_, fun h j₁ hj₁ j₂ hj₂ hne ↦ ?_⟩
  · rw [incidenceMatrix_mulVec_indicatorVec_eq_card_filter]
    exact_mod_cast Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
      let p : J → Prop := fun j ↦ i ∈ U j
      let _ : DecidablePred p := Classical.decPred p
      rcases (@Finset.mem_filter _ p _ K j₁).mp hj₁ with ⟨hj₁K, hi₁⟩
      rcases (@Finset.mem_filter _ p _ K j₂).mp hj₂ with ⟨hj₂K, hi₂⟩
      by_contra hne
      exact Set.disjoint_left.mp (h hj₁K hj₂K hne) hi₁ hi₂
  · refine Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    have hi := h i
    rw [incidenceMatrix_mulVec_indicatorVec_eq_card_filter] at hi
    have hCard : (@Finset.filter J (fun j ↦ i ∈ U j) (Classical.decPred _) K).card ≤ 1 := by
      exact_mod_cast hi
    exact hne (Finset.card_le_one.mp hCard j₁
      ((@Finset.mem_filter J (fun j ↦ i ∈ U j) (Classical.decPred _) K j₁).mpr ⟨hj₁, hi₁⟩) j₂
      ((@Finset.mem_filter J (fun j ↦ i ∈ U j) (Classical.decPred _) K j₂).mpr ⟨hj₂, hi₂⟩))

/-- `K` is a set cover for `U` if and only if `1 ≤ (incidenceMatrix U *ᵥ indicatorVec K) i` for
every `i : I`. -/
theorem isSetCover_iff_one_le_incidenceMatrix_mulVec {U : J → Set I} {K : Finset J} :
    IsSetCover U K ↔ ∀ i : I, 1 ≤ (incidenceMatrix U *ᵥ indicatorVec K) i := by
  rw [isSetCover_iff_forall_exists_mem]
  refine forall_congr' fun i ↦ ?_
  rw [incidenceMatrix_mulVec_indicatorVec_eq_card_filter]
  let p : J → Prop := fun j ↦ i ∈ U j
  let _ : DecidablePred p := Classical.decPred p
  have hCast : (1 : ℝ) ≤ ((@Finset.filter J p _ K).card : ℝ) ↔
      1 ≤ (@Finset.filter J p _ K).card := by norm_cast
  rw [hCast, Finset.one_le_card]
  simp only [Finset.Nonempty, Finset.mem_filter, p]

/-- `K` is a set partition for `U` if and only if `incidenceMatrix U *ᵥ indicatorVec K = 1`. -/
theorem isSetPartition_iff_incidenceMatrix_mulVec_eq_one {U : J → Set I} {K : Finset J} :
    IsSetPartition U K ↔ incidenceMatrix U *ᵥ indicatorVec K = 1 := by
  rw [isSetPartition_iff, isSetCover_iff_one_le_incidenceMatrix_mulVec,
    isSetPacking_iff_incidenceMatrix_mulVec_le_one, funext_iff]
  exact ⟨fun ⟨h1, h2⟩ i ↦ le_antisymm (h2 i) (h1 i),
    fun h ↦ ⟨fun i ↦ (h i).ge, fun i ↦ (h i).le⟩⟩

/-- `K` is a set partition for `U` if and only if `indicatorVec K` is feasible for the 0-1 Set
Partitioning Problem on `incidenceMatrix U`. -/
theorem isSetPartition_iff_isSPPFeasible_indicatorVec {U : J → Set I} {K : Finset J} :
    IsSetPartition U K ↔ IsSPPFeasible (incidenceMatrix U) (indicatorVec K) := by
  rw [isSPPFeasible_iff, isSetPartition_iff_incidenceMatrix_mulVec_eq_one]
  exact ⟨fun h ↦ ⟨h, isBinaryVec_indicatorVec K⟩, fun h ↦ h.1⟩

/-- A real vector `x : J → ℝ` is feasible for the 0-1 Set Partitioning Problem on
`incidenceMatrix U` if and only if `x` is binary and `binarySupport x` partitions `I` via `U`. -/
theorem isSPPFeasible_incidenceMatrix_iff_isSetPartition {U : J → Set I} {x : J → ℝ} :
    IsSPPFeasible (incidenceMatrix U) x ↔ IsBinaryVec x ∧ IsSetPartition U (binarySupport x) := by
  refine ⟨fun ⟨hAx, hxBin⟩ ↦ ⟨hxBin, ?_⟩, fun ⟨hxBin, hPart⟩ ↦ ?_⟩
  · rw [isSetPartition_iff_incidenceMatrix_mulVec_eq_one,
      indicatorVec_binarySupport_of_isBinaryVec hxBin]
    exact hAx
  · have hFeas := isSetPartition_iff_isSPPFeasible_indicatorVec.mp hPart
    rwa [indicatorVec_binarySupport_of_isBinaryVec hxBin] at hFeas

/-- `indicatorVec K` is optimal for the 0-1 Set Partitioning Problem on `incidenceMatrix U` with
cost vector `c` if and only if `K` is a set partition for `U` minimizing `∑ j ∈ K, c j` over all
set partitions `K'`. -/
theorem isSPPOptimal_indicatorVec_iff {U : J → Set I} {c : J → ℝ} {K : Finset J} :
    IsSPPOptimal (incidenceMatrix U) c (indicatorVec K) ↔
      IsSetPartition U K ∧ ∀ K', IsSetPartition U K' → ∑ j ∈ K, c j ≤ ∑ j ∈ K', c j := by
  rw [isSPPOptimal_iff, ← isSetPartition_iff_isSPPFeasible_indicatorVec, dotProduct_indicatorVec]
  refine and_congr_right fun _ ↦ ⟨fun h K' hK' ↦ ?_, fun h x' hx' ↦ ?_⟩
  · simpa [dotProduct_indicatorVec] using h (indicatorVec K')
      (isSetPartition_iff_isSPPFeasible_indicatorVec.mp hK')
  · rw [dotProduct_eq_sum_binarySupport_of_isBinaryVec c hx'.isBinaryVec]
    exact h (binarySupport x') ((isSPPFeasible_incidenceMatrix_iff_isSetPartition.mp hx').2)

/-- Automatic LP upper bound: if `x` is primal feasible for the standard-form LP relaxation
`incidenceMatrix U *ᵥ x = 1, x ≥ 0` and column `U j` is nonempty, then `x j ≤ 1`. -/
theorem le_one_of_isPrimalFeasible_incidenceMatrix {U : J → Set I} {x : J → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (incidenceMatrix U) 1 x) {j : J}
    (hNe : (U j).Nonempty) : x j ≤ 1 := by
  obtain ⟨i, hi⟩ := hNe
  have hRow : (incidenceMatrix U *ᵥ x) i = 1 := congrFun hx.mulVec_eq i
  have hSingle : incidenceMatrix U i j * x j ≤ (incidenceMatrix U *ᵥ x) i :=
    Finset.single_le_sum (fun k _ ↦ mul_nonneg (incidenceMatrix_apply_nonneg U i k) (hx.nonneg k))
      (Finset.mem_univ j)
  rw [incidenceMatrix_apply_of_mem hi, one_mul, hRow] at hSingle
  exact hSingle

end IncidenceEquivalence

section AttainmentAndOptVal

variable {I J : Type*}

private lemma finite_setOf_isBinaryVec [Finite J] : ({x : J → ℝ | IsBinaryVec x}).Finite := by
  let _ := Fintype.ofFinite J
  have hEq : {x : J → ℝ | IsBinaryVec x} =
      Subtype.val '' (Set.univ : Set {x : J → ℝ // IsBinaryVec x}) := by
    ext x; simp
  rw [hEq]
  have _ : Finite {x : J → ℝ // IsBinaryVec x} :=
    Finite.of_equiv (Finset J) (finsetEquivBinaryVec J)
  exact Set.toFinite _

variable [Fintype J]

private lemma finite_setOf_isSPPFeasible (A : Matrix I J ℝ) :
    ({x : J → ℝ | IsSPPFeasible A x}).Finite :=
  finite_setOf_isBinaryVec.subset fun _ h ↦ h.isBinaryVec

/-- Finite attainment for the 0-1 Set Partitioning Problem: whenever a feasible binary solution
exists, an optimal binary solution exists. -/
theorem exists_isSPPOptimal_of_feasible {A : Matrix I J ℝ} (c : J → ℝ)
    (hFeas : ∃ x, IsSPPFeasible A x) : ∃ xStar, IsSPPOptimal A c xStar := by
  obtain ⟨xStar, hxFeas, hMin⟩ :=
    Set.exists_min_image {x | IsSPPFeasible A x} (fun x ↦ c ⬝ᵥ x)
      (finite_setOf_isSPPFeasible A) hFeas
  exact ⟨xStar, hxFeas, hMin⟩

/-- Optimal objective value `sInf ((c ⬝ᵥ ·) '' {x | IsSPPFeasible A x})` of the 0-1 Set
Partitioning Problem. -/
noncomputable def sppOptVal (A : Matrix I J ℝ) (c : J → ℝ) : ℝ :=
  sInf ((c ⬝ᵥ ·) '' {x : J → ℝ | IsSPPFeasible A x})

lemma sppOptVal_def (A : Matrix I J ℝ) (c : J → ℝ) :
    sppOptVal A c = sInf ((c ⬝ᵥ ·) '' {x : J → ℝ | IsSPPFeasible A x}) := rfl

@[simp, grind =]
lemma sppOptVal_apply (A : Matrix I J ℝ) (c : J → ℝ) :
    sppOptVal A c = sInf ((c ⬝ᵥ ·) '' {x : J → ℝ | IsSPPFeasible A x}) := rfl

/-- The objective value of any optimal 0-1 Set Partitioning solution equals `sppOptVal A c`. -/
theorem IsSPPOptimal.dotProduct_eq_sppOptVal {A : Matrix I J ℝ} {c x : J → ℝ}
    (hx : IsSPPOptimal A c x) : c ⬝ᵥ x = sppOptVal A c :=
  (show IsLeast ((c ⬝ᵥ ·) '' {x' : J → ℝ | IsSPPFeasible A x'}) (c ⬝ᵥ x) from
    ⟨⟨x, hx.isSPPFeasible, rfl⟩,
      by rintro _ ⟨x', hx', rfl⟩; exact hx.le_dotProduct hx'⟩).csInf_eq.symm

/-- `sppOptVal A c` bounds below the objective value of every feasible 0-1 Set Partitioning
solution. -/
theorem sppOptVal_le_of_isSPPFeasible {A : Matrix I J ℝ} {c x : J → ℝ}
    (hx : IsSPPFeasible A x) : sppOptVal A c ≤ c ⬝ᵥ x := by
  obtain ⟨xStar, hOpt⟩ := exists_isSPPOptimal_of_feasible c ⟨x, hx⟩
  rw [← hOpt.dotProduct_eq_sppOptVal]
  exact hOpt.le_dotProduct hx

/-- Whenever `IsSPPFeasible A` is satisfiable, some optimal solution attains `sppOptVal A c`. -/
theorem exists_isSPPOptimal_eq_sppOptVal {A : Matrix I J ℝ} (c : J → ℝ)
    (hFeas : ∃ x, IsSPPFeasible A x) :
    ∃ xStar, IsSPPOptimal A c xStar ∧ c ⬝ᵥ xStar = sppOptVal A c := by
  obtain ⟨xStar, hOpt⟩ := exists_isSPPOptimal_of_feasible c hFeas
  exact ⟨xStar, hOpt, hOpt.dotProduct_eq_sppOptVal⟩

/-- On a nonempty row index type `I`, every feasible 0-1 Set Partitioning solution has nonempty
`binarySupport`. -/
theorem binarySupport_nonempty_of_isSPPFeasible [Nonempty I] {A : Matrix I J ℝ} {x : J → ℝ}
    (hx : IsSPPFeasible A x) : (binarySupport x).Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  have hxZero : x = 0 := by
    rw [← indicatorVec_binarySupport_of_isBinaryVec hx.isBinaryVec, hEmpty, indicatorVec_empty]
  obtain ⟨i⟩ := ‹Nonempty I›
  have hRow := congrFun hx.mulVec_eq i
  simp [hxZero] at hRow

/-- On a nonempty row index type `I`, if all costs `c j` are strictly positive, every feasible 0-1
Set Partitioning solution has strictly positive objective value `0 < c ⬝ᵥ x`. -/
theorem dotProduct_pos_of_isSPPFeasible [Nonempty I] {A : Matrix I J ℝ} {c x : J → ℝ}
    (hc : ∀ j, 0 < c j) (hx : IsSPPFeasible A x) : 0 < c ⬝ᵥ x := by
  rw [dotProduct_eq_sum_binarySupport_of_isBinaryVec c hx.isBinaryVec]
  exact Finset.sum_pos (fun j _ ↦ hc j) (binarySupport_nonempty_of_isSPPFeasible hx)

/-- On a nonempty row index type `I`, if all costs `c j` are strictly positive and `IsSPPFeasible A`
is satisfiable, then `0 < sppOptVal A c`. -/
theorem sppOptVal_pos_of_feasible [Nonempty I] {A : Matrix I J ℝ} {c : J → ℝ}
    (hc : ∀ j, 0 < c j) (hFeas : ∃ x, IsSPPFeasible A x) : 0 < sppOptVal A c := by
  obtain ⟨xStar, hOpt, hEq⟩ := exists_isSPPOptimal_eq_sppOptVal c hFeas
  rw [← hEq]
  exact dotProduct_pos_of_isSPPFeasible hc hOpt.isSPPFeasible

end AttainmentAndOptVal
end SetPartitioningProblem

/-! ### Column-restricted submatrices, reduced costs, `DRMP1`, and restricted 0-1 IP -/

section RestrictedMasterProblem

section SubmatrixAndRestriction

variable {I J : Type*}

/-- Submatrix `A[:, K]` obtained by restricting the columns of `A : Matrix I J ℝ` to the subtype
`K` of a finite column subset `K : Finset J`. -/
def submatrixCols (A : Matrix I J ℝ) (K : Finset J) : Matrix I K ℝ :=
  A.submatrix id Subtype.val

lemma submatrixCols_def (A : Matrix I J ℝ) (K : Finset J) :
    submatrixCols A K = A.submatrix id Subtype.val := rfl

@[simp, grind =]
lemma submatrixCols_apply (A : Matrix I J ℝ) (K : Finset J) (i : I) (j : K) :
    submatrixCols A K i j = A i j.1 := rfl

/-- Restriction `x_K : K → ℝ` of a vector `x : J → ℝ` to a column subset `K : Finset J`. -/
def restrictVec (K : Finset J) (x : J → ℝ) : K → ℝ :=
  fun j ↦ x j.1

lemma restrictVec_def (K : Finset J) (x : J → ℝ) :
    restrictVec K x = fun j ↦ x j.1 := rfl

@[simp, grind =]
lemma restrictVec_apply (K : Finset J) (x : J → ℝ) (j : K) :
    restrictVec K x j = x j.1 := rfl

/-- Zero-extension of a restricted vector `xK : K → ℝ` to the full index type `J`. -/
noncomputable def extendByZero (K : Finset J) (xK : K → ℝ) : J → ℝ :=
  fun j ↦ @dite ℝ (j ∈ K) (Classical.propDecidable _) (fun h ↦ xK ⟨j, h⟩) (fun _ ↦ 0)

lemma extendByZero_def (K : Finset J) (xK : K → ℝ) :
    extendByZero K xK =
      fun j ↦ @dite ℝ (j ∈ K) (Classical.propDecidable _) (fun h ↦ xK ⟨j, h⟩) (fun _ ↦ 0) := rfl

@[simp, grind =]
lemma extendByZero_of_mem {K : Finset J} (xK : K → ℝ) {j : J} (hj : j ∈ K) :
    extendByZero K xK j = xK ⟨j, hj⟩ := by
  simp [extendByZero, hj]

@[simp, grind =]
lemma extendByZero_of_notMem {K : Finset J} (xK : K → ℝ) {j : J} (hj : j ∉ K) :
    extendByZero K xK j = 0 := by
  simp [extendByZero, hj]

/-- Restricting `extendByZero K xK` back to `K` recovers `xK`. -/
@[simp, grind =]
theorem restrictVec_extendByZero (K : Finset J) (xK : K → ℝ) :
    restrictVec K (extendByZero K xK) = xK := by
  ext ⟨j, hj⟩; simp [hj]

/-- If `x : J → ℝ` vanishes outside `K`, extending its restriction `restrictVec K x` by zero
recovers `x`. -/
theorem extendByZero_restrictVec_of_support {K : Finset J} {x : J → ℝ}
    (hSupp : ∀ j, j ∉ K → x j = 0) :
    extendByZero K (restrictVec K x) = x := by
  ext j
  by_cases hj : j ∈ K
  · simp [hj]
  · rw [extendByZero_of_notMem _ hj, hSupp j hj]

/-- Multiplying `submatrixCols A K` by `xK : K → ℝ` equals multiplying `A` by `extendByZero K xK`.
-/
theorem submatrixCols_mulVec [Fintype J] (A : Matrix I J ℝ) (K : Finset J) (xK : K → ℝ) :
    submatrixCols A K *ᵥ xK = A *ᵥ extendByZero K xK := by
  classical
  ext i
  simp only [Matrix.mulVec, dotProduct, submatrixCols_apply]
  have hLHS : ∑ j : K, A i j.1 * xK j = ∑ j ∈ K, A i j * extendByZero K xK j := by
    rw [← K.sum_coe_sort (fun j ↦ A i j * extendByZero K xK j)]
    exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by rw [extendByZero_of_mem xK hj]
  rw [hLHS]
  refine Finset.sum_subset (Finset.subset_univ K) fun j _ hj ↦ ?_
  rw [extendByZero_of_notMem xK hj, mul_zero]

/-- Taking the dot product of `c : J → ℝ` with `extendByZero K xK` equals the restricted dot
product `restrictVec K c ⬝ᵥ xK`. -/
@[simp]
theorem dotProduct_extendByZero [Fintype J] (c : J → ℝ) (K : Finset J) (xK : K → ℝ) :
    c ⬝ᵥ extendByZero K xK = restrictVec K c ⬝ᵥ xK := by
  classical
  simp only [dotProduct, restrictVec_apply]
  have hRHS : ∑ j : K, c j.1 * xK j = ∑ j ∈ K, c j * extendByZero K xK j := by
    rw [← K.sum_coe_sort (fun j ↦ c j * extendByZero K xK j)]
    exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by rw [extendByZero_of_mem xK hj]
  rw [hRHS]
  symm
  refine Finset.sum_subset (Finset.subset_univ K) fun j _ hj ↦ ?_
  rw [extendByZero_of_notMem xK hj, mul_zero]

/-- `extendByZero K xK` is binary if and only if `xK` is binary. -/
theorem isBinaryVec_extendByZero_iff {K : Finset J} {xK : K → ℝ} :
    IsBinaryVec (extendByZero K xK) ↔ IsBinaryVec xK := by
  refine ⟨fun h ⟨j, hj⟩ ↦ by simpa [hj] using h j, fun h j ↦ ?_⟩
  by_cases hj : j ∈ K
  · simpa [hj] using h ⟨j, hj⟩
  · rw [extendByZero_of_notMem xK hj]; exact isBinary_zero

/-- Primal LP feasibility on `submatrixCols A K` is equivalent to primal LP feasibility of
`extendByZero K xK` on `A`. -/
theorem isPrimalFeasible_submatrixCols_iff [Fintype J] {A : Matrix I J ℝ} {b : I → ℝ}
    {K : Finset J} {xK : K → ℝ} :
    LinearProgramming.IsPrimalFeasible (submatrixCols A K) b xK ↔
      LinearProgramming.IsPrimalFeasible A b (extendByZero K xK) := by
  rw [LinearProgramming.isPrimalFeasible_iff, LinearProgramming.isPrimalFeasible_iff,
    submatrixCols_mulVec]
  refine and_congr_right fun _ ↦ ⟨fun h j ↦ ?_, fun h ⟨j, hj⟩ ↦ by simpa [hj] using h j⟩
  by_cases hj : j ∈ K
  · simpa [hj] using h ⟨j, hj⟩
  · simp [hj]

/-- 0-1 Set Partitioning feasibility on `submatrixCols A K` is equivalent to 0-1 Set Partitioning
feasibility of `extendByZero K xK` on `A`. -/
theorem isSPPFeasible_submatrixCols_iff [Fintype J] {A : Matrix I J ℝ} {K : Finset J}
    {xK : K → ℝ} :
    IsSPPFeasible (submatrixCols A K) xK ↔ IsSPPFeasible A (extendByZero K xK) := by
  rw [isSPPFeasible_iff, isSPPFeasible_iff, submatrixCols_mulVec, isBinaryVec_extendByZero_iff]

end SubmatrixAndRestriction

section ReducedCost

variable {I J : Type*} [Fintype I]

/-- Reduced cost `\widehat{c}_j = c_j - (A^\top y)_j` of column `j : J` with respect to dual vector
`y : I → ℝ`, defined directly as `LinearProgramming.dualSlack A c y j`. -/
def reducedCost (A : Matrix I J ℝ) (c : J → ℝ) (y : I → ℝ) (j : J) : ℝ :=
  LinearProgramming.dualSlack A c y j

lemma reducedCost_def (A : Matrix I J ℝ) (c : J → ℝ) (y : I → ℝ) (j : J) :
    reducedCost A c y j = LinearProgramming.dualSlack A c y j := rfl

@[simp, grind =]
lemma reducedCost_apply (A : Matrix I J ℝ) (c : J → ℝ) (y : I → ℝ) (j : J) :
    reducedCost A c y j = c j - (Aᵀ *ᵥ y) j := rfl

/-- Explicit summation expansion `reducedCost A c y j = c j - ∑ i : I, A i j * y i`. -/
theorem reducedCost_eq_sub_sum (A : Matrix I J ℝ) (c : J → ℝ) (y : I → ℝ) (j : J) :
    reducedCost A c y j = c j - ∑ i : I, A i j * y i := by
  simp [reducedCost_apply, Matrix.mulVec, dotProduct]

/-- Reduced cost of a restricted column `j : K` in `submatrixCols A K` agrees with `reducedCost` in
the full matrix `A` at `j.1`. -/
theorem reducedCost_submatrixCols (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J)
    (y : I → ℝ) (j : K) :
    reducedCost (submatrixCols A K) (restrictVec K c) y j = reducedCost A c y j.1 := by
  rw [reducedCost_eq_sub_sum, reducedCost_eq_sub_sum]
  simp

end ReducedCost

section RMPAndDRMP1

variable {I J : Type*}

/-- Primal feasibility for the LP relaxation of the Restricted Master Problem on `K : Finset J`:
`submatrixCols A K *ᵥ xK = 1` and `0 ≤ xK`. -/
def IsRMPPrimalFeasible (A : Matrix I J ℝ) (K : Finset J) (xK : K → ℝ) : Prop :=
  LinearProgramming.IsPrimalFeasible (submatrixCols A K) 1 xK

lemma isRMPPrimalFeasible_def (A : Matrix I J ℝ) (K : Finset J) (xK : K → ℝ) :
    IsRMPPrimalFeasible A K xK = LinearProgramming.IsPrimalFeasible (submatrixCols A K) 1 xK := rfl

@[simp, grind =]
lemma isRMPPrimalFeasible_iff {A : Matrix I J ℝ} {K : Finset J} {xK : K → ℝ} :
    IsRMPPrimalFeasible A K xK ↔
      submatrixCols A K *ᵥ xK = 1 ∧ ∀ j : K, 0 ≤ xK j := Iff.rfl

/-- Primal optimality for the LP relaxation of the Restricted Master Problem on `K : Finset J`. -/
def IsRMPPrimalOptimal (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) (xK : K → ℝ) : Prop :=
  LinearProgramming.IsPrimalOptimal (submatrixCols A K) 1 (restrictVec K c) xK

lemma isRMPPrimalOptimal_def (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) (xK : K → ℝ) :
    IsRMPPrimalOptimal A c K xK =
      LinearProgramming.IsPrimalOptimal (submatrixCols A K) 1 (restrictVec K c) xK := rfl

@[simp, grind =]
lemma isRMPPrimalOptimal_iff {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {xK : K → ℝ} :
    IsRMPPrimalOptimal A c K xK ↔
      IsRMPPrimalFeasible A K xK ∧
        ∀ xK', IsRMPPrimalFeasible A K xK' →
          restrictVec K c ⬝ᵥ xK ≤ restrictVec K c ⬝ᵥ xK' := Iff.rfl

/-- Feasibility for the unconstrained dual `DRMP1` of the Restricted Master Problem on `K`:
`(A[:, K]ᵀ *ᵥ y) j ≤ c_K j` for all `j ∈ K`. -/
def IsDRMP1Feasible [Fintype I] (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J)
    (y : I → ℝ) : Prop :=
  LinearProgramming.IsDualFeasible (submatrixCols A K) (restrictVec K c) y

lemma isDRMP1Feasible_def [Fintype I] (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J)
    (y : I → ℝ) :
    IsDRMP1Feasible A c K y =
      LinearProgramming.IsDualFeasible (submatrixCols A K) (restrictVec K c) y := rfl

@[simp, grind =]
lemma isDRMP1Feasible_iff [Fintype I] {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} :
    IsDRMP1Feasible A c K y ↔ ∀ j ∈ K, (Aᵀ *ᵥ y) j ≤ c j := by
  rw [isDRMP1Feasible_def, LinearProgramming.isDualFeasible_iff]
  refine ⟨fun h j hj ↦ ?_, fun h ⟨j, hj⟩ ↦ ?_⟩
  · simpa [Matrix.mulVec, dotProduct] using h ⟨j, hj⟩
  · simpa [Matrix.mulVec, dotProduct] using h j hj

/-- `DRMP1` feasibility on `K` is equivalent to nonnegativity of `reducedCost A c y j` for all
`j ∈ K`. -/
theorem isDRMP1Feasible_iff_reducedCost_nonneg [Fintype I] {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} {y : I → ℝ} :
    IsDRMP1Feasible A c K y ↔ ∀ j ∈ K, 0 ≤ reducedCost A c y j := by
  rw [isDRMP1Feasible_iff]
  exact forall₂_congr fun j _ ↦ by rw [reducedCost_apply, sub_nonneg]

/-- When `0 ≤ c j` for all `j ∈ K`, the zero dual vector `y = 0` is feasible for `DRMP1` on `K`. -/
theorem isDRMP1Feasible_zero_of_nonneg [Fintype I] {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} (hc : ∀ j ∈ K, 0 ≤ c j) : IsDRMP1Feasible A c K 0 := by
  rw [isDRMP1Feasible_iff]
  intro j hj
  simpa using hc j hj

/-- Enlarging the column set `K₁ ⊆ K₂` strengthens the dual constraints of `DRMP1`, so `DRMP1`
feasibility is antitone in `K`. -/
theorem IsDRMP1Feasible.anti_cols [Fintype I] {A : Matrix I J ℝ} {c : J → ℝ}
    {K₁ K₂ : Finset J} {y : I → ℝ} (hSub : K₁ ⊆ K₂) (hy : IsDRMP1Feasible A c K₂ y) :
    IsDRMP1Feasible A c K₁ y :=
  isDRMP1Feasible_iff.mpr fun j hj ↦ isDRMP1Feasible_iff.mp hy j (hSub hj)

/-- Optimality for the unconstrained dual `DRMP1` (`\max_y \sum_{i} y_i` subject to
`A[:, K]ᵀ y ≤ c_K`). -/
def IsDRMP1Optimal [Fintype I] (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J)
    (y : I → ℝ) : Prop :=
  LinearProgramming.IsDualOptimal (submatrixCols A K) 1 (restrictVec K c) y

lemma isDRMP1Optimal_def [Fintype I] (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J)
    (y : I → ℝ) :
    IsDRMP1Optimal A c K y =
      LinearProgramming.IsDualOptimal (submatrixCols A K) 1 (restrictVec K c) y := rfl

@[simp, grind =]
lemma isDRMP1Optimal_iff [Fintype I] {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} :
    IsDRMP1Optimal A c K y ↔
      IsDRMP1Feasible A c K y ∧ ∀ y', IsDRMP1Feasible A c K y' → ∑ i : I, y' i ≤ ∑ i : I, y i := by
  rw [isDRMP1Optimal_def, LinearProgramming.isDualOptimal_iff, ← isDRMP1Feasible_def]
  refine and_congr_right fun _ ↦ forall_congr' fun y' ↦ ?_
  rw [← isDRMP1Feasible_def]
  simp [one_dotProduct]

/-- Every `DRMP1`-optimal dual vector is `DRMP1`-feasible. -/
theorem IsDRMP1Optimal.isDRMP1Feasible [Fintype I] {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} {y : I → ℝ} (hy : IsDRMP1Optimal A c K y) :
    IsDRMP1Feasible A c K y := hy.1

/-- Every `DRMP1`-optimal dual vector maximizes `∑ i : I, y i` among all `DRMP1`-feasible vectors.
-/
theorem IsDRMP1Optimal.sum_le [Fintype I] {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} {y y' : I → ℝ} (hy : IsDRMP1Optimal A c K y)
    (hy' : IsDRMP1Feasible A c K y') : ∑ i : I, y' i ≤ ∑ i : I, y i :=
  (isDRMP1Optimal_iff.mp hy).2 y' hy'

/-- Optimal objective value of the LP relaxation of the Restricted Master Problem on `K : Finset J`.
-/
noncomputable def rmpLPOptVal (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) : ℝ :=
  sInf ((restrictVec K c ⬝ᵥ ·) '' {xK : K → ℝ | IsRMPPrimalFeasible A K xK})

lemma rmpLPOptVal_def (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) :
    rmpLPOptVal A c K =
      sInf ((restrictVec K c ⬝ᵥ ·) '' {xK : K → ℝ | IsRMPPrimalFeasible A K xK}) := rfl

@[simp, grind =]
lemma rmpLPOptVal_apply (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) :
    rmpLPOptVal A c K =
      sInf ((restrictVec K c ⬝ᵥ ·) '' {xK : K → ℝ | IsRMPPrimalFeasible A K xK}) := rfl

/-- When `0 ≤ c j` for all `j ∈ K`, the RMP LP objective image on `K` is bounded below by `0`. -/
theorem bddBelow_rmpLP_of_nonneg (A : Matrix I J ℝ) {c : J → ℝ} {K : Finset J}
    (hc : ∀ j ∈ K, 0 ≤ c j) :
    BddBelow ((restrictVec K c ⬝ᵥ ·) '' {xK : K → ℝ | IsRMPPrimalFeasible A K xK}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨xK, hxK, rfl⟩
  exact Finset.sum_nonneg fun ⟨j, hj⟩ _ ↦ mul_nonneg (hc j hj) (hxK.2 ⟨j, hj⟩)

/-- Strong LP duality for the Restricted Master Problem and `DRMP1`: when `IsRMPPrimalFeasible A K`
is satisfiable and `0 ≤ c j` for all `j ∈ K`, there exist a primal optimal `xK` and a
`DRMP1`-optimal `y` with `restrictVec K c ⬝ᵥ xK = ∑ i : I, y i`. -/
theorem exists_isRMPPrimalOptimal_and_isDRMP1Optimal [Fintype I] {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} (hFeas : ∃ xK, IsRMPPrimalFeasible A K xK) (hc : ∀ j ∈ K, 0 ≤ c j) :
    ∃ (xK : K → ℝ) (y : I → ℝ),
      IsRMPPrimalOptimal A c K xK ∧ IsDRMP1Optimal A c K y ∧
        restrictVec K c ⬝ᵥ xK = ∑ i : I, y i := by
  have hD : ∃ y, LinearProgramming.IsDualFeasible (submatrixCols A K) (restrictVec K c) y :=
    ⟨0, isDRMP1Feasible_zero_of_nonneg hc⟩
  obtain ⟨xK, y, hxK, hy, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible hFeas hD
  rw [one_dotProduct] at hEq
  exact ⟨xK, y, hxK, hy, hEq⟩

/-- The objective value of any primal optimal RMP relaxation solution equals `rmpLPOptVal A c K`. -/
theorem IsRMPPrimalOptimal.dotProduct_eq_rmpLPOptVal {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} {xK : K → ℝ} (hxK : IsRMPPrimalOptimal A c K xK) :
    restrictVec K c ⬝ᵥ xK = rmpLPOptVal A c K :=
  (show IsLeast ((restrictVec K c ⬝ᵥ ·) '' {xK' : K → ℝ | IsRMPPrimalFeasible A K xK'})
      (restrictVec K c ⬝ᵥ xK) from
    ⟨⟨xK, hxK.1, rfl⟩,
      by rintro _ ⟨xK', hxK', rfl⟩; exact hxK.2 xK' hxK'⟩).csInf_eq.symm

/-- When `IsRMPPrimalFeasible A K` is satisfiable, the objective value `∑ i : I, y i` of any
`DRMP1`-optimal dual vector `y` equals `rmpLPOptVal A c K`. -/
theorem IsDRMP1Optimal.sum_eq_rmpLPOptVal [Fintype I] {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} {y : I → ℝ} (hy : IsDRMP1Optimal A c K y) :
    ∑ i : I, y i = rmpLPOptVal A c K := by
  obtain ⟨xK, hxK, hEq⟩ := LinearProgramming.exists_isPrimalOptimal_of_isDualOptimal hy
  have hRMP : IsRMPPrimalOptimal A c K xK := hxK
  rw [← hRMP.dotProduct_eq_rmpLPOptVal, hEq, one_dotProduct]

private noncomputable def embedCols {K₁ K₂ : Finset J} (_hSub : K₁ ⊆ K₂) (x₁ : K₁ → ℝ) : K₂ → ℝ :=
  fun j ↦ @dite ℝ (j.1 ∈ K₁) (Classical.propDecidable _) (fun h ↦ x₁ ⟨j.1, h⟩) (fun _ ↦ 0)

private lemma submatrixCols_mulVec_embedCols (A : Matrix I J ℝ) {K₁ K₂ : Finset J}
    (hSub : K₁ ⊆ K₂) (x₁ : K₁ → ℝ) :
    submatrixCols A K₂ *ᵥ embedCols hSub x₁ = submatrixCols A K₁ *ᵥ x₁ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, submatrixCols_apply]
  let g : J → ℝ := fun j ↦
    A i j * @dite ℝ (j ∈ K₁) (Classical.propDecidable _) (fun h ↦ x₁ ⟨j, h⟩) (fun _ ↦ 0)
  have hL : ∑ j : K₂, A i j.1 * embedCols hSub x₁ j = ∑ j ∈ K₂, g j := by
    rw [← K₂.sum_coe_sort g]
    exact Finset.sum_congr rfl fun ⟨j, _⟩ _ ↦ rfl
  have hR : ∑ j : K₁, A i j.1 * x₁ j = ∑ j ∈ K₁, g j := by
    rw [← K₁.sum_coe_sort g]
    exact Finset.sum_congr rfl fun ⟨j, hj₁⟩ _ ↦ by simp [g, hj₁]
  rw [hL, hR]
  symm
  refine Finset.sum_subset hSub fun j _ hj₁ ↦ ?_
  simp [g, hj₁]

private lemma dotProduct_embedCols (c : J → ℝ) {K₁ K₂ : Finset J}
    (hSub : K₁ ⊆ K₂) (x₁ : K₁ → ℝ) :
    restrictVec K₂ c ⬝ᵥ embedCols hSub x₁ = restrictVec K₁ c ⬝ᵥ x₁ := by
  simp only [dotProduct, restrictVec_apply]
  let g : J → ℝ := fun j ↦
    c j * @dite ℝ (j ∈ K₁) (Classical.propDecidable _) (fun h ↦ x₁ ⟨j, h⟩) (fun _ ↦ 0)
  have hL : ∑ j : K₂, c j.1 * embedCols hSub x₁ j = ∑ j ∈ K₂, g j := by
    rw [← K₂.sum_coe_sort g]
    exact Finset.sum_congr rfl fun ⟨j, _⟩ _ ↦ rfl
  have hR : ∑ j : K₁, c j.1 * x₁ j = ∑ j ∈ K₁, g j := by
    rw [← K₁.sum_coe_sort g]
    exact Finset.sum_congr rfl fun ⟨j, hj₁⟩ _ ↦ by simp [g, hj₁]
  rw [hL, hR]
  symm
  refine Finset.sum_subset hSub fun j _ hj₁ ↦ ?_
  simp [g, hj₁]

private lemma embedCols_nonneg {K₁ K₂ : Finset J} (hSub : K₁ ⊆ K₂) {x₁ : K₁ → ℝ}
    (hx₁ : ∀ j : K₁, 0 ≤ x₁ j) (j : K₂) : 0 ≤ embedCols hSub x₁ j := by
  by_cases hj : j.1 ∈ K₁
  · simpa [embedCols, hj] using hx₁ ⟨j.1, hj⟩
  · simp [embedCols, hj]

private lemma isBinaryVec_embedCols {K₁ K₂ : Finset J} (hSub : K₁ ⊆ K₂) {x₁ : K₁ → ℝ}
    (hx₁ : IsBinaryVec x₁) : IsBinaryVec (embedCols hSub x₁) := by
  intro j
  by_cases hj : j.1 ∈ K₁
  · simpa [embedCols, hj] using hx₁ ⟨j.1, hj⟩
  · simp [embedCols, hj]

/-- Adding columns (`K₁ ⊆ K₂`) monotonically lowers (or preserves) the RMP LP optimal value
`rmpLPOptVal`, provided `K₁` is LP-feasible and `K₂` has LP objective bounded below (for instance
when `0 ≤ c` on `K₂`). -/
theorem rmpLPOptVal_anti_cols {A : Matrix I J ℝ} {c : J → ℝ} {K₁ K₂ : Finset J}
    (hSub : K₁ ⊆ K₂) (hFeas₁ : ∃ x₁, IsRMPPrimalFeasible A K₁ x₁)
    (hBdd₂ : BddBelow ((restrictVec K₂ c ⬝ᵥ ·) '' {x₂ : K₂ → ℝ | IsRMPPrimalFeasible A K₂ x₂})) :
    rmpLPOptVal A c K₂ ≤ rmpLPOptVal A c K₁ := by
  obtain ⟨x₁₀, hx₁₀⟩ := hFeas₁
  refine le_csInf ⟨restrictVec K₁ c ⬝ᵥ x₁₀, x₁₀, hx₁₀, rfl⟩ ?_
  rintro v ⟨x₁, hx₁, rfl⟩
  change rmpLPOptVal A c K₂ ≤ restrictVec K₁ c ⬝ᵥ x₁
  have hx₂ : IsRMPPrimalFeasible A K₂ (embedCols hSub x₁) := by
    rw [isRMPPrimalFeasible_iff, submatrixCols_mulVec_embedCols]
    exact ⟨hx₁.1, embedCols_nonneg hSub hx₁.2⟩
  rw [← dotProduct_embedCols c hSub x₁]
  exact csInf_le hBdd₂ ⟨embedCols hSub x₁, hx₂, rfl⟩

end RMPAndDRMP1

section RestrictedSPP

variable {I J : Type*}

/-- Feasibility for the restricted 0-1 Set Partitioning Problem on `K : Finset J`:
`submatrixCols A K *ᵥ xK = 1` and `IsBinaryVec xK`. -/
def IsRestrictedSPPFeasible (A : Matrix I J ℝ) (K : Finset J) (xK : K → ℝ) : Prop :=
  IsSPPFeasible (submatrixCols A K) xK

lemma isRestrictedSPPFeasible_def (A : Matrix I J ℝ) (K : Finset J) (xK : K → ℝ) :
    IsRestrictedSPPFeasible A K xK = IsSPPFeasible (submatrixCols A K) xK := rfl

@[simp, grind =]
lemma isRestrictedSPPFeasible_iff {A : Matrix I J ℝ} {K : Finset J} {xK : K → ℝ} :
    IsRestrictedSPPFeasible A K xK ↔ submatrixCols A K *ᵥ xK = 1 ∧ IsBinaryVec xK := Iff.rfl

/-- Optimality for the restricted 0-1 Set Partitioning Problem on `K : Finset J`. -/
def IsRestrictedSPPOptimal (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) (xK : K → ℝ) : Prop :=
  IsSPPOptimal (submatrixCols A K) (restrictVec K c) xK

lemma isRestrictedSPPOptimal_def (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) (xK : K → ℝ) :
    IsRestrictedSPPOptimal A c K xK = IsSPPOptimal (submatrixCols A K) (restrictVec K c) xK := rfl

@[simp, grind =]
lemma isRestrictedSPPOptimal_iff {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {xK : K → ℝ} :
    IsRestrictedSPPOptimal A c K xK ↔
      IsRestrictedSPPFeasible A K xK ∧
        ∀ xK', IsRestrictedSPPFeasible A K xK' →
          restrictVec K c ⬝ᵥ xK ≤ restrictVec K c ⬝ᵥ xK' := Iff.rfl

/-- Optimal objective value of the restricted 0-1 Set Partitioning Problem on `K : Finset J`. -/
noncomputable def restrictedSPPOptVal (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) : ℝ :=
  sppOptVal (submatrixCols A K) (restrictVec K c)

lemma restrictedSPPOptVal_def (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) :
    restrictedSPPOptVal A c K = sppOptVal (submatrixCols A K) (restrictVec K c) := rfl

@[simp, grind =]
lemma restrictedSPPOptVal_apply (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) :
    restrictedSPPOptVal A c K = sppOptVal (submatrixCols A K) (restrictVec K c) := rfl

/-- LP relaxation lower bound on `K`: when `IsRestrictedSPPFeasible A K` is satisfiable and the RMP
LP objective on `K` is bounded below, `rmpLPOptVal A c K ≤ restrictedSPPOptVal A c K`. -/
theorem rmpLPOptVal_le_restrictedSPPOptVal {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    (hFeas : ∃ xK, IsRestrictedSPPFeasible A K xK)
    (hBdd : BddBelow ((restrictVec K c ⬝ᵥ ·) '' {xK : K → ℝ | IsRMPPrimalFeasible A K xK})) :
    rmpLPOptVal A c K ≤ restrictedSPPOptVal A c K := by
  obtain ⟨xStar, hOpt, hEq⟩ := exists_isSPPOptimal_eq_sppOptVal (restrictVec K c) hFeas
  rw [restrictedSPPOptVal_def, ← hEq]
  exact csInf_le hBdd ⟨xStar, hOpt.isSPPFeasible.isPrimalFeasible, rfl⟩

/-- Adding columns (`K₁ ⊆ K₂`) monotonically lowers (or preserves) `restrictedSPPOptVal` whenever
`IsRestrictedSPPFeasible A K₁` is satisfiable. -/
theorem restrictedSPPOptVal_anti_cols {A : Matrix I J ℝ} {c : J → ℝ} {K₁ K₂ : Finset J}
    (hSub : K₁ ⊆ K₂) (hFeas₁ : ∃ x₁, IsRestrictedSPPFeasible A K₁ x₁) :
    restrictedSPPOptVal A c K₂ ≤ restrictedSPPOptVal A c K₁ := by
  obtain ⟨x₁, hOpt₁, hEq₁⟩ := exists_isSPPOptimal_eq_sppOptVal (restrictVec K₁ c) hFeas₁
  rw [restrictedSPPOptVal_def, restrictedSPPOptVal_def, ← hEq₁]
  have hx₂ : IsSPPFeasible (submatrixCols A K₂) (embedCols hSub x₁) := by
    rw [isSPPFeasible_iff, submatrixCols_mulVec_embedCols]
    exact ⟨hOpt₁.isSPPFeasible.mulVec_eq,
      isBinaryVec_embedCols hSub hOpt₁.isSPPFeasible.isBinaryVec⟩
  rw [← dotProduct_embedCols c hSub x₁]
  exact sppOptVal_le_of_isSPPFeasible hx₂

section FiniteFullCols

variable [Fintype J]

/-- Restricting to a column subset `K` yields an optimal 0-1 Set Partitioning value at least the
global optimal value `sppOptVal A c`, whenever `IsRestrictedSPPFeasible A K` is satisfiable. -/
theorem sppOptVal_le_restrictedSPPOptVal {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    (hFeas : ∃ xK, IsRestrictedSPPFeasible A K xK) :
    sppOptVal A c ≤ restrictedSPPOptVal A c K := by
  obtain ⟨xStar, hOpt, hEq⟩ := exists_isSPPOptimal_eq_sppOptVal (restrictVec K c) hFeas
  rw [restrictedSPPOptVal_def, ← hEq, ← dotProduct_extendByZero]
  exact sppOptVal_le_of_isSPPFeasible (isSPPFeasible_submatrixCols_iff.mp hOpt.isSPPFeasible)

/-- On the full column set `Finset.univ`, `restrictedSPPOptVal` coincides with `sppOptVal`. -/
theorem restrictedSPPOptVal_univ (A : Matrix I J ℝ) (c : J → ℝ) :
    restrictedSPPOptVal A c Finset.univ = sppOptVal A c := by
  let U : Finset J := Finset.univ
  have hImg : ((restrictVec U c ⬝ᵥ ·) ''
      {xK : U → ℝ | IsSPPFeasible (submatrixCols A U) xK}) =
      ((c ⬝ᵥ ·) '' {x : J → ℝ | IsSPPFeasible A x}) := by
    ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨xK, hxK, rfl⟩
      refine ⟨extendByZero U xK, isSPPFeasible_submatrixCols_iff.mp hxK, ?_⟩
      exact dotProduct_extendByZero c U xK
    · rintro ⟨x, hx, rfl⟩
      have hExt : extendByZero U (restrictVec U x) = x :=
        extendByZero_restrictVec_of_support fun j hj ↦ False.elim (hj (Finset.mem_univ j))
      refine ⟨restrictVec U x, ?_, ?_⟩
      · change IsSPPFeasible (submatrixCols A U) (restrictVec U x)
        rw [isSPPFeasible_submatrixCols_iff, hExt]; exact hx
      · change restrictVec U c ⬝ᵥ restrictVec U x = c ⬝ᵥ x
        rw [← dotProduct_extendByZero, hExt]
  rw [restrictedSPPOptVal_def, sppOptVal_def, sppOptVal_def]
  exact congrArg sInf hImg

/-- Initial-solution inclusion guarantee (Step 3 of Algorithm 2): if `z` is feasible for the full
0-1 Set Partitioning Problem and `binarySupport z ⊆ K`, then `restrictVec K z` is feasible for the
restricted 0-1 problem on `K`, and an optimal restricted binary solution exists with objective value
at most `c ⬝ᵥ z`. -/
theorem exists_isRestrictedSPPOptimal_of_binarySupport_subset {A : Matrix I J ℝ} (c : J → ℝ)
    {K : Finset J} {z : J → ℝ} (hz : IsSPPFeasible A z) (hSub : binarySupport z ⊆ K) :
    IsRestrictedSPPFeasible A K (restrictVec K z) ∧
      ∃ xStar : K → ℝ,
        IsRestrictedSPPOptimal A c K xStar ∧
          restrictVec K c ⬝ᵥ xStar = restrictedSPPOptVal A c K ∧
          restrictVec K c ⬝ᵥ xStar ≤ c ⬝ᵥ z := by
  have hSupp : ∀ j, j ∉ K → z j = 0 := fun j hjK ↦ by
    rcases hz.isBinaryVec j with h0 | h1
    · exact h0
    · exact False.elim (hjK (hSub (mem_binarySupport_iff.mpr h1)))
  have hExt : extendByZero K (restrictVec K z) = z := extendByZero_restrictVec_of_support hSupp
  have hzK : IsRestrictedSPPFeasible A K (restrictVec K z) := by
    rw [isRestrictedSPPFeasible_def, isSPPFeasible_submatrixCols_iff, hExt]
    exact hz
  obtain ⟨xStar, hOpt, hVal⟩ :=
    exists_isSPPOptimal_eq_sppOptVal (restrictVec K c) ⟨restrictVec K z, hzK⟩
  have hLe : restrictVec K c ⬝ᵥ xStar ≤ c ⬝ᵥ z := by
    have h1 : restrictVec K c ⬝ᵥ xStar ≤ restrictVec K c ⬝ᵥ restrictVec K z :=
      hOpt.le_dotProduct hzK
    rwa [← dotProduct_extendByZero c K (restrictVec K z), hExt] at h1
  exact ⟨hzK, xStar, hOpt, hVal, hLe⟩

end FiniteFullCols
end RestrictedSPP
end RestrictedMasterProblem

/-! ### Concrete `Fin 3` positive and negative benchmark witnesses -/

section BenchmarkWitnesses

private def benchSetFamily : Fin 3 → Set (Fin 3)
  | 0 => {0, 1}
  | 1 => {2}
  | 2 => {1, 2}

private def benchCost : Fin 3 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 3

private lemma isSetPartition_benchSetFamily_01 :
    IsSetPartition benchSetFamily ({0, 1} : Finset (Fin 3)) := by
  rw [isSetPartition_iff_forall_existsUnique]
  intro i
  fin_cases i
  · refine ⟨0, ⟨by decide, by simp [benchSetFamily]⟩, ?_⟩
    rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [benchSetFamily] at hjK hiU ⊢
  · refine ⟨0, ⟨by decide, by simp [benchSetFamily]⟩, ?_⟩
    rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [benchSetFamily] at hjK hiU ⊢
  · refine ⟨1, ⟨by decide, by simp [benchSetFamily]⟩, ?_⟩
    rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [benchSetFamily] at hjK hiU ⊢

/-- Positive `Fin 3` witness for `IsSetPartition`: `{0, 1}` partitions `Fin 3` via `{0, 1}` and
`{2}`. -/
theorem exists_isSetPartition_fin3 :
    ∃ (U : Fin 3 → Set (Fin 3)) (K : Finset (Fin 3)), IsSetPartition U K :=
  ⟨benchSetFamily, {0, 1}, isSetPartition_benchSetFamily_01⟩

/-- Negative `Fin 3` witness for `IsSetPartition`: `{0, 2}` covers `Fin 3` with overlap at `1`, so
it fails pairwise disjointness. -/
theorem exists_not_isSetPartition_fin3 :
    ∃ (U : Fin 3 → Set (Fin 3)) (K : Finset (Fin 3)),
      IsSetCover U K ∧ ¬ IsSetPartition U K := by
  refine ⟨benchSetFamily, {0, 2}, ?_, ?_⟩
  · rw [isSetCover_iff_forall_exists_mem]
    intro i
    fin_cases i
    · exact ⟨0, by decide, by simp [benchSetFamily]⟩
    · exact ⟨0, by decide, by simp [benchSetFamily]⟩
    · exact ⟨2, by decide, by simp [benchSetFamily]⟩
  · intro hPart
    have hDisj := hPart.isSetPacking.disjoint (j₁ := 0) (j₂ := 2) (by decide) (by decide)
      (by decide)
    exact Set.disjoint_left.mp hDisj (show (1 : Fin 3) ∈ benchSetFamily 0 by simp [benchSetFamily])
      (show (1 : Fin 3) ∈ benchSetFamily 2 by simp [benchSetFamily])

/-- Positive `Fin 3` witness for `IsSPPFeasible` on `incidenceMatrix`. -/
theorem exists_isSPPFeasible_fin3 :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ), IsSPPFeasible A x :=
  ⟨incidenceMatrix benchSetFamily, indicatorVec ({0, 1} : Finset (Fin 3)),
    isSetPartition_iff_isSPPFeasible_indicatorVec.mp isSetPartition_benchSetFamily_01⟩

/-- Negative `Fin 3` witness for `IsSPPFeasible` (violates `A *ᵥ x = 1` at row `1`). -/
theorem exists_not_isSPPFeasible_fin3 :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ),
      IsBinaryVec x ∧ ¬ IsSPPFeasible A x := by
  refine ⟨incidenceMatrix benchSetFamily, indicatorVec ({0, 2} : Finset (Fin 3)),
    isBinaryVec_indicatorVec _, fun hFeas ↦ ?_⟩
  have hPart := isSetPartition_iff_isSPPFeasible_indicatorVec.mpr hFeas
  have hDisj := hPart.isSetPacking.disjoint (j₁ := 0) (j₂ := 2) (by decide) (by decide) (by decide)
  exact Set.disjoint_left.mp hDisj (show (1 : Fin 3) ∈ benchSetFamily 0 by simp [benchSetFamily])
    (show (1 : Fin 3) ∈ benchSetFamily 2 by simp [benchSetFamily])

/-- Positive `Fin 3` witness for `IsSPPOptimal`. -/
theorem exists_isSPPOptimal_fin3 :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (c x : Fin 3 → ℝ), IsSPPOptimal A c x := by
  obtain ⟨xStar, hOpt⟩ := exists_isSPPOptimal_of_feasible benchCost
    ⟨indicatorVec ({0, 1} : Finset (Fin 3)),
      isSetPartition_iff_isSPPFeasible_indicatorVec.mp isSetPartition_benchSetFamily_01⟩
  exact ⟨incidenceMatrix benchSetFamily, benchCost, xStar, hOpt⟩

/-- Negative `Fin 3` witness for `IsSPPOptimal`: feasible binary solution that is strictly
suboptimal. -/
theorem exists_not_isSPPOptimal_fin3 :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (c x : Fin 3 → ℝ),
      IsSPPFeasible A x ∧ ¬ IsSPPOptimal A c x := by
  let U : Fin 3 → Set (Fin 3) := fun j ↦ match j with
    | 0 => {0, 1}
    | 1 => {2}
    | 2 => Set.univ
  let c : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => 1 | 2 => 3
  have hFeas2 : IsSPPFeasible (incidenceMatrix U) (indicatorVec ({2} : Finset (Fin 3))) := by
    rw [← isSetPartition_iff_isSPPFeasible_indicatorVec, isSetPartition_iff_forall_existsUnique]
    intro i
    refine ⟨2, ⟨by decide, by simp [U]⟩, ?_⟩
    rintro j ⟨hjK, -⟩; fin_cases j <;> simp at hjK ⊢
  have hFeas01 : IsSPPFeasible (incidenceMatrix U) (indicatorVec ({0, 1} : Finset (Fin 3))) := by
    rw [← isSetPartition_iff_isSPPFeasible_indicatorVec, isSetPartition_iff_forall_existsUnique]
    intro i
    fin_cases i
    · refine ⟨0, ⟨by decide, by simp [U]⟩, ?_⟩
      rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [U] at hjK hiU ⊢
    · refine ⟨0, ⟨by decide, by simp [U]⟩, ?_⟩
      rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [U] at hjK hiU ⊢
    · refine ⟨1, ⟨by decide, by simp [U]⟩, ?_⟩
      rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [U] at hjK hiU ⊢
  refine ⟨incidenceMatrix U, c, indicatorVec ({2} : Finset (Fin 3)), hFeas2, fun hOpt ↦ ?_⟩
  have hLe := hOpt.le_dotProduct hFeas01
  rw [dotProduct_indicatorVec, dotProduct_indicatorVec] at hLe
  norm_num [c] at hLe

/-- Positive `Fin 3` witness for `IsDRMP1Optimal`. -/
theorem exists_isDRMP1Optimal_fin3 :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ) (K : Finset (Fin 3)) (y : Fin 3 → ℝ),
      IsDRMP1Optimal A c K y := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := 1
  let c : Fin 3 → ℝ := fun _ ↦ 2
  let K : Finset (Fin 3) := Finset.univ
  have hFeas : ∃ xK, IsRMPPrimalFeasible A K xK :=
    ⟨fun _ ↦ 1, by
      rw [isRMPPrimalFeasible_def, isPrimalFeasible_submatrixCols_iff]
      have hOne : extendByZero K (fun _ : K ↦ (1 : ℝ)) = 1 := by ext j; simp [K]
      rw [hOne]
      exact ⟨by simp [A], fun _ ↦ zero_le_one⟩⟩
  obtain ⟨_, y, -, hy, -⟩ :=
    exists_isRMPPrimalOptimal_and_isDRMP1Optimal hFeas (c := c) (fun _ _ ↦ by norm_num [c])
  exact ⟨A, c, K, y, hy⟩

/-- Negative `Fin 3` witness for `IsDRMP1Optimal`: dual feasible vector that is strictly suboptimal
for `DRMP1`. -/
theorem exists_not_isDRMP1Optimal_fin3 :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ) (K : Finset (Fin 3)) (y : Fin 3 → ℝ),
      IsDRMP1Feasible A c K y ∧ ¬ IsDRMP1Optimal A c K y := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := 1
  let c : Fin 3 → ℝ := fun _ ↦ 2
  let K : Finset (Fin 3) := Finset.univ
  have hy0 : IsDRMP1Feasible A c K 0 := isDRMP1Feasible_zero_of_nonneg fun _ _ ↦ by norm_num [c]
  have hy1 : IsDRMP1Feasible A c K (fun _ ↦ 1) := by
    rw [isDRMP1Feasible_iff]
    intro j _
    simp [A, c]
  refine ⟨A, c, K, 0, hy0, fun hOpt ↦ ?_⟩
  have hLe := hOpt.sum_le hy1
  norm_num at hLe

end BenchmarkWitnesses

end Papers.arxiv_2503_16652
