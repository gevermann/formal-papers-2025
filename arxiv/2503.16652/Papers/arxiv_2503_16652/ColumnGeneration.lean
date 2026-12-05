module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yasuyuki Ihara, "A Unified Column Generation and Elimination Method for Solving Large-Scale Set
Partitioning Problems", arXiv:2503.16652 (v1), https://arxiv.org/abs/2503.16652v1. Original paper
copyright (c) 2025 Yasuyuki Ihara, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2503_16652.SetPartitioning

/-!
# Conventional Column Generation Method for Set Partitioning Problems

Formalization under standard Lean axioms of Subsection 2.2 and the conventional Column Generation
method from Yasuyuki Ihara, *A Unified Column Generation
and Elimination Method for Solving Large-Scale Set Partitioning Problems* (`arXiv:2503.16652v1`).

Starting from the active support `K_ini = binarySupport z` of an initial feasible 0-1 Set
Partitioning solution `z`, the method iteratively solves the unconstrained dual problem `DRMP1` of
the linear relaxation of the Restricted Master Problem on `K`, computes reduced costs on the
complement `J \ K`, appends the subset `K_gen` of minimum-reduced-cost columns whenever the minimum
reduced cost `α` is strictly negative, and upon termination solves the restricted 0-1 integer
program on the final column set `K`.

## Main declarations

- **Initial support feasibility and `DRMP1` attainment**:
  `exists_isRestrictedSPPFeasible_of_binarySupport_subset`,
  `exists_isRMPPrimalFeasible_of_binarySupport_subset`,
  `exists_isDRMP1Optimal_of_binarySupport_subset`,
  `IsDRMP1Optimal.one_dotProduct_eq_rmpLPOptVal`,
  `IsDRMP1Optimal.exists_isRMPPrimalOptimal`,
  `IsDRMP1Optimal.exists_isRMPPrimalFeasible`.
- **Complement columns, guarded minimum reduced cost `α`, and candidate set `K_gen`**:
  `colGenComplement`, `card_add_card_colGenComplement`,
  `colGenComplement_eq_empty_iff`, `colGenComplement_nonempty_iff`,
  `colGenAlpha`, `colGenAlpha_le_of_notMem`,
  `exists_notMem_reducedCost_eq_colGenAlpha`, `colGenCand`,
  `notMem_of_mem_colGenCand`, `disjoint_colGenCand`,
  `mem_colGenCand_iff_eq_colGenAlpha`, `colGenCand_eq_empty_iff`,
  `colGenCand_nonempty_iff`,
  `colGenCand_eq_empty_iff_nonneg_colGenAlpha`,
  `colGenCand_eq_empty_iff_colGenAlpha`.
- **Dual constraint reinforcement and RMP optimal value lowering**:
  `not_isDRMP1Feasible_union_of_colGenCand_nonempty`,
  `colGenUpdate`, `subset_colGenUpdate_left`,
  `subset_colGenUpdate_right`, `card_colGenUpdate_of_disjoint`,
  `not_isDRMP1Feasible_colGenUpdate_of_colGenCand_nonempty`,
  `rmpLPOptVal_colGenUpdate_le`,
  `rmpLPOptVal_colGenUpdate_lt_of_forall_isDRMP1Optimal`,
  `rmpLPOptVal_colGenUpdate_lt_of_unique_isDRMP1Optimal`.
- **Execution traces, LP relaxation exactness, Step 3 guarantee, and canonical solver**:
  `IsColGenStep`, `IsColGenTerminal`,
  `isDualOptimal_of_isDRMP1Optimal_of_colGenCand_eq_empty`,
  `IsColGenTerminal.isPrimalOptimal_extendByZero`,
  `IsColGenTerminal.rmpLPOptVal_eq_univ`, `IsColGenTrace`,
  `IsColGenTrace.binarySupport_subset`, `IsColGenTrace.card_lt_succ`,
  `IsColGenTrace.iter_bound`,
  `IsColGenTrace.isDualOptimal_of_isDRMP1Optimal`,
  `IsColGenTrace.isPrimalOptimal_extendByZero`,
  `IsColGenTrace.rmpLPOptVal_eq_univ`,
  `IsColGenTrace.exists_isRestrictedSPPOptimal`,
  `IsColGenTrace.isSPPFeasible_extendByZero`,
  `IsColGenTrace.rmpLPOptVal_univ_le_sppOptVal`,
  `IsColGenTrace.sppOptVal_le_restrictedSPPOptVal`,
  `IsColGenTrace.restrictedSPPOptVal_le_init`,
  `colGenLoop`, `colGenFinalCols`, `colGenIterCount`,
  `colGenTraceSeq`, `exists_isColGenTrace`,
  `colGenIterCount_le`, `colGenSolve`,
  `isSPPFeasible_colGenSolve`,
  `dotProduct_colGenSolve_eq_restrictedSPPOptVal`,
  `sppOptVal_le_dotProduct_colGenSolve`,
  `dotProduct_colGenSolve_le_init`.
- **`Fin 3` benchmark witnesses**:
  `exists_isColGenTrace_multiStep_fin3`,
  `exists_isColGenTrace_properSubset_fin3`,
  `exists_not_isColGenTerminal_fin3`.

## Source correspondence

Corresponds to Subsection 2.2 (`CGD_SPP_main.tex`, lines 93–159) of
`arXiv:2503.16652v1`:
- `\label{alg:ColGen}` Step 1 and Step 2a: initial column set
  `K_ini = binarySupport z` and attainment of the unconstrained dual `DRMP1`
  (`exists_isRMPPrimalFeasible_of_binarySupport_subset`,
  `exists_isDRMP1Optimal_of_binarySupport_subset`).
- `\label{alg:ColGen}` Steps 2b–2c: complement column set `J \ K` (`colGenComplement`), minimum
  reduced cost `\alpha = \min \{\widehat{c}_j \mid j \in J \setminus K\}` (`colGenAlpha`),
  candidate set `K_gen = \{j \in J \setminus K \mid \widehat{c}_j = \alpha \text{ and }
  \widehat{c}_j < 0\}` (`colGenCand`, `mem_colGenCand_iff_eq_colGenAlpha`), and termination check
  `K_gen = \emptyset` iff `\alpha \ge 0` or `K = J` (`colGenCand_eq_empty_iff`,
  `colGenCand_eq_empty_iff_colGenAlpha`).
- Subsection 2.2 prose and `\label{alg:ColGen}` Step 2d: dual constraint reinforcement cutting off
  the current dual iterate (`not_isDRMP1Feasible_union_of_colGenCand_nonempty`,
  `not_isDRMP1Feasible_colGenUpdate_of_colGenCand_nonempty`), column update `K \cup K_gen`
  (`colGenUpdate`), and weak and strict lowering of `rmpLPOptVal` (`rmpLPOptVal_colGenUpdate_le`,
  `rmpLPOptVal_colGenUpdate_lt_of_forall_isDRMP1Optimal`).
- `\label{alg:ColGen}` loop termination and Step 3: arbitrary valid execution traces
  (`IsColGenStep`, `IsColGenTerminal`, `IsColGenTrace`), finite iteration bound
  `|J| - |K_ini|` (`IsColGenTrace.iter_bound`), global LP relaxation exactness upon termination
  (`isDualOptimal_of_isDRMP1Optimal_of_colGenCand_eq_empty`,
  `IsColGenTrace.isPrimalOptimal_extendByZero`, `IsColGenTrace.rmpLPOptVal_eq_univ`), restricted
  0-1 integer programming feasibility and objective sandwich bounds
  (`IsColGenTrace.exists_isRestrictedSPPOptimal`, `IsColGenTrace.isSPPFeasible_extendByZero`), and
  canonical solver (`colGenFinalCols`, `colGenIterCount`, `colGenSolve`).

## Formalization Notes

- **Step 2b when `K = J`**: In `\label{alg:ColGen}`, Step 2b writes
  `\alpha := \min \{\widehat{c}_j \mid j \in J \setminus K\}` before Step 2c notes that
  `K_gen = \emptyset` occurs when `\alpha \ge 0` or `K = J`. When `K = J`, the set `J \setminus K`
  is empty so `\alpha` has no real value; here `colGenAlpha` takes an explicit nonemptiness proof
  `h : (colGenComplement K).Nonempty`, while `colGenCand` is defined directly on all `K : Finset J`
  and proved equivalent to the `\alpha`-formulation whenever `colGenComplement K` is nonempty
  (`mem_colGenCand_iff_eq_colGenAlpha`, `colGenCand_eq_empty_iff_colGenAlpha`).
- **Degeneracy in RMP LP value lowering**: Subsection 2.2 states that introducing
  negative-reduced-cost columns reinforces the dual constraints and lowers the RMP optimal value.
  Under primal degeneracy (multiple `DRMP1`-optimal dual solutions on `K`), a single iteration can
  leave `rmpLPOptVal` unchanged if an alternative dual optimum remains feasible
  (`rmpLPOptVal_colGenUpdate_le`), whereas strict decrease holds whenever no `DRMP1`-optimal vector
  on `K` remains `DRMP1`-feasible after the update, and in particular whenever the `DRMP1` optimum
  on `K` is unique (`rmpLPOptVal_colGenUpdate_lt_of_forall_isDRMP1Optimal`,
  `rmpLPOptVal_colGenUpdate_lt_of_unique_isDRMP1Optimal`).
- **Nondeterministic dual optimum selection**: Step 2a selects an `\mathrm{argmax}` solution
  `\widehat{y}` of `\label{DRMP1}`, which need not be unique. Termination, iteration bounds, global
  LP relaxation exactness, and Step 3 feasibility/objective bounds are proved universally for every
  valid execution trace (`IsColGenTrace`), alongside a canonical total solver (`colGenSolve`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2503_16652

open Optimization

/-! ### Step 1 initial column set and Step 2a `DRMP1` attainment -/

section InitialAndDRMP1

section PrimalFeasibility

variable {I J : Type*} [Fintype J]

/-- If `z` is feasible for the 0-1 Set Partitioning Problem and `binarySupport z ⊆ K`, then the
restricted 0-1 Set Partitioning Problem on `K` is feasible. -/
theorem exists_isRestrictedSPPFeasible_of_binarySupport_subset {A : Matrix I J ℝ} {K : Finset J}
    {z : J → ℝ} (hz : IsSPPFeasible A z) (hSub : binarySupport z ⊆ K) :
    ∃ xK, IsRestrictedSPPFeasible A K xK :=
  ⟨restrictVec K z, (exists_isRestrictedSPPOptimal_of_binarySupport_subset 0 hz hSub).1⟩

/-- If `z` is feasible for the 0-1 Set Partitioning Problem and `binarySupport z ⊆ K`, then the LP
relaxation of the Restricted Master Problem on `K` is primal feasible. -/
theorem exists_isRMPPrimalFeasible_of_binarySupport_subset {A : Matrix I J ℝ} {K : Finset J}
    {z : J → ℝ} (hz : IsSPPFeasible A z) (hSub : binarySupport z ⊆ K) :
    ∃ xK, IsRMPPrimalFeasible A K xK := by
  obtain ⟨xK, hxK⟩ := exists_isRestrictedSPPFeasible_of_binarySupport_subset hz hSub
  rw [isRestrictedSPPFeasible_def] at hxK
  exact ⟨xK, by rw [isRMPPrimalFeasible_def]; exact hxK.isPrimalFeasible⟩

end PrimalFeasibility

section DRMP1Attainment

variable {I J : Type*} [Fintype I]

/-- For any `DRMP1`-optimal dual vector `y` on `K`, the dual objective `(1 : I → ℝ) ⬝ᵥ y` equals
`rmpLPOptVal A c K`. -/
theorem IsDRMP1Optimal.one_dotProduct_eq_rmpLPOptVal {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} {y : I → ℝ} (hy : IsDRMP1Optimal A c K y) :
    (1 : I → ℝ) ⬝ᵥ y = rmpLPOptVal A c K := by
  rw [one_dotProduct, hy.sum_eq_rmpLPOptVal]

/-- Strong LP duality from `DRMP1` optimality: every `DRMP1`-optimal dual vector `y` on `K` admits
a primal optimal RMP relaxation solution `xK` with matching objective value. -/
theorem IsDRMP1Optimal.exists_isRMPPrimalOptimal {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} (hy : IsDRMP1Optimal A c K y) :
    ∃ xK : K → ℝ, IsRMPPrimalOptimal A c K xK ∧ restrictVec K c ⬝ᵥ xK = (1 : I → ℝ) ⬝ᵥ y := by
  rw [isDRMP1Optimal_def] at hy
  obtain ⟨xK, hxK, hEq⟩ := LinearProgramming.exists_isPrimalOptimal_of_isDualOptimal hy
  exact ⟨xK, by rw [isRMPPrimalOptimal_def]; exact hxK, hEq⟩

/-- Every `DRMP1`-optimal dual vector on `K` witnesses primal feasibility of the RMP LP relaxation
on `K`. -/
theorem IsDRMP1Optimal.exists_isRMPPrimalFeasible {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} (hy : IsDRMP1Optimal A c K y) :
    ∃ xK : K → ℝ, IsRMPPrimalFeasible A K xK := by
  obtain ⟨xK, hxK, -⟩ := hy.exists_isRMPPrimalOptimal
  exact ⟨xK, (isRMPPrimalOptimal_iff.mp hxK).1⟩

variable [Fintype J]

/-- Step 2a attainment for `\label{DRMP1}`: when `z` is feasible for the 0-1 Set Partitioning
Problem, `0 ≤ c j` for all `j`, and `binarySupport z ⊆ K`, there exists a `DRMP1`-optimal dual
solution `y` on `K` attaining `(1 : I → ℝ) ⬝ᵥ y = rmpLPOptVal A c K`. -/
theorem exists_isDRMP1Optimal_of_binarySupport_subset {A : Matrix I J ℝ} {c z : J → ℝ}
    {K : Finset J} (hz : IsSPPFeasible A z) (hc : ∀ j, 0 ≤ c j) (hSub : binarySupport z ⊆ K) :
    ∃ y : I → ℝ, IsDRMP1Optimal A c K y ∧ (1 : I → ℝ) ⬝ᵥ y = rmpLPOptVal A c K := by
  have hFeas := exists_isRMPPrimalFeasible_of_binarySupport_subset hz hSub
  obtain ⟨_, y, -, hy, -⟩ :=
    exists_isRMPPrimalOptimal_and_isDRMP1Optimal hFeas (fun j _ ↦ hc j)
  exact ⟨y, hy, hy.one_dotProduct_eq_rmpLPOptVal⟩

end DRMP1Attainment

end InitialAndDRMP1

/-! ### Step 2b–2c minimum reduced cost `α` and candidate column set `K_gen` -/

section ReducedCostPricing

section Complement

variable {J : Type*} [Fintype J]

/-- Classical complement `{j ∈ Finset.univ | j ∉ K}` of non-active column indices `J \ K`. -/
noncomputable def colGenComplement (K : Finset J) : Finset J :=
  @Finset.filter J (fun j ↦ j ∉ K) (Classical.decPred _) Finset.univ

lemma colGenComplement_def (K : Finset J) :
    colGenComplement K =
      @Finset.filter J (fun j ↦ j ∉ K) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_colGenComplement_iff {K : Finset J} {j : J} :
    j ∈ colGenComplement K ↔ j ∉ K := by
  simp [colGenComplement_def]

/-- The complement of the empty column set is `Finset.univ`. -/
@[simp]
theorem colGenComplement_empty : colGenComplement (∅ : Finset J) = Finset.univ := by
  ext j; simp

/-- The complement of `Finset.univ` is empty. -/
@[simp]
theorem colGenComplement_univ : colGenComplement (Finset.univ : Finset J) = ∅ := by
  ext j; simp

/-- `K` and `colGenComplement K` are disjoint. -/
theorem disjoint_colGenComplement (K : Finset J) : Disjoint K (colGenComplement K) :=
  Finset.disjoint_right.mpr fun _ hj ↦ mem_colGenComplement_iff.mp hj

/-- Cardinality partition `K.card + (colGenComplement K).card = Fintype.card J`. -/
theorem card_add_card_colGenComplement (K : Finset J) :
    K.card + (colGenComplement K).card = Fintype.card J := by
  classical
  have hEq : colGenComplement K = Kᶜ := by ext j; simp
  rw [hEq, Finset.card_add_card_compl]

/-- `colGenComplement K` is empty if and only if `K = Finset.univ`. -/
theorem colGenComplement_eq_empty_iff {K : Finset J} :
    colGenComplement K = ∅ ↔ K = Finset.univ := by
  rw [Finset.eq_empty_iff_forall_notMem, Finset.eq_univ_iff_forall]
  exact forall_congr' fun j ↦ by simp

/-- `colGenComplement K` is nonempty if and only if `K ≠ Finset.univ`. -/
theorem colGenComplement_nonempty_iff {K : Finset J} :
    (colGenComplement K).Nonempty ↔ K ≠ Finset.univ := by
  rw [Finset.nonempty_iff_ne_empty, not_iff_not, colGenComplement_eq_empty_iff]

end Complement

section AlphaAndCand

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Guarded minimum reduced cost `\alpha = \min \{\widehat{c}_j \mid j \in J \setminus K\}` in
Step 2b of Algorithm 1, requiring `h : (colGenComplement K).Nonempty`. -/
noncomputable def colGenAlpha (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) (y : I → ℝ)
    (h : (colGenComplement K).Nonempty) : ℝ :=
  (colGenComplement K).inf' h (reducedCost A c y)

lemma colGenAlpha_def (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) (y : I → ℝ)
    (h : (colGenComplement K).Nonempty) :
    colGenAlpha A c K y h = (colGenComplement K).inf' h (reducedCost A c y) := rfl

/-- `colGenAlpha A c K y h` bounds below `reducedCost A c y j` for every `j ∉ K`. -/
theorem colGenAlpha_le_of_notMem {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {y : I → ℝ}
    (h : (colGenComplement K).Nonempty) {j : J} (hj : j ∉ K) :
    colGenAlpha A c K y h ≤ reducedCost A c y j := by
  rw [colGenAlpha_def]
  exact Finset.inf'_le (reducedCost A c y) (mem_colGenComplement_iff.mpr hj)

/-- Greatest-lower-bound characterization of `colGenAlpha`: `b ≤ colGenAlpha A c K y h` if and only
if `b ≤ reducedCost A c y j` for all `j ∉ K`. -/
theorem le_colGenAlpha_iff {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {y : I → ℝ}
    (h : (colGenComplement K).Nonempty) {b : ℝ} :
    b ≤ colGenAlpha A c K y h ↔ ∀ j, j ∉ K → b ≤ reducedCost A c y j := by
  rw [colGenAlpha_def, Finset.le_inf'_iff]
  exact forall_congr' fun j ↦ by rw [mem_colGenComplement_iff]

/-- Strict upper-bound characterization of `colGenAlpha`: `colGenAlpha A c K y h < b` if and only
if some `j ∉ K` satisfies `reducedCost A c y j < b`. -/
theorem colGenAlpha_lt_iff {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {y : I → ℝ}
    (h : (colGenComplement K).Nonempty) {b : ℝ} :
    colGenAlpha A c K y h < b ↔ ∃ j, j ∉ K ∧ reducedCost A c y j < b := by
  rw [colGenAlpha_def, Finset.inf'_lt_iff]
  exact exists_congr fun j ↦ by rw [mem_colGenComplement_iff]

/-- Attainment of `colGenAlpha`: when `colGenComplement K` is nonempty, some column `j ∉ K` attains
`reducedCost A c y j = colGenAlpha A c K y h`. -/
theorem exists_notMem_reducedCost_eq_colGenAlpha (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J)
    (y : I → ℝ) (h : (colGenComplement K).Nonempty) :
    ∃ j, j ∉ K ∧ reducedCost A c y j = colGenAlpha A c K y h := by
  rw [colGenAlpha_def]
  obtain ⟨j, hj, hEq⟩ := Finset.exists_mem_eq_inf' h (reducedCost A c y)
  exact ⟨j, mem_colGenComplement_iff.mp hj, hEq.symm⟩

/-- Candidate column set `K_gen` in Step 2c of Algorithm 1: all columns `j ∉ K` having minimum
reduced cost on `J \ K` and strictly negative reduced cost `reducedCost A c y j < 0`. -/
noncomputable def colGenCand (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) (y : I → ℝ) :
    Finset J :=
  @Finset.filter J
    (fun j ↦ j ∉ K ∧ (∀ k, k ∉ K → reducedCost A c y j ≤ reducedCost A c y k) ∧
      reducedCost A c y j < 0)
    (Classical.decPred _) Finset.univ

lemma colGenCand_def (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) (y : I → ℝ) :
    colGenCand A c K y =
      @Finset.filter J
        (fun j ↦ j ∉ K ∧ (∀ k, k ∉ K → reducedCost A c y j ≤ reducedCost A c y k) ∧
          reducedCost A c y j < 0)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_colGenCand_iff {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {y : I → ℝ} {j : J} :
    j ∈ colGenCand A c K y ↔
      j ∉ K ∧ (∀ k, k ∉ K → reducedCost A c y j ≤ reducedCost A c y k) ∧
        reducedCost A c y j < 0 := by
  simp only [colGenCand_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every candidate column in `colGenCand A c K y` lies outside `K`. -/
theorem notMem_of_mem_colGenCand {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {y : I → ℝ}
    {j : J} (hj : j ∈ colGenCand A c K y) : j ∉ K :=
  (mem_colGenCand_iff.mp hj).1

/-- Every candidate column in `colGenCand A c K y` has strictly negative reduced cost. -/
theorem reducedCost_lt_zero_of_mem_colGenCand {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} {j : J} (hj : j ∈ colGenCand A c K y) : reducedCost A c y j < 0 :=
  (mem_colGenCand_iff.mp hj).2.2

/-- The active column set `K` and candidate column set `colGenCand A c K y` are disjoint. -/
theorem disjoint_colGenCand (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) (y : I → ℝ) :
    Disjoint K (colGenCand A c K y) :=
  Finset.disjoint_right.mpr fun _ hj ↦ notMem_of_mem_colGenCand hj

/-- `colGenCand A c K y` is a subset of `colGenComplement K`. -/
theorem colGenCand_subset_colGenComplement (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J)
    (y : I → ℝ) : colGenCand A c K y ⊆ colGenComplement K :=
  fun _ hj ↦ mem_colGenComplement_iff.mpr (notMem_of_mem_colGenCand hj)

/-- When `K = Finset.univ`, `colGenCand A c Finset.univ y` is empty. -/
@[simp]
theorem colGenCand_univ (A : Matrix I J ℝ) (c : J → ℝ) (y : I → ℝ) :
    colGenCand A c Finset.univ y = ∅ := by
  ext j; simp

/-- Equivalence with Step 2c of Algorithm 1: when `colGenComplement K` is nonempty, `j` belongs to
`colGenCand A c K y` if and only if `j ∉ K`, `reducedCost A c y j = colGenAlpha A c K y h`, and
`reducedCost A c y j < 0`. -/
theorem mem_colGenCand_iff_eq_colGenAlpha {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} (h : (colGenComplement K).Nonempty) {j : J} :
    j ∈ colGenCand A c K y ↔
      j ∉ K ∧ reducedCost A c y j = colGenAlpha A c K y h ∧ reducedCost A c y j < 0 := by
  rw [mem_colGenCand_iff]
  refine and_congr_right fun hj ↦ and_congr_left fun _ ↦ ⟨fun hMin ↦ ?_, fun hEq k hk ↦ ?_⟩
  · exact le_antisymm ((le_colGenAlpha_iff h).mpr hMin) (colGenAlpha_le_of_notMem h hj)
  · rw [hEq]; exact colGenAlpha_le_of_notMem h hk

/-- Step 2c termination criterion: `colGenCand A c K y = ∅` if and only if every non-active column
`j ∉ K` has nonnegative reduced cost `0 ≤ reducedCost A c y j`. -/
theorem colGenCand_eq_empty_iff {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {y : I → ℝ} :
    colGenCand A c K y = ∅ ↔ ∀ j, j ∉ K → 0 ≤ reducedCost A c y j := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun hEmp j hj ↦ ?_, fun hNonneg j hjCand ↦ ?_⟩
  · by_contra hLt
    have hNeg : reducedCost A c y j < 0 := lt_of_not_ge hLt
    have hComp : (colGenComplement K).Nonempty := ⟨j, mem_colGenComplement_iff.mpr hj⟩
    obtain ⟨jStar, hjStar, hEq⟩ := exists_notMem_reducedCost_eq_colGenAlpha A c K y hComp
    have hStarNeg : reducedCost A c y jStar < 0 := by
      rw [hEq]
      exact (colGenAlpha_le_of_notMem hComp hj).trans_lt hNeg
    exact hEmp jStar ((mem_colGenCand_iff_eq_colGenAlpha hComp).mpr ⟨hjStar, hEq, hStarNeg⟩)
  · exact (not_lt_of_ge (hNonneg j (notMem_of_mem_colGenCand hjCand)))
      (reducedCost_lt_zero_of_mem_colGenCand hjCand)

/-- `colGenCand A c K y` is nonempty if and only if some column `j ∉ K` has strictly negative
reduced cost `reducedCost A c y j < 0`. -/
theorem colGenCand_nonempty_iff {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {y : I → ℝ} :
    (colGenCand A c K y).Nonempty ↔ ∃ j, j ∉ K ∧ reducedCost A c y j < 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, colGenCand_eq_empty_iff]
  push Not
  rfl

/-- When `colGenComplement K` is nonempty, `colGenCand A c K y = ∅` if and only if
`0 ≤ colGenAlpha A c K y h`. -/
theorem colGenCand_eq_empty_iff_nonneg_colGenAlpha {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} (h : (colGenComplement K).Nonempty) :
    colGenCand A c K y = ∅ ↔ 0 ≤ colGenAlpha A c K y h := by
  rw [colGenCand_eq_empty_iff, le_colGenAlpha_iff]

/-- Exact parenthetical termination equivalence in Step 2c of Algorithm 1:
`colGenCand A c K y = ∅` if and only if `K = Finset.univ` or `colGenComplement K` is nonempty with
`0 ≤ colGenAlpha A c K y h`. -/
theorem colGenCand_eq_empty_iff_colGenAlpha {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} :
    colGenCand A c K y = ∅ ↔
      K = Finset.univ ∨ ∃ h : (colGenComplement K).Nonempty, 0 ≤ colGenAlpha A c K y h := by
  by_cases hUniv : K = Finset.univ
  · subst hUniv
    simp
  · have hComp : (colGenComplement K).Nonempty := colGenComplement_nonempty_iff.mpr hUniv
    rw [colGenCand_eq_empty_iff_nonneg_colGenAlpha hComp]
    exact ⟨fun h0 ↦ Or.inr ⟨hComp, h0⟩,
      fun hOr ↦ hOr.elim (fun hEq ↦ False.elim (hUniv hEq)) fun ⟨_, h0⟩ ↦ h0⟩

end AlphaAndCand

end ReducedCostPricing

/-! ### Dual constraint reinforcement, column update, and RMP optimal value lowering -/

section UpdateAndLowering

section ColGenUpdate

variable {J : Type*} [Fintype J]

/-- Classical union `{j ∈ Finset.univ | j ∈ K ∨ j ∈ Kgen}` updating the active column set in
Step 2d of Algorithm 1 without requiring a `DecidableEq J` instance. -/
noncomputable def colGenUpdate (K Kgen : Finset J) : Finset J :=
  @Finset.filter J (fun j ↦ j ∈ K ∨ j ∈ Kgen) (Classical.decPred _) Finset.univ

lemma colGenUpdate_def (K Kgen : Finset J) :
    colGenUpdate K Kgen =
      @Finset.filter J (fun j ↦ j ∈ K ∨ j ∈ Kgen) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_colGenUpdate_iff {K Kgen : Finset J} {j : J} :
    j ∈ colGenUpdate K Kgen ↔ j ∈ K ∨ j ∈ Kgen := by
  simp [colGenUpdate_def]

/-- `K` is contained in `colGenUpdate K Kgen`. -/
theorem subset_colGenUpdate_left (K Kgen : Finset J) : K ⊆ colGenUpdate K Kgen :=
  fun _ hj ↦ mem_colGenUpdate_iff.mpr (Or.inl hj)

/-- `Kgen` is contained in `colGenUpdate K Kgen`. -/
theorem subset_colGenUpdate_right (K Kgen : Finset J) : Kgen ⊆ colGenUpdate K Kgen :=
  fun _ hj ↦ mem_colGenUpdate_iff.mpr (Or.inr hj)

/-- Updating `K` by the empty candidate set leaves `K` unchanged. -/
@[simp]
theorem colGenUpdate_empty_right (K : Finset J) : colGenUpdate K ∅ = K := by
  ext j; simp

/-- When `K` and `Kgen` are disjoint, `(colGenUpdate K Kgen).card = K.card + Kgen.card`. -/
theorem card_colGenUpdate_of_disjoint {K Kgen : Finset J} (hDisj : Disjoint K Kgen) :
    (colGenUpdate K Kgen).card = K.card + Kgen.card := by
  classical
  have hEq : colGenUpdate K Kgen = K ∪ Kgen := by ext j; simp
  rw [hEq, Finset.card_union_of_disjoint hDisj]

/-- When `K` and `Kgen` are disjoint and `Kgen` is nonempty, `colGenUpdate K Kgen` has strictly
larger cardinality than `K`. -/
theorem card_lt_card_colGenUpdate_of_disjoint_of_nonempty {K Kgen : Finset J}
    (hDisj : Disjoint K Kgen) (hNe : Kgen.Nonempty) :
    K.card < (colGenUpdate K Kgen).card := by
  rw [card_colGenUpdate_of_disjoint hDisj]
  have hPos : 0 < Kgen.card := Finset.card_pos.mpr hNe
  omega

end ColGenUpdate

section SubsetFeasible

variable {I J : Type*} [Finite J]

private lemma exists_isRMPPrimalFeasible_of_subset {A : Matrix I J ℝ} {K₁ K₂ : Finset J}
    (hSub : K₁ ⊆ K₂) (hFeas₁ : ∃ x₁, IsRMPPrimalFeasible A K₁ x₁) :
    ∃ x₂, IsRMPPrimalFeasible A K₂ x₂ := by
  let _ := Fintype.ofFinite J
  obtain ⟨x₁, hx₁⟩ := hFeas₁
  rw [isRMPPrimalFeasible_def, isPrimalFeasible_submatrixCols_iff] at hx₁
  have hExt : extendByZero K₂ (restrictVec K₂ (extendByZero K₁ x₁)) = extendByZero K₁ x₁ :=
    extendByZero_restrictVec_of_support fun j hj₂ ↦
      extendByZero_of_notMem x₁ fun hj₁ ↦ hj₂ (hSub hj₁)
  refine ⟨restrictVec K₂ (extendByZero K₁ x₁), ?_⟩
  rw [isRMPPrimalFeasible_def, isPrimalFeasible_submatrixCols_iff, hExt]
  exact hx₁

end SubsetFeasible

section Lowering

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Dual constraint reinforcement (set-union form): whenever `colGenCand A c K y` is nonempty,
adding `colGenCand A c K y` to `K` cuts off the dual vector `y` from `DRMP1` feasibility. -/
theorem not_isDRMP1Feasible_union_of_colGenCand_nonempty {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} {y : I → ℝ} (hNe : (colGenCand A c K y).Nonempty) :
    ¬ IsDRMP1Feasible A c (let _ := Classical.decEq J; K ∪ colGenCand A c K y) y := by
  obtain ⟨j, hj⟩ := hNe
  intro hyFeas
  have hjMem : j ∈ (let _ := Classical.decEq J; K ∪ colGenCand A c K y) := by
    let _ := Classical.decEq J
    exact Finset.mem_union_right K hj
  have hNonneg := isDRMP1Feasible_iff_reducedCost_nonneg.mp hyFeas j hjMem
  exact (not_lt_of_ge hNonneg) (reducedCost_lt_zero_of_mem_colGenCand hj)

/-- Dual constraint reinforcement (`colGenUpdate` form): whenever `colGenCand A c K y` is nonempty,
`y` is not `DRMP1`-feasible on `colGenUpdate K (colGenCand A c K y)`. -/
theorem not_isDRMP1Feasible_colGenUpdate_of_colGenCand_nonempty {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} {y : I → ℝ} (hNe : (colGenCand A c K y).Nonempty) :
    ¬ IsDRMP1Feasible A c (colGenUpdate K (colGenCand A c K y)) y := by
  obtain ⟨j, hj⟩ := hNe
  intro hyFeas
  have hNonneg := isDRMP1Feasible_iff_reducedCost_nonneg.mp hyFeas j
    (subset_colGenUpdate_right K (colGenCand A c K y) hj)
  exact (not_lt_of_ge hNonneg) (reducedCost_lt_zero_of_mem_colGenCand hj)

/-- Weak RMP LP optimal value lowering: when `IsRMPPrimalFeasible A K` is satisfiable and `0 ≤ c j`
for all `j`, updating `K` with `colGenCand A c K y` monotonically lowers (or preserves)
`rmpLPOptVal`. -/
theorem rmpLPOptVal_colGenUpdate_le {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} (y : I → ℝ)
    (hFeas : ∃ xK, IsRMPPrimalFeasible A K xK) (hc : ∀ j, 0 ≤ c j) :
    rmpLPOptVal A c (colGenUpdate K (colGenCand A c K y)) ≤ rmpLPOptVal A c K :=
  rmpLPOptVal_anti_cols (subset_colGenUpdate_left K (colGenCand A c K y)) hFeas
    (bddBelow_rmpLP_of_nonneg A fun j _ ↦ hc j)

/-- Strict RMP LP optimal value lowering: if `y` is `DRMP1`-optimal on `K`, `0 ≤ c j` for all `j`,
and no `DRMP1`-optimal dual vector on `K` remains `DRMP1`-feasible after adding
`colGenCand A c K y`, then `rmpLPOptVal` strictly decreases. -/
theorem rmpLPOptVal_colGenUpdate_lt_of_forall_isDRMP1Optimal {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} {y : I → ℝ} (hy : IsDRMP1Optimal A c K y) (hc : ∀ j, 0 ≤ c j)
    (hCut : ∀ y', IsDRMP1Optimal A c K y' →
      ¬ IsDRMP1Feasible A c (colGenUpdate K (colGenCand A c K y)) y') :
    rmpLPOptVal A c (colGenUpdate K (colGenCand A c K y)) < rmpLPOptVal A c K := by
  let K' := colGenUpdate K (colGenCand A c K y)
  have hSub : K ⊆ K' := subset_colGenUpdate_left K (colGenCand A c K y)
  have hFeasK : ∃ xK, IsRMPPrimalFeasible A K xK := hy.exists_isRMPPrimalFeasible
  have hFeasK' : ∃ xK', IsRMPPrimalFeasible A K' xK' :=
    exists_isRMPPrimalFeasible_of_subset hSub hFeasK
  have hLe : rmpLPOptVal A c K' ≤ rmpLPOptVal A c K := rmpLPOptVal_colGenUpdate_le y hFeasK hc
  obtain ⟨_, yStar, -, hyStar, -⟩ :=
    exists_isRMPPrimalOptimal_and_isDRMP1Optimal hFeasK' (fun j _ ↦ hc j)
  refine lt_of_le_of_ne hLe fun hEq ↦ ?_
  have hyStarK : IsDRMP1Feasible A c K yStar := hyStar.isDRMP1Feasible.anti_cols hSub
  have hyStarOptK : IsDRMP1Optimal A c K yStar := by
    rw [isDRMP1Optimal_iff]
    refine ⟨hyStarK, fun y'' hy'' ↦ ?_⟩
    calc ∑ i : I, y'' i
        ≤ ∑ i : I, y i := hy.sum_le hy''
      _ = rmpLPOptVal A c K := hy.sum_eq_rmpLPOptVal
      _ = rmpLPOptVal A c K' := hEq.symm
      _ = ∑ i : I, yStar i := hyStar.sum_eq_rmpLPOptVal.symm
  exact hCut yStar hyStarOptK hyStar.isDRMP1Feasible

/-- Strict RMP LP optimal value lowering under dual uniqueness: if `y` is the unique
`DRMP1`-optimal dual vector on `K`, `0 ≤ c j` for all `j`, and `colGenCand A c K y` is nonempty,
then `rmpLPOptVal` strictly decreases after Step 2d. -/
theorem rmpLPOptVal_colGenUpdate_lt_of_unique_isDRMP1Optimal {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} {y : I → ℝ} (hy : IsDRMP1Optimal A c K y) (hc : ∀ j, 0 ≤ c j)
    (hNe : (colGenCand A c K y).Nonempty)
    (hUnique : ∀ y', IsDRMP1Optimal A c K y' → y' = y) :
    rmpLPOptVal A c (colGenUpdate K (colGenCand A c K y)) < rmpLPOptVal A c K :=
  rmpLPOptVal_colGenUpdate_lt_of_forall_isDRMP1Optimal hy hc fun y' hy' ↦ by
    rw [hUnique y' hy']
    exact not_isDRMP1Feasible_colGenUpdate_of_colGenCand_nonempty hNe

end Lowering

end UpdateAndLowering

/-! ### Universal Algorithm 1 execution traces, LP exactness, Step 3, and canonical solver -/

section UnivOptVal

variable {I J : Type*} [Fintype J]

private lemma rmpLPOptVal_univ_eq_sInf_primalFeasible (A : Matrix I J ℝ) (c : J → ℝ) :
    rmpLPOptVal A c Finset.univ =
      sInf ((c ⬝ᵥ ·) '' {x : J → ℝ | LinearProgramming.IsPrimalFeasible A 1 x}) := by
  let U : Finset J := Finset.univ
  have hImg : ((restrictVec U c ⬝ᵥ ·) '' {xK : U → ℝ | IsRMPPrimalFeasible A U xK}) =
      ((c ⬝ᵥ ·) '' {x : J → ℝ | LinearProgramming.IsPrimalFeasible A 1 x}) := by
    ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨xK, hxK, rfl⟩
      change IsRMPPrimalFeasible A U xK at hxK
      rw [isRMPPrimalFeasible_def, isPrimalFeasible_submatrixCols_iff] at hxK
      exact ⟨extendByZero U xK, hxK, dotProduct_extendByZero c U xK⟩
    · rintro ⟨x, hx, rfl⟩
      have hExt : extendByZero U (restrictVec U x) = x :=
        extendByZero_restrictVec_of_support fun j hj ↦ False.elim (hj (Finset.mem_univ j))
      refine ⟨restrictVec U x, ?_, ?_⟩
      · change IsRMPPrimalFeasible A U (restrictVec U x)
        rw [isRMPPrimalFeasible_def, isPrimalFeasible_submatrixCols_iff, hExt]
        exact hx
      · change restrictVec U c ⬝ᵥ restrictVec U x = c ⬝ᵥ x
        rw [← dotProduct_extendByZero, hExt]
  rw [rmpLPOptVal_def]
  exact congrArg sInf hImg

end UnivOptVal

section TracesAndSolver

variable {I J : Type*} [Fintype I] [Fintype J]

/-- One non-terminal iteration (Steps 2a–2d) of Algorithm 1: there exists a `DRMP1`-optimal dual
solution `y` on `K` whose candidate set `colGenCand A c K y` is nonempty and updates `K` to
`K' = colGenUpdate K (colGenCand A c K y)`. -/
def IsColGenStep (A : Matrix I J ℝ) (c : J → ℝ) (K K' : Finset J) : Prop :=
  ∃ y : I → ℝ, IsDRMP1Optimal A c K y ∧ (colGenCand A c K y).Nonempty ∧
    K' = colGenUpdate K (colGenCand A c K y)

lemma isColGenStep_def (A : Matrix I J ℝ) (c : J → ℝ) (K K' : Finset J) :
    IsColGenStep A c K K' =
      (∃ y : I → ℝ, IsDRMP1Optimal A c K y ∧ (colGenCand A c K y).Nonempty ∧
        K' = colGenUpdate K (colGenCand A c K y)) := rfl

@[simp, grind =]
lemma isColGenStep_iff {A : Matrix I J ℝ} {c : J → ℝ} {K K' : Finset J} :
    IsColGenStep A c K K' ↔
      ∃ y : I → ℝ, IsDRMP1Optimal A c K y ∧ (colGenCand A c K y).Nonempty ∧
        K' = colGenUpdate K (colGenCand A c K y) := Iff.rfl

/-- Every step of Algorithm 1 enlarges the active column set (`K ⊆ K'`). -/
theorem IsColGenStep.subset {A : Matrix I J ℝ} {c : J → ℝ} {K K' : Finset J}
    (h : IsColGenStep A c K K') : K ⊆ K' := by
  obtain ⟨y, -, -, rfl⟩ := h
  exact subset_colGenUpdate_left K (colGenCand A c K y)

/-- Every step of Algorithm 1 strictly increases the cardinality of the active column set
(`K.card < K'.card`). -/
theorem IsColGenStep.card_lt {A : Matrix I J ℝ} {c : J → ℝ} {K K' : Finset J}
    (h : IsColGenStep A c K K') : K.card < K'.card := by
  obtain ⟨y, -, hNe, rfl⟩ := h
  exact card_lt_card_colGenUpdate_of_disjoint_of_nonempty (disjoint_colGenCand A c K y) hNe

/-- When `0 ≤ c j` for all `j`, every step of Algorithm 1 monotonically lowers (or preserves)
`rmpLPOptVal`. -/
theorem IsColGenStep.rmpLPOptVal_le {A : Matrix I J ℝ} {c : J → ℝ} {K K' : Finset J}
    (h : IsColGenStep A c K K') (hc : ∀ j, 0 ≤ c j) :
    rmpLPOptVal A c K' ≤ rmpLPOptVal A c K := by
  obtain ⟨y, hy, -, rfl⟩ := h
  exact rmpLPOptVal_colGenUpdate_le y hy.exists_isRMPPrimalFeasible hc

/-- Step 2c termination predicate of Algorithm 1: there exists a `DRMP1`-optimal dual solution `y`
on `K` with `colGenCand A c K y = ∅`. -/
def IsColGenTerminal (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) : Prop :=
  ∃ y : I → ℝ, IsDRMP1Optimal A c K y ∧ colGenCand A c K y = ∅

lemma isColGenTerminal_def (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) :
    IsColGenTerminal A c K = (∃ y : I → ℝ, IsDRMP1Optimal A c K y ∧ colGenCand A c K y = ∅) :=
  rfl

@[simp, grind =]
lemma isColGenTerminal_iff {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} :
    IsColGenTerminal A c K ↔ ∃ y : I → ℝ, IsDRMP1Optimal A c K y ∧ colGenCand A c K y = ∅ :=
  Iff.rfl

/-- If `y` is `DRMP1`-feasible on `K` and `colGenCand A c K y = ∅`, then `y` is dual feasible for
the full LP relaxation across all columns `J`. -/
theorem isDualFeasible_of_isDRMP1Feasible_of_colGenCand_eq_empty {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} {y : I → ℝ} (hy : IsDRMP1Feasible A c K y) (hEmp : colGenCand A c K y = ∅) :
    LinearProgramming.IsDualFeasible A c y := by
  rw [LinearProgramming.isDualFeasible_iff_dualSlack_nonneg]
  intro j
  rw [← reducedCost_def]
  by_cases hj : j ∈ K
  · exact isDRMP1Feasible_iff_reducedCost_nonneg.mp hy j hj
  · exact colGenCand_eq_empty_iff.mp hEmp j hj

/-- Global dual LP optimality at Column Generation termination: if `y` is `DRMP1`-optimal on `K`
and `colGenCand A c K y = ∅`, then `y` is globally dual optimal (`LinearProgramming.IsDualOptimal
A 1 c y`) over the entire column set `J`. -/
theorem isDualOptimal_of_isDRMP1Optimal_of_colGenCand_eq_empty {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} {y : I → ℝ} (hy : IsDRMP1Optimal A c K y) (hEmp : colGenCand A c K y = ∅) :
    LinearProgramming.IsDualOptimal A 1 c y := by
  have hyFull : LinearProgramming.IsDualFeasible A c y :=
    isDualFeasible_of_isDRMP1Feasible_of_colGenCand_eq_empty hy.isDRMP1Feasible hEmp
  obtain ⟨xK, hxK, hEq⟩ := hy.exists_isRMPPrimalOptimal
  have hxKFeas : IsRMPPrimalFeasible A K xK := (isRMPPrimalOptimal_iff.mp hxK).1
  rw [isRMPPrimalFeasible_def, isPrimalFeasible_submatrixCols_iff] at hxKFeas
  refine LinearProgramming.isDualOptimal_iff_exists_isPrimalFeasible_eq.mpr ⟨hyFull,
    extendByZero K xK, hxKFeas, ?_⟩
  rw [dotProduct_extendByZero, hEq]

/-- Every terminal column set `K` admits a `DRMP1`-optimal dual vector that is globally dual optimal
on all of `J`. -/
theorem IsColGenTerminal.exists_isDualOptimal {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    (hTerm : IsColGenTerminal A c K) :
    ∃ y : I → ℝ, IsDRMP1Optimal A c K y ∧ colGenCand A c K y = ∅ ∧
      LinearProgramming.IsDualOptimal A 1 c y := by
  obtain ⟨y, hy, hEmp⟩ := hTerm
  exact ⟨y, hy, hEmp, isDualOptimal_of_isDRMP1Optimal_of_colGenCand_eq_empty hy hEmp⟩

/-- Global primal LP optimality at Column Generation termination: when `IsColGenTerminal A c K`
holds, zero-extending any optimal solution `xK` of the restricted LP on `K` yields a globally
optimal solution `LinearProgramming.IsPrimalOptimal A 1 c (extendByZero K xK)` of the full LP
relaxation. -/
theorem IsColGenTerminal.isPrimalOptimal_extendByZero {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} (hTerm : IsColGenTerminal A c K) {xK : K → ℝ}
    (hxK : IsRMPPrimalOptimal A c K xK) :
    LinearProgramming.IsPrimalOptimal A 1 c (extendByZero K xK) := by
  obtain ⟨y, hy, -, hyGlobal⟩ := hTerm.exists_isDualOptimal
  have hxKFeas : IsRMPPrimalFeasible A K xK := (isRMPPrimalOptimal_iff.mp hxK).1
  rw [isRMPPrimalFeasible_def, isPrimalFeasible_submatrixCols_iff] at hxKFeas
  refine LinearProgramming.isPrimalOptimal_iff_exists_isDualFeasible_eq.mpr
    ⟨hxKFeas, y, hyGlobal.isDualFeasible, ?_⟩
  rw [dotProduct_extendByZero, hxK.dotProduct_eq_rmpLPOptVal, hy.one_dotProduct_eq_rmpLPOptVal]

/-- At a terminal column set `K`, `rmpLPOptVal A c K` equals the global LP relaxation infimum
`sInf ((c ⬝ᵥ ·) '' {x | LinearProgramming.IsPrimalFeasible A 1 x})`. -/
theorem IsColGenTerminal.rmpLPOptVal_eq_sInf {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    (hTerm : IsColGenTerminal A c K) :
    rmpLPOptVal A c K =
      sInf ((c ⬝ᵥ ·) '' {x : J → ℝ | LinearProgramming.IsPrimalFeasible A 1 x}) := by
  obtain ⟨y, hy, -, -⟩ := hTerm.exists_isDualOptimal
  obtain ⟨xK, hxK, -⟩ := hy.exists_isRMPPrimalOptimal
  have hxOpt : LinearProgramming.IsPrimalOptimal A 1 c (extendByZero K xK) :=
    hTerm.isPrimalOptimal_extendByZero hxK
  have hLeast : IsLeast ((c ⬝ᵥ ·) '' {x : J → ℝ | LinearProgramming.IsPrimalFeasible A 1 x})
      (c ⬝ᵥ extendByZero K xK) :=
    ⟨⟨extendByZero K xK, hxOpt.isPrimalFeasible, rfl⟩,
      by rintro _ ⟨x', hx', rfl⟩; exact hxOpt.le_dotProduct hx'⟩
  rw [hLeast.csInf_eq, dotProduct_extendByZero, hxK.dotProduct_eq_rmpLPOptVal]

/-- At a terminal column set `K`, `rmpLPOptVal A c K` coincides with `rmpLPOptVal A c Finset.univ`.
-/
theorem IsColGenTerminal.rmpLPOptVal_eq_univ {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    (hTerm : IsColGenTerminal A c K) :
    rmpLPOptVal A c K = rmpLPOptVal A c Finset.univ := by
  rw [hTerm.rmpLPOptVal_eq_sInf, rmpLPOptVal_univ_eq_sInf_primalFeasible]

/-- Complete finite execution trace of Algorithm 1 of length `T` starting at
`seq 0 = binarySupport z`, stepping via `IsColGenStep` for `t < T`, and terminating at `seq T` via
`IsColGenTerminal`. -/
def IsColGenTrace (A : Matrix I J ℝ) (c z : J → ℝ) (T : ℕ) (seq : ℕ → Finset J) : Prop :=
  seq 0 = binarySupport z ∧
    (∀ t < T, IsColGenStep A c (seq t) (seq (t + 1))) ∧
    IsColGenTerminal A c (seq T)

lemma isColGenTrace_def (A : Matrix I J ℝ) (c z : J → ℝ) (T : ℕ) (seq : ℕ → Finset J) :
    IsColGenTrace A c z T seq =
      (seq 0 = binarySupport z ∧
        (∀ t < T, IsColGenStep A c (seq t) (seq (t + 1))) ∧
        IsColGenTerminal A c (seq T)) := rfl

@[simp, grind =]
lemma isColGenTrace_iff {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ} {seq : ℕ → Finset J} :
    IsColGenTrace A c z T seq ↔
      seq 0 = binarySupport z ∧
        (∀ t < T, IsColGenStep A c (seq t) (seq (t + 1))) ∧
        IsColGenTerminal A c (seq T) := Iff.rfl

/-- Initial column set `seq 0 = binarySupport z` of an execution trace. -/
theorem IsColGenTrace.init_eq {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ} {seq : ℕ → Finset J}
    (hTr : IsColGenTrace A c z T seq) : seq 0 = binarySupport z := hTr.1

/-- Valid transition step `IsColGenStep A c (seq t) (seq (t + 1))` for `t < T`. -/
theorem IsColGenTrace.step {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ} {seq : ℕ → Finset J}
    (hTr : IsColGenTrace A c z T seq) {t : ℕ} (ht : t < T) :
    IsColGenStep A c (seq t) (seq (t + 1)) := hTr.2.1 t ht

/-- Termination certificate `IsColGenTerminal A c (seq T)` at the final iterate `T`. -/
theorem IsColGenTrace.terminal {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ} {seq : ℕ → Finset J}
    (hTr : IsColGenTrace A c z T seq) : IsColGenTerminal A c (seq T) := hTr.2.2

/-- Active column sets grow monotonically along any valid `IsColGenTrace` for `t₁ ≤ t₂ ≤ T`. -/
theorem IsColGenTrace.subset_of_le {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (hTr : IsColGenTrace A c z T seq) {t₁ t₂ : ℕ}
    (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ T) : seq t₁ ⊆ seq t₂ := by
  induction h₁₂ with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
    exact (ih (Nat.le_of_succ_le h₂)).trans (hTr.step (Nat.lt_of_succ_le h₂)).subset

/-- Every iterate `seq t` (`t ≤ T`) of a valid `IsColGenTrace` contains `binarySupport z`. -/
theorem IsColGenTrace.binarySupport_subset {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (hTr : IsColGenTrace A c z T seq) {t : ℕ} (ht : t ≤ T) :
    binarySupport z ⊆ seq t := by
  rw [← hTr.init_eq]
  exact hTr.subset_of_le (Nat.zero_le t) ht

/-- Strict cardinality growth `(seq t).card < (seq (t + 1)).card` at every step `t < T` of a valid
`IsColGenTrace`. -/
theorem IsColGenTrace.card_lt_succ {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (hTr : IsColGenTrace A c z T seq) {t : ℕ} (ht : t < T) :
    (seq t).card < (seq (t + 1)).card :=
  (hTr.step ht).card_lt

/-- At step `t ≤ T` of a valid `IsColGenTrace`, `(binarySupport z).card + t ≤ (seq t).card`. -/
theorem IsColGenTrace.card_add_le {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (hTr : IsColGenTrace A c z T seq) {t : ℕ} (ht : t ≤ T) :
    (binarySupport z).card + t ≤ (seq t).card := by
  induction t with
  | zero => simp [hTr.init_eq]
  | succ t ih =>
    have hPrev := ih (Nat.le_of_succ_le ht)
    have hLt := hTr.card_lt_succ (Nat.lt_of_succ_le ht)
    omega

/-- Finite iteration bound for Algorithm 1: every valid execution trace terminates in at most
`Fintype.card J - (binarySupport z).card` iterations. -/
theorem IsColGenTrace.iter_bound {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (hTr : IsColGenTrace A c z T seq) :
    T ≤ Fintype.card J - (binarySupport z).card := by
  have hAdd : (binarySupport z).card + T ≤ (seq T).card := hTr.card_add_le le_rfl
  have hUniv : (seq T).card ≤ Fintype.card J := Finset.card_le_univ (seq T)
  omega

/-- When `0 ≤ c j` for all `j`, `rmpLPOptVal A c (seq t)` is antitone in `t ≤ T` along any valid
`IsColGenTrace`. -/
theorem IsColGenTrace.rmpLPOptVal_anti {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (hTr : IsColGenTrace A c z T seq) (hc : ∀ j, 0 ≤ c j)
    {t₁ t₂ : ℕ} (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ T) :
    rmpLPOptVal A c (seq t₂) ≤ rmpLPOptVal A c (seq t₁) := by
  induction h₁₂ with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact ((hTr.step (Nat.lt_of_succ_le h₂)).rmpLPOptVal_le hc).trans (ih (Nat.le_of_succ_le h₂))

/-- Along any valid `IsColGenTrace`, any terminal dual certificate `y` on `seq T` is globally dual
optimal on all of `J`. -/
theorem IsColGenTrace.isDualOptimal_of_isDRMP1Optimal {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (_hTr : IsColGenTrace A c z T seq) {y : I → ℝ}
    (hy : IsDRMP1Optimal A c (seq T) y) (hEmp : colGenCand A c (seq T) y = ∅) :
    LinearProgramming.IsDualOptimal A 1 c y :=
  isDualOptimal_of_isDRMP1Optimal_of_colGenCand_eq_empty hy hEmp

/-- Along any valid `IsColGenTrace`, zero-extending any optimal RMP LP solution `xK` on `seq T`
yields a globally primal optimal solution of the full LP relaxation. -/
theorem IsColGenTrace.isPrimalOptimal_extendByZero {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (hTr : IsColGenTrace A c z T seq) {xK : seq T → ℝ}
    (hxK : IsRMPPrimalOptimal A c (seq T) xK) :
    LinearProgramming.IsPrimalOptimal A 1 c (extendByZero (seq T) xK) :=
  hTr.terminal.isPrimalOptimal_extendByZero hxK

/-- Along any valid `IsColGenTrace`, the final RMP LP value `rmpLPOptVal A c (seq T)` equals the
full-column LP value `rmpLPOptVal A c Finset.univ`. -/
theorem IsColGenTrace.rmpLPOptVal_eq_univ {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (hTr : IsColGenTrace A c z T seq) :
    rmpLPOptVal A c (seq T) = rmpLPOptVal A c Finset.univ :=
  hTr.terminal.rmpLPOptVal_eq_univ

/-- Along any valid `IsColGenTrace`, `rmpLPOptVal A c (seq T)` equals the infimal objective value
of the full LP relaxation. -/
theorem IsColGenTrace.rmpLPOptVal_eq_sInf {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (hTr : IsColGenTrace A c z T seq) :
    rmpLPOptVal A c (seq T) =
      sInf ((c ⬝ᵥ ·) '' {x : J → ℝ | LinearProgramming.IsPrimalFeasible A 1 x}) :=
  hTr.terminal.rmpLPOptVal_eq_sInf

/-- Step 3 attainment for Algorithm 1: for any valid `IsColGenTrace` initialized from a feasible
0-1 Set Partitioning solution `z`, the restricted 0-1 integer program on `seq T` admits an optimal
solution `xK`. -/
theorem IsColGenTrace.exists_isRestrictedSPPOptimal {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (hTr : IsColGenTrace A c z T seq) (hz : IsSPPFeasible A z) :
    ∃ xK : seq T → ℝ, IsRestrictedSPPOptimal A c (seq T) xK := by
  obtain ⟨_, xK, hxK, -, -⟩ :=
    exists_isRestrictedSPPOptimal_of_binarySupport_subset c hz (hTr.binarySupport_subset le_rfl)
  exact ⟨xK, hxK⟩

/-- Step 3 global feasibility transfer: for every optimal solution `xK` of the restricted 0-1
problem on `seq T`, `extendByZero (seq T) xK` is feasible for the full 0-1 Set Partitioning Problem
with objective `c ⬝ᵥ extendByZero (seq T) xK = restrictedSPPOptVal A c (seq T)`. -/
theorem IsColGenTrace.isSPPFeasible_extendByZero {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (_hTr : IsColGenTrace A c z T seq) {xK : seq T → ℝ}
    (hxK : IsRestrictedSPPOptimal A c (seq T) xK) :
    IsSPPFeasible A (extendByZero (seq T) xK) ∧
      c ⬝ᵥ extendByZero (seq T) xK = restrictedSPPOptVal A c (seq T) := by
  rw [isRestrictedSPPOptimal_def] at hxK
  refine ⟨isSPPFeasible_submatrixCols_iff.mp hxK.isSPPFeasible, ?_⟩
  rw [dotProduct_extendByZero, hxK.dotProduct_eq_sppOptVal, restrictedSPPOptVal_def]

/-- Lower-bound inequality `rmpLPOptVal A c Finset.univ ≤ sppOptVal A c` when `z` is SPP-feasible
and `0 ≤ c j` for all `j`. -/
theorem IsColGenTrace.rmpLPOptVal_univ_le_sppOptVal {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (_hTr : IsColGenTrace A c z T seq) (hz : IsSPPFeasible A z)
    (hc : ∀ j, 0 ≤ c j) :
    rmpLPOptVal A c Finset.univ ≤ sppOptVal A c := by
  rw [← restrictedSPPOptVal_univ]
  exact rmpLPOptVal_le_restrictedSPPOptVal
    (exists_isRestrictedSPPFeasible_of_binarySupport_subset hz (Finset.subset_univ _))
    (bddBelow_rmpLP_of_nonneg A fun j _ ↦ hc j)

/-- Sandwich inequality `sppOptVal A c ≤ restrictedSPPOptVal A c (seq T)` along any valid
`IsColGenTrace` initialized from a feasible 0-1 Set Partitioning solution `z`. -/
theorem IsColGenTrace.sppOptVal_le_restrictedSPPOptVal {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (hTr : IsColGenTrace A c z T seq) (hz : IsSPPFeasible A z) :
    sppOptVal A c ≤ restrictedSPPOptVal A c (seq T) :=
  Papers.arxiv_2503_16652.sppOptVal_le_restrictedSPPOptVal
    (exists_isRestrictedSPPFeasible_of_binarySupport_subset hz (hTr.binarySupport_subset le_rfl))

/-- Sandwich upper bound `restrictedSPPOptVal A c (seq T) ≤ c ⬝ᵥ z`: Step 3 on `seq T` is never
worse than the initial feasible solution `z`. -/
theorem IsColGenTrace.restrictedSPPOptVal_le_init {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (hTr : IsColGenTrace A c z T seq) (hz : IsSPPFeasible A z) :
    restrictedSPPOptVal A c (seq T) ≤ c ⬝ᵥ z := by
  obtain ⟨_, xK, -, hVal, hLe⟩ :=
    exists_isRestrictedSPPOptimal_of_binarySupport_subset c hz (hTr.binarySupport_subset le_rfl)
  rwa [hVal] at hLe

/-- Zero-integrality-gap exactness certificate: if `restrictedSPPOptVal A c (seq T) ≤ rmpLPOptVal
A c (seq T)` (in particular when equality holds) and `0 ≤ c j` for all `j`, then every restricted
0-1 optimal solution `xK` on `seq T` extends via `extendByZero (seq T) xK` to a globally optimal
0-1 Set Partitioning solution. -/
theorem IsColGenTrace.isSPPOptimal_extendByZero_of_eq_rmpLPOptVal {A : Matrix I J ℝ}
    {c z : J → ℝ} {T : ℕ} {seq : ℕ → Finset J} (hTr : IsColGenTrace A c z T seq)
    (hz : IsSPPFeasible A z) (hc : ∀ j, 0 ≤ c j)
    (hGap : restrictedSPPOptVal A c (seq T) ≤ rmpLPOptVal A c (seq T))
    {xK : seq T → ℝ} (hxK : IsRestrictedSPPOptimal A c (seq T) xK) :
    IsSPPOptimal A c (extendByZero (seq T) xK) := by
  obtain ⟨hFeas, hVal⟩ := hTr.isSPPFeasible_extendByZero hxK
  rw [isSPPOptimal_iff]
  refine ⟨hFeas, fun x' hx' ↦ ?_⟩
  calc c ⬝ᵥ extendByZero (seq T) xK
      = restrictedSPPOptVal A c (seq T) := hVal
    _ ≤ rmpLPOptVal A c (seq T) := hGap
    _ = rmpLPOptVal A c Finset.univ := hTr.rmpLPOptVal_eq_univ
    _ ≤ sppOptVal A c := hTr.rmpLPOptVal_univ_le_sppOptVal hz hc
    _ ≤ c ⬝ᵥ x' := sppOptVal_le_of_isSPPFeasible hx'

private lemma sub_card_colGenUpdate_lt {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {y : I → ℝ}
    (hNe : (colGenCand A c K y).Nonempty) :
    Fintype.card J - (colGenUpdate K (colGenCand A c K y)).card < Fintype.card J - K.card := by
  have hLt : K.card < (colGenUpdate K (colGenCand A c K y)).card :=
    card_lt_card_colGenUpdate_of_disjoint_of_nonempty (disjoint_colGenCand A c K y) hNe
  have hLe : (colGenUpdate K (colGenCand A c K y)).card ≤ Fintype.card J :=
    Finset.card_le_univ _
  omega

/-- Well-founded recursive Column Generation loop starting from an active column set `K`, returning
`(K_fin, T, seq)` consisting of the final column set, iteration count, and active-set sequence. -/
noncomputable def colGenLoop (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) :
    Finset J × ℕ × (ℕ → Finset J) :=
  @dite _ (∃ y : I → ℝ, IsDRMP1Optimal A c K y) (Classical.propDecidable _)
    (fun hOpt ↦
      if (colGenCand A c K (Classical.choose hOpt)).Nonempty then
        let res := colGenLoop A c (colGenUpdate K (colGenCand A c K (Classical.choose hOpt)))
        (res.1, res.2.1 + 1, fun n ↦ match n with | 0 => K | t + 1 => res.2.2 t)
      else
        (K, 0, fun _ ↦ K))
    (fun _ ↦ (K, 0, fun _ ↦ K))
termination_by Fintype.card J - K.card
decreasing_by
  apply sub_card_colGenUpdate_lt
  assumption

lemma colGenLoop_def (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) :
    colGenLoop A c K =
      @dite _ (∃ y : I → ℝ, IsDRMP1Optimal A c K y) (Classical.propDecidable _)
        (fun hOpt ↦
          if (colGenCand A c K (Classical.choose hOpt)).Nonempty then
            let res := colGenLoop A c (colGenUpdate K (colGenCand A c K (Classical.choose hOpt)))
            (res.1, res.2.1 + 1, fun n ↦ match n with | 0 => K | t + 1 => res.2.2 t)
          else
            (K, 0, fun _ ↦ K))
        (fun _ ↦ (K, 0, fun _ ↦ K)) := by
  rw [colGenLoop]

private lemma colGenLoop_spec {A : Matrix I J ℝ} {c z : J → ℝ} (hz : IsSPPFeasible A z)
    (hc : ∀ j, 0 ≤ c j) :
    ∀ {m : ℕ} {K : Finset J}, Fintype.card J - K.card = m → binarySupport z ⊆ K →
      (colGenLoop A c K).2.2 0 = K ∧
        (∀ t < (colGenLoop A c K).2.1,
          IsColGenStep A c ((colGenLoop A c K).2.2 t) ((colGenLoop A c K).2.2 (t + 1))) ∧
        IsColGenTerminal A c ((colGenLoop A c K).2.2 (colGenLoop A c K).2.1) ∧
        (colGenLoop A c K).2.2 (colGenLoop A c K).2.1 = (colGenLoop A c K).1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro K hm hSub
    obtain ⟨y₀, hy₀, -⟩ := exists_isDRMP1Optimal_of_binarySupport_subset hz hc hSub
    have hOpt : ∃ y : I → ℝ, IsDRMP1Optimal A c K y := ⟨y₀, hy₀⟩
    let y := Classical.choose hOpt
    have hy : IsDRMP1Optimal A c K y := Classical.choose_spec hOpt
    have hStep1 : colGenLoop A c K =
        if (colGenCand A c K y).Nonempty then
          let res := colGenLoop A c (colGenUpdate K (colGenCand A c K y))
          (res.1, res.2.1 + 1, fun n ↦ match n with | 0 => K | t + 1 => res.2.2 t)
        else
          (K, 0, fun _ ↦ K) := by
      rw [colGenLoop_def]
      simp only [hOpt, ↓reduceDIte, y]
    by_cases hNe : (colGenCand A c K y).Nonempty
    · let K' := colGenUpdate K (colGenCand A c K y)
      have hLoop : colGenLoop A c K =
          ((colGenLoop A c K').1, (colGenLoop A c K').2.1 + 1,
            fun n ↦ match n with | 0 => K | t + 1 => (colGenLoop A c K').2.2 t) := by
        rw [hStep1]
        simp only [hNe, ↓reduceIte, K']
      have hDec : Fintype.card J - K'.card < m := by
        rw [← hm]; exact sub_card_colGenUpdate_lt hNe
      have hSub' : binarySupport z ⊆ K' := hSub.trans (subset_colGenUpdate_left K _)
      obtain ⟨h0, hSteps, hTerm, hFin⟩ := ih (Fintype.card J - K'.card) hDec rfl hSub'
      rw [hLoop]
      refine ⟨rfl, ?_, hTerm, hFin⟩
      intro t ht
      cases t with
      | zero =>
        change IsColGenStep A c K ((colGenLoop A c K').2.2 0)
        rw [h0]
        exact ⟨y, hy, hNe, rfl⟩
      | succ t =>
        exact hSteps t (Nat.lt_of_succ_lt_succ ht)
    · have hLoop : colGenLoop A c K = (K, 0, fun _ ↦ K) := by
        rw [hStep1]
        simp only [hNe, ↓reduceIte]
      have hEmp : colGenCand A c K y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNe
      rw [hLoop]
      exact ⟨rfl, fun _ ht ↦ False.elim (Nat.not_lt_zero _ ht), ⟨y, hy, hEmp⟩, rfl⟩

/-- Final active column set `K` produced by the canonical execution of Algorithm 1 starting from
`binarySupport z`. -/
noncomputable def colGenFinalCols (A : Matrix I J ℝ) (c z : J → ℝ) : Finset J :=
  (colGenLoop A c (binarySupport z)).1

lemma colGenFinalCols_def (A : Matrix I J ℝ) (c z : J → ℝ) :
    colGenFinalCols A c z = (colGenLoop A c (binarySupport z)).1 := rfl

/-- Total number of column-generation iterations executed by `colGenLoop` starting from
`binarySupport z`. -/
noncomputable def colGenIterCount (A : Matrix I J ℝ) (c z : J → ℝ) : ℕ :=
  (colGenLoop A c (binarySupport z)).2.1

lemma colGenIterCount_def (A : Matrix I J ℝ) (c z : J → ℝ) :
    colGenIterCount A c z = (colGenLoop A c (binarySupport z)).2.1 := rfl

/-- Canonical sequence of active column sets generated by `colGenLoop` starting from
`binarySupport z`. -/
noncomputable def colGenTraceSeq (A : Matrix I J ℝ) (c z : J → ℝ) : ℕ → Finset J :=
  (colGenLoop A c (binarySupport z)).2.2

lemma colGenTraceSeq_def (A : Matrix I J ℝ) (c z : J → ℝ) :
    colGenTraceSeq A c z = (colGenLoop A c (binarySupport z)).2.2 := rfl

/-- When `z` is SPP-feasible and `0 ≤ c j` for all `j`, `colGenTraceSeq A c z` forms a valid
`IsColGenTrace` of length `colGenIterCount A c z`. -/
theorem isColGenTrace_colGenTraceSeq {A : Matrix I J ℝ} {c z : J → ℝ} (hz : IsSPPFeasible A z)
    (hc : ∀ j, 0 ≤ c j) :
    IsColGenTrace A c z (colGenIterCount A c z) (colGenTraceSeq A c z) := by
  obtain ⟨h0, hSteps, hTerm, -⟩ := colGenLoop_spec hz hc rfl (Finset.Subset.refl _)
  exact ⟨h0, hSteps, hTerm⟩

/-- At `colGenIterCount A c z`, `colGenTraceSeq A c z` equals `colGenFinalCols A c z`. -/
theorem colGenTraceSeq_colGenIterCount {A : Matrix I J ℝ} {c z : J → ℝ} (hz : IsSPPFeasible A z)
    (hc : ∀ j, 0 ≤ c j) :
    colGenTraceSeq A c z (colGenIterCount A c z) = colGenFinalCols A c z :=
  (colGenLoop_spec hz hc rfl (Finset.Subset.refl _)).2.2.2

/-- Existence of a valid `IsColGenTrace` whenever `z` is SPP-feasible and `0 ≤ c j` for all `j`. -/
theorem exists_isColGenTrace {A : Matrix I J ℝ} {c z : J → ℝ} (hz : IsSPPFeasible A z)
    (hc : ∀ j, 0 ≤ c j) :
    ∃ (T : ℕ) (seq : ℕ → Finset J),
      IsColGenTrace A c z T seq ∧ T = colGenIterCount A c z ∧ seq T = colGenFinalCols A c z :=
  ⟨colGenIterCount A c z, colGenTraceSeq A c z, isColGenTrace_colGenTraceSeq hz hc, rfl,
    colGenTraceSeq_colGenIterCount hz hc⟩

/-- Canonical iteration bound: `colGenIterCount A c z ≤ Fintype.card J - (binarySupport z).card`
whenever `z` is SPP-feasible and `0 ≤ c j` for all `j`. -/
theorem colGenIterCount_le {A : Matrix I J ℝ} {c z : J → ℝ} (hz : IsSPPFeasible A z)
    (hc : ∀ j, 0 ≤ c j) :
    colGenIterCount A c z ≤ Fintype.card J - (binarySupport z).card :=
  (isColGenTrace_colGenTraceSeq hz hc).iter_bound

/-- `colGenFinalCols A c z` contains `binarySupport z` whenever `z` is SPP-feasible and
`0 ≤ c j` for all `j`. -/
theorem binarySupport_subset_colGenFinalCols {A : Matrix I J ℝ} {c z : J → ℝ}
    (hz : IsSPPFeasible A z) (hc : ∀ j, 0 ≤ c j) :
    binarySupport z ⊆ colGenFinalCols A c z := by
  rw [← colGenTraceSeq_colGenIterCount hz hc]
  exact (isColGenTrace_colGenTraceSeq hz hc).binarySupport_subset le_rfl

/-- `colGenFinalCols A c z` satisfies `IsColGenTerminal A c` whenever `z` is SPP-feasible and
`0 ≤ c j` for all `j`. -/
theorem isColGenTerminal_colGenFinalCols {A : Matrix I J ℝ} {c z : J → ℝ}
    (hz : IsSPPFeasible A z) (hc : ∀ j, 0 ≤ c j) :
    IsColGenTerminal A c (colGenFinalCols A c z) := by
  rw [← colGenTraceSeq_colGenIterCount hz hc]
  exact (isColGenTrace_colGenTraceSeq hz hc).terminal

/-- At `colGenFinalCols A c z`, the RMP LP optimal value matches the full-column LP optimal value
`rmpLPOptVal A c Finset.univ`. -/
theorem rmpLPOptVal_colGenFinalCols_eq_univ {A : Matrix I J ℝ} {c z : J → ℝ}
    (hz : IsSPPFeasible A z) (hc : ∀ j, 0 ≤ c j) :
    rmpLPOptVal A c (colGenFinalCols A c z) = rmpLPOptVal A c Finset.univ :=
  (isColGenTerminal_colGenFinalCols hz hc).rmpLPOptVal_eq_univ

/-- Canonical output vector of Algorithm 1, zero-extending an optimal
solution of the Step 3 restricted 0-1 Set Partitioning Problem on `colGenFinalCols A c z` (with
fallback `z` outside the feasible domain). -/
noncomputable def colGenSolve (A : Matrix I J ℝ) (c z : J → ℝ) : J → ℝ :=
  @dite _ (∃ xK : colGenFinalCols A c z → ℝ,
      IsRestrictedSPPOptimal A c (colGenFinalCols A c z) xK) (Classical.propDecidable _)
    (fun hOpt ↦ extendByZero (colGenFinalCols A c z) (Classical.choose hOpt))
    (fun _ ↦ z)

lemma colGenSolve_def (A : Matrix I J ℝ) (c z : J → ℝ) :
    colGenSolve A c z =
      @dite _ (∃ xK : colGenFinalCols A c z → ℝ,
          IsRestrictedSPPOptimal A c (colGenFinalCols A c z) xK) (Classical.propDecidable _)
        (fun hOpt ↦ extendByZero (colGenFinalCols A c z) (Classical.choose hOpt))
        (fun _ ↦ z) := rfl

private lemma exists_restrictedOpt_colGenFinalCols {A : Matrix I J ℝ} {c z : J → ℝ}
    (hz : IsSPPFeasible A z) (hc : ∀ j, 0 ≤ c j) :
    ∃ xK : colGenFinalCols A c z → ℝ,
      IsRestrictedSPPOptimal A c (colGenFinalCols A c z) xK := by
  rw [← colGenTraceSeq_colGenIterCount hz hc]
  exact (isColGenTrace_colGenTraceSeq hz hc).exists_isRestrictedSPPOptimal hz

/-- When `z` is SPP-feasible and `0 ≤ c j` for all `j`, `colGenSolve A c z` vanishes outside
`colGenFinalCols A c z`. -/
theorem colGenSolve_eq_zero_of_notMem {A : Matrix I J ℝ} {c z : J → ℝ}
    (hz : IsSPPFeasible A z) (hc : ∀ j, 0 ≤ c j) {j : J}
    (hj : j ∉ colGenFinalCols A c z) : colGenSolve A c z j = 0 := by
  have hOpt := exists_restrictedOpt_colGenFinalCols hz hc
  rw [colGenSolve_def]
  simp only [hOpt, ↓reduceDIte]
  exact extendByZero_of_notMem _ hj

/-- When `z` is SPP-feasible and `0 ≤ c j` for all `j`, restricting `colGenSolve A c z` to
`colGenFinalCols A c z` yields an optimal restricted 0-1 Set Partitioning solution. -/
theorem isRestrictedSPPOptimal_restrictVec_colGenSolve {A : Matrix I J ℝ} {c z : J → ℝ}
    (hz : IsSPPFeasible A z) (hc : ∀ j, 0 ≤ c j) :
    IsRestrictedSPPOptimal A c (colGenFinalCols A c z)
      (restrictVec (colGenFinalCols A c z) (colGenSolve A c z)) := by
  have hOpt := exists_restrictedOpt_colGenFinalCols hz hc
  rw [colGenSolve_def]
  simp only [hOpt, ↓reduceDIte, restrictVec_extendByZero]
  exact Classical.choose_spec hOpt

/-- When `z` is SPP-feasible and `0 ≤ c j` for all `j`, `colGenSolve A c z` is a feasible 0-1 Set
Partitioning solution on the full matrix `A`. -/
theorem isSPPFeasible_colGenSolve {A : Matrix I J ℝ} {c z : J → ℝ} (hz : IsSPPFeasible A z)
    (hc : ∀ j, 0 ≤ c j) :
    IsSPPFeasible A (colGenSolve A c z) := by
  have hOpt := exists_restrictedOpt_colGenFinalCols hz hc
  rw [colGenSolve_def]
  simp only [hOpt, ↓reduceDIte]
  have hxK := Classical.choose_spec hOpt
  rw [isRestrictedSPPOptimal_def] at hxK
  exact isSPPFeasible_submatrixCols_iff.mp hxK.isSPPFeasible

/-- When `z` is SPP-feasible and `0 ≤ c j` for all `j`, the objective value of `colGenSolve A c z`
equals `restrictedSPPOptVal A c (colGenFinalCols A c z)`. -/
theorem dotProduct_colGenSolve_eq_restrictedSPPOptVal {A : Matrix I J ℝ} {c z : J → ℝ}
    (hz : IsSPPFeasible A z) (hc : ∀ j, 0 ≤ c j) :
    c ⬝ᵥ colGenSolve A c z = restrictedSPPOptVal A c (colGenFinalCols A c z) := by
  have hOpt := exists_restrictedOpt_colGenFinalCols hz hc
  rw [colGenSolve_def]
  simp only [hOpt, ↓reduceDIte, dotProduct_extendByZero]
  have hxK := Classical.choose_spec hOpt
  rw [isRestrictedSPPOptimal_def] at hxK
  rw [hxK.dotProduct_eq_sppOptVal, restrictedSPPOptVal_def]

/-- Global lower bound on `colGenSolve`: `sppOptVal A c ≤ c ⬝ᵥ colGenSolve A c z` whenever `z` is
SPP-feasible and `0 ≤ c j` for all `j`. -/
theorem sppOptVal_le_dotProduct_colGenSolve {A : Matrix I J ℝ} {c z : J → ℝ}
    (hz : IsSPPFeasible A z) (hc : ∀ j, 0 ≤ c j) :
    sppOptVal A c ≤ c ⬝ᵥ colGenSolve A c z :=
  sppOptVal_le_of_isSPPFeasible (isSPPFeasible_colGenSolve hz hc)

/-- Improvement guarantee over the initial solution: `c ⬝ᵥ colGenSolve A c z ≤ c ⬝ᵥ z` whenever
`z` is SPP-feasible and `0 ≤ c j` for all `j`. -/
theorem dotProduct_colGenSolve_le_init {A : Matrix I J ℝ} {c z : J → ℝ}
    (hz : IsSPPFeasible A z) (hc : ∀ j, 0 ≤ c j) :
    c ⬝ᵥ colGenSolve A c z ≤ c ⬝ᵥ z := by
  rw [dotProduct_colGenSolve_eq_restrictedSPPOptVal hz hc, ← colGenTraceSeq_colGenIterCount hz hc]
  exact (isColGenTrace_colGenTraceSeq hz hc).restrictedSPPOptVal_le_init hz

end TracesAndSolver

/-! ### Concrete `Fin 3` benchmark witnesses -/

section BenchmarkWitnesses

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ j : Fin 3, P j := fun j ↦ by fin_cases j <;> assumption

private def colGenBenchFamily : Fin 3 → Set (Fin 3)
  | 0 => Set.univ
  | 1 => {0, 1}
  | 2 => {2}

private noncomputable def colGenBenchCost : Fin 3 → ℝ
  | 0 => 1
  | 1 => 1 / 4
  | 2 => 1 / 4

private def colGenBenchSeq : ℕ → Finset (Fin 3)
  | 0 => {0}
  | 1 => {0, 2}
  | _ => Finset.univ

private lemma isSPPFeasible_colGenBench_init :
    IsSPPFeasible (incidenceMatrix colGenBenchFamily) (indicatorVec ({0} : Finset (Fin 3))) := by
  rw [← isSetPartition_iff_isSPPFeasible_indicatorVec, isSetPartition_iff_forall_existsUnique]
  intro i; refine ⟨0, ⟨by decide, by simp [colGenBenchFamily]⟩, ?_⟩
  rintro j ⟨hjK, -⟩; fin_cases j <;> simp at hjK ⊢

private lemma isSPPFeasible_colGenBench_opt :
    IsSPPFeasible (incidenceMatrix colGenBenchFamily)
      (indicatorVec ({1, 2} : Finset (Fin 3))) := by
  rw [← isSetPartition_iff_isSPPFeasible_indicatorVec, isSetPartition_iff_forall_existsUnique]
  refine forall_fin3 ?_ ?_ ?_
  · refine ⟨1, ⟨by decide, by simp [colGenBenchFamily]⟩, ?_⟩
    rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [colGenBenchFamily] at hjK hiU ⊢
  · refine ⟨1, ⟨by decide, by simp [colGenBenchFamily]⟩, ?_⟩
    rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [colGenBenchFamily] at hjK hiU ⊢
  · refine ⟨2, ⟨by decide, by simp [colGenBenchFamily]⟩, ?_⟩
    rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [colGenBenchFamily] at hjK hiU ⊢

private lemma transpose_mulVec_colGenBench (y : Fin 3 → ℝ) (j : Fin 3) :
    ((incidenceMatrix colGenBenchFamily)ᵀ *ᵥ y) j =
      match j with | 0 => y 0 + y 1 + y 2 | 1 => y 0 + y 1 | 2 => y 2 := by
  rw [incidenceMatrix_transpose_mulVec, Fin.sum_univ_three]
  fin_cases j <;> simp [colGenBenchFamily, add_assoc]

/-- Concrete two-step `Fin 3` witness for `IsColGenTrace` on a Set Partitioning incidence matrix
with costs in `(0, 1]`: starting from `z = indicatorVec {0}` of cost `1`, the trace successively
adds negative-reduced-cost columns `2` and `1`, lowers `rmpLPOptVal` from `1` to `1 / 2`, and
recovers the global 0-1 optimum of cost `1 / 2 < 1`. -/
theorem exists_isColGenTrace_multiStep_fin3 :
    ∃ (U : Fin 3 → Set (Fin 3)) (c z : Fin 3 → ℝ) (seq : ℕ → Finset (Fin 3)),
      (∀ j, 0 < c j ∧ c j ≤ 1) ∧ IsSPPFeasible (incidenceMatrix U) z ∧
        IsColGenTrace (incidenceMatrix U) c z 2 seq ∧
        rmpLPOptVal (incidenceMatrix U) c (seq 2) < rmpLPOptVal (incidenceMatrix U) c (seq 0) ∧
        restrictedSPPOptVal (incidenceMatrix U) c (seq 2) = sppOptVal (incidenceMatrix U) c ∧
        restrictedSPPOptVal (incidenceMatrix U) c (seq 2) < c ⬝ᵥ z := by
  let A := incidenceMatrix colGenBenchFamily
  let c := colGenBenchCost
  let z := indicatorVec ({0} : Finset (Fin 3))
  let y0 : Fin 3 → ℝ := fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => 1
  let y1 : Fin 3 → ℝ := fun i ↦ match i with | 0 => 3 / 4 | 1 => 0 | 2 => 1 / 4
  let y2 : Fin 3 → ℝ := fun i ↦ match i with | 0 => 1 / 4 | 1 => 0 | 2 => 1 / 4
  have hy0Opt : IsDRMP1Optimal A c {0} y0 := by
    rw [isDRMP1Optimal_iff]
    refine ⟨isDRMP1Feasible_iff.mpr fun j hj ↦ ?_, fun y' hy' ↦ ?_⟩
    · fin_cases j <;> simp at hj; rw [transpose_mulVec_colGenBench]
      norm_num [y0, c, colGenBenchCost]
    · have h0 := isDRMP1Feasible_iff.mp hy' 0 (by decide)
      rw [transpose_mulVec_colGenBench] at h0; simp only [Fin.sum_univ_three]
      norm_num [y0, c, colGenBenchCost] at h0 ⊢; linarith
  have hRC0 : ∀ k : Fin 3, reducedCost A c y0 k =
      match k with | 0 => 0 | 1 => 1 / 4 | 2 => -(3 / 4) := fun k ↦ by
    rw [reducedCost_apply, transpose_mulVec_colGenBench]
    fin_cases k <;> norm_num [y0, c, colGenBenchCost]
  have hCand0 : colGenCand A c {0} y0 = {2} := by
    refine Finset.ext (forall_fin3 (by simp) ?_ ?_)
    · rw [mem_colGenCand_iff]
      exact ⟨fun h ↦ by linarith [h.2.2, hRC0 1], fun h ↦ by simp at h⟩
    · rw [mem_colGenCand_iff]
      refine ⟨fun _ ↦ by decide,
        fun _ ↦ ⟨by decide, forall_fin3 ?_ ?_ ?_, by rw [hRC0 2]; norm_num⟩⟩
      · intro hk; exact False.elim (hk (by decide))
      · intro _; rw [hRC0 2, hRC0 1]; norm_num
      · intro _; exact le_rfl
  have hy1Opt : IsDRMP1Optimal A c {0, 2} y1 := by
    rw [isDRMP1Optimal_iff]
    refine ⟨isDRMP1Feasible_iff.mpr fun j hj ↦ ?_, fun y' hy' ↦ ?_⟩
    · fin_cases j <;> simp at hj <;>
        rw [transpose_mulVec_colGenBench] <;> norm_num [y1, c, colGenBenchCost]
    · have h0 := isDRMP1Feasible_iff.mp hy' 0 (by decide)
      rw [transpose_mulVec_colGenBench] at h0; simp only [Fin.sum_univ_three]
      norm_num [y1, c, colGenBenchCost] at h0 ⊢; linarith
  have hRC1 : ∀ k : Fin 3, reducedCost A c y1 k =
      match k with | 0 => 0 | 1 => -(1 / 2) | 2 => 0 := fun k ↦ by
    rw [reducedCost_apply, transpose_mulVec_colGenBench]
    fin_cases k <;> norm_num [y1, c, colGenBenchCost]
  have hCand1 : colGenCand A c {0, 2} y1 = {1} := by
    refine Finset.ext (forall_fin3 (by simp) ?_ (by simp))
    rw [mem_colGenCand_iff]
    refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, forall_fin3 ?_ ?_ ?_, by rw [hRC1 1]; norm_num⟩⟩
    · intro hk; exact False.elim (hk (by decide))
    · intro _; exact le_rfl
    · intro hk; exact False.elim (hk (by decide))
  have hy2Opt : IsDRMP1Optimal A c Finset.univ y2 := by
    rw [isDRMP1Optimal_iff]
    refine ⟨isDRMP1Feasible_iff.mpr fun j _ ↦ ?_, fun y' hy' ↦ ?_⟩
    · fin_cases j <;> rw [transpose_mulVec_colGenBench] <;> norm_num [y2, c, colGenBenchCost]
    · have h1 := isDRMP1Feasible_iff.mp hy' 1 (Finset.mem_univ 1)
      have h2 := isDRMP1Feasible_iff.mp hy' 2 (Finset.mem_univ 2)
      rw [transpose_mulVec_colGenBench] at h1 h2; simp only [Fin.sum_univ_three]
      norm_num [y2, c, colGenBenchCost] at h1 h2 ⊢; linarith
  have hTrace : IsColGenTrace A c z 2 colGenBenchSeq := by
    rw [isColGenTrace_iff]
    refine ⟨by simp [colGenBenchSeq, z], fun t ht ↦ ?_, ⟨y2, hy2Opt, colGenCand_univ A c y2⟩⟩
    interval_cases t <;> simp only [colGenBenchSeq]
    · exact ⟨y0, hy0Opt, by rw [hCand0]; exact Finset.singleton_nonempty 2,
        by ext j; rw [hCand0]; fin_cases j <;> simp⟩
    · exact ⟨y1, hy1Opt, by rw [hCand1]; exact Finset.singleton_nonempty 1,
        by ext j; rw [hCand1]; fin_cases j <;> simp⟩
  refine ⟨colGenBenchFamily, c, z, colGenBenchSeq, ?_, isSPPFeasible_colGenBench_init, hTrace,
    ?_, restrictedSPPOptVal_univ A c, ?_⟩
  · intro j; fin_cases j <;> norm_num [c, colGenBenchCost]
  · have hVal0 : rmpLPOptVal A c (colGenBenchSeq 0) = 1 := by
      simp only [colGenBenchSeq, ← hy0Opt.sum_eq_rmpLPOptVal, Fin.sum_univ_three]; norm_num [y0]
    have hVal2 : rmpLPOptVal A c (colGenBenchSeq 2) = 1 / 2 := by
      simp only [colGenBenchSeq, ← hy2Opt.sum_eq_rmpLPOptVal, Fin.sum_univ_three]; norm_num [y2]
    linarith
  · simp only [colGenBenchSeq, z, dotProduct_indicatorVec, restrictedSPPOptVal_univ]
    have hLe := sppOptVal_le_of_isSPPFeasible (c := c) isSPPFeasible_colGenBench_opt
    rw [dotProduct_indicatorVec] at hLe
    have hSum12 : ∑ j ∈ ({1, 2} : Finset (Fin 3)), c j = 1 / 2 := by norm_num [c, colGenBenchCost]
    have hSum0 : ∑ j ∈ ({0} : Finset (Fin 3)), c j = 1 := by norm_num [c, colGenBenchCost]
    linarith

/-- Concrete `Fin 3` witness for `IsColGenTrace` terminating at a strict subset `seq 1 ≠
Finset.univ` via `0 < colGenAlpha`: column `2` has positive reduced cost at `seq 1 = {0, 1}` and is
never generated, while Step 3 still recovers the global optimum. -/
theorem exists_isColGenTrace_properSubset_fin3 :
    ∃ (U : Fin 3 → Set (Fin 3)) (c z : Fin 3 → ℝ) (seq : ℕ → Finset (Fin 3)),
      IsSPPFeasible (incidenceMatrix U) z ∧ IsColGenTrace (incidenceMatrix U) c z 1 seq ∧
        seq 1 ≠ Finset.univ ∧
        restrictedSPPOptVal (incidenceMatrix U) c (seq 1) = sppOptVal (incidenceMatrix U) c ∧
        restrictedSPPOptVal (incidenceMatrix U) c (seq 1) < c ⬝ᵥ z := by
  let U : Fin 3 → Set (Fin 3) := fun j ↦ match j with | 0 => Set.univ | 1 => Set.univ | 2 => {0}
  let c : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => 1 / 2 | 2 => 1
  let z : Fin 3 → ℝ := indicatorVec ({0} : Finset (Fin 3))
  let seq : ℕ → Finset (Fin 3) := fun t ↦ match t with | 0 => {0} | _ => {0, 1}
  let A := incidenceMatrix U
  let y0 : Fin 3 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 0
  let y1 : Fin 3 → ℝ := fun i ↦ match i with | 0 => 1 / 2 | 1 => 0 | 2 => 0
  have hMulVec : ∀ (y : Fin 3 → ℝ) (j : Fin 3),
      (Aᵀ *ᵥ y) j = match j with | 0 => y 0 + y 1 + y 2 | 1 => y 0 + y 1 + y 2 | 2 => y 0 :=
    fun y j ↦ by rw [incidenceMatrix_transpose_mulVec, Fin.sum_univ_three]; fin_cases j <;>
      simp [U, add_assoc]
  have hzFeas : IsSPPFeasible A z := by
    rw [← isSetPartition_iff_isSPPFeasible_indicatorVec, isSetPartition_iff_forall_existsUnique]
    intro i; refine ⟨0, ⟨by decide, by simp [U]⟩, ?_⟩
    rintro j ⟨hjK, -⟩; fin_cases j <;> simp at hjK ⊢
  have hy0Opt : IsDRMP1Optimal A c {0} y0 := by
    rw [isDRMP1Optimal_iff]
    refine ⟨isDRMP1Feasible_iff.mpr fun j hj ↦ ?_, fun y' hy' ↦ ?_⟩
    · fin_cases j <;> simp at hj; rw [hMulVec]; norm_num [y0, c]
    · have h0 := isDRMP1Feasible_iff.mp hy' 0 (by decide)
      rw [hMulVec] at h0; simp only [Fin.sum_univ_three]; norm_num [y0, c] at h0 ⊢; linarith
  have hRC0 : ∀ k : Fin 3, reducedCost A c y0 k =
      match k with | 0 => 0 | 1 => -(1 / 2) | 2 => 0 := fun k ↦ by
    rw [reducedCost_apply, hMulVec]; fin_cases k <;> norm_num [y0, c]
  have hCand0 : colGenCand A c {0} y0 = {1} := by
    refine Finset.ext (forall_fin3 (by simp) ?_ ?_)
    · rw [mem_colGenCand_iff]
      refine ⟨fun _ ↦ by decide,
        fun _ ↦ ⟨by decide, forall_fin3 ?_ ?_ ?_, by rw [hRC0 1]; norm_num⟩⟩
      · intro hk; exact False.elim (hk (by decide))
      · intro _; exact le_rfl
      · intro _; rw [hRC0 1, hRC0 2]; norm_num
    · rw [mem_colGenCand_iff]
      exact ⟨fun h ↦ by linarith [h.2.2, hRC0 2], fun h ↦ by simp at h⟩
  have hy1Opt : IsDRMP1Optimal A c {0, 1} y1 := by
    rw [isDRMP1Optimal_iff]
    refine ⟨isDRMP1Feasible_iff.mpr fun j hj ↦ ?_, fun y' hy' ↦ ?_⟩
    · fin_cases j <;> simp at hj <;> rw [hMulVec] <;> norm_num [y1, c]
    · have h1 := isDRMP1Feasible_iff.mp hy' 1 (by decide)
      rw [hMulVec] at h1; simp only [Fin.sum_univ_three]; norm_num [y1, c] at h1 ⊢; linarith
  have hCand1 : colGenCand A c {0, 1} y1 = ∅ := colGenCand_eq_empty_iff.mpr <|
    forall_fin3 (fun h ↦ False.elim (h (by decide))) (fun h ↦ False.elim (h (by decide)))
      fun _ ↦ by rw [reducedCost_apply, hMulVec]; norm_num [y1, c]
  have hTrace : IsColGenTrace A c z 1 seq := by
    rw [isColGenTrace_iff]
    refine ⟨by simp [seq, z], fun t ht ↦ ?_, ⟨y1, hy1Opt, hCand1⟩⟩
    interval_cases t; simp only [seq]
    exact ⟨y0, hy0Opt, by rw [hCand0]; exact Finset.singleton_nonempty 1,
      by ext j; rw [hCand0]; fin_cases j <;> simp⟩
  have hFeas1 : IsSPPFeasible A (indicatorVec ({1} : Finset (Fin 3))) := by
    rw [← isSetPartition_iff_isSPPFeasible_indicatorVec, isSetPartition_iff_forall_existsUnique]
    intro i; refine ⟨1, ⟨by decide, by simp [U]⟩, ?_⟩
    rintro j ⟨hjK, -⟩; fin_cases j <;> simp at hjK ⊢
  have hRestrLe : restrictedSPPOptVal A c {0, 1} ≤ 1 / 2 := by
    have hSub1 : binarySupport (indicatorVec ({1} : Finset (Fin 3))) ⊆ ({0, 1} : Finset (Fin 3)) :=
      by rw [binarySupport_indicatorVec]; decide
    obtain ⟨_, _, -, hVal, hLe⟩ :=
      exists_isRestrictedSPPOptimal_of_binarySupport_subset c hFeas1 hSub1
    rw [hVal, dotProduct_indicatorVec] at hLe; simpa [c] using hLe
  have hRmpEq : rmpLPOptVal A c (seq 1) = 1 / 2 := by
    simp only [seq, ← hy1Opt.sum_eq_rmpLPOptVal, Fin.sum_univ_three]; norm_num [y1]
  have hGe : (1 / 2 : ℝ) ≤ sppOptVal A c := by
    rw [← hRmpEq, hTrace.rmpLPOptVal_eq_univ]
    exact hTrace.rmpLPOptVal_univ_le_sppOptVal hzFeas fun j ↦ by fin_cases j <;> norm_num [c]
  have hLeSpp : sppOptVal A c ≤ restrictedSPPOptVal A c {0, 1} :=
    hTrace.sppOptVal_le_restrictedSPPOptVal hzFeas
  refine ⟨U, c, z, seq, hzFeas, hTrace, ?_, by simp only [seq]; linarith, ?_⟩
  · intro hUniv
    have h2 : (2 : Fin 3) ∈ seq 1 := by rw [hUniv]; exact Finset.mem_univ 2
    simp [seq] at h2
  · simp only [seq, z, dotProduct_indicatorVec]
    have hSum0 : ∑ j ∈ ({0} : Finset (Fin 3)), c j = 1 := by norm_num [c]
    linarith

/-- Negative `Fin 3` witness for `IsColGenTerminal`: an initial feasible support `{0}` where EVERY
`DRMP1`-optimal dual vector admits a strictly negative reduced cost outside `{0}`, so `{0}` is not
terminal. -/
theorem exists_not_isColGenTerminal_fin3 :
    ∃ (U : Fin 3 → Set (Fin 3)) (c z : Fin 3 → ℝ),
      (∀ j, 0 < c j ∧ c j ≤ 1) ∧ IsSPPFeasible (incidenceMatrix U) z ∧
        ¬ IsColGenTerminal (incidenceMatrix U) c (binarySupport z) := by
  let A := incidenceMatrix colGenBenchFamily
  let c := colGenBenchCost
  let z := indicatorVec ({0} : Finset (Fin 3))
  let y0 : Fin 3 → ℝ := fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => 1
  have hy0Feas : IsDRMP1Feasible A c {0} y0 := by
    rw [isDRMP1Feasible_iff]; intro j hj; fin_cases j <;> simp at hj
    rw [transpose_mulVec_colGenBench]; norm_num [y0, c, colGenBenchCost]
  refine ⟨colGenBenchFamily, c, z, fun j ↦ by fin_cases j <;> norm_num [c, colGenBenchCost],
    isSPPFeasible_colGenBench_init, ?_⟩
  rw [binarySupport_indicatorVec]
  rintro ⟨y, hyOpt, hEmp⟩
  have hSumGe : 1 ≤ y 0 + y 1 + y 2 := by
    have h := hyOpt.sum_le hy0Feas
    simp only [Fin.sum_univ_three] at h; norm_num [y0] at h; linarith
  have h1 := colGenCand_eq_empty_iff.mp hEmp 1 (by decide)
  have h2 := colGenCand_eq_empty_iff.mp hEmp 2 (by decide)
  rw [reducedCost_apply, transpose_mulVec_colGenBench] at h1 h2
  simp only [c, colGenBenchCost] at h1 h2; linarith

end BenchmarkWitnesses

end Papers.arxiv_2503_16652
